// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.
//
// This file incorporates work covered by the following copyright and
// permission notice:
//
//   Copyright (c) Mullvad VPN AB. All rights reserved.
//   Copyright (c) 2019 Cloudflare, Inc. All rights reserved.
//
// SPDX-License-Identifier: MPL-2.0
use vstd::prelude::*;
use crate::protocol::ghost_log_core::*;
use crate::protocol::WireGuard::crypto::*;
use crate::protocol::WireGuard::safety::inv;
use crate::protocol::WireGuard::state::{self as model, *};
use super::errors::WireGuardError;
use super::handshake::{none_new, still_timely, Handshake};
use super::host::{horizon, only_looked, Host, Rng};
use super::journal::*;
use super::notes::{forgotten, no_new_on, no_new_time, session_time_set, shown_times, time_set, times_from, times_of, times_on, times_stay};
use super::packet::{Packet, WgKind};
use super::ring::{self, aged, vacant};
use super::session::Session;
use super::time::{from_millis, from_secs, Duration, Instant, RangeInclusive};
use super::tunn::*;

verus! {

// Timer durations in nanoseconds.
// https://www.wireguard.com/papers/wireguard.pdf#page=14
// [port, T1]
pub(super) const REKEY_AFTER_TIME: Duration = 120_000_000_000;
pub(super) const REJECT_AFTER_TIME: Duration = 180_000_000_000;
pub(super) const REKEY_ATTEMPT_TIME: Duration = 90_000_000_000;
pub(super) const REKEY_TIMEOUT: Duration = 5_000_000_000;
pub(super) const KEEPALIVE_TIMEOUT: Duration = 10_000_000_000;
pub(super) const COOKIE_EXPIRATION_TIME: Duration = 120_000_000_000;
pub(super) const MAX_JITTER: Duration = 333_000_000;

// [port, T5] [port, T14]
#[derive(Clone, Copy)]
pub enum TimerName {
    /// Current time, updated each call to `update_timers`
    TimeCurrent,
    /// Time when last handshake was completed
    TimeSessionEstablished,
    /// Time the last attempt for a new handshake began
    TimeLastHandshakeStarted,
    /// Time we last received and authenticated a packet
    TimeLastPacketReceived,
    /// Time we last send a packet
    TimeLastPacketSent,
    /// Time we last received a valid data packet, except keepalives
    TimeLastDataPacketReceived,
    /// Time we last sent a data packet, except keepalives
    TimeLastDataPacketSent,
    /// Time we last received a cookie
    TimeCookieReceived,
    /// Time we last sent persistent keepalive
    TimePersistentKeepalive,
}

pub use self::TimerName::*;

impl TimerName {
    pub open spec fn at(self) -> int {
        match self {
            TimeCurrent => 0, TimeSessionEstablished => 1, TimeLastHandshakeStarted => 2, TimeLastPacketReceived => 3, TimeLastPacketSent => 4,
            TimeLastDataPacketReceived => 5, TimeLastDataPacketSent => 6, TimeCookieReceived => 7, TimePersistentKeepalive => 8,
        }
    }

    /// `self as usize`
    // [port, T5]
    pub(super) fn idx(self) -> (i: usize)
        ensures i == self.at(), i < 9,
    {
        match self {
            TimeCurrent => 0, TimeSessionEstablished => 1, TimeLastHandshakeStarted => 2, TimeLastPacketReceived => 3, TimeLastPacketSent => 4,
            TimeLastDataPacketReceived => 5, TimeLastDataPacketSent => 6, TimeCookieReceived => 7, TimePersistentKeepalive => 8,
        }
    }
}

/// Tuning of WireGuard timers.
///
/// Each timeout is sampled uniformly from its range when the corresponding timer is armed.
///
/// The defaults match the timings from the WireGuard paper.
///
/// # Note
///
/// Tweaking these values will cause your tunnel to deviate from the WireGuard spec. Use with
/// caution.
// [port, T1] [port, T5] [port, T14]
#[derive(Clone, Copy)]
pub struct TimerParams {
    /// How long to wait, after receiving a data packet without sending anything back, before
    /// sending a passive keepalive.
    ///
    /// Sampled when the passive keepalive timer is armed.
    pub keepalive_timeout: RangeInclusive,
    /// How long to wait, after sending a data packet without hearing anything back, before
    /// initiating a new handshake.
    ///
    /// Sampled when the new-handshake timer is armed.
    pub new_handshake_timeout: RangeInclusive,
    /// How long to wait before retransmitting an unanswered handshake initiation.
    ///
    /// Sampled each time a handshake initiation is sent.
    pub rekey_timeout: RangeInclusive,
    /// Session age after which the initiator initiates a new handshake when sending data.
    ///
    /// Sampled when a session is established.
    pub rekey_after_time: RangeInclusive,
}

impl TimerParams {
    /// Section 6.1, and for the ranges what the Linux kernel does.
    pub open spec fn usual() -> TimerParams {
        TimerParams {
            keepalive_timeout: RangeInclusive { start: 10_000_000_000, end: 10_000_000_000 },
            new_handshake_timeout: RangeInclusive { start: 15_000_000_000, end: 15_333_000_000 },
            rekey_timeout: RangeInclusive { start: 5_000_000_000, end: 5_333_000_000 },
            rekey_after_time: RangeInclusive { start: 120_000_000_000, end: 120_000_000_000 },
        }
    }

    // [port, T5] [port, T6]
    pub fn default() -> (p: Self)
        ensures p == TimerParams::usual(),
    {
        TimerParams {
            keepalive_timeout: RangeInclusive { start: KEEPALIVE_TIMEOUT, end: KEEPALIVE_TIMEOUT },
            new_handshake_timeout: RangeInclusive { start: KEEPALIVE_TIMEOUT + REKEY_TIMEOUT, end: KEEPALIVE_TIMEOUT + REKEY_TIMEOUT + MAX_JITTER },
            rekey_timeout: RangeInclusive { start: REKEY_TIMEOUT, end: REKEY_TIMEOUT + MAX_JITTER },
            rekey_after_time: RangeInclusive { start: REKEY_AFTER_TIME, end: REKEY_AFTER_TIME },
        }
    }
}

// [port, T1] [port, T14]
pub struct Timers {
    /// Is the owner of the timer the initiator or the responder for the last handshake?
    pub is_initiator: bool,
    /// Start time of the tunnel
    pub time_started: Instant,
    pub timers: [Duration; 9],
    pub session_timers: [Duration; 8],
    /// Time the first data packet was received without us sending anything back, if any.
    /// A passive keepalive is due `keepalive_timeout` after this time.
    pub want_keepalive: Option<Duration>,
    /// First data packet sent without hearing back
    pub want_handshake: Option<Duration>,
    pub persistent_keepalive: Option<Duration>,
    pub persistent_keepalive_due: bool,
    /// Timer deadline ranges that the sampled deadlines below are drawn from.
    pub params: TimerParams,
    /// Current passive keepalive deadline.
    /// Sampled from [`TimerParams::keepalive_timeout`] when `want_keepalive` is armed.
    pub keepalive_timeout: Duration,
    /// Current new-handshake-after-silence deadline.
    /// Sampled from [`TimerParams::new_handshake_timeout`] when `want_handshake` is armed.
    pub new_handshake_timeout: Duration,
    /// Current handshake retransmit deadline (including jitter).
    /// Sampled from [`TimerParams::rekey_timeout`] on each handshake initiation.
    pub rekey_timeout: Duration,
    /// Current rekey-after-time deadline.
    /// Sampled from [`TimerParams::rekey_after_time`] when a session is established.
    pub rekey_after_time: Duration,
}

/// So many seconds between two keepalives; none for no number, or for 0.
pub open spec fn interval(seconds: Option<u16>) -> Option<Duration> {
    match seconds { Some(s) => if s > 0 { Some((s as nat * 1_000_000_000) as u128) } else { None }, None => None }
}

impl Timers {
    pub open spec fn at(&self, name: TimerName) -> nat { self.timers@[name.at()] as nat }

    /// No time recorded is after the current one.
    pub open spec fn wf(&self) -> bool {
        &&& forall|i: int| 0 <= i < 9 ==> #[trigger] self.timers@[i] <= self.timers@[0]
        &&& forall|i: int| 0 <= i < 8 ==> #[trigger] self.session_timers@[i] <= self.timers@[0]
        &&& self.want_keepalive matches Some(t) ==> t <= self.timers@[0]
        &&& self.want_handshake matches Some(t) ==> t <= self.timers@[0]
        &&& self.drawn()
    }

    /// The deadlines are from the tuning.
    pub open spec fn drawn(&self) -> bool {
        &&& self.params.keepalive_timeout.has(self.keepalive_timeout) && self.params.new_handshake_timeout.has(self.new_handshake_timeout)
        &&& self.params.rekey_timeout.has(self.rekey_timeout) && self.params.rekey_after_time.has(self.rekey_after_time)
    }

    /// The times that the model has too.
    pub open spec fn same_times(&self, old: Timers) -> bool {
        &&& self.time_started == old.time_started && self.session_timers == old.session_timers
        &&& self.at(TimeCurrent) == old.at(TimeCurrent) && self.at(TimeSessionEstablished) == old.at(TimeSessionEstablished)
        &&& self.at(TimeLastHandshakeStarted) == old.at(TimeLastHandshakeStarted) && self.at(TimeCookieReceived) == old.at(TimeCookieReceived)
    }

    /// What the caller chose: the interval of the keepalive, and the tuning.
    pub open spec fn same_settings(&self, old: Timers) -> bool { self.persistent_keepalive == old.persistent_keepalive && self.params == old.params }

    /// A keepalive every so many seconds; none for no number, or for 0.
    pub open spec fn set_to(&self, seconds: Option<u16>) -> bool {
        self.persistent_keepalive == interval(seconds)
    }

    /// `self[name]`
    // [port, T5]
    pub(super) fn get(&self, name: TimerName) -> (d: Duration)
        ensures d == self.at(name),
    {
        self.timers[name.idx()]
    }

    /// `self[name] = d`
    // [port, T5]
    pub(super) fn set(&mut self, name: TimerName, d: Duration)
        ensures *self == (Timers { timers: self.timers, ..*old(self) }), self.timers@ == old(self).timers@.update(name.at(), d),
    {
        let i = name.idx();
        self.timers[i] = d;
    }

    // [port, T1] [port, T3] [port, T5]
    pub(super) fn new<H: Host>(persistent_keepalive: Option<u16>, host: &mut H) -> (t: Timers)
        ensures
            t.wf(), old(host).clock() <= t.time_started.t, host.clock() == t.time_started.t, host.drawn() == old(host).drawn(),
            forall|n: TimerName| #[trigger] t.at(n) == 0, forall|i: int| 0 <= i < 8 ==> #[trigger] t.session_timers@[i] == 0,
            host.dates() == old(host).dates(), host.looks() == old(host).looks() + 1, t.set_to(persistent_keepalive), t.params == TimerParams::usual(),
            t.want_keepalive is None, t.want_handshake is None,
    {
        let persistent_keepalive = match persistent_keepalive {
            Some(s) => if s > 0 { Some(from_secs(s as u64)) } else { None },
            None => None,
        };
        let mut timers = Timers {
            is_initiator: false,
            time_started: Instant::now(host),
            timers: [0u128; 9],
            session_timers: [0u128; 8],
            want_keepalive: None,
            want_handshake: None,
            persistent_keepalive,
            persistent_keepalive_due: persistent_keepalive.is_some(),
            params: TimerParams::default(),
            keepalive_timeout: 0,
            new_handshake_timeout: 0,
            rekey_timeout: 0,
            rekey_after_time: 0,
        };
        timers.dangerously_set_params(TimerParams::default());
        timers
    }

    /// Replace the timer params, resetting all sampled deadlines.
    ///
    /// See [TimerParams].
    // [port, T11] [port, T14]
    pub(super) fn dangerously_set_params(&mut self, params: TimerParams)
        ensures self.same_times(*old(self)), self.timers == old(self).timers, self.params == params, self.persistent_keepalive == old(self).persistent_keepalive,
            self.want_keepalive == old(self).want_keepalive, self.want_handshake == old(self).want_handshake, self.drawn(), no_new_time(*old(self), *self),
    {
        proof { reveal(times_of); }
        self.keepalive_timeout = params.keepalive_timeout.start;
        self.new_handshake_timeout = params.new_handshake_timeout.start;
        self.rekey_timeout = params.rekey_timeout.start;
        self.rekey_after_time = params.rekey_after_time.end;
        self.params = params;
    }

    // [port, T11] [port, T14]
    fn is_initiator(&self) -> bool {
        self.is_initiator
    }

    // We don't really clear the timers, but we set them to the current time to
    // so the reference time frame is the same
    // [port, T3]
    pub(super) fn clear<H: Host>(&mut self, host: &mut H)
        requires old(self).wf(),
        ensures
            self.wf(), self.session_timers == old(self).session_timers, self.time_started == old(self).time_started,
            forall|n: TimerName| #[trigger] self.at(n) == elapsed(host.clock(), old(self).time_started.t as nat, old(self).at(TimeCurrent)),
            only_looked(*old(host), *host, 1), self.same_settings(*old(self)), times_from(*old(self), *self, self.at(TimeCurrent)),
    {
        proof { reveal(times_of); }
        let now = self.now(host);
        for i in 0..9
            invariant
                self.session_timers == old(self).session_timers, self.time_started == old(self).time_started, self.same_settings(*old(self)),
                forall|j: int| 0 <= j < i ==> #[trigger] self.timers@[j] == now,
        {
            self.timers[i] = now;
        }
        self.want_handshake = None;
        self.want_keepalive = None;
        self.persistent_keepalive_due = self.persistent_keepalive.is_some();
        self.dangerously_set_params(self.params);
    }

    /// Compute the time elapsed since [`Self::time_started`] based on [`Instant::now`].
    /// This is guaranteed to be monotonic and no less than `self[TimeCurrent]`.
    /// It never panics.
    // [port, T11] [port, T14] [port, T1]
    pub(super) fn now<H: Host>(&self, host: &mut H) -> (d: Duration)
        ensures d == elapsed(host.clock(), self.time_started.t as nat, self.at(TimeCurrent)), only_looked(*old(host), *host, 1),
    {
        Instant::now(host)
            .checked_duration_since(self.time_started)
            .unwrap_or(0)
            .max(self.get(TimeCurrent))
    }
}

/// `b` is `a` but for the timers, and those the model has are the same.
pub open spec fn only_ticked<R: Rng>(a: Tunn<R>, b: Tunn<R>) -> bool {
    b == (Tunn { timers: b.timers, jitter_rng: b.jitter_rng, ..a }) && b.timers.same_times(a.timers) && (a.timers.wf() ==> b.timers.wf()) && no_new_time(a.timers, b.timers)
}

/// No time is after the clock.
proof fn none_ahead(t: Timers)
    requires t.wf(),
    ensures forall|i: int| 0 <= i < 8 ==> #[trigger] t.session_timers@[i] <= t.timers@[0],
{
}

/// The clock was set to `now`, and then `now` was noted for some sessions.
proof fn clock_on(a: Timers, b: Timers, c: Timers, now: Duration)
    requires
        a.wf(), a.timers@[0] <= now, b == (Timers { timers: b.timers, ..a }), b.timers@ == a.timers@.update(0, now),
        c == (Timers { session_timers: c.session_timers, ..b }), forall|i: int| 0 <= i < 8 ==> #[trigger] c.session_timers@[i] <= now, times_from(b, c, now as nat),
    ensures
        c.wf(), times_from(a, c, now as nat), c.at(TimeCurrent) == now, c.at(TimeSessionEstablished) == a.at(TimeSessionEstablished) <= now,
        c.at(TimeLastHandshakeStarted) == a.at(TimeLastHandshakeStarted) <= now, c.at(TimeCookieReceived) == a.at(TimeCookieReceived) <= now,
{
    time_set(a, b, 0, now);
    times_on(a, b, c, now as nat);
}

/// The model's timers may always run, and what they do.
proof fn may_run(s: State, reading: nat)
    requires s.open, s.seen <= reading,
    ensures
        can(s, Event::Clock { reading }),
        ({
            let (t, v) = (at_clock(s, reading), advance(s, Event::Clock { reading }));
            let u = at_cookie(t);
            &&& t.gave_up == s.gave_up && t.seen == reading && t.zero == s.zero && t.clock == elapsed(reading, s.zero, s.clock)
            &&& v == if t.gave_up { t } else if hopeless(u) { State { gave_up: true, ..cleared(u) } } else { u }
        }),
{
}

proof fn may_restart(u: State, reading: nat)
    requires u.open, u.seen <= reading,
    ensures can(State { gave_up: true, ..cleared(u) }, Event::Restart { reading }),
{
}

impl<R: Rng> Tunn<R> {
    // [port, T3]
    pub(super) fn timer_tick(&mut self, timer_name: TimerName)
        requires old(self).timers.wf(), !(timer_name is TimeCurrent),
        ensures
            *self == (Tunn { timers: self.timers, jitter_rng: self.jitter_rng, ..*old(self) }), self.timers.wf(),
            self.timers.time_started == old(self).timers.time_started, self.timers.session_timers == old(self).timers.session_timers,
            self.timers.same_settings(old(self).timers), no_new_time(old(self).timers, self.timers),
            forall|n: TimerName| #[trigger] self.timers.at(n) == if n == timer_name { old(self).timers.at(TimeCurrent) }
                else if n is TimePersistentKeepalive && (timer_name is TimeLastPacketReceived || timer_name is TimeLastPacketSent) { old(self).timers.at(TimeCurrent) }
                else { old(self).timers.at(n) },
    {
        proof { reveal(times_of); }
        let time = self.timers.get(TimeCurrent);

        match timer_name {
            TimeLastPacketReceived => {
                self.timers.want_handshake = None;
                self.timers.persistent_keepalive_due = false;

                // Reset persistent keepalive timer for any authenticated packet
                // Ref: https://github.com/torvalds/linux/blob/9716c086c8e8b141d35aa61f2e96a2e83de212a7/drivers/net/wireguard/timers.c#L215-L220
                self.timers.set(TimePersistentKeepalive, time);
            }
            TimeLastDataPacketReceived => if self.timers.want_keepalive.is_none() {
                self.timers.keepalive_timeout = self.sample_timer(self.timers.params.keepalive_timeout);
                self.timers.want_keepalive = Some(time);
            }
            // The Linux kernel schedules an extra keepalive here if one is already queued:
            // https://github.com/torvalds/linux/blob/9716c086c8e8b141d35aa61f2e96a2e83de212a7/drivers/net/wireguard/timers.c#L157-L166
            // This seems unnecessary?
            TimeLastPacketSent => {
                self.timers.want_keepalive = None;
                self.timers.persistent_keepalive_due = false;

                // Reset persistent keepalive timer for any authenticated packet
                // Ref: https://github.com/torvalds/linux/blob/9716c086c8e8b141d35aa61f2e96a2e83de212a7/drivers/net/wireguard/timers.c#L215-L220
                self.timers.set(TimePersistentKeepalive, time);
            }
            TimeLastDataPacketSent => if self.timers.want_handshake.is_none() {
                self.timers.new_handshake_timeout = self.sample_timer(self.timers.params.new_handshake_timeout);
                self.timers.want_handshake = Some(time);
            }
            _ => {}
        }

        self.timers.set(timer_name, time);
    }

    /// Sample a deadline uniformly from one of the [`TimerParams`] ranges.
    // [port, T3] [port, T6]
    pub(super) fn sample_timer(
        &mut self,
        range: RangeInclusive,
    ) -> (d: Duration)
        ensures *self == (Tunn { jitter_rng: self.jitter_rng, ..*old(self) }), range.has(d),
    {
        if range.start >= range.end {
            // Avoid consuming randomness for fixed deadlines.
            range.start
        } else {
            self.jitter_rng.random_range(range.start, range.end)
        }
    }

    // [port, T11] [port, T14]
    pub(super) fn timer_tick_session_established(
        &mut self,
        is_initiator: bool,
        session_idx: usize,
    )
        requires old(self).timers.wf(),
        ensures
            *self == (Tunn { timers: self.timers, jitter_rng: self.jitter_rng, ..*old(self) }), self.timers.wf(),
            self.timers.time_started == old(self).timers.time_started, self.timers.same_settings(old(self).timers),
            self.timers.session_timers@ == old(self).timers.session_timers@.update(session_idx as int % 8, old(self).timers.timers@[0]),
            forall|n: TimerName| #[trigger] self.timers.at(n) == if n is TimeSessionEstablished { old(self).timers.at(TimeCurrent) } else { old(self).timers.at(n) },
            no_new_time(old(self).timers, self.timers),
    {
        proof { reveal(times_of); }
        self.timer_tick(TimeSessionEstablished);
        let ghost mid = *self;
        assert(self.timers.at(TimeCurrent) == old(self).timers.at(TimeCurrent));
        self.timers.session_timers[session_idx % N_SESSIONS] = self.timers.get(TimeCurrent);
        self.timers.is_initiator = is_initiator;
        self.timers.rekey_after_time = self.sample_timer(self.timers.params.rekey_after_time);
        assert forall|n: TimerName| #[trigger] self.timers.at(n) == mid.timers.at(n) by {}
    }

    // We don't really clear the timers, but we set them to the current time to
    // so the reference time frame is the same
    // [port, T3] [port, T7]
    pub(super) fn clear_all<H: Host>(&mut self, host: &mut H)
        requires old(self).timers.wf(), old(self).indices_ok(),
        ensures
            *self == (Tunn { sessions: self.sessions, packet_queue: self.packet_queue, timers: self.timers, ..*old(self) }),
            vacant(self.sessions@), self.packet_queue@.len() == 0, self.timers.wf(), self.timers.session_timers == old(self).timers.session_timers,
            self.timers.time_started == old(self).timers.time_started, self.timers.same_settings(old(self).timers),
            forall|n: TimerName| #[trigger] self.timers.at(n) == elapsed(host.clock(), old(self).timers.time_started.t as nat, old(self).timers.at(TimeCurrent)),
            only_looked(*old(host), *host, 1), times_from(old(self).timers, self.timers, self.timers.at(TimeCurrent)),
    {
        self.drop_sessions();

        self.packet_queue.clear();

        self.timers.clear(host);
    }

    // [port, T3] [port, T7]
    #[verifier::spinoff_prover]
    fn update_session_timers(&mut self, time_now: Duration)
        requires
            old(self).indices_ok(), forall|i: int| 0 <= i < 8 ==> #[trigger] old(self).timers.session_timers@[i] <= time_now,
        ensures
            *self == (Tunn { sessions: self.sessions, timers: self.timers, ..*old(self) }),
            self.timers == (Timers { session_timers: self.timers.session_timers, ..old(self).timers }),
            forall|i: int| 0 <= i < 8 ==> aged(old(self).sessions@[i], old(self).timers.session_timers@[i], #[trigger] self.sessions@[i], self.timers.session_timers@[i], time_now),
            forall|i: int| 0 <= i < 8 ==> #[trigger] self.timers.session_timers@[i] <= time_now, times_from(old(self).timers, self.timers, time_now as nat),
    {
        for i in 0..N_SESSIONS
            invariant
                N_SESSIONS == 8,
                *self == (Tunn { sessions: self.sessions, timers: self.timers, ..*old(self) }),
                self.timers == (Timers { session_timers: self.timers.session_timers, ..old(self).timers }),
                old(self).indices_ok(),
                forall|j: int| 0 <= j < 8 ==> #[trigger] self.timers.session_timers@[j] <= time_now,
                forall|j: int| 0 <= j < i ==> aged(old(self).sessions@[j], old(self).timers.session_timers@[j], #[trigger] self.sessions@[j], self.timers.session_timers@[j], time_now),
                forall|j: int| i <= j < 8 ==> #[trigger] self.sessions@[j] == old(self).sessions@[j] && self.timers.session_timers@[j] == old(self).timers.session_timers@[j],
                times_from(old(self).timers, self.timers, time_now as nat),
        {
            let ghost mid = *self;
            assert(self.sessions@[i as int] == old(self).sessions@[i as int]);
            if time_now - self.timers.session_timers[i] > REJECT_AFTER_TIME {
                // Forget about expired sessions
                if let Some(session) = self.sessions[i].take() {
                    session.free(Tracked(self.turn.borrow_mut()));
                }
                self.timers.session_timers[i] = time_now;
            }
            proof {
                let (k, a, b) = (i as int, mid.sessions@, mid.timers.session_timers@);
                let gone = time_now - b[k] > REJECT_AFTER_TIME;
                assert(self.sessions@ =~= if gone { a.update(k, None) } else { a });
                assert(self.timers.session_timers@ =~= if gone { b.update(k, time_now) } else { b });
                if gone { session_time_set(mid.timers, self.timers, k, time_now); }
                assert(aged(old(self).sessions@[k], old(self).timers.session_timers@[k], self.sessions@[k], self.timers.session_timers@[k], time_now));
                assert forall|j: int| 0 <= j < k implies aged(old(self).sessions@[j], old(self).timers.session_timers@[j], #[trigger] self.sessions@[j], self.timers.session_timers@[j], time_now) by {
                    assert(self.sessions@[j] == a[j]);
                }
                assert forall|j: int| k < j < 8 implies #[trigger] self.sessions@[j] == old(self).sessions@[j] && self.timers.session_timers@[j] == old(self).timers.session_timers@[j] by {
                    assert(self.sessions@[j] == a[j]);
                }
            }
        }
    }

    /// Update the tunnel timers
    ///
    /// This returns `Ok(None)` if no action is needed, `Ok(Some(packet))` if a packet
    /// (keepalive or handshake) should be sent, or an error if something went wrong.
    // [port, T3] [port, T5] [port, T13]
    #[verifier::spinoff_prover]
    pub fn update_timers<H: Host>(&mut self, host: &mut H) -> (r: Result<Option<WgKind>, WireGuardError>)
        requires old(self).ready(*old(host)),
        ensures
            self.ready(*host), self.ran(*old(self), *old(host), *host),
            timers_ran(old(self).s(), self.done(*old(self)), r), self.stays(*old(self)),
    {
        hide(Journal::numbered);
        hide(can);
        hide(advance);
        hide(inv);
        hide(run);
        hide(legal);
        hide(outs);
        hide(initiates);
        hide(sent_or_waits);
        hide(timers_ran);
        hide(drop_old);
        hide(Journal::did);
        hide(fed);
        hide(Handshake::timely);
        hide(Handshake::tried);
        hide(times_from);
        hide(no_new_time);
        hide(Tunn::ready);
        hide(ring::held);
        hide(Timers::wf);
        let ghost (t0, s0, h0) = (*self, self.s(), *host);
        proof { self.starts(h0); }
        let mut handshake_initiation_required = false;
        let mut keepalive_required = false;

        // All the times are counted from tunnel initiation, for efficiency our timers are rounded
        // to a second, as there is no real benefit to having highly accurate timers.
        let now = self.timers.now(host);
        let ghost h1 = *host;
        let ghost e = Event::Clock { reading: host.clock() };
        proof {
            may_run(s0, h1.clock());
            fed_one(e, h0, h1);
            none_ahead(self.timers);
        }
        self.journal.act(Ghost(e));
        self.timers.set(TimeCurrent, now);
        let ghost tc = self.timers;

        self.update_session_timers(now);
        let ghost t = at_clock(s0, h1.clock());
        proof {
            clock_on(t0.timers, tc, self.timers, now);
            self.after_ageing(t0, h1.clock(), now);
            assert(t.clock == now);
            self.noted(t0, e, 0, 0);
            still_timely(t0.handshake, self.handshake, h0.clock(), h1.clock());
        }

        // Load timers only once:
        let session_established = self.timers.get(TimeSessionEstablished);
        let handshake_started = self.timers.get(TimeLastHandshakeStarted);
        let data_packet_received = self.timers.get(TimeLastDataPacketReceived);
        let data_packet_sent = self.timers.get(TimeLastDataPacketSent);
        let persistent_keepalive = self.timers.persistent_keepalive;

        {
            if self.handshake.is_expired() {
                proof {
                    self.clocked(t0, h0, h1, e);
                    did_nothing(self.journal);
                    fed_nothing(h1, h1);
                    none_new(self.handshake, self.handshake, h1.clock());
                    timers_end(t0, *self, *self, h0, h1, h1, e, seq![], Err(WireGuardError::ConnectionExpired));
                }
                return Err(WireGuardError::ConnectionExpired);
            }

            // Clear cookie after COOKIE_EXPIRATION_TIME
            if self.handshake.has_cookie()
                && now - self.timers.get(TimeCookieReceived) >= COOKIE_EXPIRATION_TIME
            {
                self.handshake.clear_cookie();
            }
            let ghost u = at_cookie(t);
            let ghost t1 = *self;
            proof { still_timely(t0.handshake, self.handshake, h0.clock(), h1.clock()); none_new(t0.handshake, self.handshake, h0.clock()); forgotten(t1.timers, t1.timers); assert(self.sees(u)) by { assert(self.handshake.pending() == t.pending); assert((State { seen: u.seen, sessions: u.sessions, made: u.made, past: u.past, ..self.state() }) =~= u); } }

            // All ephemeral private keys and symmetric session keys are zeroed out after
            // (REJECT_AFTER_TIME * 3) ms if no new keys have been exchanged.
            if now - session_established >= REJECT_AFTER_TIME * 3 {
                self.handshake.set_expired(Tracked(self.turn.borrow_mut()));
                self.clear_all(host);
                proof { may_restart(u, host.clock()); }
                self.journal.act(Ghost(Event::Restart { reading: host.clock() }));
                proof {
                    self.restarted(t1, u, h1, *host);
                    timers_end(t0, t1, *self, h0, h1, *host, e, seq![Event::Restart { reading: host.clock() }], Err(WireGuardError::ConnectionExpired));
                }
                return Err(WireGuardError::ConnectionExpired);
            }

            if let Some(time_init_sent) = self.handshake.timer() {
                // Handshake Initiation Retransmission
                if now - handshake_started >= REKEY_ATTEMPT_TIME {
                    // After REKEY_ATTEMPT_TIME ms of trying to initiate a new handshake,
                    // the retries give up and cease, and clear all existing packets queued
                    // up to be sent. If a packet is explicitly queued up to be sent, then
                    // this timer is reset.
                    self.handshake.set_expired(Tracked(self.turn.borrow_mut()));
                    self.clear_all(host);
                    proof { may_restart(u, host.clock()); }
                    self.journal.act(Ghost(Event::Restart { reading: host.clock() }));
                    proof {
                        self.restarted(t1, u, h1, *host);
                        timers_end(t0, t1, *self, h0, h1, *host, e, seq![Event::Restart { reading: host.clock() }], Err(WireGuardError::ConnectionExpired));
                    }
                    return Err(WireGuardError::ConnectionExpired);
                }

                if time_init_sent.elapsed(host) >= self.timers.rekey_timeout {
                    // We avoid using `time` here, because it can be earlier than `time_init_sent`.
                    // Once `checked_duration_since` is stable we can use that.
                    // A handshake initiation is retried after the sampled rekey timeout,
                    // by default REKEY_TIMEOUT plus some random jitter between 0 and 333 ms.
                    handshake_initiation_required = true;
                }
            } else {
                if self.timers.is_initiator() {
                    // After sending a packet, if the sender was the original initiator
                    // of the handshake and if the current session key is REKEY_AFTER_TIME
                    // ms old, we initiate a new handshake. If the sender was the original
                    // responder of the handshake, it does not re-initiate a new handshake
                    // after REKEY_AFTER_TIME ms like the original initiator does.
                    if session_established < data_packet_sent
                        && now - session_established >= self.timers.rekey_after_time
                    {
                        handshake_initiation_required = true;
                    }

                    // After receiving a packet, if the receiver was the original initiator
                    // of the handshake and if the current session key is REJECT_AFTER_TIME
                    // - KEEPALIVE_TIMEOUT - REKEY_TIMEOUT ms old, we initiate a new
                    // handshake.
                    if session_established < data_packet_received
                        && now - session_established
                            >= REJECT_AFTER_TIME - KEEPALIVE_TIMEOUT - REKEY_TIMEOUT
                    {
                        handshake_initiation_required = true;
                    }
                }

                // If we have sent a data packet to a given peer but have not received a
                // packet after from that peer for the sampled new-handshake timeout
                // (`KEEPALIVE + REKEY_TIMEOUT` by default), we initiate a new handshake.
                if let Some(since) = self.timers.want_handshake {
                    if now.saturating_sub(since) >= self.timers.new_handshake_timeout {
                        handshake_initiation_required = true;
                        self.timers.want_handshake = None;
                        proof { forgotten(t1.timers, self.timers); }
                    }
                }

                if !handshake_initiation_required {
                    // If a data packet has been received from a given peer, but we have not sent
                    // anything back within the sampled keepalive timeout (KEEPALIVE ms by
                    // default), we send an empty packet.
                    if let Some(since) = self.timers.want_keepalive {
                        if now.saturating_sub(since) >= self.timers.keepalive_timeout {
                            keepalive_required = true;
                            self.timers.want_keepalive = None;
                            proof { forgotten(t1.timers, self.timers); }
                        }
                    }

                    // Persistent KEEPALIVE
                    if let Some(persistent_keepalive) = persistent_keepalive {
                        if self.timers.persistent_keepalive_due
                            || now.saturating_sub(self.timers.get(TimePersistentKeepalive))
                                >= persistent_keepalive
                        {
                            self.timers.persistent_keepalive_due = false;
                            let ghost mid = self.timers;
                            proof { forgotten(t1.timers, mid); }
                            self.timer_tick(TimePersistentKeepalive);
                            proof { no_new_on(t1.timers, mid, self.timers); }
                            keepalive_required = true;
                        }
                    }
                }
            }
            proof { times_stay(t1.timers, self.timers, shown_times(self.journal.events())); }
        }
        let ghost (t2, h2) = (*self, *host);
        proof {
            still_timely(t0.handshake, self.handshake, h0.clock(), h2.clock());
            self.clocked(t0, h0, h2, e);
            fed_one(e, h0, h2);
        }

        if handshake_initiation_required {
            let r = self.format_handshake_initiation(true, host);
            let r = Ok(match r { Some(p) => Some(WgKind::HandshakeInit(p)), None => None });
            proof { timers_end(t0, t2, *self, h0, h2, *host, e, self.done(t2), r); }
            return r;
        }

        if keepalive_required {
            proof { self.may_take(h2); }
            let r = self.dangerously_handle_outgoing_packet(
                Packet::new(), Ghost(From::Timer), host,
            );
            let r = Ok(r);
            proof { timers_end(t0, t2, *self, h0, h2, *host, e, self.done(t2), r); }
            return r;
        }

        proof {
            did_nothing(self.journal);
            fed_nothing(h2, h2);
            none_new(t2.handshake, t2.handshake, h2.clock());
            timers_end(t0, t2, t2, h0, h2, h2, e, seq![], Ok(None));
        }
        Ok(None)
    }

    /// Get the time elapsed since the last successful handshake.
    ///
    /// Returns `None` if no session has been established.
    // [port, T11] [port, T14] [port, T1]
    pub fn time_since_last_handshake<H: Host>(&self, host: &mut H) -> (r: Option<Duration>)
        requires self.ready(*old(host)),
        ensures
            self.ready(*host), only_looked(*old(host), *host, 1), r is Some == (self.s().current is Some),
            r matches Some(d) ==> d == elapsed(host.clock(), self.s().zero, self.s().clock) - self.s().established,
    {
        let current_session = self.current;
        if self.sessions[current_session % N_SESSIONS].is_some() {
            let duration_since_tun_start = self.timers.now(host);
            let duration_since_session_established = self.timers.get(TimeSessionEstablished);

            Some(duration_since_tun_start.saturating_sub(duration_since_session_established))
        } else {
            None
        }
    }

    /// Whether the current session exists and is not yet due for rekeying.
    // [port, T11] [port, T14] [port, T1]
    pub fn has_active_session<H: Host>(&self, host: &mut H) -> (r: bool)
        requires self.ready(*old(host)),
        ensures
            self.ready(*host), only_looked(*old(host), *host, 1),
            r == (self.s().current matches Some(i) && elapsed(host.clock(), self.s().zero, self.s().clock) - self.s().sessions[i].since < self.timers.rekey_after_time),
    {
        let current_session = self.current % N_SESSIONS;
        proof {
            if let Some(x) = self.sessions@[current_session as int] {
                assert(super::ring::is_one(x, self.timers.session_timers@[current_session as int] as nat, self.handshake.index_table.id(), self.s().sessions));
            }
        }
        let session_age = self
            .timers
            .now(host)
            .saturating_sub(self.timers.session_timers[current_session]);
        self.sessions[current_session].is_some() && session_age < self.timers.rekey_after_time
    }

    /// Get the persistent keepalive interval in seconds.
    ///
    /// Returns `None` if persistent keepalive is disabled.
    // [port, T1] [port, T3]
    pub fn persistent_keepalive(&self) -> (r: Option<u16>)
        ensures r == match self.timers.persistent_keepalive {
            Some(d) => { let s = (d / 1_000_000_000 % 0x1_0000) as u16; if s > 0 { Some(s) } else { None } },
            None => None,
        },
    {
        match self.timers.persistent_keepalive {
            Some(keepalive) => {
                let s = (keepalive / 1_000_000_000 % 0x1_0000) as u16;
                if s > 0 { Some(s) } else { None }
            }
            None => None,
        }
    }

    /// Get the timer params for this tunnel.
    // [port, T11] [port, T14]
    pub fn timer_params(&self) -> (p: &TimerParams)
        ensures *p == self.timers.params,
    {
        &self.timers.params
    }

    /// Set the timer params for this tunnel, controlling when WireGuard timers fire.
    ///
    /// See [TimerParams].
    // [port, T11] [port, T14]
    pub fn dangerously_set_timer_params(&mut self, params: TimerParams)
        requires old(self).ok(),
        ensures self.ok(), self.journal == old(self).journal, self.journal.did(old(self).journal, seq![]), self.handshake == old(self).handshake,
            self.settings() == (Settings { params, ..old(self).settings() }), self.stays(*old(self)),
    {
        self.timers.dangerously_set_params(params);
        proof {
            self.ticked_ok(*old(self));
            did_nothing(self.journal);
        }
    }

    /// Set the persistent keepalive interval in seconds.
    ///
    /// Pass `None` or `Some(0)` to disable persistent keepalive.
    // [port, T1] [port, T3]
    pub fn set_persistent_keepalive(&mut self, seconds: Option<u16>)
        requires old(self).ok(),
        ensures
            self.ok(), self.journal == old(self).journal, self.journal.did(old(self).journal, seq![]), self.handshake == old(self).handshake,
            self.timers.set_to(seconds), self.settings() == (Settings { every: self.timers.persistent_keepalive, ..old(self).settings() }), self.stays(*old(self)),
    {
        proof { reveal(times_of); }
        let was_enabled = self.timers.persistent_keepalive.is_some();
        self.timers.persistent_keepalive = match seconds {
            Some(s) => if s > 0 { Some(from_secs(s as u64)) } else { None },
            None => None,
        };
        self.timers.persistent_keepalive_due = self.timers.persistent_keepalive.is_some()
            && (self.timers.persistent_keepalive_due || !was_enabled);
        if self.timers.persistent_keepalive.is_none() {
            self.timers.set(TimePersistentKeepalive, 0);
        } else {
            self.timers.set(TimePersistentKeepalive, self.timers.get(TimeCurrent));
        }
        proof {
            self.ticked_ok(*old(self));
            did_nothing(self.journal);
        }
    }
}

} // verus!
