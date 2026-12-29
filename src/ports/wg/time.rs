//! `Duration` and `Instant`, in nanoseconds.
//! [port, T1]
use vstd::prelude::*;
use crate::protocol::WireGuard::state::elapsed;
use super::host::{only_looked, Host};

verus! {

pub type Duration = u128;

pub(super) const fn from_secs(s: u64) -> (d: Duration)
    ensures d == s * 1_000_000_000,
{
    s as u128 * 1_000_000_000
}

pub(super) const fn from_millis(ms: u64) -> (d: Duration)
    ensures d == ms * 1_000_000,
{
    ms as u128 * 1_000_000
}

#[derive(Clone, Copy)]
pub struct Instant { pub t: u128 }

impl Instant {
    pub(super) fn now<H: Host>(host: &mut H) -> (i: Instant)
        ensures host.clock() == i.t, i.t < super::host::horizon(), only_looked(*old(host), *host, 1), host.looks() == old(host).looks() + 1,
    {
        Instant { t: host.now() }
    }

    pub(super) fn checked_duration_since(&self, earlier: Instant) -> (d: Option<Duration>)
        ensures d == if self.t >= earlier.t { Some((self.t - earlier.t) as u128) } else { None },
    {
        if self.t >= earlier.t { Some(self.t - earlier.t) } else { None }
    }

    pub(super) fn duration_since(&self, earlier: Instant) -> (d: Duration)
        ensures d == elapsed(self.t as nat, earlier.t as nat, 0),
    {
        self.checked_duration_since(earlier)
            .unwrap_or(0)
    }

    pub(super) fn elapsed<H: Host>(&self, host: &mut H) -> (d: Duration)
        ensures only_looked(*old(host), *host, 1),
    {
        Self::now(host).duration_since(*self)
    }
}

/// `RangeInclusive<Duration>`
#[derive(Clone, Copy)]
pub struct RangeInclusive { pub start: Duration, pub end: Duration }

impl RangeInclusive {
    /// `d` is between the ends; which of them is the greater does not matter.
    pub open spec fn has(self, d: Duration) -> bool { self.start <= d <= self.end || self.end <= d <= self.start }
}

} // verus!
