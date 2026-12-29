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
//! The claim: GotaTun's WireGuard tunnels, any number of them on one device, called in any order and for as long as one likes, with any
//! messages from the network. The obligations on the environment are what the host's functions return (`Host`, `Rng`).
use vstd::prelude::*;
use crate::protocol::ghost_log_core::*;
use crate::protocol::WireGuard::safety::{holds, inv, theorem_wireguard_safe};
use crate::protocol::WireGuard::state::{State, T};
use super::host::{Host, Rng};
use super::index_table::{IndexTable, Receipt};
use super::run::*;
use super::tunn::Tunn;

verus! {

/// In every state that the log goes through, not only in the last one, the guarantees hold.
pub open spec fn always_safe(l: Seq<Entry<T>>) -> bool {
    forall|i: int| 0 <= i < trace_of::<T>(l).len() ==> holds(#[trigger] trace_of::<T>(l)[i])
}

proof fn every_state_is_safe(l: Seq<Entry<T>>)
    requires log_inv::<T>(l, ()), fully_closed::<T>(l),
    ensures always_safe(l), is_behavior::<T>(trace_of::<T>(l), ()),
{
    hide(holds);
    hide(inv);
    theorem_log_refines::<T>(l, ());
    theorem_wireguard_safe(trace_of::<T>(l));
}

pub fn theorem_exec_wg<R: Rng, H: Host>(host: &mut H, indices: R, setups: Vec<Setup<R>>, ops: Vec<(usize, Op)>)
    -> (r: (Vec<Tunn<R>>, Vec<Got>, Ghost<Trace<H, R>>, Ghost<Draws<R>>, IndexTable<R>, Tracked<Receipt>))
    requires forall|k: int| 0 <= k < ops@.len() ==> (#[trigger] ops@[k]).0 < setups@.len() && ip_sized(ops@[k].1),
    ensures
        r.0@.len() == setups@.len(), r.2@.opened.len() == setups@.len(),
        forall|k: int| 0 <= k <= ops@.len() ==> (#[trigger] r.2@.states[k]).len() == setups@.len(),
        opened_right(setups@, setups@.len() as int, r.2@, *old(host), r.2@.hosts[0]), r.2@.hosts[0].drawn() == old(host).drawn(),
        run_right(ops@, r.1@, r.2@), r.2@.hosts.last() == *host,
        concrete_run(ops@, r.1@, r.2@, r.0@),
        forall|j: int| 0 <= j < setups@.len() ==> (#[trigger] r.2@.tunnels[0][j]).handshake.last_rtt is None,
        forall|j: int| 0 <= j < setups@.len() ==> (#[trigger] r.2@.tunnels[0][j]).settings() == chosen(setups@[j], seq![], j),
        forall|j: int| 0 <= j < setups@.len() ==> logged((#[trigger] r.0@[j]).journal, r.2@.opened[j], theirs(ops@, r.2@.did, j)) && r.0@[j].s() == r.2@.states.last()[j],
        forall|j: int| 0 <= j < setups@.len() ==> always_safe((#[trigger] r.0@[j]).journal.log@@) && is_behavior::<T>(trace_of::<T>(r.0@[j].journal.log@@), ()),
        forall|j: int| 0 <= j < setups@.len() ==> (#[trigger] r.0@[j]).ready(*host),
        forall|j: int| 0 <= j < setups@.len() ==> (#[trigger] r.0@[j]).settings() == chosen(setups@[j], ops@, j),
        draws_right(r.3@, indices.rolled(), journals(r.0@)),
        r.4.id().before == indices.rolled(), r.4.id().pages == setups@.len(),
        r.5@.id() == r.4.id().observation, r.5@@ == r.3@.dice.rolled(),
        forall|j: int| 0 <= j < setups@.len() ==> (#[trigger] r.0@[j]).handshake.index_table.id() == r.4.id()
            && r.0@[j].journal.page@.id() == r.4.id().book && r.0@[j].journal.page@.key() == j
            && r.3@.places[j] == places(r.0@[j].journal.page@),
{
    hide(holds);
    hide(inv);
    hide(run_right);
    hide(concrete_run);
    hide(draws_right);
    let r = device(host, indices, setups, ops);
    proof {
        assert forall|j: int| 0 <= j < r.0@.len() implies always_safe((#[trigger] r.0@[j]).journal.log@@) && is_behavior::<T>(trace_of::<T>(r.0@[j].journal.log@@), ()) by {
            assert(logged(r.0@[j].journal, r.2@.opened[j], theirs(ops@, r.2@.did, j)));
            every_state_is_safe(r.0@[j].journal.log@@);
        }
    }
    r
}

} // verus!
