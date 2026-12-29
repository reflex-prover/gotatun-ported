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
//! `x25519_dalek`'s types, over the host's functions.
//! [port, T6]
use vstd::prelude::*;
use crate::protocol::WireGuard::crypto::*;
use super::host::Host;

verus! {

/// `StaticSecret`, and `ReusableSecret` for the ephemeral keys.
pub struct StaticSecret(pub [u8; 32]);
pub type ReusableSecret = StaticSecret;
pub struct PublicKey(pub [u8; 32]);
pub struct SharedSecret(pub [u8; 32]);

impl View for StaticSecret { type V = Bytes; open spec fn view(&self) -> Bytes { self.0@ } }
impl View for PublicKey { type V = Bytes; open spec fn view(&self) -> Bytes { self.0@ } }
impl View for SharedSecret { type V = Bytes; open spec fn view(&self) -> Bytes { self.0@ } }

impl StaticSecret {
    pub(super) fn random_from_rng<H: Host>(host: &mut H) -> (s: StaticSecret)
        ensures host.drawn() == old(host).drawn().push(s@), host.clock() == old(host).clock(), host.looks() == old(host).looks(), host.dates() == old(host).dates(),
    {
        StaticSecret(host.random_secret())
    }

    pub(super) fn diffie_hellman<H: Host>(&self, public: &PublicKey) -> (s: SharedSecret)
        ensures s@ == dh(self@, public@),
    {
        SharedSecret(H::x25519(&self.0, &public.0))
    }
}

impl PublicKey {
    pub fn from_secret<H: Host>(secret: &StaticSecret) -> (p: PublicKey)
        ensures p@ == public_of(secret@),
    {
        PublicKey(H::x25519_public(&secret.0))
    }

    pub(super) fn as_bytes(&self) -> (b: &[u8; 32])
        ensures b@ == self@,
    {
        &self.0
    }
}

impl SharedSecret {
    pub(super) fn as_bytes(&self) -> (b: &[u8; 32])
        ensures b@ == self@,
    {
        &self.0
    }
}

} // verus!
