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
use crate::protocol::WireGuard::crypto::*;

verus! {

/// WireGuard preshared key material.
// [port, T6] [port, T14]
#[derive(Clone, Copy)]
pub struct PresharedKey(pub [u8; 32]);

impl View for PresharedKey { type V = Bytes; open spec fn view(&self) -> Bytes { self.0@ } }

impl PresharedKey {
    /// Create a [`PresharedKey`] by copying a byte array.
    // [port, T6]
    pub fn new(bytes: [u8; 32]) -> (k: Self)
        ensures k@ == bytes@,
    {
        PresharedKey(bytes)
    }

    /// Borrow the PSK bytes for cryptographic use.
    // [port, T6]
    pub fn as_bytes(&self) -> (b: &[u8; 32])
        ensures b@ == self@,
    {
        &self.0
    }
}

} // verus!
