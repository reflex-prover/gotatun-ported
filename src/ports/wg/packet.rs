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
//! The messages of `gotatun-packet`, as their fields. The codec of the octets is the host's.
//! [port, T2]
use vstd::prelude::*;
use vstd::bytes::*;
use crate::protocol::WireGuard::crypto::*;
use crate::protocol::WireGuard::messages::*;
use super::notes::{goes_on, wire_len, wraps};

verus! {

/// A packet of the tunnel's inside.
pub struct Packet { pub buf: Vec<u8> }

impl View for Packet { type V = Bytes; open spec fn view(&self) -> Bytes { self.buf@ } }

impl Packet {
    pub fn new() -> (p: Packet)
        ensures p@ == Seq::<u8>::empty(),
    {
        Packet { buf: Vec::new() }
    }

    pub fn len(&self) -> (n: usize)
        ensures n == self@.len(),
    {
        self.buf.len()
    }

    pub fn is_empty(&self) -> (b: bool)
        ensures b == (self@.len() == 0),
    {
        self.buf.len() == 0
    }
}

pub struct WgHandshakeInit {
    pub sender_idx: u32,
    pub unencrypted_ephemeral: [u8; 32],
    pub encrypted_static: [u8; 48],
    pub timestamp: [u8; 28],
    pub mac1: [u8; 16],
    pub mac2: [u8; 16],
}

pub struct WgHandshakeResp {
    pub sender_idx: u32,
    pub receiver_idx: u32,
    pub unencrypted_ephemeral: [u8; 32],
    pub encrypted_nothing: [u8; 16],
    pub mac1: [u8; 16],
    pub mac2: [u8; 16],
}

pub struct WgCookieReply { pub receiver_idx: u32, pub nonce: [u8; 24], pub encrypted_cookie: [u8; 32] }

#[derive(Clone, Copy)]
pub struct WgDataHeader { pub receiver_idx: u32, pub counter: u64 }

pub struct WgData { pub header: WgDataHeader, pub encrypted_encapsulated_packet_and_tag: Vec<u8> }

impl View for WgHandshakeInit {
    type V = Initiation;
    open spec fn view(&self) -> Initiation {
        Initiation {
            sender: self.sender_idx, ephemeral: self.unencrypted_ephemeral@, statik: self.encrypted_static@, stamp: self.timestamp@,
            mac1: self.mac1@, mac2: self.mac2@,
        }
    }
}

impl View for WgHandshakeResp {
    type V = Response;
    open spec fn view(&self) -> Response {
        Response {
            sender: self.sender_idx, receiver: self.receiver_idx, ephemeral: self.unencrypted_ephemeral@, empty: self.encrypted_nothing@,
            mac1: self.mac1@, mac2: self.mac2@,
        }
    }
}

impl View for WgCookieReply {
    type V = CookieReply;
    open spec fn view(&self) -> CookieReply { CookieReply { receiver: self.receiver_idx, nonce: self.nonce@, cookie: self.encrypted_cookie@ } }
}

impl View for WgData {
    type V = Data;
    open spec fn view(&self) -> Data {
        Data { receiver: self.header.receiver_idx, counter: self.header.counter, packet: self.encrypted_encapsulated_packet_and_tag@ }
    }
}

pub enum WgKind { HandshakeInit(WgHandshakeInit), HandshakeResp(WgHandshakeResp), CookieReply(WgCookieReply), Data(WgData) }

impl View for WgKind {
    type V = Wire;
    open spec fn view(&self) -> Wire {
        match self {
            WgKind::HandshakeInit(p) => Wire::Initiation(p@),
            WgKind::HandshakeResp(p) => Wire::Response(p@),
            WgKind::CookieReply(p) => Wire::CookieReply(p@),
            WgKind::Data(p) => Wire::Data(p@),
        }
    }
}

impl WgData {
    /// Whether the payload is only a tag.
    pub fn is_keepalive(&self) -> (b: bool)
        ensures b == (self@.packet.len() == 16),
    {
        self.encrypted_encapsulated_packet_and_tag.len() == 16
    }

    /// The length of the message in octets.
    pub(super) fn byte_len(&self) -> (n: usize)
        ensures wraps(n, wire_len(Wire::Data(self@))),
    {
        proof { goes_on(self.encrypted_encapsulated_packet_and_tag.len(), 16, self@.packet.len(), 16); }
        self.encrypted_encapsulated_packet_and_tag.len().wrapping_add(16)
    }
}

fn append(v: &mut Vec<u8>, s: &[u8])
    ensures v@ == old(v)@ + s@,
{
    v.extend_from_slice(s);
}

impl WgHandshakeInit {
    pub const LEN: usize = 148;

    pub fn new() -> (p: Self)
        ensures
            p.sender_idx == 0, p.unencrypted_ephemeral@ == zeros(32), p.encrypted_static@ == zeros(48), p.timestamp@ == zeros(28), p.mac1@ == zeros(16),
            p.mac2@ == zeros(16),
    {
        broadcast use vstd::array::group_array_axioms;
        WgHandshakeInit {
            sender_idx: 0, unencrypted_ephemeral: [0u8; 32], encrypted_static: [0u8; 48], timestamp: [0u8; 28], mac1: [0u8; 16], mac2: [0u8; 16],
        }
    }

    /// The octets before `mac1`.
    pub(super) fn until_mac1(&self) -> (v: Vec<u8>)
        ensures v@ == initiation_alpha(self@),
    {
        let mut v: Vec<u8> = Vec::new();
        append(&mut v, &[1u8, 0, 0, 0]);
        append(&mut v, u32_to_le_bytes(self.sender_idx).as_slice());
        append(&mut v, &self.unencrypted_ephemeral);
        append(&mut v, &self.encrypted_static);
        append(&mut v, &self.timestamp);
        assert(v@ =~= initiation_alpha(self@));
        v
    }

    /// The octets before `mac2`.
    pub(super) fn until_mac2(&self) -> (v: Vec<u8>)
        ensures v@ == initiation_alpha(self@) + self.mac1@,
    {
        let mut v = self.until_mac1();
        append(&mut v, &self.mac1);
        v
    }
}

impl WgHandshakeResp {
    pub const LEN: usize = 92;

    pub fn new(sender_idx: u32, receiver_idx: u32, unencrypted_ephemeral: [u8; 32]) -> (p: Self)
        ensures
            p.sender_idx == sender_idx, p.receiver_idx == receiver_idx, p.unencrypted_ephemeral == unencrypted_ephemeral, p.encrypted_nothing@ == zeros(16),
            p.mac1@ == zeros(16), p.mac2@ == zeros(16),
    {
        broadcast use vstd::array::group_array_axioms;
        WgHandshakeResp { sender_idx, receiver_idx, unencrypted_ephemeral, encrypted_nothing: [0u8; 16], mac1: [0u8; 16], mac2: [0u8; 16] }
    }

    pub(super) fn until_mac1(&self) -> (v: Vec<u8>)
        ensures v@ == response_alpha(self@),
    {
        let mut v: Vec<u8> = Vec::new();
        append(&mut v, &[2u8, 0, 0, 0]);
        append(&mut v, u32_to_le_bytes(self.sender_idx).as_slice());
        append(&mut v, u32_to_le_bytes(self.receiver_idx).as_slice());
        append(&mut v, &self.unencrypted_ephemeral);
        append(&mut v, &self.encrypted_nothing);
        assert(v@ =~= response_alpha(self@));
        v
    }

    pub(super) fn until_mac2(&self) -> (v: Vec<u8>)
        ensures v@ == response_alpha(self@) + self.mac1@,
    {
        let mut v = self.until_mac1();
        append(&mut v, &self.mac1);
        v
    }
}

} // verus!
