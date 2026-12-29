//! One end of a WireGuard tunnel to one peer (J. A. Donenfeld, "WireGuard: Next Generation Kernel Network Tunnel", NDSS 2017; section
//! numbers are those of https://www.wireguard.com/papers/wireguard.pdf). The network, the peer included, may deliver anything.
pub mod crypto;
pub mod messages;
pub mod state;
pub mod safety;
