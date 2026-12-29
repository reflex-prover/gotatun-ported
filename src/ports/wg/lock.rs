//! `std::sync::Mutex`, over vstd's lock. Its documentation: "The exact behavior on locking a mutex in the thread which already holds the
//! lock is left unspecified. However, this function will not return on the second call". vstd's lock promises nothing of that, and it is
//! not given back when its handle is dropped. So whoever locks here shows that it does not hold the lock, and is asked for it afterwards.
// [port, T6] [port, T11]
use vstd::prelude::*;
use vstd::rwlock::{RwLock, RwLockPredicate, WriteHandle};

verus! {

/// Whether the thread that has this holds the lock. A tunnel has one, and its calls run one at a time (`&mut self`).
pub tracked struct Turn { ghost held: bool }

impl Turn {
    pub closed spec fn holds(self) -> bool { self.held }

    /// The thread holds nothing yet. Only where `surface/token-sites.txt` says.
    pub proof fn begin() -> (tracked t: Turn)
        ensures !t.holds(),
    {
        Turn { held: false }
    }

    /// There is no more to it.
    pub proof fn two(a: Turn, b: Turn)
        ensures a.holds() == b.holds() ==> a == b,
    {
    }
}

pub struct Mutex<T, P: RwLockPredicate<T>>(RwLock<T, P>);

pub struct MutexGuard<'a, T, P: RwLockPredicate<T>>(WriteHandle<'a, T, P>);

impl<T, P: RwLockPredicate<T>> Mutex<T, P> {
    pub closed spec fn pred(&self) -> P { self.0.pred() }

    pub(super) fn new(t: T, Ghost(p): Ghost<P>) -> (m: Self)
        requires p.inv(t),
        ensures m.pred() == p,
    {
        Mutex(RwLock::new(t, Ghost(p)))
    }

    /// `lock().unwrap()`
    pub(super) fn lock(&self, Tracked(turn): Tracked<&mut Turn>) -> (r: (T, MutexGuard<'_, T, P>))
        requires !old(turn).holds(),
        ensures turn.holds(), r.1.pred() == self.pred(), self.pred().inv(r.0),
    {
        let (t, handle) = self.0.acquire_write();
        proof { turn.held = true; }
        (t, MutexGuard(handle))
    }
}

impl<'a, T, P: RwLockPredicate<T>> MutexGuard<'a, T, P> {
    pub closed spec fn pred(&self) -> P { self.0.rwlock().pred() }

    /// The guard's `Drop`.
    pub(super) fn unlock(self, t: T, Tracked(turn): Tracked<&mut Turn>)
        requires old(turn).holds(), self.pred().inv(t),
        ensures !turn.holds(),
    {
        self.0.release_write(t);
        proof { turn.held = false; }
    }
}

/// These three views are closed over private fields. Check their equations
/// here, where the fields are visible, as well as the lock's text gate.
proof fn lock_views<T, P: RwLockPredicate<T>>(turn: Turn, mutex: Mutex<T, P>, guard: MutexGuard<T, P>)
    ensures
        turn.holds() == turn.held,
        mutex.pred() == mutex.0.pred(),
        guard.pred() == guard.0.rwlock().pred(),
{
}

} // verus!
