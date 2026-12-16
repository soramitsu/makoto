//! Single-threaded test entry point for the unchanged projection and Makoto ABI.
//! Count Rust allocator requests only during record(). No code here is linked
//! into the timed binary. The observer measures requested bytes, not RSS.
use std::alloc::{GlobalAlloc, Layout, System};
use std::process::abort;
use std::ptr::null_mut;
use std::sync::atomic::{AtomicBool, AtomicPtr, AtomicUsize, Ordering::SeqCst};

struct Request {
    size: AtomicUsize,
    align: AtomicUsize,
    live: AtomicPtr<u8>,
}

static SLOTS: [Request; 8] = [const {
    Request {
        size: AtomicUsize::new(0),
        align: AtomicUsize::new(0),
        live: AtomicPtr::new(null_mut()),
    }
}; 8];
static ACTIVE: AtomicBool = AtomicBool::new(false);
static FAIL: AtomicUsize = AtomicUsize::new(0);
static REQUESTS: AtomicUsize = AtomicUsize::new(0);
static FREES: AtomicUsize = AtomicUsize::new(0);

struct Observer;
#[global_allocator]
static OBSERVER: Observer = Observer;

// SAFETY: Forward every actual allocation and release to System with the
// original layout and pointer. An injected failure returns null directly.
// The callbacks neither allocate nor unwind. Fixed atomics record the
// addresses for equality only. Abort on unexpected traffic inside the scope.
unsafe impl GlobalAlloc for Observer {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if !ACTIVE.load(SeqCst) {
            return unsafe { System.alloc(layout) };
        }
        let i = REQUESTS.fetch_add(1, SeqCst);
        let Some(slot) = SLOTS.get(i) else { abort() };
        if FREES.load(SeqCst) != 0 {
            abort();
        }
        slot.size.store(layout.size(), SeqCst);
        slot.align.store(layout.align(), SeqCst);
        if i + 1 == FAIL.load(SeqCst) {
            return null_mut();
        }
        let p = unsafe { System.alloc(layout) };
        if p.is_null() {
            abort(); // Distinguish a host failure from the injected one.
        }
        slot.live.store(p, SeqCst);
        p
    }

    unsafe fn dealloc(&self, p: *mut u8, layout: Layout) {
        if ACTIVE.load(SeqCst) {
            // Columns fields drop in declaration order, even after a
            // partial reservation. Clear each matched address exactly once.
            let i = FREES.fetch_add(1, SeqCst);
            let Some(slot) = SLOTS.get(i) else { abort() };
            if slot.live.swap(null_mut(), SeqCst) != p
                || slot.size.load(SeqCst) != layout.size()
                || slot.align.load(SeqCst) != layout.align()
            {
                abort();
            }
        }
        unsafe { System.dealloc(p, layout) }
    }
}

#[allow(dead_code)]
#[path = "."]
mod corpus {
    include!("selfcheck.rs");
    mod projection;
    use super::{abort, SeqCst, ACTIVE, FAIL, FREES, REQUESTS, SLOTS};

    pub fn run(len: usize, width: usize, defect: usize, fail: usize) {
        let m = u64::MAX as u128;
        let mut t = mk_totals(&(1, m, 2 * m, 3 * m, 4, 5 * m, 6 * m));
        let mut reads = 0;
        FAIL.store(fail, SeqCst);
        REQUESTS.store(0, SeqCst);
        FREES.store(0, SeqCst);
        ACTIVE.store(true, SeqCst);
        let result = projection::record(&mut t, len, width, |i| {
            if i != reads || REQUESTS.load(SeqCst) != 8 || FREES.load(SeqCst) != 0 {
                abort();
            }
            reads += 1;
            let mut row = if i % 2 == 0 {
                receipt_of_row(0, 5, 2, 3, 0, 0, 0, 4, 0)
            } else {
                receipt_of_row(1, 7, 7, 0, 11, 11, 7, 11, 0)
            };
            if i == defect {
                row.scheduled_minor += 1;
            }
            row
        });
        ACTIVE.store(false, SeqCst);
        let frees = FREES.load(SeqCst);
        assert!(SLOTS.iter().all(|s| s.live.load(SeqCst).is_null()));
        let (a, b, c, d, e, f, g) = mk_sums(&t);
        match result {
            Ok((accepted, code)) => print!("{accepted} {code}"),
            Err(_) => print!("err err"),
        }
        print!(" {reads} {a} {b} {c} {d} {e} {f} {g} {frees}");
        for s in &SLOTS[..REQUESTS.load(SeqCst)] {
            print!(" {} {}", s.size.load(SeqCst), s.align.load(SeqCst));
        }
        println!();
    }
}

fn main() {
    for line in std::io::stdin().lines() {
        let line = line.unwrap();
        let mut args = line
            .split_ascii_whitespace()
            .map(|s| s.parse::<usize>().unwrap());
        let [n, width, defect, fail] = std::array::from_fn(|_| args.next().unwrap());
        assert_eq!(args.next(), None);
        corpus::run(n, width, defect, fail);
    }
}
