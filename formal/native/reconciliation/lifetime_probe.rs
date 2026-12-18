//! Single-threaded observation of ordinary Columns destruction. The observer
//! changes code generation. It checks releases at the Rust GlobalAlloc boundary,
//! independently of instruction checks on the uninstrumented relink.
use std::alloc::{GlobalAlloc, Layout, System};
use std::process::abort;
use std::ptr::null_mut;
use std::sync::atomic::{AtomicBool, AtomicPtr, AtomicUsize, Ordering::SeqCst};

#[derive(Clone, Copy)]
struct Request {
    pointer: *mut u8,
    size: usize,
    align: usize,
}

struct Slot {
    pointer: AtomicPtr<u8>,
    size: AtomicUsize,
    align: AtomicUsize,
}

static SLOTS: [Slot; 8] = [const {
    Slot {
        pointer: AtomicPtr::new(null_mut()),
        size: AtomicUsize::new(0),
        align: AtomicUsize::new(0),
    }
}; 8];
static ACTIVE: AtomicBool = AtomicBool::new(false);
static RELEASES: AtomicUsize = AtomicUsize::new(0);

fn prepare(expected: &[Request]) {
    for (slot, event) in SLOTS.iter().zip(expected) {
        slot.pointer.store(event.pointer, SeqCst);
        slot.size.store(event.size, SeqCst);
        slot.align.store(event.align, SeqCst);
    }
    RELEASES.store(0, SeqCst);
}

fn observe(event: Request) -> bool {
    let Some(slot) = SLOTS.get(RELEASES.fetch_add(1, SeqCst)) else {
        return false;
    };
    !event.pointer.is_null()
        && slot.pointer.swap(null_mut(), SeqCst) == event.pointer
        && slot.size.load(SeqCst) == event.size
        && slot.align.load(SeqCst) == event.align
}

fn complete(n: usize) -> bool {
    RELEASES.load(SeqCst) == n && SLOTS.iter().all(|s| s.pointer.load(SeqCst).is_null())
}

struct Observer;
#[global_allocator]
static OBSERVER: Observer = Observer;

// SAFETY: All actual requests use System and pass through their original
// pointers and layouts. While active only the registered releases may run.
// The callbacks do not allocate or unwind. Each pointer is compared and
// removed before deallocation. Nothing reads the payload through a pointer.
unsafe impl GlobalAlloc for Observer {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if ACTIVE.load(SeqCst) {
            abort();
        }
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, p: *mut u8, layout: Layout) {
        if ACTIVE.load(SeqCst)
            && !observe(Request {
                pointer: p,
                size: layout.size(),
                align: layout.align(),
            })
        {
            abort();
        }
        unsafe { System.dealloc(p, layout) }
    }
}

// Exercise the very same observer on edited event lists before arming it.
// All buffers are still owned by Columns. No control calls the allocator.
fn controls(expected: &[Request]) -> usize {
    assert!(!ACTIVE.load(SeqCst));
    let accepts = |events: &[Request]| {
        prepare(expected);
        let ok = events.iter().copied().all(observe) && complete(expected.len());
        for slot in &SLOTS {
            slot.pointer.store(null_mut(), SeqCst);
        }
        ok
    };
    assert!(accepts(expected));
    let n = expected.len();
    let mut trial = [Request {
        pointer: null_mut(),
        size: 1,
        align: 1,
    }; 9];
    trial[..n].copy_from_slice(expected);
    let mut rejected = 0;
    for i in 0..n {
        let event = expected[i];
        // Point at another live allocation, retaining the right size and
        // alignment, or at null when no second allocation exists.
        trial[i].pointer = if n > 1 {
            expected[(i + 1) % n].pointer
        } else {
            null_mut()
        };
        assert!(!accepts(&trial[..n]));
        trial[i] = event;
        trial[i].size += event.align;
        assert!(!accepts(&trial[..n]));
        trial[i] = event;
        trial[i].align *= 2;
        assert!(!accepts(&trial[..n]));
        trial[i] = event;
        trial[i..n].rotate_left(1);
        assert!(!accepts(&trial[..n - 1]));
        trial[i..n].rotate_right(1);
        rejected += 4;
        if i + 1 < n {
            trial.swap(i, i + 1);
            assert!(!accepts(&trial[..n]));
            trial.swap(i, i + 1);
            rejected += 1;
        }
    }
    if n != 0 {
        trial[n] = expected[0];
    }
    assert!(!accepts(&trial[..=n]));
    rejected + 1
}

#[allow(dead_code)]
#[path = "."]
mod corpus {
    include!("selfcheck.rs");
    // projection.rs is staged beside the observer only in a temporary build.
    #[rustfmt::skip]
    mod projection;
    use super::{complete, controls, null_mut, prepare, Request, SeqCst, ACTIVE};
    use std::hint::black_box;

    struct Trace {
        // Lane, capacity, live length, size in bytes and alignment. No
        // addresses escape into the report or survive in a trace.
        fields: [[usize; 5]; 8],
        count: usize,
        edits: usize,
    }

    fn request<T>(field: &Vec<T>) -> (Request, usize, usize) {
        let layout = std::alloc::Layout::array::<T>(field.capacity()).unwrap();
        (
            Request {
                pointer: field.as_ptr().cast_mut().cast(),
                size: layout.size(),
                align: layout.align(),
            },
            field.capacity(),
            field.len(),
        )
    }

    fn arm(c: &ffi::Columns) -> Trace {
        let fields = [
            request(&c.kind),
            request(&c.scheduled),
            request(&c.collected),
            request(&c.waived),
            request(&c.count),
            request(&c.assessed_count),
            request(&c.assessed_fee),
            request(&c.flags),
        ];
        let mut trace = Trace {
            fields: [[0; 5]; 8],
            count: 0,
            edits: 0,
        };
        let mut expected = [Request {
            pointer: null_mut(),
            size: 0,
            align: 1,
        }; 8];
        for (lane, (event, cap, len)) in fields.into_iter().enumerate() {
            assert!(len <= cap);
            if cap > 0 {
                assert!(!event.pointer.is_null() && event.pointer.addr() % event.align == 0);
                assert!(expected[..trace.count]
                    .iter()
                    .all(|e| e.pointer != event.pointer));
                expected[trace.count] = event;
                trace.fields[trace.count] = [lane, cap, len, event.size, event.align];
                trace.count += 1;
            }
        }
        let expected = &expected[..trace.count];
        trace.edits = controls(expected);
        prepare(expected);
        ACTIVE.store(true, SeqCst);
        trace
    }

    fn finish(id: usize, trace: Trace) {
        ACTIVE.store(false, SeqCst);
        assert!(complete(trace.count));
        print!("{id} {} {}", trace.edits, trace.count);
        for [lane, cap, len, size, align] in &trace.fields[..trace.count] {
            print!(" {lane} {cap} {len} {size} {align}");
        }
    }

    fn vector<T: Copy>(mode: usize, mask: usize, lane: usize, tag: T) -> Vec<T> {
        if mask & (1 << lane) == 0 {
            return Vec::new();
        }
        let cap = if mode < 2 { 7 } else { 9 + lane };
        let mut v = Vec::with_capacity(cap);
        match mode {
            0 => (),
            1 => v.resize(cap, tag),
            2 => v.resize(lane, tag),
            3 | 4 => {
                v.resize(cap, tag);
                black_box(&v);
                v.clear();
                if mode == 4 {
                    v.resize(lane + 1, tag);
                }
            }
            _ => unreachable!(),
        }
        assert_eq!(v.capacity(), cap);
        v
    }

    pub fn subset(id: usize, mode: usize, mask: usize) {
        assert!(mode < 5 && mask < 256);
        let c = ffi::Columns {
            kind: vector(mode, mask, 0, 0xa0),
            scheduled: vector(mode, mask, 1, 0xa1),
            collected: vector(mode, mask, 2, 0xa2),
            waived: vector(mode, mask, 3, 0xa3),
            count: vector(mode, mask, 4, 0xa4),
            assessed_count: vector(mode, mask, 5, 0xa5),
            assessed_fee: vector(mode, mask, 6, 0xa6),
            flags: vector(mode, mask, 7, 0xa7),
        };
        let trace = arm(black_box(&c));
        drop(c);
        finish(id, trace);
        println!();
    }

    pub fn batches(id: usize, len: usize, width: usize, defect: usize) {
        assert!((1..=1_000_000).contains(&len) && defect <= len);
        let mut totals = mk_totals(&(0, 0, 0, 0, 0, 0, 0));
        let (mut reads, mut staged, mut calls) = (0, 0, 0);
        let mut trace = None;
        let result = projection::batches(
            len,
            width,
            |i| {
                assert_eq!(reads, i);
                reads += 1;
                let mut r = if i % 2 == 0 {
                    receipt_of_row(0, 5, 2, 3, 0, 0, 0, 4, 0)
                } else {
                    receipt_of_row(1, 7, 7, 0, 11, 11, 7, 11, 0)
                };
                if i == defect {
                    r.scheduled_minor += 1;
                }
                r
            },
            |c| {
                let n = c.kind.len();
                let out = ffi::record_batch(&mut totals, c, 0, n);
                calls += 1;
                staged += n;
                // Only the last callback arms observation. The ordinary
                // projection::batches return path performs the actual drop.
                if out.code != 0 || staged == len {
                    trace = Some(arm(c));
                }
                (out.accepted as usize, out.code)
            },
        );
        finish(id, trace.unwrap());
        let (accepted, code) = result.unwrap();
        let (a, b, c, d, e, f, g) = mk_sums(&totals);
        println!(" {calls} {reads} {accepted} {code} {a} {b} {c} {d} {e} {f} {g}");
    }
}

fn main() {
    for (id, line) in std::io::stdin().lines().enumerate() {
        let line = line.unwrap();
        let mut args = line
            .split_ascii_whitespace()
            .map(|s| s.parse::<usize>().unwrap());
        let mode = args.next().unwrap();
        let n = args.next().unwrap();
        if mode == 5 {
            corpus::batches(id, n, args.next().unwrap(), args.next().unwrap());
        } else {
            corpus::subset(id, mode, n);
        }
        assert_eq!(args.next(), None);
    }
}
