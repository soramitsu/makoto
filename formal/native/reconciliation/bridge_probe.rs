//! Observe a private, initialized copy of the bounded caller frame on Apple ARM64.
//! The original Columns owns the vectors throughout. No copied vector gets dropped.
//! This probe needs the exact Rust layout and instruction bodies pinned by Python.
//! The adapter's and kernel's private frames are dead on return and never sampled.
#![allow(dead_code)]
#[path = "."]
mod corpus {
    include!("selfcheck.rs");
    include!("checked.rs");
    use std::arch::global_asm;
    // X0 is a frame template, X1 the X19..X28 test pattern, X2/X3 the
    // selected range and X4 the output. Preserve the harness's registers
    // *above* the 768 bytes, with a real FP/LR pair at SP+752 in the copy.
    // Trace words 0..12 are the returned X19..X30 and SP. Words 13..18
    // are entry SP, return address, X0, original FP/LR and low byte of X1.
    // The final 96 words hold the complete caller frame after the call.
    global_asm!(r#"
        .section __TEXT,__text,regular,pure_instructions
        .p2align 2
        .globl _makoto_bridge
    _makoto_bridge:
        sub sp, sp, #112
        stp x19, x20, [sp,#16]
        stp x21, x22, [sp,#32]
        stp x23, x24, [sp,#48]
        stp x25, x26, [sp,#64]
        stp x27, x28, [sp,#80]
        stp x29, x30, [sp,#96]
        str x4, [sp]
        sub sp, sp, #768
        mov x9, sp
        mov x10, #48
    1:
        ldp x11, x12, [x0], #16
        stp x11, x12, [x9], #16
        subs x10, x10, #1
        b.ne 1b
        sub x9, x9, #16
        stp x29, x30, [x9]
        stp x29, x30, [x4,#128]
        mov x29, x9
        mov x9, sp
        str x9, [x4,#104]
        adr x9, 2f
        str x9, [x4,#112]
        ldp x19, x20, [x1]
        ldp x21, x22, [x1,#16]
        ldp x23, x24, [x1,#32]
        ldp x25, x26, [x1,#48]
        ldp x27, x28, [x1,#64]
        add x0, sp, #128
        add x1, sp, #224
        bl {adapter}
    2:
        ldr x4, [sp,#768]
        stp x19, x20, [x4]
        stp x21, x22, [x4,#16]
        stp x23, x24, [x4,#32]
        stp x25, x26, [x4,#48]
        stp x27, x28, [x4,#64]
        stp x29, x30, [x4,#80]
        mov x9, sp
        str x9, [x4,#96]
        str x0, [x4,#120]
        strb w1, [x4,#144]
        add x4, x4, #152
        mov x10, #48
    3:
        ldp x11, x12, [x9], #16
        stp x11, x12, [x4], #16
        subs x10, x10, #1
        b.ne 3b
        add sp, sp, #768
        ldp x19, x20, [sp,#16]
        ldp x21, x22, [sp,#32]
        ldp x23, x24, [sp,#48]
        ldp x25, x26, [sp,#64]
        ldp x27, x28, [sp,#80]
        ldp x29, x30, [sp,#96]
        add sp, sp, #112
        ret
    "#, adapter=sym ffi::record_batch);
    unsafe extern "C" {
        fn makoto_bridge(
            input: *const (),
            regs: *const u64,
            lo: usize,
            hi: usize,
            output: *mut u64,
        );
    }
    use std::io::{self, BufRead};
    use std::mem::{offset_of, size_of};

    #[repr(C, align(16))]
    struct Frame {
        cache: [u64; 16],
        ledger: ffi::Totals,
        columns: ffi::Columns,
        suffix: [u64; 44],
    }

    const _: () = {
        assert!(size_of::<ffi::Columns>() == 192);
        assert!(size_of::<ffi::Totals>() == 96);
        assert!(size_of::<Frame>() == 768);
        assert!(offset_of!(Frame, ledger) == 128);
        assert!(offset_of!(Frame, columns) == 224);
        assert!(offset_of!(Frame, suffix) == 416);
    };

    // A nonzero pad gives the columns deliberately unequal capacities.
    // Initialize spare capacity so even a one-byte change there is observable.
    fn vector<T: Copy>(n: usize, pad: usize, lane: usize, canary: T) -> Vec<T> {
        let capacity = if pad == 0 { n } else { n + pad + lane };
        let mut col = Vec::with_capacity(capacity);
        col.resize(n, canary);
        assert_eq!(col.capacity(), capacity);
        col.spare_capacity_mut().iter_mut().for_each(|slot| {
            slot.write(canary);
        });
        col
    }

    fn shorten<T>(col: &mut Vec<T>) {
        let value = col.pop().unwrap();
        col.spare_capacity_mut()[0].write(value);
    }

    fn columns_for(n: usize, pad: usize, issue: usize, at: usize, tag: u64) -> ffi::Columns {
        let mut c = ffi::Columns {
            kind: vector(n, pad, 0, tag as u8),
            scheduled: vector(n, pad, 1, tag ^ 1),
            collected: vector(n, pad, 2, tag ^ 2),
            waived: vector(n, pad, 3, tag ^ 3),
            count: vector(n, pad, 4, tag ^ 4),
            assessed_count: vector(n, pad, 5, tag ^ 5),
            assessed_fee: vector(n, pad, 6, tag ^ 6),
            flags: vector(n, pad, 7, !tag as u8),
        };
        for i in 0..n {
            let (k, s, paid, w, count, ac, af, flags) = if i % 2 == 0 {
                (0, 5, 2, 3, 0, 0, 0, 4)
            } else {
                (1, 7, 7, 0, 11, 11, 7, 11)
            };
            c.kind[i] = k;
            c.scheduled[i] = s;
            c.collected[i] = paid;
            c.waived[i] = w;
            c.count[i] = count;
            c.assessed_count[i] = ac;
            c.assessed_fee[i] = af;
            c.flags[i] = flags;
        }
        match issue {
            1 => c.scheduled[at] += 1,
            2 | 3 => c.flags[at] = 0,
            6 => c.kind[at] = 2,
            8 => {
                shorten(&mut c.kind);
            }
            9 => {
                shorten(&mut c.scheduled);
            }
            10 => {
                shorten(&mut c.collected);
            }
            11 => {
                shorten(&mut c.waived);
            }
            12 => {
                shorten(&mut c.count);
            }
            13 => {
                shorten(&mut c.assessed_count);
            }
            14 => {
                shorten(&mut c.assessed_fee);
            }
            15 => {
                shorten(&mut c.flags);
            }
            0 | 4 | 5 | 7 => {}
            _ => panic!("unexpected defect"),
        }
        c
    }

    struct Snapshot {
        headers: Vec<u64>,
        bytes: Vec<u8>,
    }

    impl Snapshot {
        fn capture(c: &ffi::Columns) -> Self {
            let mut log = Self {
                headers: Vec::with_capacity(24),
                bytes: Vec::with_capacity(50 * c.flags.capacity()),
            };
            macro_rules! add {
                ($field:ident) => {{
                    let v = &c.$field;
                    let p = v.as_ptr();
                    log.headers
                        .extend([v.capacity() as u64, p as u64, v.len() as u64]);
                    for i in 0..v.capacity() {
                        // SAFETY: vector initializes every u8 or u64, including the
                        // spare slots. shorten reinitializes the vacated slot.
                        // Neither call moves the allocation or drops its owner.
                        let value = unsafe { p.add(i).read_volatile() };
                        log.bytes.extend(value.to_le_bytes());
                    }
                }};
            }
            add!(kind);
            add!(scheduled);
            add!(collected);
            add!(waived);
            add!(count);
            add!(assessed_count);
            add!(assessed_fee);
            add!(flags);
            log
        }
    }

    fn ledger(s: Sums) -> [u64; 12] {
        let hi = |v: u128| (v >> 64) as u64;
        [
            s.0,
            hi(s.1),
            s.1 as u64,
            hi(s.2),
            s.2 as u64,
            hi(s.3),
            s.3 as u64,
            s.4,
            hi(s.5),
            s.5 as u64,
            hi(s.6),
            s.6 as u64,
        ]
    }

    const FRAME: usize = 19;
    type Trace = [u64; FRAME + 96];

    fn first<T: PartialEq>(after: &[T], expected: &[T]) -> Option<usize> {
        assert_eq!(after.len(), expected.len());
        after.iter().zip(expected).position(|(x, y)| x != y)
    }

    // Change one captured word or one payload byte at a time. Never change
    // the actual pointers, return path, ledger or column allocations.
    fn controls(mut trace: Trace, expected: &Trace, mut bytes: Vec<u8>, original: &[u8]) {
        for i in 0..trace.len() {
            trace[i] ^= 1;
            assert_eq!(first(&trace, expected), Some(i));
            trace[i] ^= 1;
        }
        for i in 0..bytes.len() {
            bytes[i] ^= 1;
            assert_eq!(first(&bytes, original), Some(i));
            bytes[i] ^= 1;
        }
        println!("controls {} {}", trace.len(), bytes.len());
    }

    // Use the same call site, owner and live stack addresses for all phases
    // of a case. Change the cache, reused slot and nonvolatile register pattern.
    #[inline(never)]
    fn observe(
        id: usize,
        phase: u8,
        tag: u64,
        frame: &mut Frame,
        before: &Snapshot,
        lo: usize,
        hi: usize,
    ) -> Trace {
        let salt = tag ^ (phase as u64).wrapping_mul(0x1249_62ad_eb77_5b61);
        let pattern = |i: usize| salt ^ (i as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        frame.cache = std::array::from_fn(pattern);
        frame.suffix = std::array::from_fn(|i| pattern(i + 52));
        let regs: [u64; 10] = std::array::from_fn(|i| pattern(i + 96));
        let n = frame.columns.kind.len();
        let mut s = mk_sums(&frame.ledger);
        let unequal = before.headers.chunks_exact(3).any(|h| h[2] != n as u64);
        let (accepted, code) = if lo > hi || hi > n || hi - lo > 65535 || unequal {
            (0, 7)
        } else {
            checked_record(&mut s, &frame.columns, lo, hi)
        };
        let mut out: Trace = [0; FRAME + 96];
        // SAFETY: the input arrays, frame and live allocations outlive the call.
        // The assembly wrapper takes a private stack copy of the frame (no
        // ownership transfer), calls the pinned Rust symbol once, then copies
        // the result to a disjoint output array. The test launcher first
        // compares the compiled adapter, kernel and wrapper instruction words.
        unsafe {
            makoto_bridge(
                (&raw const *frame).cast(),
                regs.as_ptr(),
                lo,
                hi,
                out.as_mut_ptr(),
            );
        }
        let after = Snapshot::capture(&frame.columns);
        let mut expected: Trace = [0; FRAME + 96];
        expected[..10].copy_from_slice(&regs);
        let sp = out[13];
        let link = out[14];
        assert!(sp != 0 && sp % 16 == 0 && link != 0 && link % 4 == 0);
        expected[10..16].copy_from_slice(&[sp + 752, link, sp, sp, link, accepted as u64]);
        expected[16..18].copy_from_slice(&out[16..18]);
        expected[18] = code as u64;
        let visible = &mut expected[FRAME..];
        visible[..16].copy_from_slice(&frame.cache);
        visible[16..28].copy_from_slice(&ledger(s));
        visible[28..52].copy_from_slice(&before.headers);
        visible[52..94].copy_from_slice(&frame.suffix[..42]);
        visible[94..].copy_from_slice(&out[16..18]);
        assert_eq!(first(&out, &expected), None, "trace word in case {id}");
        assert_eq!(
            first(&after.headers, &before.headers),
            None,
            "header word in case {id}"
        );
        assert_eq!(
            first(&after.bytes, &before.bytes),
            None,
            "payload byte in case {id}"
        );

        print!(
            "{id} {phase} {lo} {hi} {} {} {}",
            out[15],
            out[18],
            before.bytes.len()
        );
        for word in &out[FRAME + 16..FRAME + 28] {
            print!(" {word}");
        }
        println!();
        if id == 0 && phase == 0 {
            assert!(before.bytes.len() < 1024);
            controls(out, &expected, after.bytes, &before.bytes);
        }
        out
    }

    // Continue from the actual 96 returned bytes. No pointer or padding
    // bytes enter the ledger. Headers stay owned by the original frame.
    fn carry(frame: &mut Frame, trace: &Trace) {
        let words = &trace[FRAME + 16..FRAME + 28];
        // SAFETY: the source and destination are disjoint, both span 96
        // bytes, and every bit pattern is valid in these twelve u64 limbs.
        unsafe {
            std::ptr::copy_nonoverlapping(
                words.as_ptr().cast::<u8>(),
                (&raw mut frame.ledger).cast::<u8>(),
                size_of::<ffi::Totals>(),
            );
        }
        assert_eq!(ledger(mk_sums(&frame.ledger)), words);
    }

    // Compare the second result against the original unsplit call.
    // For a retry, the original accepted count is already committed.
    fn mismatch(whole: &Trace, next: &Trace, prefix: u64) -> Option<usize> {
        if next[13] != whole[13] {
            return Some(13);
        }
        if prefix.checked_add(next[15]) != Some(whole[15]) {
            return Some(15);
        }
        if next[18] != whole[18] {
            return Some(18);
        }
        (FRAME + 16..FRAME + 28).find(|&i| next[i] != whole[i])
    }

    fn compare(id: usize, whole: &Trace, mut next: Trace, prefix: u64) {
        assert_eq!(
            mismatch(whole, &next, prefix),
            None,
            "continuation in case {id}"
        );
        let mut rejected = 0;
        for i in [13, 15, 18].into_iter().chain(FRAME + 16..FRAME + 28) {
            next[i] ^= 1;
            assert_eq!(mismatch(whole, &next, prefix), Some(i));
            next[i] ^= 1;
            rejected += 1;
        }
        println!("continuation {id} {rejected}");
    }

    fn exercise(id: usize, input: &str) {
        let mut args = input.split_ascii_whitespace();
        let mut small = || args.next().unwrap().parse::<usize>().unwrap();
        let (n, lo, hi, pad, issue, at, tag) = (
            small(),
            small(),
            small(),
            small(),
            small(),
            small(),
            small() as u64,
        );
        let mut wide = || args.next().unwrap().parse::<u128>().unwrap();
        let initial = (
            wide() as u64,
            wide(),
            wide(),
            wide(),
            wide() as u64,
            wide(),
            wide(),
        );
        assert!(args.next().is_none() && n <= 65536 && pad <= 32);

        let mut frame = Frame {
            cache: [0; 16],
            ledger: mk_totals(&initial),
            columns: columns_for(n, pad, issue, at, tag),
            suffix: [0; 44],
        };
        let before = Snapshot::capture(&frame.columns);
        let whole = observe(id, 0, tag, &mut frame, &before, lo, hi);
        match whole[18] {
            0 => {
                // Execute the same successful range again in two pieces,
                // starting at the original opening ledger. Either may be empty.
                let mid = lo + (hi - lo) / 2;
                let left = observe(id, 1, tag, &mut frame, &before, lo, mid);
                assert_eq!(left[13], whole[13]);
                assert_eq!((left[15], left[18]), ((mid - lo) as u64, 0));
                carry(&mut frame, &left);
                let right = observe(id, 2, tag, &mut frame, &before, mid, hi);
                compare(id, &whole, right, left[15]);
            }
            1..=6 => {
                // Keep the failing row in the suffix. No earlier rows
                // should be credited again, even at a carry or overflow.
                let start = lo + whole[15] as usize;
                assert!(start < hi);
                carry(&mut frame, &whole);
                let retry = observe(id, 3, tag, &mut frame, &before, start, hi);
                compare(id, &whole, retry, whole[15]);
            }
            7 => {}
            _ => panic!("invalid status"),
        }
    }

    pub fn run() {
        for (id, line) in io::stdin().lock().lines().enumerate() {
            exercise(id, &line.unwrap());
        }
    }
}

fn main() {
    corpus::run();
}
