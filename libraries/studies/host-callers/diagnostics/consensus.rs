//! Run the production committee readers and original cases in the linked program.
use kamotsu::{commands::Ctx, Reporter};
use makoto_core::{FnId, IntTy, Program, TypeId};
use makoto_interp::{Interpreter, Limits, Outcome, Run, Value};
use std::path::PathBuf;

fn size(n: usize) -> Value {
    Value::Int(n as i128, IntTy::Usize)
}
fn word(n: u64) -> Value {
    Value::Int(n.into(), IntTy::U64)
}
fn bytes(input: &[u8]) -> Value {
    Value::Array(
        input
            .iter()
            .map(|&b| Value::Int(b.into(), IntTy::U8))
            .collect(),
    )
}
fn ty(program: &Program, name: &str) -> TypeId {
    TypeId(
        program
            .types
            .iter()
            .position(|t| t.name().to_string() == name)
            .unwrap() as u32,
    )
}
fn checked(run: &Run, name: &str) -> u64 {
    assert!(
        matches!(run.outcome, Outcome::Returned(_))
            && run.contracts_ok()
            && run.conformance.is_empty()
            && run.stats.unknown == 0
            && run.stats.unexplored_ghost_branches == 0
            && run.dropped_records == 0,
        "{name}: {:?}, {:?}, {:?}, {:?}",
        run.outcome,
        run.stats,
        run.violations.first(),
        run.unknown.first()
    );
    run.stats.held
}

// Compare the full result, including every field of accepted records.
type Case = (Vec<Value>, Value);
fn compare(vm: &Interpreter, name: &str, cases: &[Case]) {
    let index = vm
        .program()
        .fns
        .iter()
        .position(|f| f.name.to_string() == name)
        .unwrap();
    let mut checks = 0;
    let mut accepted = 0;
    assert!(!cases.is_empty());
    for (chunk, batch) in cases.chunks(32).enumerate() {
        let inputs: Vec<_> = batch
            .iter()
            .map(|(args, _)| (args.clone(), vec![]))
            .collect();
        let runs = vm.run_function_batch(FnId(index as u32), &inputs).unwrap();
        assert_eq!(runs.len(), batch.len());
        for (i, (run, (_, expected))) in runs.iter().zip(batch).enumerate() {
            checks += checked(run, name);
            assert_eq!(
                run.outcome,
                Outcome::Returned(expected.clone()),
                "{name} case {}",
                32 * chunk + i
            );
            accepted += usize::from(matches!(
                expected,
                Value::Bool(true) | Value::Option(Some(_))
            ));
        }
    }
    assert!(accepted > 0 && accepted < cases.len());
    println!(
        "{name} matched {} cases ({accepted} accepted, {checks} checks held)",
        cases.len()
    );
}

fn canonical_bitmap(n: usize, bitmap: &[u8], used: usize) -> bool {
    (1..=1024).contains(&n)
        && used == n.div_ceil(8)
        && used <= bitmap.len()
        && (n..8 * used).all(|i| bitmap[i / 8] & (1 << (i % 8)) == 0)
        && bitmap[..used]
            .iter()
            .map(|b| b.count_ones() as usize)
            .sum::<usize>()
            == 2 * n / 3 + 1
}

fn bitmaps(vm: &Interpreter) {
    let mut cases = vec![];
    let mut add = |n: usize, bitmap: &[u8], used: usize| {
        let valid = canonical_bitmap(n, bitmap, used);
        cases.push((vec![size(n), bytes(bitmap), size(used)], Value::Bool(valid)));
    };
    for n in 1..=8 {
        for b in 0..=255 {
            add(n, &[b, 255], 1);
        }
    }
    for n in (9usize..=32).chain([63, 64, 65, 127, 128, 129, 1023, 1024]) {
        let used = n.div_ceil(8);
        let mut bitmap = vec![0u8; used + 1];
        bitmap[used] = 255;
        for bit in 0..(2 * n / 3 + 1) {
            bitmap[bit / 8] |= 1 << (bit % 8);
        }
        for length in [used - 1, used, used + 1] {
            add(n, &bitmap, length);
        }
        add(n, &bitmap[..used - 1], used);
        for bit in [0, n - 1, 8 * used - 1] {
            bitmap[bit / 8] ^= 1 << (bit % 8);
            add(n, &bitmap, used);
            bitmap[bit / 8] ^= 1 << (bit % 8);
        }
    }
    for n in [0, 1025, usize::MAX] {
        add(n, &[255], 1);
    }
    compare(vm, "sumeragi::exact_signers_prefix", &cases);
}

fn rosters(vm: &Interpreter) {
    let context = Value::Struct(
        ty(vm.program(), "sumeragi::Context"),
        vec![bytes(&[1; 32]), word(2), bytes(&[3; 32]), word(4)],
    );
    let authority = ty(vm.program(), "sumeragi::Authority");
    let mut cases = vec![];
    for n in 0usize..=32 {
        let mut data = (n as u32).to_be_bytes().to_vec();
        for i in 0..n {
            data.extend_from_slice(&48u16.to_be_bytes());
            data.extend_from_slice(&[17; 47]);
            data.push(i as u8);
        }
        let end = data.len();
        data.push(0xff);
        let mut add = |used: usize, valid: bool| {
            let expected =
                valid.then(|| Box::new(Value::Struct(authority, vec![context.clone(), size(n)])));
            cases.push((
                vec![context.clone(), bytes(&data), size(used)],
                Value::Option(expected),
            ));
        };
        for used in [0, 3, end - 1, end, end + 1, end + 2, usize::MAX] {
            add(used, used == end && (4..=31).contains(&n) && n % 3 == 1);
        }
        if n >= 4 && n % 3 == 1 {
            let mut reject = |data: &[u8]| {
                cases.push((
                    vec![context.clone(), bytes(data), size(end)],
                    Value::Option(None),
                ))
            };
            data[5] = 47;
            reject(&data);
            data[5] = 48;
            data[end - 1] = data[end - 51];
            reject(&data);
            data[end - 1] -= 1;
            reject(&data);
        }
    }
    compare(vm, "sumeragi::global_authority_prefix", &cases);
}

// Keep the expected identity separate from the certificate and timeout inputs.
// Use distinct bytes across the instance, epoch, context digest and height.
type Context = [u8; 80];
fn context(p: &Program, data: &Context) -> Value {
    Value::Struct(
        ty(p, "sumeragi::Context"),
        vec![
            bytes(&data[..32]),
            word(u64::from_be_bytes(data[32..40].try_into().unwrap())),
            bytes(&data[40..72]),
            word(u64::from_be_bytes(data[72..].try_into().unwrap())),
        ],
    )
}

#[derive(Clone, Copy)]
struct Qc {
    context: Context,
    view: u64,
    commit: bool,
}
impl Qc {
    fn valid(self, expected: &Context, n: usize, bitmap: &[u8], len: usize) -> bool {
        self.context == *expected && len == 96 && canonical_bitmap(n, bitmap, bitmap.len())
    }

    fn value(self, p: &Program) -> Value {
        Value::Struct(
            ty(p, "sumeragi::Qc"),
            vec![
                Value::Enum(ty(p, "sumeragi::VoteKind"), u32::from(self.commit)),
                context(p, &self.context),
                word(self.view),
            ],
        )
    }
}

#[derive(Clone, Copy)]
struct Timeout<'a> {
    context: Context,
    view: u64,
    signers: &'a [u32],
    present: &'a [bool],
    reports: &'a [u64],
    aggregate: usize,
    high: Option<Qc>,
    bitmap: &'a [u8],
    high_aggregate: usize,
}

impl Timeout<'_> {
    fn valid(self, expected: &Context, n: usize) -> bool {
        // Enumerating roster order yields the unique canonical seat list.
        // Only reports marked present enter the maximum, including view zero.
        let selected = (0..n as u32).filter(|seat| self.signers.contains(seat));
        let maximum = self
            .present
            .iter()
            .zip(self.reports)
            .filter_map(|(&present, &view)| present.then_some(view))
            .max();
        let attached = match (maximum, self.high) {
            (None, None) => self.bitmap.is_empty() && self.high_aggregate == 0,
            (Some(view), Some(vote)) => {
                view <= self.view
                    && view == vote.view
                    && !vote.commit
                    && vote.valid(expected, n, self.bitmap, self.high_aggregate)
            }
            _ => false,
        };
        self.context == *expected
            && self.aggregate == 96
            && attached
            && self.signers.len() == 2 * n / 3 + 1
            && selected.eq(self.signers.iter().copied())
            && self.present.len() == self.signers.len()
            && self.reports.len() == self.signers.len()
    }
}

fn shapes(vm: &Interpreter) {
    let p = vm.program();
    let expected: Context = std::array::from_fn(|i| (i as u8).wrapping_mul(173).wrapping_add(19));
    let authority = |n| {
        Value::Struct(
            ty(p, "sumeragi::Authority"),
            vec![context(p, &expected), size(n)],
        )
    };
    let mut certificates = vec![];
    let mut timeouts = vec![];
    let mut qc = |n, vote: Qc, bitmap: &[u8], len| {
        let valid = vote.valid(&expected, n, bitmap, len);
        certificates.push((
            vec![
                authority(n),
                vote.value(p),
                bytes(bitmap),
                bytes(&vec![0xa5; len]),
            ],
            Value::Bool(valid),
        ));
    };
    let mut timeout = |n: usize, t: Timeout<'_>| {
        timeouts.push((
            vec![
                authority(n),
                context(p, &t.context),
                word(t.view),
                Value::Array(
                    t.signers
                        .iter()
                        .map(|&i| Value::Int(i.into(), IntTy::U32))
                        .collect(),
                ),
                Value::Array(t.present.iter().copied().map(Value::Bool).collect()),
                Value::Array(t.reports.iter().copied().map(word).collect()),
                bytes(&vec![0x5a; t.aggregate]),
                Value::Option(t.high.map(|vote| Box::new(vote.value(p)))),
                bytes(t.bitmap),
                bytes(&vec![0xa5; t.high_aggregate]),
            ],
            Value::Bool(t.valid(&expected, n)),
        ));
    };

    let prepare = Qc {
        context: expected,
        view: 0,
        commit: false,
    };
    let commit = Qc {
        view: u64::MAX,
        commit: true,
        ..prepare
    };
    let absent = Timeout {
        context: expected,
        view: 0,
        signers: &[0, 1, 3],
        present: &[false; 3],
        reports: &[u64::MAX; 3],
        aggregate: 96,
        high: None,
        bitmap: &[],
        high_aggregate: 0,
    };
    let zero = Timeout {
        present: &[true, false, false],
        reports: &[0, u64::MAX, 7],
        high: Some(prepare),
        bitmap: &[7],
        high_aggregate: 96,
        ..absent
    };
    for i in 0..expected.len() {
        let mut changed = expected;
        changed[i] ^= 0x80;
        let mut wrong = commit;
        wrong.context = changed;
        qc(4, wrong, &[7], 96);
        for mut t in [absent, zero] {
            t.context = changed;
            timeout(4, t);
        }
        let mut wrong_high = zero;
        wrong_high.high.as_mut().unwrap().context = changed;
        timeout(4, wrong_high);
    }
    // Core committees also allow sizes outside the global 3f+1 policy.
    // Set the highest seats to exercise the last legal index of each roster.
    for n in [1usize, 2, 3, 5, 6, 8, 9, 31, 32, 65] {
        let quorum = 2 * n / 3 + 1;
        let signers: Vec<_> = ((n - quorum) as u32..n as u32).collect();
        let mut bitmap = vec![0u8; n.div_ceil(8)];
        for &seat in &signers {
            bitmap[seat as usize / 8] |= 1 << (seat % 8);
        }
        qc(n, prepare, &bitmap, 96);
        let present = vec![true; quorum];
        let reports = vec![0; quorum];
        let t = Timeout {
            signers: &signers,
            present: &present,
            reports: &reports,
            bitmap: &bitmap,
            ..zero
        };
        timeout(n, t);
    }
    // Four seats exercise every spare-bit pattern. Ten seats also require a
    // second bitmap byte, with a quorum independent of the timeout signers.
    for b in 0..=255 {
        qc(4, prepare, &[b], 96);
        qc(4, commit, &[b], 96);
    }
    for bitmap in [
        &[][..],
        &[127],
        &[127, 0],
        &[63, 2],
        &[63, 4],
        &[63, 0],
        &[255, 0],
        &[127, 0, 0],
    ] {
        qc(10, commit, bitmap, 96);
        let t = Timeout {
            signers: &[0, 1, 2, 3, 4, 5, 9],
            present: &[true; 7],
            reports: &[0; 7],
            bitmap,
            ..zero
        };
        timeout(10, t);
    }
    for len in [0, 1, 95, 96, 97] {
        qc(4, commit, &[7], len);
        let mut t = zero;
        t.aggregate = len;
        timeout(4, t);
        for mut other in [zero, absent] {
            other.high_aggregate = len;
            timeout(4, other);
        }
    }
    // Surplus high-QC fields with no reports, then independently missing
    // fields and a Commit where the maximum report requires a Prepare.
    for len in [0, 96] {
        let mut extra = absent;
        extra.bitmap = &[7];
        extra.high_aggregate = len;
        timeout(4, extra);
    }
    timeout(4, Timeout { high: None, ..zero });
    let mut missing = zero;
    missing.bitmap = &[];
    timeout(4, missing);
    let mut wrong_kind = zero;
    wrong_kind.high.as_mut().unwrap().commit = true;
    timeout(4, wrong_kind);

    // Include every ordering, duplicate position and out-of-roster position.
    let seats = [0, 1, 2, 3, 4, u32::MAX];
    for a in seats {
        for b in seats {
            for c in seats {
                let signers = [a, b, c];
                let mut t = absent;
                t.signers = &signers;
                timeout(4, t);
            }
        }
    }
    for n in 0..=4 {
        for m in 0..=4 {
            for k in 0..=4 {
                let mut t = absent;
                t.signers = &[0, 1, 2, 3][..n];
                t.present = &[false; 4][..m];
                t.reports = &[0; 4][..k];
                timeout(4, t);
            }
        }
    }
    // Cross every presence mask with missing, stale, exact and future QCs.
    // Move the largest view through each seat and include a tied maximum.
    for reports in [
        [0, 7, u64::MAX],
        [7, u64::MAX, 0],
        [u64::MAX, 0, 7],
        [7, 0, 7],
    ] {
        for mask in 0..8 {
            let present = [1, 2, 4].map(|bit| mask & bit != 0);
            for view in [0, 7, u64::MAX - 1, u64::MAX] {
                let report = Timeout {
                    present: &present,
                    reports: &reports,
                    view,
                    ..absent
                };
                timeout(4, report);
                for supplied in [0, 7, u64::MAX] {
                    let mut attached = report;
                    attached.high = Some(Qc {
                        view: supplied,
                        ..prepare
                    });
                    attached.bitmap = &[7];
                    attached.high_aggregate = 96;
                    timeout(4, attached);
                }
            }
        }
    }
    compare(vm, "sumeragi::qc_shape", &certificates);
    compare(vm, "sumeragi::timeout_shape", &timeouts);
}

// Every field in these fixtures is shorter than 128 bytes. Compact lengths
// use one byte, whereas the bitmap count uses a fixed little-endian word.
fn field(data: &[u8]) -> Vec<u8> {
    assert!(data.len() < 128);
    [&[data.len() as u8][..], data].concat()
}
fn certificates(vm: &Interpreter) {
    let p = vm.program();
    let mut cases = vec![];
    for tag in 0u32..=2 {
        for count in 0usize..=5 {
            let epoch = [field(&2u64.to_le_bytes()), field(&field(&[3; 32]))].concat();
            let bitmap = [(count as u64).to_le_bytes().to_vec(), vec![7; count]].concat();
            let mut data = vec![0xee; 3];
            for part in [
                field(&tag.to_le_bytes()),
                field(&field(&[1; 32])),
                field(&epoch),
                field(&4u64.to_le_bytes()),
                field(&u64::MAX.to_le_bytes()),
                field(&field(&[5; 32])),
                field(&field(&[6; 32])),
                field(&field(&bitmap)),
                field(&field(&[8; 96])),
            ] {
                data.extend(part);
            }
            let end = data.len();
            data.push(0x99);
            let expected = (tag < 2 && (1..=4).contains(&count)).then(|| {
                let context = Value::Struct(
                    ty(p, "sumeragi::Context"),
                    vec![bytes(&[1; 32]), word(2), bytes(&[3; 32]), word(4)],
                );
                let subject = Value::Struct(
                    ty(p, "sumeragi::Qc"),
                    vec![
                        Value::Enum(ty(p, "sumeragi::VoteKind"), tag),
                        context,
                        word(u64::MAX),
                    ],
                );
                let mut stored = [0u8; 4];
                stored[..count].fill(7);
                Box::new(Value::Struct(
                    ty(p, "qc_wire::Certificate"),
                    vec![
                        subject,
                        bytes(&[5; 32]),
                        bytes(&[6; 32]),
                        bytes(&stored),
                        size(count),
                        bytes(&[8; 96]),
                    ],
                ))
            });
            let valid = expected.is_some();
            cases.push((
                vec![bytes(&data), size(3), size(end)],
                Value::Option(expected),
            ));
            if valid {
                // Leave both compact lengths and the actual bitmap intact.
                let offset = end - 98 - bitmap.len();
                assert_eq!(&data[offset..end - 98], bitmap.as_slice());
                for declared in [0, 1, 2, 3, 4, 5, u64::MAX] {
                    if declared != count as u64 {
                        let mut bad = data.clone();
                        bad[offset..offset + 8].copy_from_slice(&declared.to_le_bytes());
                        cases.push((vec![bytes(&bad), size(3), size(end)], Value::Option(None)));
                    }
                }
            }
            if tag == 0 && count == 1 {
                for stop in 0..=end + 2 {
                    if stop != end {
                        cases.push((vec![bytes(&data), size(3), size(stop)], Value::Option(None)));
                    }
                }
                for index in [3, 8, 9, end - 98, end - 97] {
                    data[index] ^= 1;
                    cases.push((vec![bytes(&data), size(3), size(end)], Value::Option(None)));
                    data[index] ^= 1;
                }
            }
        }
    }
    assert_eq!(cases.len(), 354);
    compare(vm, "qc_wire::decode", &cases);
}

fn hex(s: &str) -> Vec<u8> {
    assert_eq!(s.len() % 2, 0);
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

fn votes(vm: &Interpreter, lines: impl Iterator<Item = String>) {
    let mut held = 0;
    let mut run = |name: &str, args: &[Value]| {
        let id = vm
            .program()
            .fns
            .iter()
            .position(|f| f.name.to_string() == name)
            .unwrap();
        let result = vm
            .run_function(FnId(id as u32), args, &[], &mut std::io::sink())
            .unwrap();
        held += checked(&result, name);
        let Outcome::Returned(value) = result.outcome else {
            unreachable!()
        };
        value
    };
    let (mut accepted, mut rejected) = (0, 0);
    for line in lines {
        let (expected, frame) = line.split_once(' ').unwrap();
        let mut data = hex(frame);
        let end = data.len();
        data.extend([0xfe; 3]);
        let decoded = run("qc_wire::decode_frame", &[bytes(&data), size(end)]);
        if expected == "-" {
            assert_eq!(decoded, Value::Option(None));
            rejected += 1;
        } else {
            let Value::Option(Some(cert)) = decoded else {
                panic!("Expected a certificate")
            };
            assert_eq!(run("qc_wire::vote_digest", &[*cert]), bytes(&hex(expected)));
            accepted += 1;
        }
    }
    assert_eq!((accepted, rejected), (24, 10));
    println!("Matched {accepted} vote digests and rejected {rejected} malformed frames ({held} checks held)");
}

fn boundary(vm: &Interpreter, lines: impl Iterator<Item = String>) {
    let span = ty(vm.program(), "payload::Span");
    let mut cases = vec![];
    for line in lines {
        let mut fields = line.split_whitespace();
        let valid = fields.next().unwrap();
        let height = fields.next().unwrap().parse::<u64>().unwrap();
        let digest = hex(fields.next().unwrap());
        let preimage = hex(fields.next().unwrap());
        assert!(fields.next().is_none() && digest.len() == 32 && matches!(valid, "0" | "1"));
        let mut buffer = vec![0xff; 5];
        buffer.extend(preimage);
        let end = buffer.len();
        buffer.extend([0xff; 7]);
        let extent = |start, stop| Value::Struct(span, vec![size(start), size(stop)]);
        let args = |start, stop| {
            vec![
                bytes(&buffer),
                extent(start, stop),
                word(height),
                bytes(&digest),
            ]
        };
        let expected = (valid == "1").then(|| Box::new(extent(5 + 221 + 40, end)));
        cases.push((args(5, end), Value::Option(expected)));
        if valid == "1" {
            for (start, stop) in [
                (end, 5),
                (5, 5 + 260),
                (5, buffer.len() + 1),
                (usize::MAX, end),
                (5, usize::MAX),
            ] {
                cases.push((args(start, stop), Value::Option(None)));
            }
        }
    }
    assert_eq!(cases.len(), 55);
    compare(vm, "epoch_boundary::authenticated_body", &cases);
}

fn main() {
    let mut args = std::env::args().skip(1);
    let root = PathBuf::from(args.next().unwrap());
    let reporter = Reporter::silent();
    let ctx = Ctx::new(root, &reporter);
    let package = ctx.load().expect("load host trial");
    assert_eq!(package.inventory.tree.to_string(), args.next().unwrap());
    assert!(args.next().is_none());
    let mut program = package.program().clone();
    let selected = ["sumeragi", "qc_wire", "da_manifest", "epoch_boundary"];
    program
        .examples
        .retain(|ex| selected.contains(&ex.name.module.as_str()));
    let vm = Interpreter::new(&program).unwrap().with_limits(Limits {
        max_steps: 100_000_000,
        ..Limits::default()
    });
    let mut held = 0;
    let mut tests = 0;
    for (i, f) in program.fns.iter().enumerate() {
        if f.test && selected.contains(&f.name.module.as_str()) {
            let run = vm
                .run_function(FnId(i as u32), &[], &[], &mut std::io::sink())
                .unwrap();
            held += checked(&run, &f.name.to_string());
            tests += 1;
        }
    }
    let examples = vm.run_examples(&mut std::io::sink()).unwrap();
    assert!(examples.constants.ok() && examples.constants.undecided.is_empty());
    for ex in &examples.examples {
        let name = ex.name.to_string();
        assert!(
            ex.passed() && ex.stated_outcome_matches != Some(false),
            "{name}: {:?}",
            ex.checks
        );
        held += checked(ex.run.as_ref().unwrap(), &name);
    }
    assert_eq!((tests, examples.examples.len()), (10, 58));
    println!(
        "{tests} tests, {} examples and {held} checks held",
        examples.examples.len()
    );
    bitmaps(&vm);
    rosters(&vm);
    shapes(&vm);
    certificates(&vm);
    let mut cases = std::io::stdin().lines().map(Result::unwrap);
    boundary(&vm, cases.by_ref().take(25));
    votes(&vm, cases);
}
