//! Exhaustive byte choices, checked slice operations and Ed25519 wire-format comparisons.
pub mod probe;
use makoto_core::FnId;
use makoto_interp::{Interpreter, Outcome, Value};
use probe::{byte, bytes, checked, size, ty};

// Batch only the interpreter dispatch. Each call gets fresh storage. Mutating
// operations put their mutable arguments first, in the order checked here.
struct Cases<'a> {
    vm: &'a Interpreter<'a>,
    name: &'static str,
    id: FnId,
    inputs: Vec<Vec<Value>>,
    expected: Vec<(Value, Vec<Value>)>,
    calls: usize,
    checks: u64,
}

impl<'a> Cases<'a> {
    fn new(vm: &'a Interpreter<'a>, name: &'static str) -> Self {
        let id = vm
            .program()
            .fns
            .iter()
            .position(|f| f.name.to_string() == name)
            .unwrap_or_else(|| panic!("missing {name}"));
        Self {
            vm,
            name,
            id: FnId(id as u32),
            inputs: vec![],
            expected: vec![],
            calls: 0,
            checks: 0,
        }
    }

    fn push(&mut self, args: Vec<Value>, result: Value, after: Vec<Value>) {
        self.inputs.push(args);
        self.expected.push((result, after));
        if self.inputs.len() == 256 {
            self.flush();
        }
    }

    fn flush(&mut self) {
        if self.inputs.is_empty() {
            return;
        }
        let batch: Vec<_> = self.inputs.drain(..).map(|args| (args, vec![])).collect();
        let runs = self.vm.run_function_batch(self.id, &batch).unwrap();
        assert_eq!(runs.len(), self.expected.len());
        for (run, (result, after)) in runs.into_iter().zip(self.expected.drain(..)) {
            self.checks += checked(&run, self.name);
            self.calls += 1;
            assert_eq!(
                run.outcome,
                Outcome::Returned(result),
                "{} case {}",
                self.name,
                self.calls
            );
            for (index, value) in after.into_iter().enumerate() {
                assert_eq!(
                    run.referents[index],
                    Some(value),
                    "{} case {} argument {index}",
                    self.name,
                    self.calls
                );
            }
        }
    }

    fn finish(mut self) {
        self.flush();
        println!(
            "{} matched {} calls ({} checks held)",
            self.name, self.calls, self.checks
        );
    }
}

fn option(v: Option<Value>) -> Value {
    Value::Option(v.map(Box::new))
}

fn range(data: &[u8], start: usize, count: usize) -> Option<&[u8]> {
    data.get(start..start.checked_add(count)?)
}

const EXTENTS: [usize; 7] = [0, 1, 2, 3, 4, 5, usize::MAX];

fn choices(vm: &Interpreter) {
    let id = ty(vm.program(), "subtle::Choice");
    let choice = |bit: bool| Value::Struct(id, vec![byte(u8::from(bit))]);
    let mut reveal = Cases::new(vm, "subtle::reveal");
    let mut from = Cases::new(vm, "subtle::from_byte");
    let mut equal = Cases::new(vm, "subtle::byte_equal");
    let mut select = Cases::new(vm, "subtle::select_byte");
    for bit in [false, true] {
        reveal.push(vec![choice(bit)], Value::Bool(bit), vec![]);
    }
    for a in 0..=u8::MAX {
        from.push(
            vec![byte(a)],
            option((a <= 1).then(|| choice(a == 1))),
            vec![],
        );
        for b in 0..=u8::MAX {
            equal.push(vec![byte(a), byte(b)], choice(a == b), vec![]);
            for bit in [false, true] {
                select.push(
                    vec![byte(a), byte(b), choice(bit)],
                    byte(if bit { b } else { a }),
                    vec![],
                );
            }
        }
    }
    for cases in [reveal, from, equal, select] {
        cases.finish();
    }
    let a = [0, 128, 255, 0];
    let b = [128, 255, 0, 1];
    let mut whole = Cases::new(vm, "subtle::equal");
    let mut slices = Vec::new();
    for start in 0..=a.len() {
        for end in start..=a.len() {
            slices.push(&a[start..end]);
        }
    }
    for x in &slices {
        for y in &slices {
            whole.push(vec![bytes(x), bytes(y)], choice(x == y), vec![]);
        }
    }
    whole.finish();
    let mut part = Cases::new(vm, "subtle::equal_range");
    for i in EXTENTS {
        for j in EXTENTS {
            for n in EXTENTS {
                let same = range(&a, i, n)
                    .zip(range(&b, j, n))
                    .is_some_and(|(x, y)| x == y);
                part.push(
                    vec![bytes(&a), size(i), bytes(&b), size(j), size(n)],
                    choice(same),
                    vec![],
                );
            }
        }
    }
    part.finish();
}

fn vectors(vm: &Interpreter) {
    let id = ty(vm.program(), "arrayvec::Vector");
    let src = [0, 127, 128, 255];
    let mut new = Cases::new(vm, "arrayvec::new");
    let mut len = Cases::new(vm, "arrayvec::len");
    let mut push = Cases::new(vm, "arrayvec::try_push");
    let mut pop = Cases::new(vm, "arrayvec::pop");
    let mut truncate = Cases::new(vm, "arrayvec::truncate");
    let mut extend = Cases::new(vm, "arrayvec::try_extend_from_slice");
    for capacity in [0, 1, 2, 3, 4, usize::MAX] {
        let vector = |n| Value::Struct(id, vec![size(n), size(capacity)]);
        new.push(vec![size(capacity)], vector(0), vec![]);
        for count in 0..=capacity.min(4) {
            len.push(vec![vector(count)], size(count), vec![]);
            for n in EXTENTS {
                truncate.push(
                    vec![vector(count), size(n)],
                    Value::Unit,
                    vec![vector(count.min(n))],
                );
            }
            // A caller may supply storage shorter than the declared capacity.
            // Check every byte, including the prefix and tail sentinels.
            for length in 0..=5 {
                let dst = &[0x91, 0x92, 0x93, 0x94, 0x95][..length];
                let room = dst.get(count..capacity);
                let mut out = dst.to_vec();
                let accepted = room.is_some_and(|space| !space.is_empty());
                if accepted {
                    out[count] = 0xe3;
                }
                push.push(
                    vec![vector(count), bytes(dst), byte(0xe3)],
                    Value::Bool(accepted),
                    vec![vector(count + usize::from(accepted)), bytes(&out)],
                );
                let top = dst
                    .get(..capacity)
                    .and_then(|all| all[..count].last())
                    .copied();
                pop.push(
                    vec![vector(count), bytes(dst)],
                    option(top.map(byte)),
                    vec![vector(count - usize::from(top.is_some()))],
                );
                for start in EXTENTS {
                    for n in EXTENTS {
                        let allowed = range(&src, start, n)
                            .filter(|slice| room.is_some_and(|space| slice.len() <= space.len()));
                        let mut out = dst.to_vec();
                        let mut end = count;
                        if let Some(slice) = allowed {
                            end += slice.len();
                            out[count..end].copy_from_slice(slice);
                        }
                        extend.push(
                            vec![vector(count), bytes(dst), bytes(&src), size(start), size(n)],
                            Value::Bool(allowed.is_some()),
                            vec![vector(end), bytes(&out)],
                        );
                    }
                }
            }
        }
    }
    for cases in [new, len, push, pop, truncate, extend] {
        cases.finish();
    }
}

fn signatures(vm: &Interpreter) {
    let id = ty(vm.program(), "ed25519::Signature");
    let mut components = Cases::new(vm, "ed25519::from_components");
    let mut fixed = Cases::new(vm, "ed25519::from_bytes");
    let mut dynamic = Cases::new(vm, "ed25519::from_slice");
    let mut encode = Cases::new(vm, "ed25519::to_bytes");
    // Sweep every byte value at each wire position. Compare both directions
    // with the same independent split so a compensating swap cannot pass.
    for seed in 0..=u8::MAX {
        let wire: [u8; 64] = std::array::from_fn(|i| (usize::from(seed) + 73 * i) as u8);
        let (r, s) = wire.split_at(32);
        let signature = Value::Struct(id, vec![bytes(r), bytes(s)]);
        components.push(vec![bytes(r), bytes(s)], signature.clone(), vec![]);
        fixed.push(vec![bytes(&wire)], signature.clone(), vec![]);
        dynamic.push(vec![bytes(&wire)], option(Some(signature.clone())), vec![]);
        encode.push(vec![signature], bytes(&wire), vec![]);
    }
    for n in (0..=128).filter(|&n| n != 64) {
        dynamic.push(vec![bytes(&[0xa5; 128][..n])], option(None), vec![]);
    }
    for cases in [components, fixed, dynamic, encode] {
        cases.finish();
    }
}

fn main() {
    let (mut program, _) = probe::load();
    let vm = probe::run_examples(&mut program, &["subtle", "arrayvec", "ed25519"], (6, 32));
    choices(&vm);
    vectors(&vm);
    signatures(&vm);
}
