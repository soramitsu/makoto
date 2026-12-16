//! Run the original keyed lookup functions in the checked host trial.
//! Input uses the Rust witness generator's conformance/keyed_lookup case format.
use kamotsu::{commands::Ctx, Reporter};
use makoto_core::{FnId, IntTy, TypeId};
use makoto_interp::{Interpreter, Outcome, Value};
use std::{io::Read, path::PathBuf};

fn bytes(data: &[u8]) -> Value {
    Value::Array(
        data.iter()
            .map(|&b| Value::Int(b.into(), IntTy::U8))
            .collect(),
    )
}
fn size(n: usize) -> Value {
    Value::Int(n as i128, IntTy::Usize)
}
fn number(value: &Value) -> usize {
    let Value::Int(n, _) = value else {
        panic!("expected integer")
    };
    (*n).try_into().unwrap()
}
fn fields(value: &Value) -> &[Value] {
    let Value::Struct(_, fields) = value else {
        panic!("expected struct")
    };
    fields
}
fn offsets(value: &Value) -> &[Value] {
    let Value::Array(v) = value else {
        panic!("expected offsets")
    };
    assert_eq!(v.len(), 32);
    v
}

struct Input<'a>(&'a [u8]);
impl<'a> Input<'a> {
    fn take(&mut self, n: usize) -> &'a [u8] {
        let (head, tail) = self.0.split_at(n);
        self.0 = tail;
        head
    }
    fn byte(&mut self) -> u8 {
        self.take(1)[0]
    }
    fn short(&mut self) -> usize {
        u16::from_le_bytes(self.take(2).try_into().unwrap()) as usize
    }
    fn blob(&mut self) -> &'a [u8] {
        let n = self.short();
        self.take(n)
    }
    fn cut(&mut self, id: TypeId, batch: bool) -> Value {
        let schema = bytes(self.take(32));
        let profile = bytes(self.take(32));
        let block = bytes(self.take(32));
        let root = bytes(self.take(32));
        let height = if batch { 2 } else { self.byte() };
        Value::Struct(
            id,
            vec![
                Value::Int(height.into(), IntTy::U64),
                block,
                root,
                profile,
                schema,
            ],
        )
    }
}

fn main() {
    let mut arguments = std::env::args().skip(1);
    let root = PathBuf::from(arguments.next().expect("expected trial package"));
    let reporter = Reporter::silent();
    let package = Ctx::new(root, &reporter)
        .load()
        .expect("cannot load trial package");
    assert_eq!(
        package.inventory.tree.to_string(),
        arguments.next().expect("expected source tree")
    );
    assert!(arguments.next().is_none());
    let program = package.program();
    let ty = |name: &str| {
        TypeId(
            program
                .types
                .iter()
                .position(|t| t.name().to_string() == name)
                .unwrap() as u32,
        )
    };
    let function = |name: &str| {
        FnId(
            program
                .fns
                .iter()
                .position(|f| f.name.to_string() == name)
                .unwrap() as u32,
        )
    };
    let open = function("keyed_lookup::open");
    let open_batch = function("keyed_lookup::open_batch");
    let cut = ty("keyed_lookup::Cut");
    let requests = ty("keyed_lookup::Requests");
    // Full replies can occupy over 13 KiB. The CRC specification recurses
    // once per byte, including on calls which reject a malformed reply.
    let interpreter = Interpreter::new(program)
        .unwrap()
        .with_limits(makoto_interp::Limits {
            max_spec_depth: 16_384,
            max_spec_steps: 16_000_000,
            max_steps: 100_000_000,
            ..makoto_interp::Limits::default()
        });
    let (mut checks, mut singles, mut batches, mut accepted) = (0, 0, 0, 0);
    let mut wire = Vec::new();
    std::io::stdin().read_to_end(&mut wire).unwrap();
    let mut input = Input(&wire);
    let mut index = 0;
    loop {
        let kind = input.byte();
        if kind == 0 {
            break;
        }
        assert!(matches!(kind, 1 | 2));
        let batch = kind == 2;
        let expected = input.byte();
        let frame = input.blob();
        let directory = input.blob();
        let mut expected_values = Vec::new();
        let mut args = vec![bytes(frame), size(frame.len())];
        let mut tail = vec![bytes(directory), size(directory.len())];
        if batch {
            batches += 1;
            assert!(expected <= 1);
            let count = input.byte() as usize;
            let packed = input.blob();
            let mut tables = vec![size(0); 32];
            let mut keys = tables.clone();
            for i in 0..count.min(32) {
                tables[i] = size(input.short());
                keys[i] = size(input.short());
            }
            args.push(input.cut(cut, true));
            let request = Value::Struct(
                requests,
                vec![size(count), Value::Array(tables), Value::Array(keys)],
            );
            tail.extend([bytes(packed), size(packed.len()), request]);
            if expected == 1 {
                for _ in 0..count {
                    let present = input.byte();
                    assert!(present <= 1);
                    expected_values.push((present == 1, input.blob()));
                }
            }
        } else {
            singles += 1;
            assert!(expected <= 2);
            let table = input.blob();
            let key = input.blob();
            let value = input.blob();
            expected_values.push((expected == 2, value));
            args.push(input.cut(cut, false));
            tail.extend([bytes(table), size(table.len()), bytes(key), size(key.len())]);
        }
        args.extend(tail);
        let id = if batch { open_batch } else { open };
        let run = interpreter
            .run_function(id, &args, &[], &mut std::io::sink())
            .unwrap();
        assert!(
            run.contracts_ok()
                && run.stats.unknown == 0
                && run.unknown.is_empty()
                && run.conformance.is_empty()
                && run.stats.unexplored_ghost_branches == 0
                && run.dropped_records == 0,
            "case {index} {:?}, first failure {:?}, first unknown {:?}",
            run.stats,
            run.violations.first(),
            run.unknown.first()
        );
        let Outcome::Returned(Value::Option(answer)) = &run.outcome else {
            panic!("case {index}: {:?}", run.outcome)
        };
        assert_eq!(answer.is_some(), expected != 0, "case {index}");
        if let Some(row) = answer {
            accepted += 1;
            let values = fields(row);
            if batch {
                assert_eq!(number(&values[0]), expected_values.len(), "case {index}");
            }
            for (i, (present, contents)) in expected_values.iter().enumerate() {
                let (found, start, end) = if batch {
                    (
                        number(&values[1]) & (1 << i) != 0,
                        &offsets(&values[2])[i],
                        &offsets(&values[3])[i],
                    )
                } else {
                    let span = fields(&values[1]);
                    (values[0] == Value::Bool(true), &span[0], &span[1])
                };
                assert_eq!(found, *present, "case {index} row {i}");
                assert_eq!(
                    &frame[number(start)..number(end)],
                    *contents,
                    "case {index} row {i}"
                );
            }
        }
        checks += run.stats.held;
        index += 1;
    }
    assert!(input.0.is_empty());
    assert_eq!((singles, batches, accepted), (1172, 60, 6));
    let checked = singles + batches;
    println!("{singles} single and {batches} batch replies matched ({accepted} accepted, {checked} with contracts, {checks} checks held)");
}
