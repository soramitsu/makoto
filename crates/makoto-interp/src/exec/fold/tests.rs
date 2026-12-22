use super::super::{bind_arguments, Machine};
use crate::{Interpreter, Limits, Outcome, ResourceLimit, Run, TreeInput, Value};
use makoto_core::{FnId, IntTy, Program, Ty, TypeId};
use makoto_front::{check_linked_package_as, LanguageProfile, Options};
use std::slice;

fn checked(body: &[u8], spec: &[u8]) -> Program {
    check_linked_package_as(
        LanguageProfile::V0_2,
        &[
            ("src/main.mkt", b"mod tree; fn main() {}"),
            ("src/tree.mkt", body),
            ("src/tree.spec.mkt", spec),
        ],
        &Options::default(),
        &[],
    )
    .unwrap()
    .program
}

fn example() -> Program {
    checked(
        include_bytes!("../../../../../examples/learn-fold/src/tree.mkt"),
        include_bytes!("../../../../../examples/learn-fold/src/tree.spec.mkt"),
    )
}

fn function(p: &Program, name: &str) -> (FnId, TypeId) {
    let index = p.fns.iter().position(|f| f.name.name == name).unwrap();
    let Ty::Struct(id) = p.fns[index].locals[0].ty else {
        panic!("expected a borrowed tree");
    };
    (FnId(index as u32), id)
}

fn byte(x: i128) -> Value {
    Value::Int(x, IntTy::U8)
}

fn node(id: TypeId, x: i128, left: Option<Value>, right: Option<Value>) -> Value {
    let link =
        |child: Option<Value>| Value::Option(child.map(|n| Box::new(Value::Box(Box::new(n)))));
    Value::Struct(id, vec![byte(x), link(left), link(right)])
}

fn chain(id: TypeId, depth: usize, leaf: i128) -> TreeInput {
    let mut tree = node(id, leaf, None, None);
    for i in 1..depth {
        tree = if i % 2 == 0 {
            node(id, 0, Some(tree), None)
        } else {
            node(id, 0, None, Some(tree))
        };
    }
    TreeInput::new(tree)
}

// Call the very same engine as run_function directly, without its large
// interpreter thread, so a regression in stack use cannot pass unnoticed.
fn run(p: &Program, id: FnId, input: &TreeInput, check: bool) -> Run {
    let slots = bind_arguments(p, id, slice::from_ref(input.value()), &[]).unwrap();
    let mut machine = Machine::new(p, Limits::default(), check, None);
    machine.explicit_call_depth = false;
    machine.run_function(id, slots, true).unwrap()
}

fn worker<T: Send>(task: impl FnOnce() -> T + Send) -> T {
    // Rust's unoptimized evaluator has substantially bigger stack frames.
    let bytes = if cfg!(debug_assertions) {
        2 << 20
    } else {
        128 << 10
    };
    std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(bytes)
            .spawn_scoped(s, task)
            .unwrap()
            .join()
            .unwrap()
    })
}

#[test]
fn deep_input_validation_execution_and_release_use_bounded_host_stack() {
    let p = example();
    let (id, ty) = function(&p, "score");
    let depth = 8193;
    worker(|| {
        let tree = chain(ty, depth, 137);
        let checked = run(&p, id, &tree, true);
        assert_eq!(checked.outcome, Outcome::Returned(byte(137)));
        assert_eq!(checked.stats.held, 3 * depth as u64 + 1);
        assert!(checked.contracts_ok() && checked.unknown.is_empty());
        let unchecked = run(&p, id, &tree, false);
        assert_eq!(unchecked.outcome, checked.outcome);
        assert_eq!(unchecked.steps, checked.steps);
        assert_eq!(unchecked.stats.held, 0);
        let malformed = chain(ty, depth, 256);
        assert!(bind_arguments(&p, id, slice::from_ref(malformed.value()), &[]).is_err());
    });
}

#[test]
fn explicit_budgets_count_logical_calls_and_every_executed_statement() {
    let p = example();
    let (id, ty) = function(&p, "score");
    let tree = chain(ty, 8, 91);
    let execute = |depth, steps| {
        Interpreter::new(&p)
            .unwrap()
            .with_limits(Limits {
                max_call_depth: depth,
                max_steps: steps,
                ..Limits::default()
            })
            .run_function(id, slice::from_ref(tree.value()), &[], &mut std::io::sink())
            .unwrap()
    };
    // One call to the public wrapper, then eight calls to the helper.
    let complete = execute(9, u64::MAX);
    assert_eq!(complete.outcome, Outcome::Returned(byte(91)));
    assert_eq!(execute(9, complete.steps), complete);
    assert_eq!(
        execute(9, complete.steps - 1).outcome,
        Outcome::ResourceLimit(ResourceLimit::Steps(complete.steps - 1))
    );
    let stopped = execute(8, u64::MAX);
    assert_eq!(
        stopped.outcome,
        Outcome::ResourceLimit(ResourceLimit::CallDepth(8))
    );
    // Check the descent measure before refusing the last call.
    assert_eq!(stopped.stats.held, 7);
}

#[test]
fn compact_folds_preserve_siblings_signed_values_order_and_diagnostics() {
    let p = checked(
        br#"
        struct Node { x: u8, left: Option<Box<Node>>, right: Option<Box<Node>> }

        fn visit(n: &Node, fuel: u64) -> u8
            ensures result != 0
            ensures None != n.left || n.left == None
            decreases fuel
        {
            if fuel == 0 { return 0u8; }
            let saved = (n.x as i32) - 127;
            let flag = n.x > 3;
            let left = match n.left {
                Some(child) => visit(&(*child), fuel - 1),
                None => 0u8,
            };
            let right = match n.right {
                Some(child) => visit(&(*child), fuel - 1),
                None => 0u8,
            };
            let extra = if flag { 7i32 } else { 2i32 };
            ((saved + 127 + extra + 3 * (left as i32) + 5 * (right as i32)) % 251) as u8
        }"#,
        b"",
    );
    let (id, ty) = function(&p, "visit");
    let root = node(
        ty,
        1,
        Some(node(ty, 7, None, None)),
        Some(node(ty, 3, None, Some(node(ty, 4, None, None)))),
    );
    for fuel in [0, 1, 2, 3, 5] {
        let args = [root.clone(), Value::Int(fuel, IntTy::U64)];
        let borrowed = Interpreter::new(&p)
            .unwrap()
            .run_function(id, &args, &[], &mut std::io::sink())
            .unwrap();
        // Force the existing owned path for a differential comparison.
        let params = args.into_iter().map(super::Slot::Val).collect();
        let ordinary = Machine::new(&p, Limits::default(), true, None)
            .run_function(id, params, true)
            .unwrap();
        assert_eq!(borrowed, ordinary);
        if fuel == 1 {
            assert_eq!(borrowed.stats.failed, 2);
        }
        if fuel >= 3 {
            // Left yields 14, right yields 60. The parent weights them differently.
            assert_eq!(borrowed.outcome, Outcome::Returned(byte(94)));
        }
    }
}

#[test]
fn public_entry_and_batch_borrow_nested_arguments_and_validate_every_row() {
    let p = example();
    let (id, ty) = function(&p, "preview");
    let interp = Interpreter::new(&p).unwrap();
    let input = chain(ty, 4001, 179);
    let run = interp
        .run_function(
            id,
            slice::from_ref(input.value()),
            &[],
            &mut std::io::sink(),
        )
        .unwrap();
    assert_eq!(run.outcome, Outcome::Returned(byte(179)));
    let rows = [
        (
            vec![node(ty, 3, Some(node(ty, 4, None, None)), None)],
            vec![],
        ),
        (
            vec![node(ty, 254, None, Some(node(ty, 9, None, None)))],
            vec![],
        ),
    ];
    let batch = interp.run_function_batch(id, &rows).unwrap();
    assert_eq!(batch[0].outcome, Outcome::Returned(byte(7)));
    assert_eq!(batch[1].outcome, Outcome::Returned(byte(255)));
}

#[test]
fn faults_keep_their_original_site_and_non_child_recursion_keeps_its_budget() {
    let p = checked(
        br#"
        struct Node { x: u8, left: Option<Box<Node>>, right: Option<Box<Node>> }

        fn visit(n: &Node, fuel: u64) -> u8
            decreases fuel
        {
            if fuel == 0 { return 0u8; }
            let v = n.x + 1u8;
            let left = match n.left {
                Some(child) => visit(&(*child), fuel - 1),
                None => 0u8,
            };
            let right = match n.right {
                Some(child) => visit(&(*child), fuel - 1),
                None => 0u8,
            };
            v + left + right
        }
        fn again(n: &Node, fuel: u64) -> u8
            decreases fuel
        {
            if fuel == 0 { return n.x; }
            again(&n, fuel - 1)
        }"#,
        b"",
    );
    let (visit, ty) = function(&p, "visit");
    let (again, _) = function(&p, "again");
    let execute = |id, depth| {
        let tree = chain(ty, depth, 255);
        let params = vec![
            super::Slot::Borrowed(tree.value()),
            super::Slot::Val(Value::Int(5000, IntTy::U64)),
        ];
        let mut machine = Machine::new(&p, Limits::default(), true, None);
        machine.explicit_call_depth = false;
        machine.run_function(id, params, true).unwrap()
    };
    let shallow = execute(visit, 1);
    assert!(matches!(shallow.outcome, Outcome::Fault(_)));
    assert_eq!(execute(visit, 3000).outcome, shallow.outcome);
    assert_eq!(
        execute(again, 1).outcome,
        Outcome::ResourceLimit(ResourceLimit::CallDepth(2000))
    );
}

// Benchmark the interpreter itself. A separate executable in examples/learn-fold
// measures the compiled C implementations on the same chain lengths.
#[test]
#[ignore = "release benchmark, optionally with MAKOTO_TREE_PACKAGE=/path/to/fitted/package"]
fn benchmark_tree_inference() {
    use std::time::Instant;
    let mut functions = vec!["score"];
    let program = if let Some(dir) = std::env::var_os("MAKOTO_TREE_PACKAGE") {
        let src = std::path::PathBuf::from(dir).join("src");
        let body = std::fs::read(src.join("tree.mkt")).unwrap();
        let spec = std::fs::read(src.join("tree.spec.mkt")).unwrap();
        functions.push("preview");
        checked(&body, &spec)
    } else {
        example()
    };
    let (_, ty) = function(&program, "score");
    worker(|| {
        for depth in [64, 2048, 262144] {
            let tree = chain(ty, depth, 137);
            for &name in &functions {
                let (id, _) = function(&program, name);
                let mut times = [0; 5];
                let first = run(&program, id, &tree, true);
                assert_eq!(first.outcome, Outcome::Returned(byte(137)));
                assert!(first.contracts_ok() && first.unknown.is_empty());
                for t in &mut times {
                    let start = Instant::now();
                    let actual = run(&program, id, &tree, true);
                    *t = start.elapsed().as_nanos();
                    assert_eq!(actual, first);
                }
                times.sort_unstable();
                println!(
                    "{name:8} depth {depth:6} {:9} steps, {:8} checks, {:12} ns, {:.1} ns/node",
                    first.steps,
                    first.stats.held,
                    times[2],
                    times[2] as f64 / depth as f64
                );
            }
        }
    });
}

#[test]
fn vector_children_are_validated_without_recursing_through_the_parent_type() {
    let p = checked(
        br#"
        struct Branch { children: Vec<Branch> }
        fn size(b: &Branch) -> usize { b.children.len() }
    "#,
        b"",
    );
    let (id, ty) = function(&p, "size");
    worker(|| {
        for cap in [0, 1] {
            let mut item = Value::Struct(ty, vec![Value::Vec(vec![], 0)]);
            for level in 0..8193 {
                let capacity = if level == 0 { cap } else { 1 };
                item = Value::Struct(ty, vec![Value::Vec(vec![item], capacity)]);
            }
            let tree = TreeInput::new(item);
            assert_eq!(
                bind_arguments(&p, id, slice::from_ref(tree.value()), &[]).is_ok(),
                cap == 1
            );
        }
    });
}

#[test]
fn tag_only_match_does_not_materialize_unobserved_children() {
    let p = checked(
        br#"
        struct Node { x: u8, left: Option<Box<Node>>, right: Option<Box<Node>> }
        fn head(n: &Node) -> u8
            ensures match n.left { Some(_) => result == 0, None => result == 137, }
        { n.x }
    "#,
        b"",
    );
    let (id, ty) = function(&p, "head");
    worker(|| {
        for depth in [1, 8193] {
            let tree = chain(ty, depth, 137);
            let checked = run(&p, id, &tree, true);
            assert_eq!(checked.stats.held, 1);
            assert!(checked.contracts_ok() && checked.unknown.is_empty());
        }
    });
}

#[test]
fn streamed_postorder_rows_preserve_growing_vectors_budgets_and_failure() {
    let p = checked(
        br#"
        struct Node { x: u8, left: Option<Box<Node>>, right: Option<Box<Node>> }

        fn write(n: &Node, fuel: u64, out: &mut Vec<[u8; 2]>) -> u64
            uses alloc
            decreases fuel
        {
            if fuel == 0 { return u64::MAX; }
            let row = [n.x, 255u8 - n.x];
            let left = match n.left {
                Some(child) => write(&(*child), fuel - 1, &mut out),
                None => 0u64,
            };
            if left == u64::MAX {return u64::MAX;}
            let right = match n.right {
                Some(child) => write(&(*child), fuel - 1, &mut out),
                None => 0u64,
            };
            if right == u64::MAX {return u64::MAX;}
            let reserved = vec_try_reserve(&mut out, 1);
            if !reserved {return u64::MAX;}
            vec_push(&mut out, row);
            n.x as u64
        }
        fn gather(n: &Node) -> Vec<[u8; 2]>
            uses alloc
        {
            let mut out: Vec<[u8; 2]> = vec_new();
            let status = write(&n, u64::MAX, &mut out);
            if status == u64::MAX {vec_new()} else {out}
        }
        "#,
        b"",
    );
    let (id, ty) = function(&p, "gather");
    let row = |v| Value::Array(vec![byte(v), byte(255 - v)]);
    let input = node(
        ty,
        11,
        Some(node(ty, 23, None, None)),
        Some(node(ty, 39, None, None)),
    );
    let interpreter = Interpreter::new(&p).unwrap();
    let result = interpreter
        .run_function(id, slice::from_ref(&input), &[], &mut std::io::sink())
        .unwrap();
    assert_eq!(
        result.outcome,
        Outcome::Returned(Value::Vec(vec![row(23), row(39), row(11)], 4))
    );
    assert!(result.contracts_ok() && result.unknown.is_empty());
    let limited = Interpreter::new(&p)
        .unwrap()
        .with_limits(Limits {
            max_call_depth: 2,
            ..Limits::default()
        })
        .run_function(id, slice::from_ref(&input), &[], &mut std::io::sink())
        .unwrap();
    assert_eq!(
        limited.outcome,
        Outcome::ResourceLimit(ResourceLimit::CallDepth(2))
    );
    for fail in 0..3 {
        let failed = Interpreter::new(&p)
            .unwrap()
            .with_alloc_failure(crate::AllocFailure::At(fail))
            .run_function(id, slice::from_ref(&input), &[], &mut std::io::sink())
            .unwrap();
        assert_eq!(failed.outcome, Outcome::Returned(Value::Vec(vec![], 0)));
        assert_eq!(failed.allocations, fail + 1);
        assert!(failed.contracts_ok());
    }
    worker(|| {
        let tree = chain(ty, 8193, 193);
        let checked = run(&p, id, &tree, true);
        let unchecked = run(&p, id, &tree, false);
        assert_eq!(checked.outcome, unchecked.outcome);
        assert!(checked.contracts_ok() && checked.unknown.is_empty());
        let Outcome::Returned(Value::Vec(rows, _)) = checked.outcome else {
            panic!("missing rows")
        };
        assert_eq!(rows.len(), 8193);
        assert_eq!(rows[0], row(193));
        assert!(rows[1..].iter().all(|r| r == &row(0)));
    });
}

#[test]
fn stream_loan_is_written_back_and_old_values_use_the_ordinary_call_path() {
    let body = r#"
        struct Node { x: u8, left: Option<Box<Node>>, right: Option<Box<Node>> }
        fn append(n: &Node, fuel: u64, out: &mut Vec<u8>) -> bool
            uses alloc
            decreases fuel
        {
            if fuel == 0 {return false;}
            let ok = match n.left {
                Some(l) => append(&(*l), fuel - 1, &mut out),
                None => true,
            };
            if !ok {return false;}
            let reserved = vec_try_reserve(&mut out, 1);
            if !reserved {return false;}
            vec_push(&mut out, n.x);
            true
        }
    "#;
    let mut reference = None;
    for old in [false, true] {
        let source = if old {
            body.replace(
                "decreases fuel",
                "ensures out.len() >= old(out).len()\n decreases fuel",
            )
        } else {
            body.to_owned()
        };
        let p = checked(source.as_bytes(), b"");
        let (id, ty) = function(&p, "append");
        assert_eq!(super::eligible(&p, id, p.func(id)), !old);
        let args = [
            node(ty, 9, Some(node(ty, 7, None, None)), None),
            Value::Int(2, IntTy::U64),
            Value::Vec(vec![byte(1)], 1),
        ];
        let result = Interpreter::new(&p)
            .unwrap()
            .run_function(id, &args, &[], &mut std::io::sink())
            .unwrap();
        assert!(result.contracts_ok() && result.unknown.is_empty());
        assert_eq!(result.outcome, Outcome::Returned(Value::Bool(true)));
        assert_eq!(
            result.referents[2],
            Some(Value::Vec(vec![byte(1), byte(7), byte(9)], 4))
        );
        let measured = (result.steps, result.allocations);
        assert_eq!(*reference.get_or_insert(measured), measured);
    }
}
