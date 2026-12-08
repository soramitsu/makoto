//! Source spans of executable Core statements reached by an interpreter.

use makoto_base::Span;
use makoto_core::{Program, Stmt, StmtKind};
use std::collections::BTreeMap;
use std::sync::atomic::{AtomicBool, Ordering};

/// Eligible source spans for one program, with one hit bit per distinct span.
/// Includes test functions, nested blocks, and bodies that have never been called.
pub struct ExecutionCoverage {
    hits: BTreeMap<Span, AtomicBool>,
}

impl ExecutionCoverage {
    pub(crate) fn new(program: &Program) -> Self {
        let mut hits = BTreeMap::new();
        for body in program
            .fns
            .iter()
            .filter_map(|function| function.body.as_ref())
        {
            collect(body, &mut hits);
        }
        Self { hits }
    }

    /// Visit each eligible span once, in source order. The flag is true if any
    /// execution on this interpreter reached a statement with that span.
    pub fn spans(&self) -> impl Iterator<Item = (Span, bool)> + '_ {
        self.hits
            .iter()
            .map(|(&span, hit)| (span, hit.load(Ordering::Relaxed)))
    }

    pub(crate) fn record(&self, statement: &Stmt) {
        if let Some(span) = executable_span(statement) {
            self.hits[&span].store(true, Ordering::Relaxed);
        }
    }
}

fn executable_span(statement: &Stmt) -> Option<Span> {
    let span = statement.span;
    if span.is_dummy() || span.lo >= span.hi || matches!(statement.kind, StmtKind::Ghost(_)) {
        return None;
    }
    // The frontend gives a unit fall-through return the one-byte closing brace.
    // Explicit unit return statements have their full source span.
    if matches!(statement.kind, StmtKind::Return { value: None }) && span.hi - span.lo == 1 {
        return None;
    }
    Some(span)
}

fn collect(block: &[Stmt], hits: &mut BTreeMap<Span, AtomicBool>) {
    for statement in block {
        if let Some(span) = executable_span(statement) {
            hits.entry(span).or_default();
        }
        match &statement.kind {
            StmtKind::If {
                then_block,
                else_block,
                ..
            } => {
                collect(then_block, hits);
                collect(else_block, hits);
            }
            StmtKind::Switch { arms, .. } => {
                for arm in arms {
                    collect(&arm.body, hits);
                }
            }
            StmtKind::While { head, body, .. } => {
                collect(head, hits);
                collect(body, hits);
            }
            _ => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Interpreter, Limits, Outcome, ResourceLimit, Value};
    use makoto_base::FileId;
    use makoto_core::{Arg, BinOp, IntTy, ParamMode, Pattern, Ty};
    use makoto_validate::{build::*, samples};

    fn span(offset: u32) -> Span {
        Span::new(FileId(0), offset, offset + 3)
    }

    fn at(offset: u32, mut statement: Stmt) -> Stmt {
        statement.span = span(offset);
        statement
    }

    #[test]
    fn tests_and_examples_accumulate_only_the_executable_spans_they_reach() {
        let mut program = ProgramBuilder::new("coverage");
        let mut choose = FnBuilder::new("main", "choose", Ty::Bool);
        let flag = choose.param("flag", Ty::Bool, ParamMode::Value);
        let running = choose.local_mut("running", Ty::Bool);
        let cond = choose.temp(Ty::Bool);
        let decreases = s_if(choose.var(running), s_int(1), s_int(0));
        let body = vec![
            at(10, let_(running, use_(copy(flag)))),
            at(
                20,
                while_(
                    vec![at(30, let_(cond, use_(copy(running))))],
                    copy(cond),
                    vec![],
                    vec![decreases],
                    vec![at(
                        40,
                        if_(
                            copy(flag),
                            vec![at(50, assign(pl(running), cbool(false)))],
                            vec![at(60, unreachable())],
                        ),
                    )],
                ),
            ),
            at(
                70,
                switch(
                    copy(flag),
                    vec![
                        (Pattern::Bool(true), vec![at(80, ret(cbool(true)))]),
                        (Pattern::Bool(false), vec![at(90, ret(cbool(false)))]),
                    ],
                ),
            ),
        ];
        let choose = program.add_fn(choose.finish(body));

        let mut test = FnBuilder::new("main", "choose_true", Ty::Unit);
        test.test();
        let result = test.temp(Ty::Bool);
        let mut implicit = ret_unit();
        implicit.span = Span::new(FileId(0), 118, 119);
        program.add_fn(test.finish(vec![
            at(90, assert_(s_bool(true))), // Same span as the initially untaken return.
            at(100, assert_(s_bool(true))),
            at(
                110,
                call(Some(result), choose, vec![Arg::Value(cbool(true))]),
            ),
            implicit,
        ]));
        program.add_example(
            "main",
            choose,
            vec![ex_arg(s_bool(false))],
            Some(s_bool(false)),
            true,
        );
        let main = program
            .add_fn(FnBuilder::new("main", "main", Ty::Unit).finish(vec![at(120, ret_unit())]));
        program.set_entry(main);
        let program = program.finish();
        let interp = Interpreter::new(&program).unwrap();
        assert!(interp.coverage().is_none());
        let interp = interp.with_coverage();
        let all = || {
            interp
                .coverage()
                .unwrap()
                .spans()
                .collect::<BTreeMap<_, _>>()
        };
        let expected = [10, 20, 30, 40, 50, 60, 70, 80, 90, 110, 120];
        let mut hits: BTreeMap<_, _> = expected.into_iter().map(|i| (span(i), false)).collect();
        assert_eq!(all(), hits);
        assert!(interp.run_tests(&mut Vec::new()).unwrap().tests[0].passed());
        for i in [10, 20, 30, 40, 50, 70, 80, 110] {
            hits.insert(span(i), true);
        }
        assert_eq!(all(), hits);
        assert!(interp.run_examples(&mut Vec::new()).unwrap().examples[0].passed());
        hits.insert(span(90), true);
        assert_eq!(all(), hits);
    }

    #[test]
    fn a_faulting_operation_is_reached_but_an_exhausted_step_is_not() {
        let (mut program, id) = samples::binary_op(BinOp::Add, IntTy::U8);
        let body = program.fns[id.index()].body.as_mut().unwrap();
        body[0].span = span(10);
        body[1].span = span(20);
        let args = [Value::Int(255, IntTy::U8), Value::Int(1, IntTy::U8)];
        let interp = Interpreter::new(&program).unwrap().with_coverage();
        let run = interp
            .run_function(id, &args, &[], &mut Vec::new())
            .unwrap();
        assert!(matches!(run.outcome, Outcome::Fault(_)));
        let coverage = interp.coverage().unwrap();
        assert_eq!(
            coverage.spans().collect::<Vec<_>>(),
            [(span(10), true), (span(20), false)]
        );

        let interp = Interpreter::new(&program)
            .unwrap()
            .with_limits(Limits {
                max_steps: 0,
                ..Limits::default()
            })
            .with_coverage();
        let run = interp
            .run_function(id, &args, &[], &mut Vec::new())
            .unwrap();
        assert_eq!(run.outcome, Outcome::ResourceLimit(ResourceLimit::Steps(0)));
        assert!(interp
            .coverage()
            .unwrap()
            .spans()
            .all(|(_, reached)| !reached));
    }
}
