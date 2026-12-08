use crate::executable_identity::executable_identity;
use makoto_base::{FileId, Span};
use makoto_core::*;
use makoto_validate::build::*;

fn executable(order: bool) -> (Program, FnId) {
    let mut program = ProgramBuilder::new("identity");
    let word = Ty::Int(IntTy::U8);
    let mut step = FnBuilder::new("main", "step", word.clone());
    let input = step.param("input", word.clone(), ParamMode::Value);
    step.param("proof", Ty::Bool, ParamMode::Ghost);
    let computed = step.temp(word.clone());
    let step = step.finish(vec![
        let_(
            computed,
            bin(BinOp::AddWrap, copy(input), cint(1, IntTy::U8)),
        ),
        ret(copy(computed)),
    ]);
    if order {
        program.add_fn(FnBuilder::new("main", "unrelated", Ty::Unit).finish(vec![ret_unit()]));
    }
    let step = program.add_fn(step);
    let mut parent = FnBuilder::new("main", "parent", word.clone());
    let flag = parent.param("flag", Ty::Bool, ParamMode::Value);
    let input = parent.param("word", word.clone(), ParamMode::Value);
    let yes = parent.temp(word.clone());
    let no = parent.temp(word);
    let invoke = |dst| {
        call_ghost(
            Some(dst),
            step,
            vec![Arg::Value(copy(input))],
            vec![s_bool(true)],
        )
    };
    let parent = program.add_fn(parent.finish(vec![if_(
        copy(flag),
        vec![invoke(yes), ret(copy(yes))],
        vec![invoke(no), ret(copy(no))],
    )]));
    (program.finish(), parent)
}

#[test]
fn executable_graph_identity_ignores_metadata_and_global_ids_but_keeps_operations() {
    let (first, id) = executable(false);
    let (mut other, other_id) = executable(true);
    makoto_validate::validate_partial(&first).unwrap();
    makoto_validate::validate_partial(&other).unwrap();
    let expected = executable_identity(&first, id).unwrap();
    assert_eq!(expected.0, 2);
    assert_eq!(executable_identity(&other, other_id), Some(expected));

    other.package = "renamed".into();
    let parent = &mut other.fns[other_id.index()];
    parent.name = QName::new("main", "relabelled");
    parent.inline_always = true;
    parent.public = true;
    parent.requires.push(Clause {
        prop: s_bool(true),
        origin: ClauseOrigin::Inline,
        span: Span::DUMMY,
    });
    parent.locals[0].origin = LocalOrigin::Source {
        name: "another_flag".into(),
        shadow: 0,
    };
    let body = parent.body.as_mut().unwrap();
    let StmtKind::If { then_block, .. } = &mut body[0].kind else {
        unreachable!()
    };
    let StmtKind::Call {
        ghost_args,
        callee: Callee::Fn(child),
        ..
    } = &mut then_block[0].kind
    else {
        unreachable!()
    };
    let child = *child;
    ghost_args[0] = s_bool(false);
    then_block.insert(0, assert_(s_bool(true)));
    number_sites(body);
    body[0].span = Span::new(FileId(0), 18, 22);
    makoto_validate::validate_partial(&other).unwrap();
    assert_eq!(executable_identity(&other, other_id), Some(expected));

    let body = other.fns[child.index()].body.as_mut().unwrap();
    let StmtKind::Let {
        rv: Rvalue::Binary { rhs, .. },
        ..
    } = &mut body[0].kind
    else {
        unreachable!()
    };
    *rhs = cint(2, IntTy::U8);
    makoto_validate::validate_partial(&other).unwrap();
    assert_ne!(executable_identity(&other, other_id), Some(expected));
}

#[test]
fn executable_identity_refuses_graphs_outside_the_recognizer_domain() {
    let mut program = ProgramBuilder::new("limits");
    let mut next = None;
    for label in ["fifth", "fourth", "third", "second", "first"] {
        let mut body = Vec::new();
        if let Some(next) = next {
            body.push(call(None, next, vec![]));
        }
        body.push(ret_unit());
        next = Some(program.add_fn(FnBuilder::new("main", label, Ty::Unit).finish(body)));
    }
    let root = next.unwrap();
    let switched =
        program.add_fn(
            FnBuilder::new("main", "switched", Ty::Unit).finish(vec![switch(
                cbool(false),
                vec![(Pattern::Wildcard, vec![ret_unit()])],
            )]),
        );
    let mut unread = FnBuilder::new("main", "unread", Ty::Unit);
    unread.param(
        "input",
        Ty::Slice(Box::new(Ty::Int(IntTy::U16))),
        ParamMode::Ref,
    );
    let unread = program.add_fn(unread.finish(vec![ret_unit()]));
    let program = program.finish();
    makoto_validate::validate_partial(&program).unwrap();
    assert_eq!(
        executable_identity(&program, FnId(root.0 - 1)).unwrap().0,
        4
    );
    for entry in [root, switched, unread, intrinsic_id(Intrinsic::Println)] {
        assert_eq!(
            executable_identity(&program, entry),
            None,
            "{}",
            program.func(entry).name
        );
    }
}
