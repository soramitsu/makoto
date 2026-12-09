use super::*;
use makoto_core::{Arg, IntTy, ParamMode, Pattern, Ty};
use makoto_validate::build::*;

#[test]
fn scratch_detection_walks_loop_heads_and_nested_alternatives() {
    for scratch in [false, true] {
        let byte = Ty::Int(IntTy::U8);
        let mut p = ProgramBuilder::new("scratch");
        let mut probe = FnBuilder::new("main", "probe", Ty::Bool);
        probe.param("work", Ty::Slice(Box::new(byte.clone())), ParamMode::RefMut);
        let probe = p.add_fn(probe.finish(vec![ret(cbool(false))]));
        let mut main = FnBuilder::new("main", "main", Ty::Unit);
        main.uses(makoto_core::Effect::Io);
        let owned = main.local_mut("owned", Ty::Array(Box::new(byte), 4));
        let more = main.temp(Ty::Bool);
        let loan = if scratch {
            Arg::Scratch(32)
        } else {
            Arg::Mut(pl(owned))
        };
        let loop_ = while_(
            vec![call(Some(more), probe, vec![loan])],
            copy(more),
            vec![],
            vec![s_int(0)],
            vec![unreachable()],
        );
        let main = p.add_fn(main.finish(vec![
            let_(
                owned,
                makoto_core::Rvalue::Repeat {
                    elem: cint(0, IntTy::U8),
                    len: 4,
                },
            ),
            if_(
                cbool(false),
                vec![],
                vec![switch(
                    cbool(true),
                    vec![
                        (Pattern::Bool(false), vec![]),
                        (Pattern::Bool(true), vec![loop_]),
                    ],
                )],
            ),
            ret_unit(),
        ]));
        p.set_entry(main);
        let program = p.finish();
        makoto_validate::validate(&program).unwrap();
        assert_eq!(uses_scratch(&program), scratch);
    }
}
