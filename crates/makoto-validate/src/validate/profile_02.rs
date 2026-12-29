//! The 0.2 additions to Core (`kotowari/03-core.md` §6): each test builds a small valid
//! program that uses the new nodes, checks that it is accepted, and then breaks one rule of
//! §6.3 at a time and expects the code and message of that rule. The fixtures S2-4, S2-11,
//! S2-14 and S2-21 of ch. 09 have their Core part here.
use super::*;

const U32: Ty = Ty::Int(IntTy::U32);
const USIZE: Ty = Ty::Int(IntTy::Usize);

fn bx(t: Ty) -> Box<Ty> {
    Box::new(t)
}

#[track_caller]
fn accepts(p: &Program) {
    if let Err(ds) = validate_partial(p) {
        let m: Vec<String> = ds.iter().map(|d| format!("{}: {}", d.code, d.message)).collect();
        panic!("valid 0.2 Core was refused:\n{}", m.join("\n"));
    }
}

/// `p` with the body of `f` replaced and renumbered.
fn with_body(p: &Program, f: FnId, mut body: Block) -> Program {
    let mut q = p.clone();
    number_sites(&mut body);
    q.fns[f.index()].body = Some(body);
    q
}

#[test]
fn sample_bodies_require_each_of_their_declared_effects() {
    for (name, program, _) in crate::samples::all_02() {
        validate(&program).unwrap_or_else(|ds| panic!("{name}: {ds:?}"));
        for (index, f) in program.fns.iter().enumerate().filter(|(_, f)| f.body.is_some()) {
            for effect in &f.effects {
                let mut changed = program.clone();
                changed.fns[index].effects.retain(|e| e != effect);
                let message = format!("uses `{}`, not in the effects of {}", effect.name(), f.name);
                rejects(&changed, E_EFFECTS, &message);
            }
        }
    }
}

#[test]
fn types_of_the_0_2_profile_are_formed_by_the_rules_of_6_3() {
    let fine = [
        Ty::Int(IntTy::U128),
        Ty::Int(IntTy::I128),
        Ty::Box(bx(U8)),
        Ty::Vec(bx(U8)),
        Ty::Shared(bx(U8)),
        Ty::Mutex(bx(Ty::Vec(bx(U8)))),
        Ty::Atomic(bx(U32)),
        Ty::Task(bx(Ty::Unit)),
        Ty::Option(bx(Ty::Vec(bx(U8)))),
        Ty::Array(bx(Ty::Box(bx(U8))), 2),
    ];
    for ty in fine {
        let mut b = ProgramBuilder::new("types");
        b.add_struct("main", "Holder", &[("x", ty.clone())], false);
        let mut f = FnBuilder::new("main", "unused", Ty::Unit);
        f.param("x", ty, ParamMode::Ref);
        b.add_fn(f.finish(vec![ret_unit()]));
        accepts(&b.finish());
    }
    // Recursion through `Box` or `Vec` only.
    let mut b = ProgramBuilder::new("types");
    let list = TypeId(b.program().types.len() as u32);
    b.add_payload_enum("main", "List", &[("Nil", vec![]), ("Cons", vec![U8, Ty::Box(bx(Ty::Enum(list)))])]);
    let tree = TypeId(b.program().types.len() as u32);
    b.add_struct("main", "Tree", &[("kids", Ty::Vec(bx(Ty::Struct(tree))))], false);
    accepts(&b.finish());
    for (ty, message) in [
        (Ty::Atomic(bx(Ty::Bool)), "content of `Atomic`"),
        (Ty::Box(bx(Ty::Slice(bx(U8)))), "only behind a loan"),
        (Ty::MathMap(bx(Ty::MathInt), bx(Ty::Bool)), "specification-only"),
        (Ty::MathSet(bx(U8)), "specification-only"),
    ] {
        let mut b = ProgramBuilder::new("types");
        let mut f = FnBuilder::new("main", "unused", Ty::Unit);
        f.param("x", ty, ParamMode::Ref);
        b.add_fn(f.finish(vec![ret_unit()]));
        rejects(&b.finish(), E_TYPE_FORMATION, message);
    }
    let mut b = ProgramBuilder::new("types");
    let me = TypeId(b.program().types.len() as u32);
    b.add_struct("main", "Loop", &[("next", Ty::Option(bx(Ty::Struct(me))))], false);
    rejects(&b.finish(), E_TYPE_FORMATION, "contains itself by value");
    let mut b = ProgramBuilder::new("types");
    let me = TypeId(b.program().types.len() as u32);
    b.add_payload_enum("main", "Loop", &[("A", vec![Ty::Array(bx(Ty::Enum(me)), 1)])]);
    rejects(&b.finish(), E_TYPE_FORMATION, "contains itself by value");
    let mut b = ProgramBuilder::new("types");
    b.add_struct_02("main", "Both", &[], true, true, None);
    rejects(&b.finish(), E_TYPE_FORMATION, "both Copy and linear");
}

/// `fn inner(x: Shape) -> u8`: `match x { Byte(v) => v, _ => 0 }` lowered with `Tag`, a
/// `Switch` on the tag and a `VariantCheck` at the head of the projecting arm.
fn shape_program() -> (Program, FnId, LocalId, TypeId) {
    let mut b = ProgramBuilder::new("variants");
    let shape = b.add_payload_enum("main", "Shape", &[("Empty", vec![]), ("Byte", vec![U8])]);
    let mut f = FnBuilder::new("main", "inner", U8);
    let x = f.param("x", Ty::Enum(shape), ParamMode::Value);
    let t = f.temp(U32);
    let v = f.temp(U8);
    let id = b.add_fn(f.finish(vec![
        let_(t, tag(pl(x))),
        switch(
            copy(t),
            vec![
                (
                    Pattern::Int("1".into()),
                    vec![variant_check(pl(x), 1), let_(v, Rvalue::Load(pl_payload(pl(x), 1, 0))), ret(copy(v))],
                ),
                (Pattern::Wildcard, vec![ret(cint(0, IntTy::U8))]),
            ],
        ),
    ]));
    (b.finish(), id, x, shape)
}

#[test]
fn variant_projections_need_a_dominating_variant_check() {
    // S2-4 (Core part).
    let (p, f, x, shape) = shape_program();
    accepts(&p);
    let text = pretty(&p);
    for needle in ["enum main::Shape { Empty, Byte(u8) }", "tag(x#0)", "variant_check(x#0 is main::Shape::Byte)", "load x#0.<Byte>.0"] {
        assert!(text.contains(needle), "{needle} missing from\n{text}");
    }
    let t = LocalId(1);
    let v = LocalId(2);
    let arm = |check: Option<Stmt>, k: u32| {
        let mut a: Block = check.into_iter().collect();
        a.push(let_(v, Rvalue::Load(pl_payload(pl(x), k, 0))));
        a.push(ret(copy(v)));
        vec![
            let_(t, tag(pl(x))),
            switch(copy(t), vec![(Pattern::Int("1".into()), a), (Pattern::Wildcard, vec![ret(cint(0, IntTy::U8))])]),
        ]
    };
    rejects(&with_body(&p, f, arm(None, 1)), E_VARIANT_PROVENANCE, "no `VariantCheck`");
    rejects(&with_body(&p, f, arm(Some(variant_check(pl(x), 0)), 1)), E_VARIANT_PROVENANCE, "no `VariantCheck`");
    rejects(&with_body(&p, f, arm(Some(variant_check(pl(t), 1)), 1)), E_VARIANT_PROVENANCE, "not an enum or Option");
    rejects(&with_body(&p, f, arm(Some(variant_check(pl(x), 7)), 1)), E_VARIANT_PROVENANCE, "does not exist");
    // A binding pattern on the moved or copied scrutinee needs no check.
    let bound = vec![switch(
        copy(x),
        vec![
            (Pattern::Bind { variant: 1, binds: vec![Some(v)] }, vec![ret(copy(v))]),
            (Pattern::Bind { variant: 0, binds: vec![] }, vec![ret(cint(0, IntTy::U8))]),
        ],
    )];
    accepts(&with_body(&p, f, bound));
    let wrong_slots = vec![switch(
        copy(x),
        vec![
            (Pattern::Bind { variant: 1, binds: vec![] }, vec![ret(cint(0, IntTy::U8))]),
            (Pattern::Wildcard, vec![ret(cint(0, IntTy::U8))]),
        ],
    )];
    rejects(&with_body(&p, f, wrong_slots), E_PATTERNS, "does not fit");
    // Constructors supply exactly the payload.
    let y = LocalId(3);
    let mut q = p.clone();
    q.fns[f.index()].locals.push(LocalDecl {
        origin: LocalOrigin::Temp(9),
        ty: Ty::Enum(shape),
        ghost: false,
        mutable: false,
        span: Span::DUMMY,
    });
    accepts(&with_body(&q, f, vec![let_(y, variant(shape, 1, vec![cint(7, IntTy::U8)])), ret(cint(0, IntTy::U8))]));
    rejects(&with_body(&q, f, vec![let_(y, variant(shape, 1, vec![])), ret(cint(0, IntTy::U8))]), E_EXEC_TYPING, "payload fields");
}

#[test]
fn ranges_name_the_checked_ends_of_a_range_check() {
    let mut b = ProgramBuilder::new("ranges");
    let mut g = FnBuilder::new("main", "takes", Ty::Unit);
    g.param("s", Ty::Slice(bx(U8)), ParamMode::Ref);
    let takes = b.add_fn(g.finish(vec![ret_unit()]));
    let mut f = FnBuilder::new("main", "f", Ty::Unit);
    let a = f.param("a", Ty::Slice(bx(U8)), ParamMode::Ref);
    let lo = f.temp(USIZE);
    let hi = f.temp(USIZE);
    let x = f.temp(USIZE);
    let y = f.temp(USIZE);
    let zero = || cint(0, IntTy::Usize);
    let f = b.add_fn(f.finish(vec![
        range_check(pl(a), zero(), zero(), lo, hi),
        call(None, takes, vec![Arg::Shared(pl_range(pl(a), lo, hi))]),
        ret_unit(),
    ]));
    let p = b.finish();
    accepts(&p);
    let text = pretty(&p);
    assert!(text.contains("let (%t0#1, %t1#2) = range_check(0usize <= 0usize <= len(a#0))"), "{text}");
    assert!(text.contains("call main::takes(&a#0[%t0#1..%t1#2])"), "{text}");
    let unchecked = vec![
        let_(x, use_(zero())),
        let_(y, use_(zero())),
        call(None, takes, vec![Arg::Shared(pl_range(pl(a), x, y))]),
        ret_unit(),
    ];
    rejects(&with_body(&p, f, unchecked), E_RANGE_PROVENANCE, "not the checked ends");
    let swapped = vec![
        range_check(pl(a), zero(), zero(), lo, hi),
        call(None, takes, vec![Arg::Shared(pl_range(pl(a), hi, lo))]),
        ret_unit(),
    ];
    rejects(&with_body(&p, f, swapped), E_RANGE_PROVENANCE, "not the checked ends");
    let same = vec![range_check(pl(a), zero(), zero(), lo, lo), ret_unit()];
    rejects(&with_body(&p, f, same), E_RANGE_PROVENANCE, "one local");
}

#[test]
fn break_and_continue_name_an_enclosing_loop_outside_its_head() {
    let mut b = ProgramBuilder::new("loops");
    let f = FnBuilder::new("main", "f", Ty::Unit);
    let f = b.add_fn(f.finish(vec![while_(vec![], cbool(true), vec![], vec![s_int(0)], vec![break_(0)]), ret_unit()]));
    let p = b.finish();
    accepts(&p);
    assert!(pretty(&p).contains("break 0"));
    let looped = |body: Block| vec![while_(vec![], cbool(true), vec![], vec![s_int(0)], body), ret_unit()];
    accepts(&with_body(&p, f, looped(vec![continue_(0)])));
    let nested = vec![while_(vec![], cbool(true), vec![], vec![s_int(0)], vec![break_(1)])];
    accepts(&with_body(&p, f, looped(nested)));
    rejects(&with_body(&p, f, looped(vec![break_(1)])), E_LOOP_DEPTH, "does not name an enclosing loop");
    rejects(&with_body(&p, f, vec![break_(0)]), E_LOOP_DEPTH, "does not name an enclosing loop");
    let in_head = vec![while_exiting_head(vec![break_(0)], vec![], vec![s_int(0)]), ret_unit()];
    rejects(&with_body(&p, f, in_head), E_LOOP_DEPTH, "inside that loop's head");
    // A statement after `break` never runs.
    rejects(&with_body(&p, f, looped(vec![break_(0), ret_unit()])), E_EXITS, "never completes normally");
}

#[test]
fn owned_values_are_dropped_or_moved_and_linear_values_moved() {
    // S2-11 (Core part).
    let mut b = ProgramBuilder::new("drops");
    let vec_u8 = Ty::Vec(bx(U8));
    let f = b.reserve_fn();
    let new = b.add_intrinsic_record(Intrinsic::Heap(HeapOp::VecNew), &[U8]);
    let mut fb = FnBuilder::new("main", "f", Ty::Unit);
    let c = fb.param("c", Ty::Bool, ParamMode::Value);
    let v = fb.temp(vec_u8.clone());
    let w = fb.temp(vec_u8.clone());
    let n = fb.temp(U8);
    let m = fb.local_mut("m", vec_u8.clone());
    b.define_fn(f, fb.finish(vec![call(Some(v), new, vec![]), drop_(pl(v)), ret_unit()]));
    let p = b.finish();
    accepts(&p);
    assert!(pretty(&p).contains("drop %t0#1"), "{}", pretty(&p));
    let mk = || call(Some(v), new, vec![]);
    rejects(&with_body(&p, f, vec![mk(), ret_unit()]), E_DROPS, "may still be initialised at `Return`");
    rejects(&with_body(&p, f, vec![mk(), drop_(pl(v)), drop_(pl(v)), ret_unit()]), E_DROPS, "not definitely initialized");
    rejects(&with_body(&p, f, vec![mk(), if_(copy(c), vec![drop_(pl(v))], vec![]), ret_unit()]), E_DROPS, "may still be initialised");
    accepts(&with_body(&p, f, vec![mk(), if_(copy(c), vec![drop_(pl(v))], vec![drop_(pl(v))]), ret_unit()]));
    rejects(&with_body(&p, f, vec![let_(n, use_(cint(1, IntTy::U8))), drop_(pl(n)), ret_unit()]), E_DROPS, "Copy place");
    let overwrite = vec![mk(), let_(m, use_(mov(v))), call(Some(w), new, vec![]), assign(pl(m), mov(w)), drop_(pl(m)), ret_unit()];
    rejects(&with_body(&p, f, overwrite), E_DROPS, "before it is overwritten");
    // S2-11: a `Drop` of a moved place, and a use after a move.
    let moved = vec![mk(), let_(m, use_(mov(v))), drop_(pl(v)), drop_(pl(m)), ret_unit()];
    rejects(&with_body(&p, f, moved), E_DROPS, "not definitely initialized");
    let reused = vec![mk(), let_(m, use_(mov(v))), let_(w, use_(mov(v))), drop_(pl(m)), drop_(pl(w)), ret_unit()];
    rejects(&with_body(&p, f, reused), E_INIT, "not definitely initialized (or was moved)");
    let replaced = vec![
        mk(),
        let_(m, use_(mov(v))),
        call(Some(w), new, vec![]),
        drop_(pl(m)),
        assign(pl(m), mov(w)),
        drop_(pl(m)),
        ret_unit(),
    ];
    accepts(&with_body(&p, f, replaced));

    // Linear values.
    let mut b = ProgramBuilder::new("linear");
    let token = b.add_struct_02("main", "Token", &[("id", U8)], false, true, None);
    let mut fb = FnBuilder::new("main", "mint", Ty::Struct(token));
    let t = fb.temp(Ty::Struct(token));
    let make = || let_(t, Rvalue::Struct { ty: token, fields: vec![cint(1, IntTy::U8)] });
    let mint = b.add_fn(fb.finish(vec![make(), ret(mov(t))]));
    let p = b.finish();
    accepts(&p);
    assert!(pretty(&p).contains("struct main::Token linear { id: u8 }"), "{}", pretty(&p));
    let mut q = p.clone();
    q.fns[mint.index()].ret = Ty::Unit;
    rejects(&with_body(&q, mint, vec![make(), ret_unit()]), E_DROPS, "linear local");
    rejects(&with_body(&q, mint, vec![make(), drop_(pl(t)), ret_unit()]), E_DROPS, "never dropped");
}

#[test]
fn dropping_affine_fields_cannot_consume_a_linear_wrapper() {
    let mut b = ProgramBuilder::new("linear_fields");
    let bytes = Ty::Vec(bx(U8));
    let ticket = Ty::Struct(b.add_struct_02("main", "Ticket", &[("bytes", bytes.clone())], false, true, None));
    let outer = Ty::Struct(b.add_struct("main", "Envelope", &[("ticket", ticket.clone())], false));

    let mut f = FnBuilder::new("main", "consume", Ty::Unit);
    let x = f.param("x", ticket.clone(), ParamMode::Value);
    let split = f.param("split", Ty::Bool, ParamMode::Value);
    let payload = f.temp(bytes.clone());
    let consume = vec![let_(payload, Rvalue::Unpack(mov(x))), drop_(pl(payload))];
    let id = b.add_fn(f.finish(vec![if_(copy(split), consume.clone(), consume.clone()), ret_unit()]));

    let mut f = FnBuilder::new("main", "forward", outer.clone());
    let nested = f.param("nested", outer, ParamMode::Value);
    let forward = b.add_fn(f.finish(vec![ret(mov(nested))]));

    let mut f = FnBuilder::new("main", "replace", Ty::Unit);
    let dst = f.param("dst", ticket.clone(), ParamMode::RefMut);
    let fresh = f.param("fresh", ticket, ParamMode::Value);
    let value = f.temp(bytes.clone());
    let take = let_(value, Rvalue::Unpack(mov(fresh)));
    let replace = b.add_fn(f.finish(vec![take.clone(), drop_(pl(value)), ret_unit()]));

    // A surviving sibling keeps the wrapper available for a projected write.
    let tagged = b.add_struct_02("main", "Tagged", &[("bytes", bytes.clone()), ("tag", Ty::Bool)], false, true, None);
    let mut f = FnBuilder::new("main", "refill", Ty::Unit);
    let owner = f.param("owner", Ty::Struct(tagged), ParamMode::RefMut);
    let replacement = f.param("replacement", bytes, ParamMode::Value);
    let field = pl_field(owner, &[0]);
    b.add_fn(f.finish(vec![drop_(field.clone()), assign(field, mov(replacement)), ret_unit()]));
    let p = b.finish();
    accepts(&p);

    let discard = vec![drop_(pl_field(x, &[0]))];
    rejects(&with_body(&p, id, vec![if_(copy(split), discard, consume), ret_unit()]), E_DROPS, "linear local");
    let mut q = with_body(&p, forward, vec![drop_(pl_field(nested, &[0, 0])), ret_unit()]);
    q.fns[forward.index()].ret = Ty::Unit;
    rejects(&q, E_DROPS, "linear local");

    let drop_bytes = drop_(pl_field(dst, &[0]));
    let lost = vec![drop_bytes.clone(), assign(pl(dst), mov(fresh)), ret_unit()];
    rejects(&with_body(&p, replace, lost), E_DROPS, "may still hold a value");
    let refill = vec![take, drop_bytes, assign(pl_field(dst, &[0]), mov(value)), ret_unit()];
    rejects(&with_body(&p, replace, refill), E_INIT, "is not definitely initialized");
}

#[test]
fn dropping_every_nested_field_consumes_the_owner_on_either_path() {
    let mut b = ProgramBuilder::new("nested_drops");
    let bytes = Ty::Vec(bx(U8));
    let pair = b.add_struct("main", "Pair", &[("left", bytes.clone()), ("right", bytes.clone())], false);
    let outer = b.add_struct("main", "Outer", &[("pair", Ty::Struct(pair)), ("tail", bytes)], false);
    let mut f = FnBuilder::new("main", "dispose", Ty::Unit);
    let x = f.param("x", Ty::Struct(outer), ParamMode::Value);
    let split = f.param("split", Ty::Bool, ParamMode::Value);
    let left = drop_(pl_field(x, &[0, 0]));
    let right = drop_(pl_field(x, &[0, 1]));
    let tail = drop_(pl_field(x, &[1]));
    let by_field = vec![left.clone(), tail.clone(), right.clone()];
    let id = b.add_fn(f.finish(vec![if_(copy(split), by_field, vec![drop_(pl(x))]), ret_unit()]));
    let p = b.finish();
    accepts(&p);

    let missing = vec![left.clone(), tail.clone(), ret_unit()];
    rejects(&with_body(&p, id, missing), E_DROPS, "may still be initialised");
    let overlap = vec![left.clone(), right, drop_(pl_field(x, &[0])), tail, ret_unit()];
    rejects(&with_body(&p, id, overlap), E_DROPS, "which was dropped");
    let conditional = vec![if_(copy(split), vec![left], vec![]), drop_(pl(x)), ret_unit()];
    rejects(&with_body(&p, id, conditional), E_DROPS, "which was dropped");

    // The union of the holes covers every leaf, but one of the two vectors
    // in the pair still needs a destructor on each path.
    let either = if_(copy(split), vec![drop_(pl_field(x, &[0, 0]))], vec![drop_(pl_field(x, &[0, 1]))]);
    let leaked = vec![either, drop_(pl_field(x, &[1])), ret_unit()];
    rejects(&with_body(&p, id, leaked), E_DROPS, "may still be initialised");
}

#[test]
fn refilling_an_owned_field_requires_a_drop_on_every_incoming_edge() {
    let mut b = ProgramBuilder::new("refill");
    let bytes = Ty::Vec(bx(U8));
    let pair = b.add_struct("main", "Pair", &[("left", bytes.clone()), ("right", bytes.clone())], false);
    let mut f = FnBuilder::new("main", "replace", Ty::Unit);
    let x = f.param("x", Ty::Struct(pair), ParamMode::RefMut);
    let value = f.param("value", bytes, ParamMode::Value);
    let split = f.param("split", Ty::Bool, ParamMode::Value);
    let inner = f.param("inner", Ty::Bool, ParamMode::Value);
    let left = drop_(pl_field(x, &[0]));
    let fill = assign(pl_field(x, &[0]), mov(value));
    let both = if_(copy(split), vec![left.clone()], vec![left.clone()]);
    let id = b.add_fn(f.finish(vec![both, fill.clone(), ret_unit()]));
    let p = b.finish();
    accepts(&p);

    // An early return cannot reach the assignment.
    let early = if_(copy(split), vec![left.clone()], vec![drop_(pl(value)), ret_unit()]);
    accepts(&with_body(&p, id, vec![early, fill.clone(), ret_unit()]));

    let one = if_(copy(split), vec![left.clone()], vec![]);
    let nested = if_(copy(split), vec![left.clone()], vec![if_(copy(inner), vec![], vec![left.clone()])]);
    let loop_exit = while_(vec![], copy(split), vec![], vec![s_int(0)], vec![left, break_(0)]);
    for edge in [one, nested, loop_exit] {
        let changed = vec![edge, fill.clone(), ret_unit()];
        rejects(&with_body(&p, id, changed), E_DROPS, "not dropped on every path");
    }
}

/// `worker(x: u8) -> u8`, `main()` spawning it and joining the task, `body(&mut c: u8)` and
/// `locker(&m: Mutex<u8>)` running `body` under the lock.
struct Tasks {
    p: Program,
    worker: FnId,
    main: FnId,
    body: FnId,
    locker: FnId,
    handle: LocalId,
    m: LocalId,
}

fn tasks() -> Tasks {
    let mut b = ProgramBuilder::new("tasks");
    let worker = b.reserve_fn();
    let main = b.reserve_fn();
    let body = b.reserve_fn();
    let locker = b.reserve_fn();
    let join = b.add_intrinsic_record(Intrinsic::Sync(SyncOp::TaskJoin), &[U8]);
    let mut w = FnBuilder::new("main", "worker", U8);
    let x = w.param("x", U8, ParamMode::Value);
    b.define_fn(worker, w.finish(vec![ret(copy(x))]));
    let mut f = FnBuilder::new("main", "main", Ty::Unit);
    f.uses(Effect::Alloc).uses(Effect::Thread);
    let byte = f.temp(U8);
    let handle = f.temp(Ty::Option(bx(Ty::Task(bx(U8)))));
    let task = f.temp(Ty::Task(bx(U8)));
    let r = f.temp(U8);
    b.define_fn(
        main,
        f.finish(vec![
            let_(byte, use_(cint(1, IntTy::U8))),
            spawn(handle, worker, vec![copy(byte)]),
            switch(
                mov(handle),
                vec![
                    (Pattern::None, vec![ret_unit()]),
                    (
                        Pattern::Bind { variant: 1, binds: vec![Some(task)] },
                        vec![call(Some(r), join, vec![Arg::Value(mov(task))]), ret_unit()],
                    ),
                ],
            ),
        ]),
    );
    let mut bd = FnBuilder::new("main", "body", Ty::Unit);
    let c = bd.param("c", U8, ParamMode::RefMut);
    b.define_fn(body, bd.finish(vec![assign(pl(c), cint(1, IntTy::U8)), ret_unit()]));
    let mut lk = FnBuilder::new("main", "locker", Ty::Unit);
    lk.uses(Effect::Thread);
    let m = lk.param("m", Ty::Mutex(bx(U8)), ParamMode::Ref);
    b.define_fn(locker, lk.finish(vec![with_lock(None, pl(m), body, vec![]), ret_unit()]));
    Tasks { p: b.finish(), worker, main, body, locker, handle, m }
}

#[test]
fn spawn_and_with_lock_follow_their_signatures() {
    // S2-14 (Core part).
    let t = tasks();
    accepts(&t.p);
    let text = pretty(&t.p);
    for needle in ["= spawn main::worker(%t0#0)", "with_lock main::body(&mut lock m#0)"] {
        assert!(text.contains(needle), "{needle} missing from\n{text}");
    }
    let mut q = t.p.clone();
    q.fns[t.main.index()].effects = vec![Effect::Alloc];
    rejects(&q, E_EFFECTS, "uses `thread`");
    let mut q = t.p.clone();
    q.fns[t.worker.index()].params[0].mode = ParamMode::Ref;
    rejects(&q, E_TASKS, "`Value` parameter");
    let mut q = t.p.clone();
    q.fns[t.main.index()].locals[t.handle.index()].ty = Ty::Option(bx(Ty::Task(bx(Ty::Bool))));
    rejects(&q, E_TASKS, "spawn destination has type");
    // The task handle is linear: it must be consumed.
    let byte = LocalId(0);
    let lost = vec![let_(byte, use_(cint(1, IntTy::U8))), spawn(t.handle, t.worker, vec![copy(byte)]), ret_unit()];
    rejects(&with_body(&t.p, t.main, lost), E_DROPS, "linear local");
    let wild = vec![
        let_(byte, use_(cint(1, IntTy::U8))),
        spawn(t.handle, t.worker, vec![copy(byte)]),
        switch(mov(t.handle), vec![(Pattern::Wildcard, vec![ret_unit()])]),
    ];
    rejects(&with_body(&t.p, t.main, wild), E_DROPS, "wildcard arm would drop a linear scrutinee");
    // WithLock.
    let mut q = t.p.clone();
    q.fns[t.body.index()].effects = vec![Effect::Io];
    rejects(&q, E_TASKS, "contained in {alloc}");
    let mut q = t.p.clone();
    q.fns[t.body.index()].partial = true;
    rejects(&q, E_TASKS, "must be total");
    let mut q = t.p.clone();
    q.fns[t.locker.index()].effects = vec![];
    rejects(&q, E_EFFECTS, "uses `thread`");
    let mut q = t.p.clone();
    q.fns[t.locker.index()].locals[t.m.index()].ty = U8;
    rejects(&q, E_TASKS, "not a `Mutex`");
    // A mutex reached through `Shared` (ch. 03 §6.2), and a lock body of the wrong content type.
    let mut q = t.p.clone();
    q.fns[t.locker.index()].locals[t.m.index()].ty = Ty::Shared(bx(Ty::Mutex(bx(U8))));
    let through = vec![with_lock(None, pl_deref(pl(t.m)), t.body, vec![]), ret_unit()];
    accepts(&with_body(&q, t.locker, through));
    let mut q = t.p.clone();
    q.fns[t.locker.index()].locals[t.m.index()].ty = Ty::Mutex(bx(U32));
    rejects(&q, E_TASKS, "the lock content has type `u32`");
    let mut q = t.p.clone();
    q.fns[t.body.index()].params[0].mode = ParamMode::Value;
    rejects(&q, E_TASKS, "must be `&mut` of the lock content");
}

#[test]
fn task_and_lock_calls_validate_the_target_and_explicit_arguments() {
    let t = tasks();
    accepts(&t.p);
    let spawn_call = |callee, args| edit_body(&t.p, t.main, |body| {
        body[1].kind = spawn(t.handle, callee, args).kind;
    });
    let lock_call = |callee, args| edit_body(&t.p, t.locker, |body| {
        body[0].kind = with_lock(None, pl(t.m), callee, args).kind;
    });
    let missing = FnId(t.p.fns.len() as u32);
    rejects(&spawn_call(missing, vec![]), E_STRUCTURE, "spawned fn");
    rejects(&lock_call(missing, vec![]), E_STRUCTURE, "lock body fn");
    let builtin = intrinsic_id(Intrinsic::Println);
    rejects(&spawn_call(builtin, vec![]), E_TASKS, "a task runs a function with a body");
    rejects(&lock_call(builtin, vec![]), E_TASKS, "a lock body is a function with a body");
    rejects(&spawn_call(t.worker, vec![]), E_TASKS, "main::worker takes 1");
    rejects(&spawn_call(t.worker, vec![cbool(true)]), E_TASKS, "argument 0 has type `bool`, the parameter `u8`");
    let extra = lock_call(t.body, vec![Arg::Value(cint(1, IntTy::U8))]);
    rejects(&extra, E_TASKS, "takes 0 arguments after the content, given 1");
}

#[test]
fn checked_vec_ranges_survive_only_length_preserving_lock_loans() {
    let mut b = ProgramBuilder::new("locked_ranges");
    let mut update = FnBuilder::new("main", "update", Ty::Unit);
    update.param("counter", U32, ParamMode::RefMut);
    let data = update.param("data", Ty::Slice(bx(U8)), ParamMode::RefMut);
    let update = b.add_fn(update.finish(vec![ret_unit()]));
    let mut f = FnBuilder::new("main", "length", USIZE);
    f.uses(Effect::Thread);
    let mutex = f.param("mutex", Ty::Mutex(bx(U32)), ParamMode::Ref);
    let v = f.param("v", Ty::Vec(bx(U8)), ParamMode::RefMut);
    let (lo, hi, len) = (f.temp(USIZE), f.temp(USIZE), f.temp(USIZE));
    b.add_fn(f.finish(vec![
        range_check(pl(v), cint(0, IntTy::Usize), cint(1, IntTy::Usize), lo, hi),
        with_lock(None, pl(mutex), update, vec![Arg::Mut(pl(v))]),
        let_(len, Rvalue::Len(pl_range(pl(v), lo, hi))),
        ret(copy(len)),
    ]));
    let mut p = b.finish();
    accepts(&p);
    p.fns[update.index()].locals[data.index()].ty = Ty::Vec(bx(U8));
    rejects(&p, E_RANGE_PROVENANCE, "may have changed since its range check");
}

#[test]
fn shared_values_are_read_only() {
    // S2-21 (Core part).
    let mut b = ProgramBuilder::new("shared");
    let mut g = FnBuilder::new("main", "bump", Ty::Unit);
    g.param("x", U8, ParamMode::RefMut);
    let bump = b.add_fn(g.finish(vec![ret_unit()]));
    let mut f = FnBuilder::new("main", "read", U8);
    let s = f.param("s", Ty::Shared(bx(U8)), ParamMode::RefMut);
    let v = f.temp(U8);
    let read = b.add_fn(f.finish(vec![let_(v, Rvalue::Load(pl_deref(pl(s)))), ret(copy(v))]));
    let p = b.finish();
    accepts(&p);
    assert!(pretty(&p).contains("load s#0.*"));
    let write = vec![assign(pl_deref(pl(s)), cint(1, IntTy::U8)), ret(cint(0, IntTy::U8))];
    rejects(&with_body(&p, read, write), E_SHARED_WRITE, "through a `Deref` of `Shared`");
    let lend = vec![call(None, bump, vec![Arg::Mut(pl_deref(pl(s)))]), ret(cint(0, IntTy::U8))];
    rejects(&with_body(&p, read, lend), E_SHARED_WRITE, "exclusive loan through a `Deref` of `Shared`");
}

#[test]
fn total_functions_call_no_partial_function() {
    let mut b = ProgramBuilder::new("partial");
    let mut pf = FnBuilder::new("main", "spin", Ty::Unit);
    pf.partial();
    let spin = b.add_fn(pf.finish(vec![while_(vec![], cbool(true), vec![], vec![], vec![]), ret_unit()]));
    let caller = b.reserve_fn();
    let detach = b.add_intrinsic_record(Intrinsic::Sync(SyncOp::TaskDetach), &[Ty::Unit]);
    let mut f = FnBuilder::new("main", "caller", Ty::Unit);
    f.uses(Effect::Alloc).uses(Effect::Thread);
    let h = f.temp(Ty::Option(bx(Ty::Task(bx(Ty::Unit)))));
    let t = f.temp(Ty::Task(bx(Ty::Unit)));
    // A total function may spawn a partial one: it does not wait for it.
    b.define_fn(
        caller,
        f.finish(vec![
            spawn(h, spin, vec![]),
            switch(
                mov(h),
                vec![
                    (Pattern::None, vec![ret_unit()]),
                    (
                        Pattern::Bind { variant: 1, binds: vec![Some(t)] },
                        vec![call(None, detach, vec![Arg::Value(mov(t))]), ret_unit()],
                    ),
                ],
            ),
        ]),
    );
    let p = b.finish();
    accepts(&p);
    assert!(pretty(&p).contains("main::spin() -> () [partial]"), "{}", pretty(&p));
    rejects(&with_body(&p, caller, vec![call(None, spin, vec![]), ret_unit()]), E_PARTIAL, "calls the partial function");
    let mut q = p.clone();
    q.fns[spin.index()].partial = false;
    rejects(&q, E_LOOPS, "without `decreases`");
}

#[test]
fn intrinsic_records_match_their_schemas() {
    let build = |edit: &dyn Fn(&mut ProgramBuilder, FnId)| {
        let mut b = ProgramBuilder::new("records");
        let f = b.reserve_fn();
        edit(&mut b, f);
        b.finish()
    };
    let user = |b: &mut ProgramBuilder, f: FnId, new: FnId| {
        let mut fb = FnBuilder::new("main", "f", Ty::Unit);
        let v = fb.temp(Ty::Vec(bx(U8)));
        b.define_fn(f, fb.finish(vec![call(Some(v), new, vec![]), drop_(pl(v)), ret_unit()]));
    };
    let good = build(&|b, f| {
        let new = b.add_intrinsic_record(Intrinsic::Heap(HeapOp::VecNew), &[U8]);
        user(b, f, new);
    });
    accepts(&good);
    let new = FnId(INTRINSICS.len() as u32 + 1);
    assert_eq!(good.fns[new.index()].name.name, "vec_new<u8>");
    let mut q = good.clone();
    q.fns[new.index()].name.name = "vec_new<u16>".into();
    rejects(&q, E_INTRINSIC_SCHEMA, "must be named so");
    let mut q = good.clone();
    q.fns[new.index()].effects = vec![Effect::Alloc];
    rejects(&q, E_INTRINSIC_SCHEMA, "effects must be []");
    let mut q = good.clone();
    q.fns[new.index()].ret = Ty::Vec(bx(Ty::Bool));
    rejects(&q, E_INTRINSIC_SCHEMA, "must be named so");
    let mut q = good.clone();
    q.fns[new.index()].ensures.push(Clause { prop: s_bool(true), origin: ClauseOrigin::Inline, span: Span::DUMMY });
    rejects(&q, E_INTRINSIC_SCHEMA, "origin `Intrinsic`");
    let mut q = good.clone();
    q.fns[new.index()].ensures.push(Clause { prop: s_bool(true), origin: ClauseOrigin::Intrinsic, span: Span::DUMMY });
    accepts(&q);
    let unused = build(&|b, f| {
        let new = b.add_intrinsic_record(Intrinsic::Heap(HeapOp::VecNew), &[U8]);
        b.add_intrinsic_record(Intrinsic::Heap(HeapOp::VecPush), &[U8]);
        user(b, f, new);
    });
    rejects(&unused, E_INTRINSIC_SCHEMA, "never called");
    let unsorted = build(&|b, f| {
        b.add_intrinsic_record(Intrinsic::Heap(HeapOp::VecPush), &[U8]);
        let new = b.add_intrinsic_record(Intrinsic::Heap(HeapOp::VecNew), &[U8]);
        user(b, f, new);
    });
    rejects(&unsorted, E_INTRINSIC_SCHEMA, "strictly increasing order");
    let not_copy = build(&|b, f| {
        let ext = b.add_intrinsic_record(Intrinsic::Heap(HeapOp::VecExtendFromSlice), &[Ty::Box(bx(U8))]);
        let mut fb = FnBuilder::new("main", "f", Ty::Unit);
        let v = fb.param("v", Ty::Vec(bx(Ty::Box(bx(U8)))), ParamMode::RefMut);
        let s = fb.param("s", Ty::Slice(bx(Ty::Box(bx(U8)))), ParamMode::Ref);
        b.define_fn(f, fb.finish(vec![call(None, ext, vec![Arg::Mut(pl(v)), Arg::Shared(pl(s))]), ret_unit()]));
    });
    rejects(&not_copy, E_INTRINSIC_SCHEMA, "not an admissible type argument");
    // A 0.2 host operation in its 0.2 form, charged to its effect.
    let unix = Intrinsic::Host(HostOp::named_02("os_unix_ms").unwrap());
    let clock = |record: Func| {
        let mut b = ProgramBuilder::new("records");
        let f = b.reserve_fn();
        let r = b.add_fn(record);
        let mut fb = FnBuilder::new("main", "f", Ty::Unit);
        fb.uses(Effect::Io).uses(Effect::Time);
        let t = fb.temp(Ty::Int(IntTy::I64));
        b.define_fn(f, fb.finish(vec![call(Some(t), r, vec![]), ret_unit()]));
        b.finish()
    };
    let empty = ProgramBuilder::new("x").finish();
    accepts(&clock(crate::build::intrinsic_record(&empty, unix, &[]).unwrap()));
    rejects(&clock(intrinsic_func(unix)), E_INTRINSIC_SCHEMA, "not the 0.2 record of host operation");
    // A `Sync` operation without type parameters has one record, which `intrinsic_func` builds.
    let yield_now = Intrinsic::Sync(SyncOp::TaskYield);
    let record = intrinsic_func(yield_now);
    assert_eq!(Some(record.clone()), crate::build::intrinsic_record(&empty, yield_now, &[]));
    assert_eq!(record.name.to_string(), "@builtin::task_yield");
    assert_eq!(record.effects, vec![Effect::Thread]);
    let mut b = ProgramBuilder::new("records");
    let f = b.reserve_fn();
    let r = b.add_fn(record);
    let mut fb = FnBuilder::new("main", "f", Ty::Unit);
    fb.uses(Effect::Thread);
    b.define_fn(f, fb.finish(vec![call(None, r, vec![]), ret_unit()]));
    accepts(&b.finish());
}

#[test]
fn discarding_heap_intrinsics_require_non_linear_payloads() {
    fn program(op: HeapOp, payload: fn(Ty) -> Ty) -> Program {
        let mut b = ProgramBuilder::new("discard");
        let token = b.add_struct_02("main", "Token", &[("id", U8)], false, true, None);
        let t = payload(Ty::Struct(token));
        let caller = b.reserve_fn();
        let callee = b.add_intrinsic_record(Intrinsic::Heap(op), std::slice::from_ref(&t));
        let result = b.program().fns[callee.index()].ret.clone();
        let mut f = FnBuilder::new("main", "f", result.clone());
        let body = if op == HeapOp::VecTruncate {
            let v = f.param("v", Ty::Vec(bx(t)), ParamMode::RefMut);
            vec![
                call(
                    None,
                    callee,
                    vec![Arg::Mut(pl(v)), Arg::Value(cint(0, IntTy::Usize))],
                ),
                ret_unit(),
            ]
        } else {
            // Return the entire option, so only allocation failure could discard the input.
            f.uses(Effect::Alloc);
            let arg = if is_copy(b.program(), &t) { copy } else { mov };
            let x = f.param("x", t, ParamMode::Value);
            let out = f.temp(result);
            vec![
                call(Some(out), callee, vec![Arg::Value(arg(x))]),
                ret(mov(out)),
            ]
        };
        b.define_fn(caller, f.finish(body));
        b.finish()
    }

    for op in [HeapOp::VecTruncate, HeapOp::BoxTryNew, HeapOp::SharedTryNew] {
        accepts(&program(op, |_| U8));
        accepts(&program(op, |_| Ty::Option(bx(Ty::Box(bx(U8))))));
        let reject =
            |p: Program| rejects(&p, E_INTRINSIC_SCHEMA, "not an admissible type argument");
        reject(program(op, |token| token));
        reject(program(op, |token| Ty::Option(bx(Ty::Box(bx(token))))));
        reject(program(op, |_| Ty::Task(bx(U8))));
    }
}

#[test]
fn loans_are_path_disjoint() {
    let mut b = ProgramBuilder::new("loans");
    let pair = b.add_struct("main", "Pair", &[("l", U8), ("r", U8)], true);
    let mut g = FnBuilder::new("main", "two", Ty::Unit);
    g.param("a", U8, ParamMode::RefMut);
    g.param("b", U8, ParamMode::RefMut);
    let two = b.add_fn(g.finish(vec![ret_unit()]));
    let mut f = FnBuilder::new("main", "f", Ty::Unit);
    let p = f.local_mut("p", Ty::Struct(pair));
    let a = f.local_mut("a", Ty::Array(bx(U8), 2));
    let i = f.temp(USIZE);
    let j = f.temp(USIZE);
    let init = vec![
        let_(p, Rvalue::Struct { ty: pair, fields: vec![cint(1, IntTy::U8), cint(2, IntTy::U8)] }),
        let_(a, Rvalue::Array(vec![cint(1, IntTy::U8), cint(2, IntTy::U8)])),
        bounds_check(i, cint(0, IntTy::Usize), pl(a)),
        bounds_check(j, cint(1, IntTy::Usize), pl(a)),
    ];
    let with = |c: Stmt| {
        let mut body = init.clone();
        body.push(c);
        body.push(ret_unit());
        body
    };
    let f = b.add_fn(f.finish(with(call(None, two, vec![Arg::Mut(pl_field(p, &[0])), Arg::Mut(pl_field(p, &[1]))]))));
    let prog = b.finish();
    accepts(&prog);
    // Two elements of one array: disjoint only dynamically (Ukehi's `disjoint`).
    let elements = call(None, two, vec![Arg::Mut(pl_index(pl(a), i)), Arg::Mut(pl_index(pl(a), j))]);
    accepts(&with_body(&prog, f, with(elements)));
    let same_field = call(None, two, vec![Arg::Mut(pl_field(p, &[0])), Arg::Mut(pl_field(p, &[0]))]);
    rejects(&with_body(&prog, f, with(same_field)), E_LOANS, "overlap");
    let same_index = call(None, two, vec![Arg::Mut(pl_index(pl(a), i)), Arg::Mut(pl_index(pl(a), i))]);
    rejects(&with_body(&prog, f, with(same_index)), E_LOANS, "overlap");
}

#[test]
fn a_checked_index_of_a_vec_lapses_when_its_length_may_change() {
    let mut b = ProgramBuilder::new("vecs");
    let f = b.reserve_fn();
    let push = b.add_intrinsic_record(Intrinsic::Heap(HeapOp::VecPush), &[U8]);
    let mut fb = FnBuilder::new("main", "f", U8);
    let v = fb.param("v", Ty::Vec(bx(U8)), ParamMode::RefMut);
    let i = fb.temp(USIZE);
    let x = fb.temp(U8);
    let y = fb.temp(U8);
    let n = fb.temp(USIZE);
    b.define_fn(
        f,
        fb.finish(vec![
            bounds_check(i, cint(0, IntTy::Usize), pl(v)),
            let_(x, Rvalue::Load(pl_index(pl(v), i))),
            let_(n, Rvalue::Len(pl(v))),
            call(None, push, vec![Arg::Mut(pl(v)), Arg::Value(copy(x))]),
            ret(copy(x)),
        ]),
    );
    let p = b.finish();
    accepts(&p);
    let stale = vec![
        bounds_check(i, cint(0, IntTy::Usize), pl(v)),
        let_(x, Rvalue::Load(pl_index(pl(v), i))),
        call(None, push, vec![Arg::Mut(pl(v)), Arg::Value(copy(x))]),
        let_(y, Rvalue::Load(pl_index(pl(v), i))),
        ret(copy(y)),
    ];
    rejects(&with_body(&p, f, stale), E_BOUNDS, "may have changed");
}

#[test]
fn wide_integers_byte_arrays_and_constant_loans() {
    let mut b = ProgramBuilder::new("values");
    let k = b.add_const("main", "K", Ty::Array(bx(U8), 2), s_int_array(IntTy::U8, &[1, 2]));
    let mut g = FnBuilder::new("main", "reader", Ty::Unit);
    g.param("s", Ty::Slice(bx(U8)), ParamMode::Ref);
    let reader = b.add_fn(g.finish(vec![ret_unit()]));
    let mut f = FnBuilder::new("main", "f", Ty::Unit);
    let x = f.temp(Ty::Int(IntTy::U128));
    let y = f.temp(Ty::Array(bx(U8), 3));
    let max = IntTy::U128.max_big();
    b.add_fn(f.finish(vec![
        let_(x, use_(cint_big(&max, IntTy::U128))),
        let_(y, use_(cbytes(b"abc"))),
        call(None, reader, vec![Arg::Const(k as u32)]),
        ret_unit(),
    ]));
    let p = b.finish();
    accepts(&p);
    assert!(pretty(&p).contains("call main::reader(&const main::K)"), "{}", pretty(&p));
    let mut q = p.clone();
    q.fns[reader.index()].locals[0].ty = Ty::Slice(bx(Ty::Bool));
    rejects(&q, E_LOANS, "constant main::K");
}

#[test]
fn the_profile_01_gate_refuses_the_shapes_that_0_2_relaxes() {
    let gate = |p: &Program, needle: &str| {
        accepts(p);
        let ds = require_profile_01(p).expect_err(needle);
        assert!(ds.iter().any(|d| d.code == E_PROFILE_01 && d.message.contains(needle)), "{needle}: {ds:#?}");
    };
    // A struct with an `Option` field, and an array of structs.
    let mut b = ProgramBuilder::new("shapes");
    let s = b.add_struct("main", "S", &[("o", Ty::Option(bx(U8)))], true);
    let mut f = FnBuilder::new("main", "f", Ty::Unit);
    f.param("a", Ty::Array(bx(Ty::Struct(s)), 2), ParamMode::Ref);
    b.add_fn(f.finish(vec![ret_unit()]));
    let p = b.finish();
    gate(&p, "field `o`");
    gate(&p, "elements of the non-scalar type");
    // A byte-string operand outside `print_str`, and a loan of an array element.
    let mut b = ProgramBuilder::new("shapes");
    let mut g = FnBuilder::new("main", "g", Ty::Unit);
    g.param("x", U8, ParamMode::Ref);
    let g = b.add_fn(g.finish(vec![ret_unit()]));
    let mut f = FnBuilder::new("main", "f", Ty::Unit);
    let a = f.local("a", Ty::Array(bx(U8), 3));
    let i = f.temp(USIZE);
    b.add_fn(f.finish(vec![
        let_(a, use_(cbytes(b"abc"))),
        bounds_check(i, cint(0, IntTy::Usize), pl(a)),
        call(None, g, vec![Arg::Shared(pl_index(pl(a), i))]),
        ret_unit(),
    ]));
    let p = b.finish();
    gate(&p, "a byte-string constant outside the argument of print_str");
    gate(&p, "argument 0: a loan of an array element");
    // A program inside the 0.1 profile passes.
    let mut b = ProgramBuilder::new("shapes");
    let s = b.add_struct("main", "P", &[("x", U8), ("a", Ty::Array(bx(U8), 2))], true);
    let mut f = FnBuilder::new("main", "f", Ty::Unit);
    f.param("p", Ty::Struct(s), ParamMode::Ref);
    f.param("o", Ty::Option(bx(U8)), ParamMode::Value);
    b.add_fn(f.finish(vec![ret_unit()]));
    let p = b.finish();
    accepts(&p);
    require_profile_01(&p).unwrap();
}

/// Two checked indices of one container may be equal at run time. Every fact about an element
/// lapses when any element of the container may have changed, whatever its index is called.
#[test]
fn facts_about_an_element_lapse_when_an_aliasing_element_may_change() {
    let option = |t: Ty| Ty::Option(bx(t));
    let cell = || Ty::Box(bx(U8));
    let two = |t: Ty| Ty::Array(bx(t), 2);
    let mut b = ProgramBuilder::new("aliases");
    let pair = b.add_payload_enum("main", "Pair", &[("Both", vec![option(U8), option(U8)]), ("Neither", vec![])]);
    // Each callee may change every part of what it borrows.
    let mut f = FnBuilder::new("main", "clear", Ty::Unit);
    f.param("s", Ty::Slice(bx(option(U8))), ParamMode::RefMut);
    let clear = b.add_fn(f.finish(vec![ret_unit()]));
    let mut f = FnBuilder::new("main", "empty", Ty::Unit);
    f.param("s", Ty::Slice(bx(Ty::Vec(bx(U8)))), ParamMode::RefMut);
    let empty = b.add_fn(f.finish(vec![ret_unit()]));
    let mut f = FnBuilder::new("main", "set", Ty::Unit);
    f.param("s", option(U8), ParamMode::RefMut);
    let set = b.add_fn(f.finish(vec![ret_unit()]));
    let mut f = FnBuilder::new("main", "bytes", Ty::Unit);
    f.param("s", Ty::Slice(bx(U8)), ParamMode::RefMut);
    let bytes = b.add_fn(f.finish(vec![ret_unit()]));
    let base = b.finish();
    // `act` over an array `l` with checked indices `x` and `y` and the checked range `lo..hi`.
    struct Act {
        f: FnBuilder,
        l: LocalId,
        x: LocalId,
        y: LocalId,
        lo: LocalId,
        hi: LocalId,
        extra: LocalId,
        head: Block,
    }
    let open = |elem: Ty, extra: Ty| {
        let mut f = FnBuilder::new("main", "act", U8);
        let a = f.param("a", two(elem.clone()), ParamMode::Value);
        let (i, j) = (f.param("i", USIZE, ParamMode::Value), f.param("j", USIZE, ParamMode::Value));
        let extra = f.param("extra", extra, ParamMode::Value);
        let l = f.local_mut("l", two(elem.clone()));
        let (x, y, lo, hi) = (f.temp(USIZE), f.temp(USIZE), f.temp(USIZE), f.temp(USIZE));
        let from = if elem == option(U8) || elem == Ty::Enum(pair) { copy(a) } else { mov(a) };
        let head = vec![
            let_(l, use_(from)),
            bounds_check(x, copy(i), pl(l)),
            bounds_check(y, copy(j), pl(l)),
            range_check(pl(l), copy(i), copy(j), lo, hi),
        ];
        Act { f, l, x, y, lo, hi, extra, head }
    };
    let program = |f: FnBuilder, code: Block| {
        let mut p = base.clone();
        p.fns.push(f.finish(code));
        p
    };
    let stale = |p: &Program| rejects(p, E_VARIANT_PROVENANCE, "or the place was written since");

    // A write of one element, read or written below the check of the other.
    for write in [false, true] {
        for same in [false, true] {
            let Act { mut f, l, x, y, extra, mut head, .. } = open(option(U8), option(U8));
            let r = f.temp(U8);
            let below = pl_payload(pl_index(pl(l), x), 1, 0);
            head.extend([variant_check(pl_index(pl(l), x), 1), assign(pl_index(pl(l), if same { x } else { y }), copy(extra))]);
            if write {
                head.push(assign(below, cint(9, IntTy::U8)));
                head.push(ret(cint(0, IntTy::U8)));
            } else {
                head.extend([let_(r, Rvalue::Load(below)), ret(copy(r))]);
            }
            stale(&program(f, head));
        }
    }
    // The same through a loan of an element, of a range of elements or of the whole array.
    let lent: [&dyn Fn(&Act) -> (FnId, Place); 4] = [
        &|a| (set, pl_index(pl(a.l), a.y)),
        &|a| (clear, pl_range(pl(a.l), a.lo, a.hi)),
        &|a| (clear, pl(a.l)),
        &|a| (set, pl_index(pl(a.l), a.x)),
    ];
    for of in lent {
        let act = open(option(U8), option(U8));
        let (callee, place) = of(&act);
        let Act { mut f, l, x, mut head, .. } = act;
        let r = f.temp(U8);
        head.extend([
            variant_check(pl_index(pl(l), x), 1),
            call(None, callee, vec![Arg::Mut(place)]),
            let_(r, Rvalue::Load(pl_payload(pl_index(pl(l), x), 1, 0))),
            ret(copy(r)),
        ]);
        stale(&program(f, head));
    }
    // A box freed through the other index.
    let Act { mut f, l, x, y, extra, mut head, .. } = open(option(cell()), option(cell()));
    let r = f.temp(U8);
    head.extend([
        variant_check(pl_index(pl(l), x), 1),
        drop_(pl_index(pl(l), y)),
        assign(pl_index(pl(l), y), mov(extra)),
        let_(r, Rvalue::Load(pl_deref(pl_payload(pl_index(pl(l), x), 1, 0)))),
        drop_(pl(l)),
        ret(copy(r)),
    ]);
    stale(&program(f, head));
    // A write below an element that was dropped through the other index.
    let Act { mut f, l, x, y, extra, mut head, .. } = open(cell(), cell());
    let r = f.temp(U8);
    head.extend([
        drop_(pl_index(pl(l), x)),
        assign(pl_deref(pl_index(pl(l), y)), cint(77, IntTy::U8)),
        assign(pl_index(pl(l), x), mov(extra)),
        let_(r, Rvalue::Load(pl_deref(pl_index(pl(l), y)))),
        drop_(pl(l)),
        ret(copy(r)),
    ]);
    rejects(&program(f, head), E_INIT, "which was dropped");
    // The length of a `Vec` element, after a replacement or a loan of a range of elements.
    for range in [false, true] {
        let list = || Ty::Vec(bx(U8));
        let Act { mut f, l, x, y, lo, hi, extra, mut head } = open(list(), list());
        let (z, r) = (f.temp(USIZE), f.temp(U8));
        head.push(bounds_check(z, copy(LocalId(1)), pl_index(pl(l), x)));
        if range {
            head.push(call(None, empty, vec![Arg::Mut(pl_range(pl(l), lo, hi))]));
            head.push(drop_(pl(extra)));
        } else {
            head.extend([drop_(pl_index(pl(l), y)), assign(pl_index(pl(l), y), mov(extra))]);
        }
        head.extend([let_(r, Rvalue::Load(pl_index(pl_index(pl(l), x), z))), drop_(pl(l)), ret(copy(r))]);
        rejects(&program(f, head), E_BOUNDS, "may have changed since the bounds check");
    }

    // A loan of a `Vec` element as a slice keeps every length. Different fields never overlap.
    let list = || Ty::Vec(bx(U8));
    let Act { mut f, l, x, y, extra, mut head, .. } = open(list(), list());
    let (z, r) = (f.temp(USIZE), f.temp(U8));
    head.extend([
        bounds_check(z, copy(LocalId(1)), pl_index(pl(l), x)),
        call(None, bytes, vec![Arg::Mut(pl_index(pl(l), y))]),
        let_(r, Rvalue::Load(pl_index(pl_index(pl(l), x), z))),
        drop_(pl(l)),
        drop_(pl(extra)),
        ret(copy(r)),
    ]);
    accepts(&program(f, head));
    let Act { mut f, l, x, y, extra, mut head, .. } = open(Ty::Enum(pair), option(U8));
    let r = f.temp(U8);
    let part = |i: LocalId, k: u32| pl_payload(pl_index(pl(l), i), 0, k);
    head.extend([
        variant_check(pl_index(pl(l), x), 0),
        variant_check(pl_index(pl(l), y), 0),
        variant_check(part(x, 0), 1),
        assign(part(y, 1), copy(extra)),
        let_(r, Rvalue::Load(pl_payload(part(x, 0), 1, 0))),
        ret(copy(r)),
    ]);
    accepts(&program(f, head));
}

/// A later bounds check of a `Vec` must not revive an index checked against an earlier length.
/// The front end checks the index of `v[i] = e` before it evaluates `e`, so a source program
/// reaches this when `e` replaces `v` and then indexes it.
#[test]
fn a_new_bounds_check_does_not_revive_an_older_index() {
    let list = || Ty::Vec(bx(U8));
    let mut b = ProgramBuilder::new("lengths");
    let mut f = FnBuilder::new("main", "bytes", Ty::Unit);
    f.param("s", Ty::Slice(bx(U8)), ParamMode::RefMut);
    let bytes = b.add_fn(f.finish(vec![ret_unit()]));
    let mut f = FnBuilder::new("main", "resize", Ty::Unit);
    f.param("s", list(), ParamMode::RefMut);
    let resize = b.add_fn(f.finish(vec![ret_unit()]));
    let base = b.finish();
    // Check `v` at `i` and as `i..j`, run `change`, then use the older index or range.
    let program = |change: &dyn Fn(LocalId, LocalId, [LocalId; 3]) -> Block, range: bool| {
        let mut f = FnBuilder::new("main", "act", U8);
        let v = f.param("v", list(), ParamMode::RefMut);
        let (i, j, c) = (f.param("i", USIZE, ParamMode::Value), f.param("j", USIZE, ParamMode::Value), f.param("c", Ty::Bool, ParamMode::Value));
        let (x, lo, hi, r) = (f.temp(USIZE), f.temp(USIZE), f.temp(USIZE), f.temp(U8));
        let again = [f.temp(USIZE), f.temp(USIZE), f.temp(USIZE)];
        let mut code = vec![bounds_check(x, copy(i), pl(v)), range_check(pl(v), copy(i), copy(j), lo, hi)];
        code.extend(change(v, c, again));
        if range {
            code.extend([call(None, bytes, vec![Arg::Mut(pl_range(pl(v), lo, hi))]), ret(cint(0, IntTy::U8))]);
        } else {
            code.extend([let_(r, Rvalue::Load(pl_index(pl(v), x))), ret(copy(r))]);
        }
        let mut p = base.clone();
        p.fns.push(f.finish(code));
        p
    };
    let first = || cint(0, IntTy::Usize);
    let shrink = |v| call(None, resize, vec![Arg::Mut(pl(v))]);
    for range in [false, true] {
        let refused = |p: &Program| {
            let (code, message) = if range { (E_RANGE_PROVENANCE, "since its range check") } else { (E_BOUNDS, "may have changed since the bounds check") };
            rejects(p, code, message);
        };
        refused(&program(&|v, _, _| vec![shrink(v)], range));
        refused(&program(&|v, _, [y, ..]| vec![shrink(v), bounds_check(y, first(), pl(v))], range));
        refused(&program(&|v, _, [_, lo, hi]| vec![shrink(v), range_check(pl(v), first(), first(), lo, hi)], range));
        // The change on one path only, with a new check on both.
        refused(&program(
            &|v, c, [y, z, _]| vec![if_(copy(c), vec![shrink(v), bounds_check(y, first(), pl(v))], vec![bounds_check(z, first(), pl(v))])],
            range,
        ));
        // Writes and loans of elements keep the length.
        accepts(&program(
            &|v, _, [y, ..]| vec![bounds_check(y, first(), pl(v)), assign(pl_index(pl(v), y), cint(9, IntTy::U8)), call(None, bytes, vec![Arg::Mut(pl(v))])],
            range,
        ));
    }
}
