//! Small Core programs for cases that the acceptance samples do not isolate.

use makoto_base::{FileId, Span};
use makoto_core::*;
pub(crate) use makoto_validate::build::{bin as binary, cint as int, copy, pl_field as field};
use makoto_validate::build::{s_gt, s_int, s_lift, s_local, s_self, FnBuilder, ProgramBuilder};

pub(crate) const SPAN: Span = Span::new(FileId(0), 17, 23);

pub(crate) fn byte(n: u8) -> Operand {
    int(n.into(), IntTy::U8)
}
pub(crate) fn stmt(kind: StmtKind) -> Stmt {
    Stmt {
        kind,
        site: Site(0),
        span: SPAN,
    }
}
pub(crate) fn ret(value: Option<Operand>) -> StmtKind {
    StmtKind::Return { value }
}
pub(crate) fn let_at(dst: LocalId, rv: Rvalue) -> StmtKind {
    StmtKind::Let { dst, rv }
}
pub(crate) fn call(dst: Option<LocalId>, f: FnId, args: Vec<Arg>) -> StmtKind {
    StmtKind::Call {
        dst,
        callee: Callee::Fn(f),
        args,
        ghost_args: vec![],
    }
}
fn val(value: Operand) -> Arg {
    Arg::Value(value)
}
// The shared builder owns declarations and numbering. This adapter collects statements
// in execution order and attaches package-relative spans for the checked-fault assertions.
pub(crate) struct Function {
    pub(crate) slots: FnBuilder,
    body: Block,
}

impl Function {
    pub fn new(name: &str, ret: Ty) -> Self {
        Self {
            slots: FnBuilder::new("main", name, ret),
            body: vec![],
        }
    }
    pub fn push(&mut self, kind: StmtKind) {
        self.body.push(stmt(kind));
    }
    pub fn bind(&mut self, ty: Ty, rv: Rvalue) -> LocalId {
        let id = self.slots.temp(ty);
        self.push(let_at(id, rv));
        id
    }
    pub fn eq(&mut self, lhs: Operand, rhs: Operand) {
        let cond = self.bind(Ty::Bool, binary(BinOp::Eq, lhs, rhs));
        self.push(StmtKind::If {
            cond: copy(cond),
            then_block: vec![],
            else_block: vec![stmt(StmtKind::Unreachable)],
        });
    }
    pub fn finish(self) -> Func {
        self.slots.finish(self.body)
    }
}

pub(crate) fn builder() -> ProgramBuilder {
    ProgramBuilder::new("cgen_fixture")
}

pub(crate) fn entry(mut p: ProgramBuilder, main: Func) -> Program {
    let id = p.add_fn(main);
    p.set_entry(id);
    p.finish()
}

pub(crate) fn standalone(main: Func) -> Program {
    entry(builder(), main)
}

pub(crate) fn console() -> Program {
    let p = builder();
    let signed = p.intrinsic(Intrinsic::PrintInt);
    let unsigned = p.intrinsic(Intrinsic::PrintUint);
    let boolean = p.intrinsic(Intrinsic::PrintBool);
    let print_bytes = p.intrinsic(Intrinsic::PrintStr);
    let newline = p.intrinsic(Intrinsic::Println);
    let mut m = Function::new("main", Ty::Unit);
    m.slots.uses(Effect::Io);
    for n in [i64::MIN as i128, -1, 0, i64::MAX as i128] {
        m.push(call(None, signed, vec![val(int(n, IntTy::I64))]));
        m.push(call(None, newline, vec![]));
    }
    for n in [0, 1, u64::MAX as i128] {
        m.push(call(None, unsigned, vec![val(int(n, IntTy::U64))]));
        m.push(call(None, newline, vec![]));
    }
    for b in [false, true] {
        m.push(call(
            None,
            boolean,
            vec![val(Operand::Const(ConstVal::Bool(b)))],
        ));
    }
    for bytes in [
        vec![],
        vec![0, b'7', b'"', b'\\', b'%', b'\r', 0xc3, 0xa9, 0xff, 0, b'9'],
    ] {
        m.push(call(
            None,
            print_bytes,
            vec![val(Operand::Const(ConstVal::Bytes(bytes)))],
        ));
    }
    m.push(ret(None));
    entry(p, m.finish())
}

pub(crate) fn aggregates() -> Program {
    let mut p = builder();
    let u8_ty = Ty::Int(IntTy::U8);
    let usize_ty = Ty::Int(IntTy::Usize);
    let slice = Ty::Slice(Box::new(u8_ty.clone()));
    // Forward the slice loan, take its length, and mutate a single element.
    let mut writer = Function::new("write_first", usize_ty.clone());
    let data = writer.slots.param("data", slice.clone(), ParamMode::RefMut);
    let len = writer.bind(usize_ty.clone(), Rvalue::Len(Place::local(data)));
    let empty = writer.bind(Ty::Bool, binary(BinOp::Eq, copy(len), int(0, IntTy::Usize)));
    writer.push(StmtKind::If {
        cond: copy(empty),
        then_block: vec![stmt(ret(Some(copy(len))))],
        else_block: vec![],
    });
    let checked = writer.slots.temp(usize_ty.clone());
    writer.push(StmtKind::BoundsCheck {
        dst: checked,
        index: int(0, IntTy::Usize),
        place: Place::local(data),
    });
    writer.push(StmtKind::Assign {
        place: Place {
            local: data,
            proj: vec![Proj::Index(checked)],
        },
        src: byte(252),
    });
    writer.push(ret(Some(copy(len))));
    let write_first = p.add_fn(writer.finish());
    let mut forward = Function::new("forward", usize_ty.clone());
    let data = forward.slots.param("data", slice, ParamMode::RefMut);
    let len = forward.slots.temp(usize_ty.clone());
    forward.push(call(
        Some(len),
        write_first,
        vec![Arg::Mut(Place::local(data))],
    ));
    forward.push(ret(Some(copy(len))));

    let forward_slice = p.add_fn(forward.finish());
    let mut main = Function::new("main", u8_ty.clone());
    let array_ty = Ty::Array(Box::new(u8_ty.clone()), 2);
    let empty_array = Ty::Array(Box::new(u8_ty.clone()), 0);
    let inner_type = TypeId(0);
    let empty_type = TypeId(1);
    let outer_type = TypeId(2);
    let array = main.bind(array_ty.clone(), Rvalue::Array(vec![byte(1), byte(3)]));
    let nested = main.bind(
        Ty::Struct(inner_type),
        Rvalue::Struct {
            ty: inner_type,
            fields: vec![copy(array)],
        },
    );
    let empty = main.bind(
        empty_array.clone(),
        Rvalue::Repeat {
            elem: byte(57),
            len: 0,
        },
    );
    let marker = main.bind(
        Ty::Struct(empty_type),
        Rvalue::Struct {
            ty: empty_type,
            fields: vec![],
        },
    );
    let left = main.slots.local_mut("left", Ty::Struct(outer_type));
    main.push(let_at(
        left,
        Rvalue::Struct {
            ty: outer_type,
            fields: vec![copy(nested), copy(empty), copy(marker)],
        },
    ));
    let right = main.bind(Ty::Struct(outer_type), Rvalue::Use(copy(left)));
    main.eq(copy(left), copy(right));
    let n = main.slots.temp(usize_ty.clone());
    main.push(call(
        Some(n),
        forward_slice,
        vec![Arg::Mut(field(left, &[1]))],
    ));
    main.eq(copy(n), int(0, IntTy::Usize));
    let n = main.slots.temp(usize_ty.clone());
    main.push(call(
        Some(n),
        forward_slice,
        vec![Arg::Mut(field(left, &[0, 0]))],
    ));
    main.eq(copy(n), int(2, IntTy::Usize));
    let different = main.bind(Ty::Bool, binary(BinOp::Ne, copy(left), copy(right)));
    main.eq(copy(different), Operand::Const(ConstVal::Bool(true)));
    for (owner, index, expected) in [(left, 0, 252), (right, 0, 1), (left, 1, 3), (right, 1, 3)] {
        let mut place = field(owner, &[0, 0]);
        let checked = main.slots.temp(usize_ty.clone());
        main.push(StmtKind::BoundsCheck {
            dst: checked,
            index: int(index, IntTy::Usize),
            place: place.clone(),
        });
        place.proj.push(Proj::Index(checked));
        let read = main.bind(u8_ty.clone(), Rvalue::Load(place));
        main.eq(copy(read), byte(expected));
    }
    main.push(ret(Some(byte(255))));
    let mut p = entry(p, main.finish());
    let structure = |name: &str, fields: Vec<(&str, Ty)>| {
        TypeDef::Struct(StructDef {
            name: QName::new("main", name),
            copy: true,
            linear: false,
            origin: None,
            span: SPAN,
            fields: fields
                .into_iter()
                .map(|(n, ty)| FieldDef { name: n.into(), ty })
                .collect(),
        })
    };
    p.types = vec![
        structure("Inner", vec![("bytes", array_ty)]),
        structure("Marker", vec![]),
        structure(
            "Outer",
            vec![
                ("inner", Ty::Struct(inner_type)),
                ("empty", empty_array),
                ("marker", Ty::Struct(empty_type)),
            ],
        ),
    ];
    p
}

fn measure(id: LocalId, ty: Ty) -> Spec {
    s_lift(s_local(id, ty))
}

pub(crate) fn recursive() -> Program {
    let mut p = builder();
    let fact_id = p.reserve_fn();
    let ty = Ty::Int(IntTy::U8);
    let mut factorial = Function::new("factorial", ty.clone());
    let arg = factorial.slots.param("n", ty.clone(), ParamMode::Value);
    factorial.slots.decreases(measure(arg, ty.clone()));
    let done = factorial.bind(Ty::Bool, binary(BinOp::Eq, copy(arg), byte(0)));
    factorial.push(StmtKind::If {
        cond: copy(done),
        then_block: vec![stmt(ret(Some(byte(1))))],
        else_block: vec![],
    });
    let prev = factorial.bind(ty.clone(), binary(BinOp::Sub, copy(arg), byte(1)));
    let partial = factorial.slots.temp(ty.clone());
    factorial.push(call(Some(partial), fact_id, vec![val(copy(prev))]));
    let full = factorial.bind(ty.clone(), binary(BinOp::Mul, copy(arg), copy(partial)));
    factorial.push(ret(Some(copy(full))));
    p.define_fn(fact_id, factorial.finish());
    let mut main = Function::new("main", ty.clone());
    let answer = main.slots.temp(ty);
    main.push(call(Some(answer), fact_id, vec![val(byte(5))]));
    main.push(ret(Some(copy(answer))));
    entry(p, main.finish())
}

pub(crate) fn patterns_and_loops() -> Program {
    let u8_ty = Ty::Int(IntTy::U8);
    let mut f = Function::new("main", u8_ty.clone());
    let state = f.slots.local_mut("counter", u8_ty.clone());
    f.push(let_at(state, Rvalue::Use(byte(4))));
    let cond = f.slots.temp(Ty::Bool);
    let next = f.slots.temp(u8_ty.clone());
    f.push(StmtKind::While {
        unroll: false,
        head: vec![stmt(let_at(cond, binary(BinOp::Gt, copy(state), byte(0))))],
        cond: copy(cond),
        invariants: vec![],
        decreases: vec![measure(state, u8_ty.clone())],
        body: vec![
            stmt(let_at(next, binary(BinOp::Sub, copy(state), byte(1)))),
            stmt(StmtKind::Assign {
                place: Place::local(state),
                src: copy(next),
            }),
        ],
    });
    let left = f.bind(Ty::Unit, Rvalue::Use(Operand::Const(ConstVal::Unit)));
    let right = f.bind(Ty::Unit, Rvalue::Use(Operand::Const(ConstVal::Unit)));
    f.eq(copy(left), copy(right));
    for value in [false, true] {
        let condition = f.bind(Ty::Bool, Rvalue::Use(Operand::Const(ConstVal::Bool(value))));
        let arms = [true, false]
            .into_iter()
            .map(|pattern| SwitchArm {
                pattern: Pattern::Bool(pattern),
                body: if value == pattern {
                    vec![]
                } else {
                    vec![stmt(StmtKind::Unreachable)]
                },
            })
            .collect();
        f.push(StmtKind::Switch {
            scrutinee: copy(condition),
            arms,
        });
    }
    let enum_id = TypeId(0);
    let red = f.bind(
        Ty::Enum(enum_id),
        Rvalue::Variant {
            ty: enum_id,
            index: 1,
            fields: Vec::new(),
        },
    );
    let option = Ty::Option(Box::new(Ty::Enum(enum_id)));
    let some = f.bind(option.clone(), Rvalue::Some(copy(red)));
    let none = f.bind(option.clone(), Rvalue::None);
    let same_none = f.bind(option, Rvalue::None);
    f.eq(copy(none), copy(same_none));
    let mismatch = f.bind(Ty::Bool, binary(BinOp::Ne, copy(none), copy(some)));
    f.eq(copy(mismatch), Operand::Const(ConstVal::Bool(true)));
    let bound = f.slots.local("color", Ty::Enum(enum_id));
    let arm = |pattern, kind| SwitchArm {
        pattern,
        body: vec![stmt(kind)],
    };
    f.push(StmtKind::Switch {
        scrutinee: copy(some),
        arms: vec![
            arm(
                Pattern::Some(Some(bound)),
                StmtKind::Switch {
                    scrutinee: copy(bound),
                    arms: vec![
                        arm(Pattern::Variant(0), StmtKind::Unreachable),
                        arm(
                            Pattern::Variant(1),
                            StmtKind::Switch {
                                scrutinee: copy(state),
                                arms: vec![
                                    arm(Pattern::Int("0".into()), ret(Some(byte(1)))),
                                    arm(Pattern::Wildcard, StmtKind::Unreachable),
                                ],
                            },
                        ),
                    ],
                },
            ),
            arm(Pattern::None, StmtKind::Unreachable),
        ],
    });
    let mut p = standalone(f.finish());
    p.types.push(TypeDef::Enum(EnumDef {
        name: QName::new("main", "Color"),
        span: SPAN,
        variants: vec!["Blue".into(), "Red".into()],
        payloads: Vec::new(),
        origin: None,
    }));
    p
}

pub(crate) fn move_and_writeback() -> Program {
    let owned = TypeId(0);
    let ty = Ty::Struct(owned);
    let byte_ty = Ty::Int(IntTy::U8);
    let mut swap = Function::new("replace", ty.clone());
    let target = swap.slots.param("target", ty.clone(), ParamMode::RefMut);
    let next = swap.slots.param("next", ty.clone(), ParamMode::Value);
    let old_value = swap.bind(byte_ty.clone(), Rvalue::Load(field(target, &[0])));
    let old = swap.bind(
        ty.clone(),
        Rvalue::Struct {
            ty: owned,
            fields: vec![copy(old_value)],
        },
    );
    swap.push(StmtKind::Assign {
        place: Place::local(target),
        src: Operand::Move(next),
    });
    swap.push(ret(Some(Operand::Move(old))));

    let mut p = builder();
    let replacement = p.add_fn(swap.finish());
    let mut main = Function::new("main", byte_ty.clone());
    let current = main.slots.local_mut("current", ty.clone());
    main.push(let_at(
        current,
        Rvalue::Struct {
            ty: owned,
            fields: vec![byte(13)],
        },
    ));
    let next = main.bind(
        ty.clone(),
        Rvalue::Struct {
            ty: owned,
            fields: vec![byte(55)],
        },
    );
    let previous = main.slots.temp(ty);
    main.push(call(
        Some(previous),
        replacement,
        vec![Arg::Mut(Place::local(current)), val(Operand::Move(next))],
    ));
    let old = main.bind(byte_ty.clone(), Rvalue::Load(field(previous, &[0])));
    main.eq(copy(old), byte(13));
    let current = main.bind(byte_ty, Rvalue::Load(field(current, &[0])));
    main.push(ret(Some(copy(current))));
    let mut program = entry(p, main.finish());
    program.types.push(TypeDef::Struct(StructDef {
        name: QName::new("main", "Owned"),
        fields: vec![FieldDef {
            name: "value".into(),
            ty: Ty::Int(IntTy::U8),
        }],
        span: SPAN,
        copy: false,
        linear: false,
        origin: None,
    }));
    program
}

pub(crate) fn empty_slice_failure() -> Program {
    // The sentinel has one byte. Access a u64 element to expose an incorrect pointer cast.
    let ty = Ty::Int(IntTy::U64);
    let mut f = Function::new("write", Ty::Int(IntTy::U8));
    let slice = f
        .slots
        .param("data", Ty::Slice(Box::new(ty.clone())), ParamMode::RefMut);
    let checked = f.slots.temp(Ty::Int(IntTy::Usize));
    f.push(StmtKind::BoundsCheck {
        dst: checked,
        index: int(0, IntTy::Usize),
        place: Place::local(slice),
    });
    let element = Place {
        local: slice,
        proj: vec![Proj::Index(checked)],
    };
    f.push(StmtKind::Assign {
        place: element.clone(),
        src: int(123456, IntTy::U64),
    });
    let read = f.bind(ty.clone(), Rvalue::Load(element));
    let result = f.bind(
        Ty::Int(IntTy::U8),
        Rvalue::Cast {
            arg: copy(read),
            to: IntTy::U8,
            wrapping: true,
        },
    );
    f.push(ret(Some(copy(result))));
    let mut p = builder();
    let write_slice = p.add_fn(f.finish());
    let mut main = Function::new("main", Ty::Int(IntTy::U8));
    let array = main.slots.local_mut("empty", Ty::Array(Box::new(ty), 0));
    main.push(let_at(array, Rvalue::Array(vec![])));
    let result = main.slots.temp(Ty::Int(IntTy::U8));
    main.push(call(
        Some(result),
        write_slice,
        vec![Arg::Mut(Place::local(array))],
    ));
    main.push(ret(Some(copy(result))));
    entry(p, main.finish())
}

pub(crate) fn erased_ghosts_and_shared_refinement() -> Program {
    // A shared loan at a weaker type preserves the scalar representation. The ghost
    // parameter sits before the reference and the value parameter, exercising erased slots.
    let u8_ty = Ty::Int(IntTy::U8);
    let refining_type = TypeId(0);
    let mut reader = Function::new("read", u8_ty.clone());
    reader
        .slots
        .param("description", Ty::MathInt, ParamMode::Ghost);
    let arg = reader.slots.param("number", u8_ty.clone(), ParamMode::Ref);
    let addend = reader
        .slots
        .param("addend", u8_ty.clone(), ParamMode::Value);
    let result = reader.bind(u8_ty.clone(), binary(BinOp::Add, copy(arg), copy(addend)));
    reader.push(ret(Some(copy(result))));
    let mut p = builder();
    let read = p.add_fn(reader.finish());
    let mut main = Function::new("main", u8_ty.clone());
    let positive = main.bind(Ty::Refined(refining_type), Rvalue::Coerce(byte(37)));
    let ordinary = main.bind(u8_ty.clone(), Rvalue::Coerce(copy(positive)));
    main.eq(copy(ordinary), byte(37));
    let result = main.slots.temp(u8_ty);
    let ghost_argument = Spec::new(
        SpecKind::Int("1500000000000000000000000".into()),
        Ty::MathInt,
        SPAN,
    );
    main.push(StmtKind::Call {
        dst: Some(result),
        callee: Callee::Fn(read),
        args: vec![Arg::Shared(Place::local(positive)), Arg::Value(byte(5))],
        ghost_args: vec![ghost_argument],
    });
    main.push(ret(Some(copy(result))));
    let mut p = entry(p, main.finish());
    p.types.push(TypeDef::Refine(RefineDef {
        name: QName::new("main", "Positive"),
        base: Ty::Int(IntTy::U8),
        span: SPAN,
        pred: s_gt(s_lift(s_self(Ty::Int(IntTy::U8))), s_int(0)),
    }));
    p
}

pub(crate) fn returning_loop_head() -> Program {
    // The first head runs normally. Its second execution returns from inside the
    // branch, before the test, body, and post-loop return can run.
    let ty = Ty::Int(IntTy::U8);
    let mut main = Function::new("main", ty.clone());
    let n = main.slots.local_mut("iterations", ty.clone());
    main.push(let_at(n, Rvalue::Use(byte(1))));
    let done = main.slots.temp(Ty::Bool);
    let keep_running = main.slots.temp(Ty::Bool);
    main.push(StmtKind::While {
        unroll: false,
        head: vec![
            stmt(let_at(done, binary(BinOp::Eq, copy(n), byte(0)))),
            stmt(let_at(
                keep_running,
                Rvalue::Unary {
                    op: UnOp::Not,
                    arg: copy(done),
                },
            )),
            stmt(StmtKind::If {
                cond: copy(done),
                then_block: vec![stmt(ret(Some(byte(87))))],
                else_block: vec![],
            }),
        ],
        cond: copy(keep_running),
        invariants: vec![],
        decreases: vec![measure(n, ty)],
        body: vec![stmt(StmtKind::Assign {
            place: Place::local(n),
            src: byte(0),
        })],
    });
    main.push(ret(Some(byte(64))));
    standalone(main.finish())
}

/// Chapter 06 §5.3 assignment-order conformance fixture. The RHS would print true.
pub(crate) fn bounds_before_rhs_console() -> Program {
    let p = builder();
    let print = p.intrinsic(Intrinsic::PrintBool);
    let mut main = Function::new("main", Ty::Unit);
    main.slots.uses(Effect::Io);
    let array = main
        .slots
        .local_mut("a", Ty::Array(Box::new(Ty::Int(IntTy::U8)), 1));
    main.push(let_at(array, Rvalue::Array(vec![byte(0)])));
    let checked = main.slots.temp(Ty::Int(IntTy::Usize));
    main.push(StmtKind::BoundsCheck {
        dst: checked,
        index: int(1, IntTy::Usize),
        place: Place::local(array),
    });
    main.push(call(
        None,
        print,
        vec![val(Operand::Const(ConstVal::Bool(true)))],
    ));
    main.push(StmtKind::Assign {
        place: Place {
            local: array,
            proj: vec![Proj::Index(checked)],
        },
        src: byte(0),
    });
    main.push(ret(None));
    entry(p, main.finish())
}
