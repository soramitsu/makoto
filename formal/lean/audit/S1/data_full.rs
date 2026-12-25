//! Core value operations through the real validator and interpreter.
//! Run in a disposable source tree. Every program is serialized with its
//! inputs, results, fault sites and step counts. Refused programs are kept apart.
use makoto_core::*;
use makoto_interp::{Error, Interpreter, Limits, Outcome, ResourceLimit, Value};
use makoto_validate::build::*;
use num_bigint::BigInt;
use serde_json::{Value as Json, json};
use std::{env, fs, path::Path};

const M: &str = "main";

fn int(t: IntTy) -> Ty {
    Ty::Int(t)
}
fn owner(t: Ty) -> Ty {
    Ty::Box(Box::new(t))
}
fn maybe(t: Ty) -> Ty {
    Ty::Option(Box::new(t))
}
fn byte() -> Ty {
    int(IntTy::U8)
}
fn held(n: i128) -> Value {
    Value::Box(Box::new(Value::int(n, IntTy::U8)))
}
fn some(v: Value) -> Value {
    Value::Option(Some(Box::new(v)))
}
fn none() -> Value {
    Value::Option(None)
}

fn show(v: &Value) -> Json {
    let all = |xs: &[Value]| xs.iter().map(show).collect::<Vec<_>>();
    match v {
        Value::Unit => json!([0]),
        Value::Bool(b) => json!([1, b]),
        Value::Int(n, t) => json!([2, n.to_string(), format!("{t:?}")]),
        Value::Big(n, t) => json!([2, n.to_string(), format!("{t:?}")]),
        Value::Struct(t, xs) => json!([3, t.0, all(xs)]),
        Value::Array(xs) => json!([4, all(xs)]),
        Value::Box(x) => json!([5, show(x)]),
        Value::Option(None) => json!([6]),
        Value::Option(Some(x)) => json!([7, show(x)]),
        Value::Enum(t, k) => json!([8, t.0, k, []]),
        Value::Variant(t, k, xs) => json!([8, t.0, k, all(xs)]),
        other => panic!("outside the experiment: {other:?}"),
    }
}

struct Lab<'a> {
    folder: &'a Path,
}

impl Lab<'_> {
    fn write(&self, name: &str, ext: &str, value: &Json) {
        let raw = serde_json::to_vec(value).unwrap();
        fs::write(self.folder.join(format!("{name}.{ext}")), raw).unwrap();
    }

    fn save(&self, name: &str, p: &Program, runs: Vec<(FnId, Vec<Vec<Value>>)>) {
        self.budgets(name, p, runs, &[]);
    }

    /// Default limits, then the same inputs under each explicit step limit.
    fn budgets(&self, name: &str, p: &Program, runs: Vec<(FnId, Vec<Vec<Value>>)>, steps: &[u64]) {
        self.write(name, "json", &serde_json::to_value(p).unwrap());
        let vm = match Interpreter::new(p) {
            Ok(vm) => vm,
            Err(Error::IllFormed(ds)) => {
                let mut codes: Vec<_> = ds.iter().map(|d| d.code.clone()).collect();
                codes.sort();
                codes.dedup();
                let inputs: Vec<_> = runs
                    .iter()
                    .map(|(f, rows)| {
                        let rows: Vec<Vec<Json>> = rows.iter().map(|r| r.iter().map(show).collect()).collect();
                        json!([f.0, rows])
                    })
                    .collect();
                self.write(name, "refused", &json!([codes, inputs]));
                return;
            }
            Err(e) => panic!("{name}: {e}"),
        };
        let mut out = Vec::new();
        let mut observe = |vm: &Interpreter, limit: u64| {
            for (fid, rows) in &runs {
                let batch: Vec<_> = rows.iter().map(|r| (r.clone(), Vec::new())).collect();
                let results = vm.run_function_batch(*fid, &batch).unwrap_or_else(|e| panic!("{name}: {e}"));
                let rows: Vec<Json> = results
                    .iter()
                    .zip(rows)
                    .map(|(run, args)| {
                        let (kind, answer) = match &run.outcome {
                            Outcome::Returned(v) => ("return", show(v)),
                            Outcome::Fault(f) => (f.class.name(), json!(f.site.0)),
                            Outcome::ResourceLimit(ResourceLimit::Steps(_)) => ("limit", json!(0)),
                            other => panic!("{name}: {other:?}"),
                        };
                        let args: Vec<_> = args.iter().map(show).collect();
                        let issues: Vec<_> = run.conformance.iter().map(|r| &r.reason).collect();
                        json!([args, kind, answer, run.steps, issues])
                    })
                    .collect();
                out.push(json!([fid.0, limit, rows]));
            }
        };
        observe(&vm, 5000);
        let mut vm = vm;
        for n in steps {
            vm = vm.with_limits(Limits { max_steps: *n, ..Limits::default() });
            observe(&vm, *n);
        }
        self.write(name, "runs", &json!(out));
    }

    /// One function with parameters, locals and a body.
    fn one(&self, name: &str, ret: Ty, body: impl FnOnce(&mut FnBuilder) -> Block, inputs: Vec<Vec<Value>>) {
        self.with(name, ProgramBuilder::new("full"), ret, body, inputs);
    }

    fn with(
        &self,
        name: &str,
        mut b: ProgramBuilder,
        ret: Ty,
        body: impl FnOnce(&mut FnBuilder) -> Block,
        inputs: Vec<Vec<Value>>,
    ) {
        let mut f = FnBuilder::new(M, "act", ret);
        f.without_termination().public();
        let code = body(&mut f);
        let id = b.add_fn(f.finish(code));
        self.save(name, &b.finish(), vec![(id, inputs)]);
    }
}

/// A fixed generator, so that every replay uses the same operands.
struct Dice(u64);

impl Dice {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// Uniform bits of a random length, reduced into the type.
    fn value(&mut self, t: IntTy) -> BigInt {
        let wide = (BigInt::from(self.next()) << 64) + BigInt::from(self.next());
        let keep = 1 + (self.next() % u64::from(t.bits())) as usize;
        let low: BigInt = wide >> (128 - keep);
        let signed = if t.signed() && self.next() % 2 == 1 { -low } else { low };
        if t.contains_big(&signed) { signed } else { t.min_big() }
    }
}

fn edges(t: IntTy) -> Vec<BigInt> {
    let (lo, hi) = (t.min_big(), t.max_big());
    let mut xs: Vec<BigInt> = [&lo + 1, &hi - 1, &hi / 2, &hi / 2 + 1, &lo / 2].into();
    xs.extend([-2, -1, 0, 1, 2, 3].map(BigInt::from));
    xs.extend([lo, hi]);
    xs.retain(|x| t.contains_big(x));
    xs.sort();
    xs.dedup();
    xs
}

fn number(n: &BigInt, t: IntTy) -> Value {
    Value::int_big(n.clone(), t)
}

fn arithmetic(lab: &Lab, dice: &mut Dice) {
    const OPS: [BinOp; 20] = [
        BinOp::Add, BinOp::Sub, BinOp::Mul, BinOp::AddWrap, BinOp::SubWrap, BinOp::MulWrap,
        BinOp::Div, BinOp::Rem, BinOp::Shl, BinOp::ShlWrap, BinOp::Shr, BinOp::BitAnd,
        BinOp::BitOr, BinOp::BitXor, BinOp::Eq, BinOp::Ne, BinOp::Lt, BinOp::Le, BinOp::Gt,
        BinOp::Ge,
    ];
    for t in IntTy::ALL_02 {
        let mut b = ProgramBuilder::new("full");
        let mut runs = Vec::new();
        let values = edges(t);
        for op in OPS {
            let right = if op.is_shift() { IntTy::U32 } else { t };
            let ret = if op.is_comparison() { Ty::Bool } else { int(t) };
            let mut f = FnBuilder::new(M, &format!("{op:?}").to_lowercase(), ret.clone());
            f.public();
            let x = f.param("x", int(t), ParamMode::Value);
            let y = f.param("y", int(right), ParamMode::Value);
            let r = f.temp(ret);
            let body = vec![let_(r, bin(op, copy(x), copy(y))), ret_copy(r)];
            let id = b.add_fn(f.finish(body));
            let mut inputs = Vec::new();
            let w = t.bits();
            let counts = [0, 1, 2, w / 2, w - 2, w - 1, w, w + 1, 2 * w, 255, 1 << 31, u32::MAX];
            for i in &values {
                if op.is_shift() {
                    for k in counts {
                        inputs.push(vec![number(i, t), Value::int(i128::from(k), IntTy::U32)]);
                    }
                } else {
                    for j in &values {
                        inputs.push(vec![number(i, t), number(j, t)]);
                    }
                }
            }
            for _ in 0..32 {
                let i = dice.value(t);
                let j = if op.is_shift() {
                    BigInt::from(dice.next() % u64::from(w + 2))
                } else {
                    dice.value(t)
                };
                inputs.push(vec![number(&i, t), number(&j, right)]);
            }
            runs.push((id, inputs));
        }
        let ones: Vec<_> = values.iter().cloned().chain((0..32).map(|_| dice.value(t))).collect();
        let ones: Vec<_> = ones.iter().map(|x| vec![number(x, t)]).collect();
        for op in [UnOp::Neg, UnOp::BitNot] {
            if op == UnOp::Neg && !t.signed() {
                continue;
            }
            let mut f = FnBuilder::new(M, &format!("{op:?}").to_lowercase(), int(t));
            f.public();
            let x = f.param("x", int(t), ParamMode::Value);
            let r = f.temp(int(t));
            let id = b.add_fn(f.finish(vec![let_(r, un(op, copy(x))), ret_copy(r)]));
            runs.push((id, ones.clone()));
        }
        for v in &values {
            let mut f = FnBuilder::new(M, &format!("const{}", runs.len()), int(t));
            f.public();
            let id = b.add_fn(f.finish(vec![ret(cint_big(v, t))]));
            runs.push((id, vec![vec![]]));
        }
        lab.save(&format!("int_{t:?}"), &b.finish(), runs);
    }
}

fn ret_copy(r: LocalId) -> Stmt {
    ret(copy(r))
}

fn casts(lab: &Lab, dice: &mut Dice) {
    for from in IntTy::ALL_02 {
        let mut b = ProgramBuilder::new("full");
        let mut runs = Vec::new();
        for to in IntTy::ALL_02 {
            let mut xs = edges(from);
            for bound in [to.min_big(), to.max_big()] {
                for d in [-1, 0, 1] {
                    xs.push(&bound + d);
                }
            }
            for _ in 0..8 {
                xs.push(dice.value(from));
            }
            xs.retain(|x| from.contains_big(x));
            xs.sort();
            xs.dedup();
            for wrapping in [false, true] {
                let mut f = FnBuilder::new(M, &format!("cast{}", runs.len()), int(to));
                f.public();
                let x = f.param("x", int(from), ParamMode::Value);
                let r = f.temp(int(to));
                let make = if wrapping { cast_wrap } else { cast };
                let id = b.add_fn(f.finish(vec![let_(r, make(copy(x), to)), ret_copy(r)]));
                runs.push((id, xs.iter().map(|x| vec![number(x, from)]).collect()));
            }
        }
        lab.save(&format!("cast_{from:?}"), &b.finish(), runs);
    }
}

/// Integer patterns of every type, including both ends.
fn literals(lab: &Lab) {
    for t in IntTy::ALL_02 {
        let mut b = ProgramBuilder::new("full");
        let mut f = FnBuilder::new(M, "arm", byte());
        f.public();
        let x = f.param("x", int(t), ParamMode::Value);
        let mut keys: Vec<BigInt> = vec![t.min_big(), t.max_big(), BigInt::from(1), BigInt::from(-1)];
        keys.retain(|x| t.contains_big(x));
        keys.dedup();
        let mut arms: Vec<_> = keys
            .iter()
            .enumerate()
            .map(|(i, k)| (Pattern::Int(k.to_string()), vec![ret(cint(i as i128, IntTy::U8))]))
            .collect();
        arms.push((Pattern::Wildcard, vec![ret(cint(9, IntTy::U8))]));
        let id = b.add_fn(f.finish(vec![switch(copy(x), arms)]));
        let inputs = edges(t).iter().map(|x| vec![number(x, t)]).collect();
        lab.save(&format!("literal_{t:?}"), &b.finish(), vec![(id, inputs)]);
    }
}

fn equality(lab: &Lab) {
    let mut b = ProgramBuilder::new("full");
    let pair = b.add_struct(M, "Pair", &[("n", int(IntTy::I16)), ("b", Ty::Bool)], true);
    let color = b.add_enum(M, "Color", &["Red", "Green", "Blue"]);
    let shape = b.add_payload_enum(
        M,
        "Shape",
        &[("Dot", vec![]), ("Line", vec![int(IntTy::U128)]), ("Box", vec![byte(), maybe(byte())])],
    );
    let u = |n| Value::int(n, IntTy::U8);
    let i = |n, x| Value::Struct(pair, vec![Value::int(n, IntTy::I16), Value::Bool(x)]);
    let big = Value::int_big(IntTy::U128.max_big(), IntTy::U128);
    let table: Vec<(Ty, Vec<Value>)> = vec![
        (Ty::Unit, vec![Value::Unit]),
        (Ty::Bool, vec![Value::Bool(false), Value::Bool(true)]),
        (Ty::Struct(pair), vec![i(-1, true), i(-1, false), i(0, true)]),
        (Ty::Enum(color), (0..3).map(|k| Value::Enum(color, k)).collect()),
        (
            Ty::Enum(shape),
            vec![
                Value::variant(shape, 0, vec![]),
                Value::variant(shape, 1, vec![big]),
                Value::variant(shape, 1, vec![Value::int(0, IntTy::U128)]),
                Value::variant(shape, 2, vec![u(0), none()]),
                Value::variant(shape, 2, vec![u(0), some(u(0))]),
                Value::variant(shape, 2, vec![u(0), some(u(1))]),
            ],
        ),
        (maybe(byte()), vec![none(), some(u(0)), some(u(1))]),
        (maybe(maybe(byte())), vec![none(), some(none()), some(some(u(0)))]),
        (
            Ty::Array(Box::new(byte()), 2),
            vec![Value::Array(vec![u(0), u(1)]), Value::Array(vec![u(1), u(0)])],
        ),
        (Ty::Array(Box::new(byte()), 0), vec![Value::Array(vec![])]),
    ];
    let mut runs = Vec::new();
    for (t, values) in table {
        for op in [BinOp::Eq, BinOp::Ne] {
            let mut f = FnBuilder::new(M, &format!("cmp{}", runs.len()), Ty::Bool);
            f.public();
            let x = f.param("x", t.clone(), ParamMode::Value);
            let y = f.param("y", t.clone(), ParamMode::Value);
            let r = f.temp(Ty::Bool);
            let id = b.add_fn(f.finish(vec![let_(r, bin(op, copy(x), copy(y))), ret_copy(r)]));
            let mut inputs = Vec::new();
            for x in &values {
                for y in &values {
                    inputs.push(vec![x.clone(), y.clone()]);
                }
            }
            runs.push((id, inputs));
        }
    }
    lab.save("equality", &b.finish(), runs);
}

fn bind(k: u32, xs: Vec<Option<LocalId>>) -> Pattern {
    Pattern::Bind { variant: k, binds: xs }
}

fn options(lab: &Lab) {
    let ob = || maybe(owner(byte()));
    let u = |n| Value::int(n, IntTy::U8);
    lab.one(
        "option_make",
        ob(),
        |f| {
            let b = f.param("b", owner(byte()), ParamMode::Value);
            let keep = f.param("keep", Ty::Bool, ParamMode::Value);
            let (x, y) = (f.temp(ob()), f.temp(ob()));
            vec![if_(
                copy(keep),
                vec![let_(x, Rvalue::Some(mov(b))), ret(mov(x))],
                vec![drop_(pl(b)), let_(y, Rvalue::None), ret(mov(y))],
            )]
        },
        vec![vec![held(5), Value::Bool(true)], vec![held(6), Value::Bool(false)]],
    );
    let both = |n| vec![vec![some(held(n)), u(9)], vec![none(), u(9)]];
    lab.one(
        "option_take",
        byte(),
        |f| {
            let o = f.param("o", ob(), ParamMode::Value);
            let d = f.param("d", byte(), ParamMode::Value);
            let (x, v) = (f.temp(owner(byte())), f.temp(byte()));
            vec![switch(
                mov(o),
                vec![
                    (
                        bind(1, vec![Some(x)]),
                        vec![let_(v, Rvalue::Load(pl_deref(pl(x)))), drop_(pl(x)), ret(copy(v))],
                    ),
                    (Pattern::None, vec![ret(copy(d))]),
                ],
            )]
        },
        both(70),
    );
    lab.one(
        "option_unbox",
        byte(),
        |f| {
            let o = f.param("o", ob(), ParamMode::Value);
            let d = f.param("d", byte(), ParamMode::Value);
            let (x, v) = (f.temp(owner(byte())), f.temp(byte()));
            vec![switch(
                mov(o),
                vec![
                    (Pattern::None, vec![ret(copy(d))]),
                    (bind(1, vec![Some(x)]), vec![let_(v, unbox(x)), ret(copy(v))]),
                ],
            )]
        },
        both(71),
    );
    lab.one(
        "option_unbound",
        byte(),
        |f| {
            let o = f.param("o", ob(), ParamMode::Value);
            let d = f.param("d", byte(), ParamMode::Value);
            vec![switch(
                mov(o),
                vec![(bind(1, vec![None]), vec![ret(cint(1, IntTy::U8))]), (Pattern::None, vec![ret(copy(d))])],
            )]
        },
        both(72),
    );
    lab.one(
        "option_rest",
        byte(),
        |f| {
            let o = f.param("o", ob(), ParamMode::Value);
            let d = f.param("d", byte(), ParamMode::Value);
            vec![switch(
                mov(o),
                vec![(Pattern::None, vec![ret(cint(0, IntTy::U8))]), (Pattern::Wildcard, vec![ret(copy(d))])],
            )]
        },
        both(73),
    );
    lab.one(
        "option_copy",
        byte(),
        |f| {
            let o = f.param("o", maybe(byte()), ParamMode::Value);
            let (x, v) = (f.temp(byte()), f.temp(byte()));
            vec![switch(
                copy(o),
                vec![
                    (
                        Pattern::Some(Some(x)),
                        vec![let_(v, bin(BinOp::Add, copy(x), cint(1, IntTy::U8))), ret(copy(v))],
                    ),
                    (Pattern::None, vec![ret(cint(0, IntTy::U8))]),
                ],
            )]
        },
        [0, 1, 254, 255].map(|n| vec![some(u(n))]).into_iter().chain([vec![none()]]).collect(),
    );
    lab.one(
        "option_some_unbound",
        Ty::Bool,
        |f| {
            let o = f.param("o", maybe(byte()), ParamMode::Value);
            vec![switch(
                copy(o),
                vec![(Pattern::Some(None), vec![ret(cbool(true))]), (Pattern::None, vec![ret(cbool(false))])],
            )]
        },
        vec![vec![some(u(3))], vec![none()]],
    );
    lab.one(
        "option_twice",
        maybe(ob()),
        |f| {
            let o = f.param("o", maybe(ob()), ParamMode::Value);
            let x = f.temp(ob());
            let y = f.temp(owner(byte()));
            let (a, b) = (f.temp(ob()), f.temp(maybe(ob())));
            let (c, d) = (f.temp(maybe(ob())), f.temp(maybe(ob())));
            vec![switch(
                mov(o),
                vec![
                    (
                        bind(1, vec![Some(x)]),
                        vec![switch(
                            mov(x),
                            vec![
                                (
                                    bind(1, vec![Some(y)]),
                                    vec![let_(a, Rvalue::Some(mov(y))), let_(b, Rvalue::Some(mov(a))), ret(mov(b))],
                                ),
                                (Pattern::None, vec![let_(c, Rvalue::None), ret(mov(c))]),
                            ],
                        )],
                    ),
                    (Pattern::None, vec![let_(d, Rvalue::None), ret(mov(d))]),
                ],
            )]
        },
        vec![vec![some(some(held(8)))], vec![some(none())], vec![none()]],
    );
}

fn tags(lab: &Lab) {
    let ob = maybe(owner(byte()));
    lab.one(
        "option_tag",
        int(IntTy::U32),
        |f| {
            let o = f.param("o", ob, ParamMode::Value);
            let r = f.temp(int(IntTy::U32));
            vec![let_(r, tag(pl(o))), drop_(pl(o)), ret(copy(r))]
        },
        vec![vec![some(held(74))], vec![none()]],
    );
}

fn parcel(b: &mut ProgramBuilder) -> TypeId {
    b.add_payload_enum(
        M,
        "Parcel",
        &[
            ("Empty", vec![]),
            ("One", vec![owner(byte())]),
            ("Two", vec![owner(byte()), int(IntTy::I32), owner(byte())]),
        ],
    )
}

fn parcels(e: TypeId) -> Vec<Vec<Value>> {
    vec![
        vec![Value::variant(e, 0, vec![])],
        vec![Value::variant(e, 1, vec![held(31)])],
        vec![Value::variant(e, 2, vec![held(41), Value::int(-7, IntTy::I32), held(42)])],
    ]
}

fn enums(lab: &Lab) {
    let ob = || maybe(owner(byte()));
    for name in ["enum_pick", "enum_first", "enum_swap", "enum_tag", "enum_look", "enum_drop"] {
        let mut b = ProgramBuilder::new("full");
        let e = parcel(&mut b);
        let ret_ty = match name {
            "enum_swap" => Ty::Enum(e),
            "enum_tag" => int(IntTy::U32),
            "enum_look" => byte(),
            "enum_drop" => Ty::Unit,
            _ => ob(),
        };
        let body = |f: &mut FnBuilder| {
            let p = f.param("p", Ty::Enum(e), ParamMode::Value);
            let (x, y) = (f.temp(owner(byte())), f.temp(owner(byte())));
            let z = f.temp(owner(byte()));
            let n = f.temp(int(IntTy::I32));
            match name {
                "enum_pick" | "enum_first" => {
                    let (r, s, t) = (f.temp(ob()), f.temp(ob()), f.temp(ob()));
                    let slots = if name == "enum_pick" {
                        vec![None, Some(n), Some(y)]
                    } else {
                        vec![Some(y), None, None]
                    };
                    vec![switch(
                        mov(p),
                        vec![
                            (bind(0, vec![]), vec![let_(r, Rvalue::None), ret(mov(r))]),
                            (bind(1, vec![Some(x)]), vec![let_(s, Rvalue::Some(mov(x))), ret(mov(s))]),
                            (bind(2, slots), vec![let_(t, Rvalue::Some(mov(y))), ret(mov(t))]),
                        ],
                    )]
                }
                "enum_swap" => {
                    let (r, s, t) = (f.temp(Ty::Enum(e)), f.temp(Ty::Enum(e)), f.temp(Ty::Enum(e)));
                    let m = f.temp(int(IntTy::I32));
                    vec![switch(
                        mov(p),
                        vec![
                            (
                                bind(2, vec![Some(x), Some(n), Some(y)]),
                                vec![
                                    let_(m, un(UnOp::Neg, copy(n))),
                                    let_(t, variant(e, 2, vec![mov(y), copy(m), mov(x)])),
                                    ret(mov(t)),
                                ],
                            ),
                            (bind(1, vec![Some(z)]), vec![let_(s, variant(e, 1, vec![mov(z)])), ret(mov(s))]),
                            (Pattern::Wildcard, vec![let_(r, variant(e, 0, vec![])), ret(mov(r))]),
                        ],
                    )]
                }
                "enum_tag" => {
                    let r = f.temp(int(IntTy::U32));
                    vec![let_(r, tag(pl(p))), drop_(pl(p)), ret(copy(r))]
                }
                "enum_look" => {
                    let r = f.temp(byte());
                    vec![
                        variant_check(pl(p), 2),
                        let_(r, Rvalue::Load(pl_deref(pl_payload(pl(p), 2, 2)))),
                        drop_(pl(p)),
                        ret(copy(r)),
                    ]
                }
                _ => vec![drop_(pl(p)), ret_unit()],
            }
        };
        lab.with(name, b, ret_ty, body, parcels(e));
    }
    let mut b = ProgramBuilder::new("full");
    let e = parcel(&mut b);
    let inputs = parcels(e)
        .into_iter()
        .map(|mut v| vec![some(v.remove(0))])
        .chain([vec![none()]])
        .collect();
    lab.with(
        "enum_nested",
        b,
        int(IntTy::I32),
        |f| {
            let o = f.param("o", maybe(Ty::Enum(e)), ParamMode::Value);
            let p = f.temp(Ty::Enum(e));
            let n = f.temp(int(IntTy::I32));
            vec![switch(
                mov(o),
                vec![
                    (Pattern::None, vec![ret(cint(-1, IntTy::I32))]),
                    (
                        bind(1, vec![Some(p)]),
                        vec![switch(
                            mov(p),
                            vec![
                                (bind(2, vec![None, Some(n), None]), vec![ret(copy(n))]),
                                (Pattern::Wildcard, vec![ret(cint(0, IntTy::I32))]),
                            ],
                        )],
                    ),
                ],
            )]
        },
        inputs,
    );
    let mut b = ProgramBuilder::new("full");
    let c = b.add_enum(M, "Color", &["Red", "Green", "Blue"]);
    lab.with(
        "enum_plain",
        b,
        Ty::Enum(c),
        |f| {
            let x = f.param("x", Ty::Enum(c), ParamMode::Value);
            let (r, s, t) = (f.temp(Ty::Enum(c)), f.temp(Ty::Enum(c)), f.temp(Ty::Enum(c)));
            vec![switch(
                copy(x),
                vec![
                    (Pattern::Variant(1), vec![let_(r, variant(c, 2, vec![])), ret(copy(r))]),
                    (Pattern::Variant(0), vec![let_(s, variant(c, 1, vec![])), ret(copy(s))]),
                    (Pattern::Variant(2), vec![let_(t, variant(c, 0, vec![])), ret(copy(t))]),
                ],
            )]
        },
        (0..3).map(|k| vec![Value::Enum(c, k)]).collect(),
    );
    let mut b = ProgramBuilder::new("full");
    let p = b.add_payload_enum(
        M,
        "Reading",
        &[("Small", vec![byte()]), ("Wide", vec![int(IntTy::I64), Ty::Bool])],
    );
    let values = vec![
        vec![Value::variant(p, 0, vec![Value::int(200, IntTy::U8)])],
        vec![Value::variant(p, 1, vec![Value::int(-5, IntTy::I64), Value::Bool(true)])],
        vec![Value::variant(p, 1, vec![Value::int(IntTy::I64.max(), IntTy::I64), Value::Bool(false)])],
    ];
    lab.with(
        "payload_write",
        b,
        Ty::Enum(p),
        |f| {
            let x = f.param("x", Ty::Enum(p), ParamMode::Value);
            let l = f.local_mut("l", Ty::Enum(p));
            let (v, w) = (f.temp(int(IntTy::I64)), f.temp(int(IntTy::I64)));
            let at = pl_payload(pl(l), 1, 0);
            vec![
                let_(l, use_(copy(x))),
                variant_check(pl(l), 1),
                let_(v, Rvalue::Load(at.clone())),
                let_(w, bin(BinOp::Add, copy(v), cint(1, IntTy::I64))),
                assign(at, copy(w)),
                ret(copy(l)),
            ]
        },
        values,
    );
    let ob = maybe(owner(byte()));
    lab.one(
        "payload_refill",
        ob.clone(),
        |f| {
            let a = f.param("a", ob.clone(), ParamMode::Value);
            let b = f.param("b", owner(byte()), ParamMode::Value);
            let l = f.local_mut("l", ob);
            let at = pl_payload(pl(l), 1, 0);
            vec![
                let_(l, use_(mov(a))),
                variant_check(pl(l), 1),
                drop_(at.clone()),
                assign(at, mov(b)),
                ret(mov(l)),
            ]
        },
        vec![vec![some(held(20)), held(21)], vec![none(), held(22)]],
    );
    lab.one(
        "payload_option",
        byte(),
        |f| {
            let x = f.param("x", maybe(byte()), ParamMode::Value);
            let v = f.temp(byte());
            vec![variant_check(pl(x), 1), let_(v, Rvalue::Load(pl_payload(pl(x), 1, 0))), ret(copy(v))]
        },
        vec![vec![some(Value::int(17, IntTy::U8))], vec![none()]],
    );
}

fn aggregates(lab: &Lab) {
    let array = |n| Ty::Array(Box::new(owner(byte())), n);
    let size = |n| Value::int(n, IntTy::Usize);
    lab.one(
        "array_boxes",
        array(2),
        |f| {
            let a = f.param("a", owner(byte()), ParamMode::Value);
            let b = f.param("b", owner(byte()), ParamMode::Value);
            let r = f.temp(array(2));
            vec![let_(r, Rvalue::Array(vec![mov(b), mov(a)])), ret(mov(r))]
        },
        vec![vec![held(1), held(2)]],
    );
    lab.one(
        "repeat_box",
        array(1),
        |f| {
            let a = f.param("a", owner(byte()), ParamMode::Value);
            let r = f.temp(array(1));
            vec![let_(r, Rvalue::Repeat { elem: mov(a), len: 1 }), ret(mov(r))]
        },
        vec![vec![held(3)]],
    );
    for n in [0u32, 1, 5] {
        let t = Ty::Array(Box::new(int(IntTy::I8)), n);
        lab.one(
            &format!("repeat_{n}"),
            t.clone(),
            |f| {
                let a = f.param("a", int(IntTy::I8), ParamMode::Value);
                let r = f.temp(t);
                vec![let_(r, Rvalue::Repeat { elem: copy(a), len: n }), ret(copy(r))]
            },
            vec![vec![Value::int(-128, IntTy::I8)]],
        );
    }
    lab.one(
        "index_refill",
        array(3),
        |f| {
            let a = f.param("a", array(3), ParamMode::Value);
            let i = f.param("i", int(IntTy::Usize), ParamMode::Value);
            let b = f.param("b", owner(byte()), ParamMode::Value);
            let l = f.local_mut("l", array(3));
            let k = f.temp(int(IntTy::Usize));
            let at = pl_index(pl(l), k);
            vec![
                let_(l, use_(mov(a))),
                bounds_check(k, copy(i), pl(l)),
                drop_(at.clone()),
                assign(at, mov(b)),
                ret(mov(l)),
            ]
        },
        (0..5).map(|i| vec![Value::Array(vec![held(10), held(11), held(12)]), size(i), held(13)]).collect(),
    );
    lab.one(
        "deref_refill",
        owner(owner(byte())),
        |f| {
            let a = f.param("a", owner(owner(byte())), ParamMode::Value);
            let b = f.param("b", owner(byte()), ParamMode::Value);
            let l = f.local_mut("l", owner(owner(byte())));
            let at = pl_deref(pl(l));
            vec![let_(l, use_(mov(a))), drop_(at.clone()), assign(at, mov(b)), ret(mov(l))]
        },
        vec![vec![Value::Box(Box::new(held(20))), held(21)]],
    );
    let mut b = ProgramBuilder::new("full");
    let s = b.add_struct(M, "Slot", &[("o", maybe(owner(byte()))), ("n", byte())], false);
    let slot = |o, n| Value::Struct(s, vec![o, Value::int(n, IntTy::U8)]);
    lab.with(
        "field_refill",
        b,
        Ty::Struct(s),
        |f| {
            let a = f.param("a", Ty::Struct(s), ParamMode::Value);
            let x = f.param("x", owner(byte()), ParamMode::Value);
            let l = f.local_mut("l", Ty::Struct(s));
            let y = f.temp(maybe(owner(byte())));
            vec![
                let_(l, use_(mov(a))),
                drop_(pl_field(l, &[0])),
                let_(y, Rvalue::Some(mov(x))),
                assign(pl_field(l, &[0]), mov(y)),
                ret(mov(l)),
            ]
        },
        vec![vec![slot(none(), 4), held(30)], vec![slot(some(held(31)), 5), held(32)]],
    );
    let mut b = ProgramBuilder::new("full");
    let l = b.add_struct_02(M, "Key", &[("inner", owner(byte()))], false, true, None);
    lab.with(
        "linear_box",
        b,
        owner(byte()),
        |f| {
            let x = f.param("x", owner(byte()), ParamMode::Value);
            let (k, r) = (f.temp(Ty::Struct(l)), f.temp(owner(byte())));
            vec![
                let_(k, Rvalue::Struct { ty: l, fields: vec![mov(x)] }),
                let_(r, Rvalue::Unpack(mov(k))),
                ret(mov(r)),
            ]
        },
        vec![vec![held(50)]],
    );
    let mut b = ProgramBuilder::new("full");
    let l = b.add_struct_02(M, "Token", &[("n", int(IntTy::U64))], false, true, None);
    lab.with(
        "linear_word",
        b,
        int(IntTy::U64),
        |f| {
            let k = f.param("k", Ty::Struct(l), ParamMode::Value);
            let r = f.temp(int(IntTy::U64));
            vec![let_(r, Rvalue::Unpack(mov(k))), ret(copy(r))]
        },
        vec![vec![Value::Struct(l, vec![Value::int(IntTy::U64.max(), IntTy::U64)])]],
    );
}

fn coercions(lab: &Lab) {
    let refine = |b: &mut ProgramBuilder| {
        let small = s_bin(SpecBinOp::Lt, s_lift(s_self(byte())), s_int(10));
        b.add_refine(M, "Small", byte(), small)
    };
    let mut b = ProgramBuilder::new("full");
    let r = refine(&mut b);
    lab.with(
        "coerce_round",
        b,
        byte(),
        |f| {
            let x = f.param("x", byte(), ParamMode::Value);
            let (y, z) = (f.temp(Ty::Refined(r)), f.temp(byte()));
            vec![let_(y, Rvalue::Coerce(copy(x))), let_(z, Rvalue::Coerce(copy(y))), ret(copy(z))]
        },
        [0, 9].map(|n| vec![Value::int(n, IntTy::U8)]).into(),
    );
    let mut b = ProgramBuilder::new("full");
    let base = maybe(owner(byte()));
    let r = b.add_refine(M, "Held", base.clone(), s_bool(true));
    lab.with(
        "coerce_box",
        b,
        Ty::Refined(r),
        |f| {
            let x = f.param("x", base, ParamMode::Value);
            let y = f.temp(Ty::Refined(r));
            vec![let_(y, Rvalue::Coerce(mov(x))), ret(mov(y))]
        },
        vec![vec![some(held(6))], vec![none()]],
    );
}

fn control(lab: &Lab) {
    let byte_of = |n| Value::int(n, IntTy::U8);
    lab.one(
        "not",
        Ty::Bool,
        |f| {
            let x = f.param("x", Ty::Bool, ParamMode::Value);
            let r = f.temp(Ty::Bool);
            vec![let_(r, un(UnOp::Not, copy(x))), ret(copy(r))]
        },
        vec![vec![Value::Bool(false)], vec![Value::Bool(true)]],
    );
    lab.one(
        "stop",
        Ty::Unit,
        |f| {
            let x = f.param("x", Ty::Bool, ParamMode::Value);
            let u = f.temp(Ty::Unit);
            vec![switch(
                copy(x),
                vec![
                    (Pattern::Bool(true), vec![let_(u, use_(cunit())), unreachable()]),
                    (Pattern::Bool(false), vec![ret_unit()]),
                ],
            )]
        },
        vec![vec![Value::Bool(false)], vec![Value::Bool(true)]],
    );
    // A box is held in an `Option` when the division faults.
    lab.one(
        "fault_held",
        byte(),
        |f| {
            let b = f.param("b", owner(byte()), ParamMode::Value);
            let n = f.param("n", byte(), ParamMode::Value);
            let (o, q) = (f.temp(maybe(owner(byte()))), f.temp(byte()));
            vec![
                let_(o, Rvalue::Some(mov(b))),
                let_(q, bin(BinOp::Rem, cint(100, IntTy::U8), copy(n))),
                drop_(pl(o)),
                ret(copy(q)),
            ]
        },
        [0, 1, 7, 255].map(|n| vec![held(1), byte_of(n)]).into(),
    );
    let mut b = ProgramBuilder::new("full");
    let word = int(IntTy::U64);
    let mut f = FnBuilder::new(M, "ones", int(IntTy::U32));
    f.without_termination().public();
    let x = f.param("x", word.clone(), ParamMode::Value);
    let left = f.local_mut("left", word.clone());
    let count = f.local_mut("count", int(IntTy::U32));
    let more = f.temp(Ty::Bool);
    let (low, next) = (f.temp(word.clone()), f.temp(word));
    let (digit, sum) = (f.temp(int(IntTy::U32)), f.temp(int(IntTy::U32)));
    let ones = b.add_fn(f.finish(vec![
        let_(left, use_(copy(x))),
        let_(count, use_(cint(0, IntTy::U32))),
        while_(
            vec![let_(more, bin(BinOp::Ne, copy(left), cint(0, IntTy::U64)))],
            copy(more),
            vec![],
            vec![],
            vec![
                let_(low, bin(BinOp::BitAnd, copy(left), cint(1, IntTy::U64))),
                let_(digit, cast(copy(low), IntTy::U32)),
                let_(sum, bin(BinOp::Add, copy(count), copy(digit))),
                assign(pl(count), copy(sum)),
                let_(next, bin(BinOp::Shr, copy(left), cint(1, IntTy::U32))),
                assign(pl(left), copy(next)),
            ],
        ),
        ret(copy(count)),
    ]));
    let words = [0, 1, 0x8001, i128::from(u64::MAX), 0x5555_5555_5555_5555];
    let inputs: Vec<_> = words.iter().map(|n| vec![Value::int(*n, IntTy::U64)]).collect();
    lab.budgets("loop_bits", &b.finish(), vec![(ones, inputs)], &[0, 1, 2, 3, 4, 5, 6, 11, 12, 13, 14]);

    // The same bound slot is refilled by each iteration.
    let mut b = ProgramBuilder::new("full");
    let ob = maybe(owner(byte()));
    let mut f = FnBuilder::new(M, "carry", ob.clone());
    f.without_termination().public();
    let o = f.param("o", ob.clone(), ParamMode::Value);
    let n = f.param("n", byte(), ParamMode::Value);
    let cell = f.local_mut("cell", ob.clone());
    let left = f.local_mut("left", byte());
    let more = f.temp(Ty::Bool);
    let (x, y, z) = (f.temp(owner(byte())), f.temp(ob.clone()), f.temp(ob.clone()));
    let less = f.temp(byte());
    let carry = b.add_fn(f.finish(vec![
        let_(cell, use_(mov(o))),
        let_(left, use_(copy(n))),
        while_(
            vec![let_(more, bin(BinOp::Gt, copy(left), cint(0, IntTy::U8)))],
            copy(more),
            vec![],
            vec![],
            vec![
                let_(less, bin(BinOp::SubWrap, copy(left), cint(1, IntTy::U8))),
                assign(pl(left), copy(less)),
                switch(
                    mov(cell),
                    vec![
                        (
                            bind(1, vec![Some(x)]),
                            vec![let_(y, Rvalue::Some(mov(x))), assign(pl(cell), mov(y)), continue_(0)],
                        ),
                        (Pattern::None, vec![let_(z, Rvalue::None), assign(pl(cell), mov(z)), break_(0)]),
                    ],
                ),
            ],
        ),
        ret(mov(cell)),
    ]));
    let mut inputs = Vec::new();
    for n in [0, 1, 3, 40] {
        inputs.push(vec![some(held(60)), byte_of(n)]);
        inputs.push(vec![none(), byte_of(n)]);
    }
    lab.budgets("loop_boxes", &b.finish(), vec![(carry, inputs)], &[5, 8, 9, 10]);

    let mut b = ProgramBuilder::new("full");
    let t = int(IntTy::I32);
    let mut f = FnBuilder::new(M, "route", t.clone());
    f.without_termination().public();
    let n = f.param("n", t.clone(), ParamMode::Value);
    let at = f.local_mut("at", t.clone());
    let gate = f.temp(Ty::Bool);
    let (rest, down, half) = (f.temp(t.clone()), f.temp(t.clone()), f.temp(t));
    let route = b.add_fn(f.finish(vec![
        let_(at, use_(copy(n))),
        while_(
            vec![let_(gate, bin(BinOp::Ne, copy(at), cint(1, IntTy::I32)))],
            copy(gate),
            vec![],
            vec![],
            vec![
                let_(rest, bin(BinOp::Rem, copy(at), cint(4, IntTy::I32))),
                switch(
                    copy(rest),
                    vec![
                        (Pattern::Int("0".into()), vec![
                            let_(half, bin(BinOp::Div, copy(at), cint(2, IntTy::I32))),
                            assign(pl(at), copy(half)),
                            continue_(0),
                        ]),
                        (Pattern::Int("-3".into()), vec![break_(0)]),
                        (Pattern::Wildcard, vec![]),
                    ],
                ),
                let_(down, bin(BinOp::Sub, copy(at), cint(1, IntTy::I32))),
                assign(pl(at), copy(down)),
            ],
        ),
        ret(copy(at)),
    ]));
    let inputs = [1, 2, 3, 4, 40, 1023, -1, -3, -8, -16]
        .map(|n| vec![Value::int(n, IntTy::I32)])
        .into();
    lab.save("loop_routes", &b.finish(), vec![(route, inputs)]);
}

/// Programs that must not reach the interpreter.
fn refused(lab: &Lab) {
    let ob = || maybe(owner(byte()));
    let u = |n| Value::int(n, IntTy::U8);
    let ok_byte = |f: &mut FnBuilder, rv: Rvalue| {
        let r = f.temp(byte());
        vec![let_(r, rv), ret(copy(r))]
    };
    let two = || vec![vec![u(3), u(2)]];
    lab.one("no_neg", byte(), |f| {
        let x = f.param("x", byte(), ParamMode::Value);
        ok_byte(f, un(UnOp::Neg, copy(x)))
    }, vec![vec![u(3)], vec![u(0)]]);
    lab.one("no_not", byte(), |f| {
        let x = f.param("x", byte(), ParamMode::Value);
        ok_byte(f, un(UnOp::Not, copy(x)))
    }, vec![vec![u(3)]]);
    lab.one("no_shift", byte(), |f| {
        let x = f.param("x", byte(), ParamMode::Value);
        let y = f.param("y", byte(), ParamMode::Value);
        ok_byte(f, bin(BinOp::Shl, copy(x), copy(y)))
    }, two());
    lab.one("no_mixed", byte(), |f| {
        let x = f.param("x", byte(), ParamMode::Value);
        let y = f.param("y", int(IntTy::I8), ParamMode::Value);
        ok_byte(f, bin(BinOp::Add, copy(x), copy(y)))
    }, vec![vec![u(3), Value::int(2, IntTy::I8)]]);
    lab.one("no_order", Ty::Bool, |f| {
        let x = f.param("x", Ty::Bool, ParamMode::Value);
        let r = f.temp(Ty::Bool);
        vec![let_(r, bin(BinOp::Lt, copy(x), cbool(true))), ret(copy(r))]
    }, vec![vec![Value::Bool(false)]]);
    lab.one("no_cast", byte(), |f| {
        let x = f.param("x", Ty::Bool, ParamMode::Value);
        ok_byte(f, cast(copy(x), IntTy::U8))
    }, vec![vec![Value::Bool(true)]]);
    lab.one("no_copy", ob(), |f| {
        let x = f.param("x", ob(), ParamMode::Value);
        let r = f.temp(ob());
        vec![let_(r, use_(copy(x))), drop_(pl(x)), ret(mov(r))]
    }, vec![vec![some(held(1))], vec![none()]]);
    lab.one("no_move", byte(), |f| {
        let x = f.param("x", byte(), ParamMode::Value);
        ok_byte(f, use_(mov(x)))
    }, vec![vec![u(1)]]);
    lab.one("no_twice", ob(), |f| {
        let x = f.param("x", ob(), ParamMode::Value);
        let r = f.temp(ob());
        let y = f.temp(owner(byte()));
        vec![
            switch(mov(x), vec![
                (bind(1, vec![Some(y)]), vec![drop_(pl(y))]),
                (Pattern::None, vec![]),
            ]),
            let_(r, use_(mov(x))),
            ret(mov(r)),
        ]
    }, vec![vec![some(held(1))], vec![none()]]);
    lab.one("no_leak", Ty::Unit, |f| {
        let x = f.param("x", ob(), ParamMode::Value);
        let y = f.temp(owner(byte()));
        vec![
            switch(mov(x), vec![(bind(1, vec![Some(y)]), vec![]), (Pattern::None, vec![])]),
            ret_unit(),
        ]
    }, vec![vec![some(held(1))], vec![none()]]);
    lab.one("no_arity", Ty::Unit, |f| {
        let x = f.param("x", ob(), ParamMode::Value);
        vec![
            switch(mov(x), vec![(bind(1, vec![]), vec![]), (Pattern::None, vec![])]),
            ret_unit(),
        ]
    }, vec![vec![some(held(1))], vec![none()]]);
    lab.one("no_cover", Ty::Unit, |f| {
        let x = f.param("x", ob(), ParamMode::Value);
        vec![switch(mov(x), vec![(bind(1, vec![None]), vec![])]), ret_unit()]
    }, vec![vec![some(held(1))], vec![none()]]);
    lab.one("no_kind", Ty::Unit, |f| {
        let x = f.param("x", byte(), ParamMode::Value);
        vec![switch(copy(x), vec![(Pattern::Bool(true), vec![]), (Pattern::Wildcard, vec![])]), ret_unit()]
    }, vec![vec![u(1)]]);
    lab.one("no_repeat", Ty::Array(Box::new(owner(byte())), 2), |f| {
        let x = f.param("x", owner(byte()), ParamMode::Value);
        let r = f.temp(Ty::Array(Box::new(owner(byte())), 2));
        vec![let_(r, Rvalue::Repeat { elem: mov(x), len: 2 }), ret(mov(r))]
    }, vec![vec![held(1)]]);
    lab.one("no_coerce", byte(), |f| {
        let x = f.param("x", byte(), ParamMode::Value);
        ok_byte(f, Rvalue::Coerce(copy(x)))
    }, vec![vec![u(1)]]);
    lab.one("no_check", byte(), |f| {
        let x = f.param("x", maybe(byte()), ParamMode::Value);
        ok_byte(f, Rvalue::Load(pl_payload(pl(x), 1, 0)))
    }, vec![vec![some(u(1))], vec![none()]]);
    lab.one("no_literal", byte(), |_| {
        vec![ret(Operand::Const(ConstVal::Int { value: "256".into(), ty: IntTy::U8 }))]
    }, vec![vec![]]);
    for (name, text) in [("no_plus", "+5"), ("no_gap", "1_0"), ("no_pad", "007"), ("no_minus", "-0")] {
        lab.one(name, byte(), |f| {
            let x = f.param("x", byte(), ParamMode::Value);
            vec![switch(copy(x), vec![
                (Pattern::Int(text.into()), vec![ret(cint(1, IntTy::U8))]),
                (Pattern::Wildcard, vec![ret(cint(0, IntTy::U8))]),
            ])]
        }, [0, 5, 7, 10].map(|n| vec![u(n)]).into());
    }
    lab.one("no_tag", int(IntTy::U32), |f| {
        let x = f.param("x", byte(), ParamMode::Value);
        let r = f.temp(int(IntTy::U32));
        vec![let_(r, tag(pl(x))), ret(copy(r))]
    }, vec![vec![u(1)]]);
    let mut b = ProgramBuilder::new("full");
    let s = b.add_struct(M, "Plain", &[("inner", owner(byte()))], false);
    lab.with("no_unpack", b, owner(byte()), |f| {
        let x = f.param("x", Ty::Struct(s), ParamMode::Value);
        let r = f.temp(owner(byte()));
        vec![let_(r, Rvalue::Unpack(mov(x))), ret(mov(r))]
    }, vec![vec![Value::Struct(s, vec![held(1)])]]);
    let mut b = ProgramBuilder::new("full");
    let l = b.add_struct_02(M, "Key", &[("inner", owner(byte()))], false, true, None);
    lab.with("no_forget", b, Ty::Unit, |f| {
        let x = f.param("x", Ty::Struct(l), ParamMode::Value);
        vec![drop_(pl(x)), ret_unit()]
    }, vec![vec![Value::Struct(l, vec![held(1)])]]);
    let mut b = ProgramBuilder::new("full");
    let e = parcel(&mut b);
    lab.with("no_variant", b, Ty::Enum(e), |f| {
        let r = f.temp(Ty::Enum(e));
        vec![let_(r, variant(e, 3, vec![])), ret(mov(r))]
    }, vec![vec![]]);
}

fn main() {
    let args = env::args_os().nth(1).unwrap();
    let lab = Lab { folder: Path::new(&args) };
    let mut dice = Dice(20_261_222);
    arithmetic(&lab, &mut dice);
    casts(&lab, &mut dice);
    literals(&lab);
    equality(&lab);
    options(&lab);
    tags(&lab);
    enums(&lab);
    aggregates(&lab);
    coercions(&lab);
    control(&lab);
    refused(&lab);
}
