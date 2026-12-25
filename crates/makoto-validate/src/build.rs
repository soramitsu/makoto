//! A small builder API for constructing Makoto Core by hand (`kotowari/03-core.md`).
//!
//! It exists for tests and shared fixtures while no front end produces Core: it allocates
//! locals and bound variables, numbers sites densely in pre-order (ch. 03 §3.1) when an item
//! is finished, and provides typed helpers for specification expressions. Every node it
//! creates carries [`Span::DUMMY`].
//!
//! The builder is a programmer's tool, not a checker: misuse that it can detect cheaply (a
//! parameter declared after a local, a reserved item never defined, an out-of-range integer
//! constant) panics; everything else is left to [`crate::validate`], which every test should
//! run on the finished [`Program`].
//!
//! ```
//! use makoto_core::*;
//! use makoto_validate::build::*;
//!
//! let mut pb = ProgramBuilder::new("demo");
//! let mut f = FnBuilder::new("main", "add1", Ty::Int(IntTy::U8));
//! let x = f.param("x", Ty::Int(IntTy::U8), ParamMode::Value);
//! f.requires(s_lt(s_lift(f.var(x)), s_int(255)));
//! f.ensures(s_eq(s_lift(f.result()), s_add(s_lift(f.var(x)), s_int(1))));
//! let t = f.temp(Ty::Int(IntTy::U8));
//! let add1 = pb.add_fn(f.finish(vec![
//!     let_(t, bin(BinOp::Add, copy(x), cint(1, IntTy::U8))),
//!     ret(copy(t)),
//! ]));
//! let main = FnBuilder::new("main", "main", Ty::Unit).finish(vec![ret_unit()]);
//! let main = pb.add_fn(main);
//! pb.set_entry(main);
//! let program = pb.finish();
//! makoto_validate::validate(&program).unwrap();
//! # let _ = add1;
//! ```

use makoto_base::Span;
use makoto_core::*;
use std::collections::BTreeMap;
use std::ops::{Deref, DerefMut};

/// The reserved Core module of the console intrinsic records (`kotowari/03-core.md` §5,
/// `Program::fns`).
pub const INTRINSIC_MODULE: &str = "@builtin";

/// The fixed output intrinsics in [`Intrinsic`] declaration order: `Program::fns[k]` is the record of
/// `INTRINSICS[k]`.
pub const INTRINSICS: [Intrinsic; 5] =
    [Intrinsic::PrintInt, Intrinsic::PrintUint, Intrinsic::PrintBool, Intrinsic::PrintStr, Intrinsic::Println];

/// The fixed index of an output intrinsic.
///
/// # Panics
///
/// Input has a program-specific index. Allocate its record using
/// `builder.add_fn(intrinsic_func(Intrinsic::ReadByte))` and use the returned ID.
pub fn intrinsic_id(i: Intrinsic) -> FnId {
    FnId(INTRINSICS.iter().position(|x| *x == i).expect("input has a program-specific index") as u32)
}

/// The source name of a console intrinsic (`kotowari/01-language.md` §6.4).
pub fn intrinsic_name(i: Intrinsic) -> &'static str {
    match i {
        Intrinsic::PrintInt => "print_int",
        Intrinsic::PrintUint => "print_uint",
        Intrinsic::PrintBigInt => "print_bigint",
        Intrinsic::PrintBigUint => "print_biguint",
        Intrinsic::PrintBool => "print_bool",
        Intrinsic::PrintStr => "print_str",
        Intrinsic::Println => "println",
        Intrinsic::ReadByte => "read_byte",
        Intrinsic::PrintBytes => "print_bytes",
        Intrinsic::EprintBytes => "eprint_bytes",
        Intrinsic::Host(op) => op.name(),
        Intrinsic::Heap(op) => op.name(),
        Intrinsic::Sync(op) => op.name(),
    }
}

/// The exact `Func` record of a console intrinsic (`Program::fns`): module `@builtin`, its
/// source name, `public`, not a test, `Span::DUMMY`, effect `io`, no clauses, no body, and one
/// by-value parameter `x` of the printed type as local 0 for the typed print operations.
///
/// [0.2] `print_bytes` and `eprint_bytes` get one `Ref` parameter `x` of referent type
/// `[u8]`. A record of a 0.2 host operation has the shape of the 0.1 host records (effect
/// `io`, no clauses); its 0.2 effect and contract are added by later lanes.
///
/// [0.2] A `Sync` operation without type parameters (`task_yield`, `task_park`,
/// `task_unpark`, `task_current`, `runtime_workers`) has exactly one record, the one
/// [`intrinsic_record`] builds for it.
///
/// # Panics
///
/// For a `Heap` intrinsic or a `Sync` intrinsic with a type parameter: those are families with
/// one record per instantiation. Build it with [`intrinsic_record`] at the type arguments.
pub fn intrinsic_func(i: Intrinsic) -> Func {
    let param = match i {
        Intrinsic::PrintInt => Some((ParamMode::Value, Ty::Int(IntTy::I64))),
        Intrinsic::PrintUint => Some((ParamMode::Value, Ty::Int(IntTy::U64))),
        Intrinsic::PrintBigInt => Some((ParamMode::Value, Ty::BigInt)),
        Intrinsic::PrintBigUint => Some((ParamMode::Value, Ty::BigUint)),
        Intrinsic::PrintBool => Some((ParamMode::Value, Ty::Bool)),
        Intrinsic::PrintBytes | Intrinsic::EprintBytes => Some((ParamMode::Ref, Ty::Slice(Box::new(Ty::Int(IntTy::U8))))),
        Intrinsic::PrintStr | Intrinsic::Println | Intrinsic::ReadByte | Intrinsic::Host(_) => None,
        Intrinsic::Sync(op) if op.type_params() == 0 => {
            let parts = record_parts(i, &[], &|name, _| name.to_string());
            return record_func(i, parts.expect("an operation without type parameters fits no type arguments"));
        }
        Intrinsic::Heap(_) | Intrinsic::Sync(_) => {
            panic!("intrinsic_func({i:?}): a family with one record per instantiation; use intrinsic_record with its type arguments")
        }
    };
    let mut locals = Vec::new();
    let mut params = Vec::new();
    if let Some((mode, ty)) = param {
        locals.push(LocalDecl {
            origin: LocalOrigin::Source { name: "x".into(), shadow: 0 },
            ty,
            ghost: false,
            mutable: false,
            span: Span::DUMMY,
        });
        params.push(Param { local: LocalId(0), mode });
    }
    if let Intrinsic::Host(op) = i {
        for (k, kind) in op.params().iter().enumerate() {
            let (mode, ty) = kind.formal();
            locals.push(LocalDecl { origin: LocalOrigin::Source { name: format!("arg{k}"), shadow: 0 },
                ty, ghost: false, mutable: false, span: Span::DUMMY });
            params.push(Param { local: LocalId(k as u32), mode });
        }
    }
    Func {
        name: QName::new(INTRINSIC_MODULE, intrinsic_name(i)),
        public: true,
        test: false,
        inline_always: false,
        clear_registers: false,
        contract_cases: Vec::new(),
        params,
        ret: i.return_type().expect("a monomorphic intrinsic"),
        locals,
        requires: Vec::new(),
        ensures: Vec::new(),
        decreases: Vec::new(),
        effects: vec![Effect::Io],
        body: None,
        intrinsic: Some(i),
        trait_contract: None,
        partial: false,
        span: Span::DUMMY,
    }
}

/// [0.2] The `Func` record of an intrinsic at the type arguments `args`, without its contract
/// (`kotowari/03-core.md` §6.2): module `@builtin`, public, not a test, `Span::DUMMY`, no body,
/// no clauses, not partial.
///
/// - `Heap` and `Sync` families: the record of one instantiation, named `<op><T,…>`
///   ([`makoto_core::names::instance_name_of`]), with the parameters of
///   [`HeapOp::signature`] / [`SyncOp::signature`] (locals `0..n`, origin
///   `Source { name, shadow: 0 }` with the schema's parameter names) and the family's effect.
/// - `Host`: the 0.2 form of a host record, which is charged to the operation's effect of
///   ch. 01 §8.11 (none for `os_wipe` and the crypto operations) instead of `io`. Parameters are
///   named `arg0`, `arg1`, … as in the 0.1 form. `args` must be empty.
/// - the console records: [`intrinsic_func`]; `args` must be empty.
///
/// The front end adds the trusted contract from `std::intrinsics` as clauses with origin
/// [`ClauseOrigin::Intrinsic`]. `None` when `args` does not fit the operation.
pub fn intrinsic_record(p: &Program, i: Intrinsic, args: &[Ty]) -> Option<Func> {
    match i {
        Intrinsic::Heap(_) | Intrinsic::Sync(_) | Intrinsic::Host(_) => {
            record_parts(i, args, &|name, args| names::instance_name_of(p, name, args)).map(|parts| record_func(i, parts))
        }
        Intrinsic::PrintInt
        | Intrinsic::PrintUint
        | Intrinsic::PrintBigInt
        | Intrinsic::PrintBigUint
        | Intrinsic::PrintBool
        | Intrinsic::PrintStr
        | Intrinsic::Println
        | Intrinsic::ReadByte
        | Intrinsic::PrintBytes
        | Intrinsic::EprintBytes => args.is_empty().then(|| intrinsic_func(i)),
    }
}

/// The name, formals (name, mode, type), result and effects of a record.
type RecordParts = (String, Vec<(String, ParamMode, Ty)>, Ty, Vec<Effect>);

/// The parts of the 0.2 record of a `Heap`, `Sync` or `Host` intrinsic at `args`; `None` when
/// `args` does not fit or `i` is a console intrinsic. `name_of` names an instantiation from the
/// operation's source name and the type arguments.
fn record_parts(i: Intrinsic, args: &[Ty], name_of: &dyn Fn(&str, &[Ty]) -> String) -> Option<RecordParts> {
    let formals = |params: Vec<makoto_core::IntrinsicParam>| -> Vec<(String, ParamMode, Ty)> {
        params.into_iter().map(|x| (x.name.to_string(), x.mode, x.ty)).collect()
    };
    match i {
        Intrinsic::Heap(op) => {
            let sig = op.signature(args)?;
            Some((name_of(op.name(), args), formals(sig.params), sig.ret, op.effect().into_iter().collect()))
        }
        Intrinsic::Sync(op) => {
            let sig = op.signature(args)?;
            Some((name_of(op.name(), args), formals(sig.params), sig.ret, op.effect().into_iter().collect()))
        }
        Intrinsic::Host(op) => {
            if !args.is_empty() {
                return None;
            }
            let params = op
                .params()
                .iter()
                .enumerate()
                .map(|(k, kind)| {
                    let (mode, ty) = kind.formal();
                    (format!("arg{k}"), mode, ty)
                })
                .collect();
            Some((op.name().to_string(), params, op.return_type(), op.effect().into_iter().collect()))
        }
        Intrinsic::PrintInt
        | Intrinsic::PrintUint
        | Intrinsic::PrintBigInt
        | Intrinsic::PrintBigUint
        | Intrinsic::PrintBool
        | Intrinsic::PrintStr
        | Intrinsic::Println
        | Intrinsic::ReadByte
        | Intrinsic::PrintBytes
        | Intrinsic::EprintBytes => None,
    }
}

/// The bodiless `Func` record with the given parts (locals `0..n` are the formals).
fn record_func(i: Intrinsic, (name, sig_params, ret, effects): RecordParts) -> Func {
    let locals = sig_params
        .iter()
        .map(|(n, _, ty)| LocalDecl {
            origin: LocalOrigin::Source { name: n.clone(), shadow: 0 },
            ty: ty.clone(),
            ghost: false,
            mutable: false,
            span: Span::DUMMY,
        })
        .collect();
    let params = sig_params.iter().enumerate().map(|(k, (_, mode, _))| Param { local: LocalId(k as u32), mode: *mode }).collect();
    Func {
        name: QName::new(INTRINSIC_MODULE, name),
        public: true,
        test: false,
        inline_always: false,
        clear_registers: false,
        contract_cases: Vec::new(),
        params,
        ret,
        locals,
        requires: Vec::new(),
        ensures: Vec::new(),
        decreases: Vec::new(),
        effects,
        body: None,
        intrinsic: Some(i),
        trait_contract: None,
        partial: false,
        span: Span::DUMMY,
    }
}

// ---------------------------------------------------------------------------------------------
// Program

/// Accumulates the item tables of a [`Program`].
pub struct ProgramBuilder {
    program: Program,
    reserved_fns: Vec<bool>,
    reserved_spec_fns: Vec<bool>,
    reserved_lemmas: Vec<bool>,
    examples_per_module: BTreeMap<String, u32>,
}

impl ProgramBuilder {
    /// A program with one source file, `src/main.mkt`, the five intrinsic records as
    /// `fns[0..5]` (see [`intrinsic_id`]), and no other items.
    pub fn new(package: &str) -> Self {
        let mut pb = ProgramBuilder {
            program: Program {
                package: package.to_string(),
                files: vec!["src/main.mkt".to_string()],
                types: Vec::new(),
                consts: Vec::new(),
                spec_fns: Vec::new(),
                lemmas: Vec::new(),
                fns: Vec::new(),
                examples: Vec::new(),
                entry: None,
            },
            reserved_fns: Vec::new(),
            reserved_spec_fns: Vec::new(),
            reserved_lemmas: Vec::new(),
            examples_per_module: BTreeMap::new(),
        };
        for i in INTRINSICS {
            pb.add_fn(intrinsic_func(i));
        }
        pb
    }

    /// The program built so far (for type lookups while building).
    pub fn program(&self) -> &Program {
        &self.program
    }

    pub fn add_file(&mut self, path: &str) -> makoto_base::FileId {
        self.program.files.push(path.to_string());
        makoto_base::FileId(self.program.files.len() as u32 - 1)
    }

    pub fn add_struct(&mut self, module: &str, name: &str, fields: &[(&str, Ty)], copy: bool) -> TypeId {
        self.program.types.push(TypeDef::Struct(StructDef {
            name: QName::new(module, name),
            fields: fields
                .iter()
                .map(|(n, t)| FieldDef { name: n.to_string(), ty: t.clone() })
                .collect(),
            copy,
            linear: false,
            origin: None,
            span: Span::DUMMY,
        }));
        TypeId(self.program.types.len() as u32 - 1)
    }

    pub fn add_enum(&mut self, module: &str, name: &str, variants: &[&str]) -> TypeId {
        self.program.types.push(TypeDef::Enum(EnumDef {
            name: QName::new(module, name),
            variants: variants.iter().map(|v| v.to_string()).collect(),
            payloads: Vec::new(),
            origin: None,
            span: Span::DUMMY,
        }));
        TypeId(self.program.types.len() as u32 - 1)
    }

    /// [0.2] A struct with the 0.2 attributes: `#[linear]` and the construct it was generated
    /// from (`origin`).
    pub fn add_struct_02(
        &mut self,
        module: &str,
        name: &str,
        fields: &[(&str, Ty)],
        copy: bool,
        linear: bool,
        origin: Option<TypeOrigin>,
    ) -> TypeId {
        let id = self.add_struct(module, name, fields, copy);
        if let TypeDef::Struct(s) = &mut self.program.types[id.index()] {
            s.linear = linear;
            s.origin = origin;
        }
        id
    }

    /// [0.2] An enum whose variants may carry payloads: one `(name, field types)` per variant.
    /// `payloads` is stored empty when every variant is fieldless (the canonical form).
    pub fn add_payload_enum(&mut self, module: &str, name: &str, variants: &[(&str, Vec<Ty>)]) -> TypeId {
        let payloads: Vec<Vec<Ty>> = variants.iter().map(|(_, p)| p.clone()).collect();
        let all_empty = payloads.iter().all(Vec::is_empty);
        self.program.types.push(TypeDef::Enum(EnumDef {
            name: QName::new(module, name),
            variants: variants.iter().map(|(v, _)| v.to_string()).collect(),
            payloads: if all_empty { Vec::new() } else { payloads },
            origin: None,
            span: Span::DUMMY,
        }));
        TypeId(self.program.types.len() as u32 - 1)
    }

    /// [0.2] Append the contract-free record of an intrinsic instantiation
    /// ([`intrinsic_record`]) and return its index. Records of the polymorphic families and of
    /// 0.2 host operations follow the user functions, ordered by name (ch. 03 §6.2): add them
    /// last, in that order.
    ///
    /// # Panics
    ///
    /// When `args` does not fit the operation.
    pub fn add_intrinsic_record(&mut self, i: Intrinsic, args: &[Ty]) -> FnId {
        let f = intrinsic_record(&self.program, i, args).expect("type arguments fit the intrinsic");
        self.add_fn(f)
    }

    /// `type name = base where pred;` — build `pred` over [`s_self`]`(base)`.
    pub fn add_refine(&mut self, module: &str, name: &str, base: Ty, pred: Spec) -> TypeId {
        self.program.types.push(TypeDef::Refine(RefineDef {
            name: QName::new(module, name),
            base,
            pred,
            span: Span::DUMMY,
        }));
        TypeId(self.program.types.len() as u32 - 1)
    }

    pub fn add_const(&mut self, module: &str, name: &str, ty: Ty, value: Spec) -> usize {
        self.program.consts.push(ConstDef {
            name: QName::new(module, name),
            ty,
            value,
            public: false,
            span: Span::DUMMY,
        });
        self.program.consts.len() - 1
    }

    /// Reserve the index of a function that is defined later with [`Self::define_fn`]
    /// (needed for self-recursion and for forward references).
    pub fn reserve_fn(&mut self) -> FnId {
        self.program.fns.push(placeholder_func());
        self.reserved_fns.push(true);
        FnId(self.program.fns.len() as u32 - 1)
    }

    pub fn define_fn(&mut self, id: FnId, f: Func) {
        assert!(self.reserved_fns[id.index()], "function {} was not reserved", id.0);
        self.program.fns[id.index()] = f;
        self.reserved_fns[id.index()] = false;
    }

    pub fn add_fn(&mut self, f: Func) -> FnId {
        self.program.fns.push(f);
        self.reserved_fns.push(false);
        FnId(self.program.fns.len() as u32 - 1)
    }

    /// Look up a console operation in the current program.
    ///
    /// # Panics
    ///
    /// The five output records are always present. Add the optional input record
    /// with [`Self::add_fn`] and [`intrinsic_func`] before looking it up.
    pub fn intrinsic(&self, i: Intrinsic) -> FnId {
        let index = self.program.fns.iter().position(|f| f.intrinsic == Some(i));
        FnId(index.expect("intrinsic has not been added to this program") as u32)
    }

    pub fn reserve_spec_fn(&mut self) -> SpecFnId {
        self.program.spec_fns.push(placeholder_spec_fn());
        self.reserved_spec_fns.push(true);
        SpecFnId(self.program.spec_fns.len() as u32 - 1)
    }

    pub fn define_spec_fn(&mut self, id: SpecFnId, f: SpecFn) {
        assert!(self.reserved_spec_fns[id.index()], "spec function {} was not reserved", id.0);
        self.program.spec_fns[id.index()] = f;
        self.reserved_spec_fns[id.index()] = false;
    }

    pub fn add_spec_fn(&mut self, f: SpecFn) -> SpecFnId {
        self.program.spec_fns.push(f);
        self.reserved_spec_fns.push(false);
        SpecFnId(self.program.spec_fns.len() as u32 - 1)
    }

    pub fn reserve_lemma(&mut self) -> LemmaId {
        self.program.lemmas.push(placeholder_lemma());
        self.reserved_lemmas.push(true);
        LemmaId(self.program.lemmas.len() as u32 - 1)
    }

    pub fn define_lemma(&mut self, id: LemmaId, l: Lemma) {
        assert!(self.reserved_lemmas[id.index()], "lemma {} was not reserved", id.0);
        self.program.lemmas[id.index()] = l;
        self.reserved_lemmas[id.index()] = false;
    }

    pub fn add_lemma(&mut self, l: Lemma) -> LemmaId {
        self.program.lemmas.push(l);
        self.reserved_lemmas.push(false);
        LemmaId(self.program.lemmas.len() as u32 - 1)
    }

    /// `example callee(args) == outcome;` (`positive`) or `!= outcome;`. The example is named
    /// `module::@example<k>`, `k` counting this module's examples from 1.
    pub fn add_example(
        &mut self,
        module: &str,
        callee: FnId,
        args: Vec<ExampleArg>,
        outcome: Option<Spec>,
        positive: bool,
    ) -> usize {
        let k = self.examples_per_module.entry(module.to_string()).or_insert(0);
        *k += 1;
        self.program.examples.push(Example {
            name: QName::new(module, format!("@example{k}")),
            callee,
            args,
            outcome,
            positive,
            span: Span::DUMMY,
        });
        self.program.examples.len() - 1
    }

    pub fn set_entry(&mut self, f: FnId) {
        self.program.entry = Some(f);
    }

    /// The finished program. Panics if a reserved item was never defined.
    pub fn finish(self) -> Program {
        for (i, r) in self.reserved_fns.iter().enumerate() {
            assert!(!r, "function {i} was reserved but never defined");
        }
        for (i, r) in self.reserved_spec_fns.iter().enumerate() {
            assert!(!r, "spec function {i} was reserved but never defined");
        }
        for (i, r) in self.reserved_lemmas.iter().enumerate() {
            assert!(!r, "lemma {i} was reserved but never defined");
        }
        self.program
    }
}

fn placeholder_func() -> Func {
    Func {
        name: QName::new("", ""),
        public: false,
        test: false,
        inline_always: false,
        clear_registers: false,
        contract_cases: Vec::new(),
        params: Vec::new(),
        ret: Ty::Unit,
        locals: Vec::new(),
        requires: Vec::new(),
        ensures: Vec::new(),
        decreases: Vec::new(),
        effects: Vec::new(),
        body: None,
        intrinsic: None,
        trait_contract: None,
        partial: false,
        span: Span::DUMMY,
    }
}

fn placeholder_spec_fn() -> SpecFn {
    SpecFn {
        name: QName::new("", ""),
        params: Vec::new(),
        locals: Vec::new(),
        ret: Ty::Unit,
        requires: Vec::new(),
        decreases: Vec::new(),
        body: s_unit(),
        recursive: false,
        sealed: false,
        public: false,
        span: Span::DUMMY,
    }
}

fn placeholder_lemma() -> Lemma {
    Lemma {
        name: QName::new("", ""),
        params: Vec::new(),
        locals: Vec::new(),
        requires: Vec::new(),
        ensures: Vec::new(),
        decreases: Vec::new(),
        body: None,
        public: false,
        span: Span::DUMMY,
    }
}

/// The index of the function named `module::name`, if any.
pub fn find_fn(p: &Program, module: &str, name: &str) -> Option<FnId> {
    p.fns
        .iter()
        .position(|f| f.name.module == module && f.name.name == name)
        .map(|i| FnId(i as u32))
}

/// The index of the spec function named `module::name`, if any.
pub fn find_spec_fn(p: &Program, module: &str, name: &str) -> Option<SpecFnId> {
    p.spec_fns
        .iter()
        .position(|f| f.name.module == module && f.name.name == name)
        .map(|i| SpecFnId(i as u32))
}

// ---------------------------------------------------------------------------------------------
// Locals and bound variables, shared by the item builders

/// The locals table of an item under construction, and its bound-variable counter.
#[derive(Clone, Debug, Default)]
pub struct Locals {
    pub decls: Vec<LocalDecl>,
    nparams: usize,
    temps: u32,
    shadows: BTreeMap<String, u32>,
    next_bound: u32,
}

impl Locals {
    fn push(&mut self, origin: LocalOrigin, ty: Ty, ghost: bool, mutable: bool) -> LocalId {
        self.decls.push(LocalDecl { origin, ty, ghost, mutable, span: Span::DUMMY });
        LocalId(self.decls.len() as u32 - 1)
    }

    fn source(&mut self, name: &str) -> LocalOrigin {
        let n = self.shadows.entry(name.to_string()).or_insert(0);
        let origin = LocalOrigin::Source { name: name.to_string(), shadow: *n };
        *n += 1;
        origin
    }

    fn push_param(&mut self, name: &str, ty: Ty, ghost: bool) -> LocalId {
        assert_eq!(
            self.nparams,
            self.decls.len(),
            "parameters must be declared before any other local"
        );
        let origin = self.source(name);
        let id = self.push(origin, ty, ghost, false);
        self.nparams += 1;
        id
    }

    /// An immutable source local (`let x`). A second local of the same name gets the next
    /// shadow index.
    pub fn local(&mut self, name: &str, ty: Ty) -> LocalId {
        let origin = self.source(name);
        self.push(origin, ty, false, false)
    }

    /// A mutable source local (`let mut x`).
    pub fn local_mut(&mut self, name: &str, ty: Ty) -> LocalId {
        let origin = self.source(name);
        self.push(origin, ty, false, true)
    }

    /// A ghost local (`ghost let x`, or a `let` in proof code).
    pub fn ghost_local(&mut self, name: &str, ty: Ty) -> LocalId {
        let origin = self.source(name);
        self.push(origin, ty, true, false)
    }

    /// The next compiler temporary (immutable, executable).
    pub fn temp(&mut self, ty: Ty) -> LocalId {
        let origin = LocalOrigin::Temp(self.temps);
        self.temps += 1;
        self.push(origin, ty, false, false)
    }

    pub fn ty(&self, l: LocalId) -> &Ty {
        &self.decls[l.index()].ty
    }

    /// `Spec::Local(l)` at the local's type.
    pub fn var(&self, l: LocalId) -> Spec {
        s_local(l, self.ty(l).clone())
    }

    /// A typed binder (quantifier, `let`, pattern) with a fresh [`BoundId`].
    pub fn binder(&mut self, name: &str, ty: Ty) -> Binder {
        let id = BoundId(self.next_bound);
        self.next_bound += 1;
        Binder { id, name: name.to_string(), ty, range: None }
    }

    /// A bounded quantifier binder `name in lo..hi` (both `int`).
    pub fn range_binder(&mut self, name: &str, lo: Spec, hi: Spec) -> Binder {
        let mut b = self.binder(name, Ty::MathInt);
        b.range = Some(Box::new((lo, hi)));
        b
    }

    /// A specification comparison chain `e₀ op₁ e₁ … opₙ eₙ`, lowered as the front end does:
    /// strict `Let` bindings of **all** operands in textual order, each binder named `chain`,
    /// then the conjunction of the comparisons of the bindings in textual order, nested to
    /// the right: `c1 ∧ (c2 ∧ (… ∧ cn))`. A chain of one comparison is just that comparison.
    pub fn chain(&mut self, first: Spec, rest: Vec<(SpecBinOp, Spec)>) -> Spec {
        if rest.len() == 1 {
            let (op, e) = rest.into_iter().next().unwrap();
            return s_bin(op, first, e);
        }
        let mut binders = Vec::new();
        let mut values = vec![first];
        let mut ops = Vec::new();
        for (op, e) in rest {
            ops.push(op);
            values.push(e);
        }
        for v in &values {
            binders.push(self.binder("chain", v.ty.clone()));
        }
        let comparisons: Vec<Spec> =
            ops.iter().enumerate().map(|(k, op)| s_bin(*op, s_bound(&binders[k]), s_bound(&binders[k + 1]))).collect();
        let mut body = s_all(comparisons);
        for (b, v) in binders.into_iter().zip(values).rev() {
            body = s_let(b, v, body);
        }
        body
    }
}

fn clause(prop: Spec, origin: ClauseOrigin) -> Clause {
    Clause { prop, origin, span: Span::DUMMY }
}

// ---------------------------------------------------------------------------------------------
// Functions

/// Builds one executable [`Func`].
pub struct FnBuilder {
    name: QName,
    ret: Ty,
    public: bool,
    test: bool,
    params: Vec<Param>,
    locals: Locals,
    requires: Vec<Clause>,
    ensures: Vec<Clause>,
    decreases: Vec<Spec>,
    effects: Vec<Effect>,
    partial: bool,
}

impl Deref for FnBuilder {
    type Target = Locals;
    fn deref(&self) -> &Locals {
        &self.locals
    }
}

impl DerefMut for FnBuilder {
    fn deref_mut(&mut self) -> &mut Locals {
        &mut self.locals
    }
}

impl FnBuilder {
    pub fn new(module: &str, name: &str, ret: Ty) -> Self {
        FnBuilder {
            name: QName::new(module, name),
            ret,
            public: false,
            test: false,
            params: Vec::new(),
            locals: Locals::default(),
            requires: Vec::new(),
            ensures: Vec::new(),
            decreases: Vec::new(),
            effects: Vec::new(),
            partial: false,
        }
    }

    pub fn public(&mut self) -> &mut Self {
        self.public = true;
        self
    }

    /// [0.2] Mark as `#[partial]`: termination is not claimed, and `decreases` may be omitted.
    pub fn partial(&mut self) -> &mut Self {
        self.partial = true;
        self
    }

    /// The same mark as [`Self::partial`]. Harnesses below `formal/lean` use this name,
    /// because the source scan there refuses the other word in every file.
    pub fn without_termination(&mut self) -> &mut Self {
        self.partial()
    }

    /// Mark as `#[test]`.
    pub fn test(&mut self) -> &mut Self {
        self.test = true;
        self
    }

    /// `uses e`.
    pub fn uses(&mut self, e: Effect) -> &mut Self {
        if !self.effects.contains(&e) {
            self.effects.push(e);
            self.effects.sort();
        }
        self
    }

    /// A parameter. For `Ref`/`RefMut`, `ty` is the referent type (`Ty::Slice` for `&[T]`).
    /// Must precede every other local.
    pub fn param(&mut self, name: &str, ty: Ty, mode: ParamMode) -> LocalId {
        let id = self.locals.push_param(name, ty, mode == ParamMode::Ghost);
        self.params.push(Param { local: id, mode });
        id
    }

    pub fn ret_ty(&self) -> &Ty {
        &self.ret
    }

    /// `result` at the return type.
    pub fn result(&self) -> Spec {
        s_result(self.ret.clone())
    }

    pub fn requires(&mut self, prop: Spec) -> &mut Self {
        self.requires.push(clause(prop, ClauseOrigin::Inline));
        self
    }

    pub fn requires_from(&mut self, prop: Spec, origin: ClauseOrigin) -> &mut Self {
        self.requires.push(clause(prop, origin));
        self
    }

    pub fn ensures(&mut self, prop: Spec) -> &mut Self {
        self.ensures.push(clause(prop, ClauseOrigin::Inline));
        self
    }

    pub fn ensures_from(&mut self, prop: Spec, origin: ClauseOrigin) -> &mut Self {
        self.ensures.push(clause(prop, origin));
        self
    }

    /// Append a component to the `decreases` tuple.
    pub fn decreases(&mut self, measure: Spec) -> &mut Self {
        self.decreases.push(measure);
        self
    }

    /// The finished function, with sites numbered densely in pre-order.
    pub fn finish(self, mut body: Block) -> Func {
        number_sites(&mut body);
        Func {
            name: self.name,
            public: self.public,
            test: self.test,
            inline_always: false,
            clear_registers: false,
            contract_cases: Vec::new(),
            params: self.params,
            ret: self.ret,
            locals: self.locals.decls,
            requires: self.requires,
            ensures: self.ensures,
            decreases: self.decreases,
            effects: self.effects,
            body: Some(body),
            intrinsic: None,
            trait_contract: None,
            partial: self.partial,
            span: Span::DUMMY,
        }
    }
}

/// Builds one [`SpecFn`].
pub struct SpecFnBuilder {
    name: QName,
    ret: Ty,
    public: bool,
    sealed: bool,
    params: Vec<LocalId>,
    locals: Locals,
    requires: Vec<Clause>,
    decreases: Vec<Spec>,
}

impl Deref for SpecFnBuilder {
    type Target = Locals;
    fn deref(&self) -> &Locals {
        &self.locals
    }
}

impl DerefMut for SpecFnBuilder {
    fn deref_mut(&mut self) -> &mut Locals {
        &mut self.locals
    }
}

impl SpecFnBuilder {
    pub fn new(module: &str, name: &str, ret: Ty) -> Self {
        SpecFnBuilder {
            name: QName::new(module, name),
            ret,
            public: false,
            sealed: false,
            params: Vec::new(),
            locals: Locals::default(),
            requires: Vec::new(),
            decreases: Vec::new(),
        }
    }

    pub fn public(&mut self) -> &mut Self {
        self.public = true;
        self
    }

    /// Defined in a `.spec.mkt` file.
    pub fn sealed(&mut self) -> &mut Self {
        self.sealed = true;
        self
    }

    pub fn param(&mut self, name: &str, ty: Ty) -> LocalId {
        let id = self.locals.push_param(name, ty, false);
        self.params.push(id);
        id
    }

    pub fn requires(&mut self, prop: Spec) -> &mut Self {
        self.requires.push(clause(prop, ClauseOrigin::Inline));
        self
    }

    pub fn decreases(&mut self, measure: Spec) -> &mut Self {
        self.decreases.push(measure);
        self
    }

    /// The finished spec function. `recursive` is set when `body` calls `self_id` (pass the
    /// id from [`ProgramBuilder::reserve_spec_fn`], or `None` for a non-recursive function).
    pub fn finish(self, self_id: Option<SpecFnId>, body: Spec) -> SpecFn {
        let recursive = self_id.is_some_and(|id| spec_calls(&body, id));
        SpecFn {
            name: self.name,
            params: self.params,
            locals: self.locals.decls,
            ret: self.ret,
            requires: self.requires,
            decreases: self.decreases,
            body,
            recursive,
            sealed: self.sealed,
            public: self.public,
            span: Span::DUMMY,
        }
    }
}

/// Whether `e` contains a call of `f`.
pub fn spec_calls(e: &Spec, f: SpecFnId) -> bool {
    let mut found = false;
    visit_spec(e, &mut |n| {
        if let SpecKind::Call(g, _) = &n.kind {
            if *g == f {
                found = true;
            }
        }
    });
    found
}

/// Calls `visit` on every node of `e` in pre-order, including binder endpoints.
pub fn visit_spec(e: &Spec, visit: &mut dyn FnMut(&Spec)) {
    visit(e);
    let mut go = |x: &Spec| visit_spec(x, visit);
    match &e.kind {
        SpecKind::Local(_)
        | SpecKind::Bound(_)
        | SpecKind::SelfValue
        | SpecKind::Result
        | SpecKind::Int(_)
        | SpecKind::Bool(_)
        | SpecKind::Unit
        | SpecKind::IntMin(_)
        | SpecKind::IntMax(_)
        | SpecKind::SeqEmpty
        | SpecKind::None
        | SpecKind::MapEmpty
        | SpecKind::SetEmpty => {}
        SpecKind::Variant(_, _, xs) => xs.iter().for_each(go),
        SpecKind::Old(a)
        | SpecKind::Lift(a)
        | SpecKind::Coerce(a)
        | SpecKind::Not(a)
        | SpecKind::Neg(a)
        | SpecKind::Field(a, _)
        | SpecKind::View(a)
        | SpecKind::SeqLen(a)
        | SpecKind::Repeat(a, _)
        | SpecKind::Some(a)
        | SpecKind::MapDom(a)
        | SpecKind::SetLen(a)
        | SpecKind::Tag(a)
        | SpecKind::Capacity(a) => go(a),
        SpecKind::Binary(_, a, b)
        | SpecKind::SeqIndex(a, b)
        | SpecKind::SeqPush(a, b)
        | SpecKind::SeqConcat(a, b)
        | SpecKind::MapRemove(a, b)
        | SpecKind::MapGet(a, b)
        | SpecKind::SetInsert(a, b)
        | SpecKind::SetRemove(a, b)
        | SpecKind::SetContains(a, b) => {
            go(a);
            go(b);
        }
        SpecKind::SeqUpdate(a, b, c) | SpecKind::SeqSubrange(a, b, c) | SpecKind::If(a, b, c) | SpecKind::MapInsert(a, b, c) => {
            go(a);
            go(b);
            go(c);
        }
        SpecKind::Machine(_, _, xs)
        | SpecKind::BigBits(_, xs)
        | SpecKind::SeqLit(xs)
        | SpecKind::Call(_, xs)
        | SpecKind::Struct(_, xs)
        | SpecKind::Array(xs) => {
            for x in xs {
                go(x);
            }
        }
        SpecKind::Match(s, arms) => {
            go(s);
            for a in arms {
                go(&a.body);
            }
        }
        SpecKind::Let(b, v, body) => {
            if let Some(r) = &b.range {
                go(&r.0);
                go(&r.1);
            }
            go(v);
            go(body);
        }
        SpecKind::Forall(bs, body) | SpecKind::Exists(bs, body) => {
            for b in bs {
                if let Some(r) = &b.range {
                    go(&r.0);
                    go(&r.1);
                }
            }
            go(body);
        }
    }
}

/// Builds one [`Lemma`] or axiom.
pub struct LemmaBuilder {
    name: QName,
    public: bool,
    params: Vec<LocalId>,
    locals: Locals,
    requires: Vec<Clause>,
    ensures: Vec<Clause>,
    decreases: Vec<Spec>,
}

impl Deref for LemmaBuilder {
    type Target = Locals;
    fn deref(&self) -> &Locals {
        &self.locals
    }
}

impl DerefMut for LemmaBuilder {
    fn deref_mut(&mut self) -> &mut Locals {
        &mut self.locals
    }
}

impl LemmaBuilder {
    pub fn new(module: &str, name: &str) -> Self {
        LemmaBuilder {
            name: QName::new(module, name),
            public: false,
            params: Vec::new(),
            locals: Locals::default(),
            requires: Vec::new(),
            ensures: Vec::new(),
            decreases: Vec::new(),
        }
    }

    pub fn public(&mut self) -> &mut Self {
        self.public = true;
        self
    }

    pub fn param(&mut self, name: &str, ty: Ty) -> LocalId {
        let id = self.locals.push_param(name, ty, false);
        self.params.push(id);
        id
    }

    pub fn requires(&mut self, prop: Spec) -> &mut Self {
        self.requires.push(clause(prop, ClauseOrigin::Inline));
        self
    }

    pub fn ensures(&mut self, prop: Spec) -> &mut Self {
        self.ensures.push(clause(prop, ClauseOrigin::Inline));
        self
    }

    pub fn decreases(&mut self, measure: Spec) -> &mut Self {
        self.decreases.push(measure);
        self
    }

    /// A lemma with a proof body (sites numbered from 0), or an axiom when `body` is `None`.
    pub fn finish(self, body: Option<Vec<GhostStmt>>) -> Lemma {
        let body = body.map(|mut steps| {
            let mut next = 0;
            number_steps(&mut steps, &mut next);
            steps
        });
        Lemma {
            name: self.name,
            params: self.params,
            locals: self.locals.decls,
            requires: self.requires,
            ensures: self.ensures,
            decreases: self.decreases,
            body,
            public: self.public,
            span: Span::DUMMY,
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Site numbering (ch. 03 §3.1)

/// Number every statement of a function body densely from 0 in pre-order: a compound
/// statement before its nested statements; `If` then-block then else-block; `Switch` arms in
/// order; `While` head then body; nested ghost steps after their statement.
pub fn number_sites(body: &mut [Stmt]) {
    let mut next = 0;
    number_block(body, &mut next);
}

/// Continue numbering at `*next`.
pub fn number_block(block: &mut [Stmt], next: &mut u32) {
    for s in block {
        s.site = Site(*next);
        *next += 1;
        match &mut s.kind {
            StmtKind::If { then_block, else_block, .. } => {
                number_block(then_block, next);
                number_block(else_block, next);
            }
            StmtKind::Switch { arms, .. } => {
                for a in arms {
                    number_block(&mut a.body, next);
                }
            }
            StmtKind::While { head, body, .. } => {
                number_block(head, next);
                number_block(body, next);
            }
            StmtKind::Ghost(k) => number_ghost_kind(k, next),
            StmtKind::Let { .. }
            | StmtKind::BoundsCheck { .. }
            | StmtKind::Assign { .. }
            | StmtKind::Call { .. }
            | StmtKind::Return { .. }
            | StmtKind::Unreachable
            | StmtKind::Break { .. }
            | StmtKind::Continue { .. }
            | StmtKind::VariantCheck { .. }
            | StmtKind::RangeCheck { .. }
            | StmtKind::Drop { .. }
            | StmtKind::Spawn { .. }
            | StmtKind::WithLock { .. } => {}
        }
    }
}

/// Number ghost steps (a lemma body, or steps nested in a ghost statement) from `*next`.
pub fn number_steps(steps: &mut [GhostStmt], next: &mut u32) {
    for g in steps {
        g.site = Site(*next);
        *next += 1;
        number_ghost_kind(&mut g.kind, next);
    }
}

fn number_ghost_kind(k: &mut GhostKind, next: &mut u32) {
    match k {
        GhostKind::AssertBy { steps, .. } | GhostKind::AssertForall { steps, .. } => {
            number_steps(steps, next)
        }
        GhostKind::If { then_steps, else_steps, .. } => {
            number_steps(then_steps, next);
            number_steps(else_steps, next);
        }
        GhostKind::Match { arms, .. } => {
            for a in arms {
                number_steps(&mut a.steps, next);
            }
        }
        _ => {}
    }
}

// ---------------------------------------------------------------------------------------------
// Operands, places, rvalues

pub fn copy(l: LocalId) -> Operand {
    Operand::Copy(l)
}

pub fn mov(l: LocalId) -> Operand {
    Operand::Move(l)
}

/// An integer constant. Panics if `v` is outside the range of `ty`.
pub fn cint(v: i128, ty: IntTy) -> Operand {
    assert!(ty.contains(v), "constant {v} out of range of {ty}");
    Operand::Const(ConstVal::Int { value: v.to_string(), ty })
}

pub fn cbool(b: bool) -> Operand {
    Operand::Const(ConstVal::Bool(b))
}

pub fn cunit() -> Operand {
    Operand::Const(ConstVal::Unit)
}

pub fn cbytes(b: &[u8]) -> Operand {
    Operand::Const(ConstVal::Bytes(b.to_vec()))
}

/// The whole local `l`.
pub fn pl(l: LocalId) -> Place {
    Place::local(l)
}

/// `l.f₁.f₂…` by field indices.
pub fn pl_field(l: LocalId, fields: &[u32]) -> Place {
    Place { local: l, proj: fields.iter().map(|f| Proj::Field(*f)).collect() }
}

/// `base[idx]`, where `idx` is a checked index for `base` (bound by a `BoundsCheck`).
pub fn pl_index(base: Place, idx: LocalId) -> Place {
    let mut p = base;
    p.proj.push(Proj::Index(idx));
    p
}

/// [0.2] `base.*`: the payload of a `Box` or `Shared` place.
pub fn pl_deref(base: Place) -> Place {
    let mut p = base;
    p.proj.push(Proj::Deref);
    p
}

/// [0.2] `base.<variant k>.field`: payload field `field` of variant `k` (valid under a
/// dominating `VariantCheck` of `base`).
pub fn pl_payload(base: Place, k: u32, field: u32) -> Place {
    let mut p = base;
    p.proj.push(Proj::Variant(k));
    p.proj.push(Proj::Field(field));
    p
}

/// [0.2] `base[lo..hi]` at the checked range ends of a `RangeCheck` of `base`.
pub fn pl_range(base: Place, lo: LocalId, hi: LocalId) -> Place {
    let mut p = base;
    p.proj.push(Proj::Range(lo, hi));
    p
}

/// A 128-bit (or any) integer constant given exactly.
pub fn cint_big(v: &num_bigint::BigInt, ty: IntTy) -> Operand {
    assert!(ty.contains_big(v), "constant {v} out of range of {ty}");
    Operand::Const(ConstVal::Int { value: v.to_string(), ty })
}

/// [0.2] Variant `index` of enum `ty` with payload operands.
pub fn variant(ty: TypeId, index: u32, fields: Vec<Operand>) -> Rvalue {
    Rvalue::Variant { ty, index, fields }
}

/// [0.2] The variant index of the enum or `Option` at `place` (type `u32`).
pub fn tag(place: Place) -> Rvalue {
    Rvalue::Tag(place)
}

/// [0.2] The payload of the `Box` local `b`, which is moved.
pub fn unbox(b: LocalId) -> Rvalue {
    Rvalue::Unbox(Operand::Move(b))
}

pub fn use_(o: Operand) -> Rvalue {
    Rvalue::Use(o)
}

pub fn bin(op: BinOp, lhs: Operand, rhs: Operand) -> Rvalue {
    Rvalue::Binary { op, lhs, rhs }
}

pub fn un(op: UnOp, arg: Operand) -> Rvalue {
    Rvalue::Unary { op, arg }
}

/// `arg as to` (value-preserving; may fault).
pub fn cast(arg: Operand, to: IntTy) -> Rvalue {
    Rvalue::Cast { arg, to, wrapping: false }
}

/// `arg as% to`.
pub fn cast_wrap(arg: Operand, to: IntTy) -> Rvalue {
    Rvalue::Cast { arg, to, wrapping: true }
}

// ---------------------------------------------------------------------------------------------
// Statements. Sites are placeholders (0) until the item is finished.

fn stmt(kind: StmtKind) -> Stmt {
    Stmt { kind, site: Site(0), span: Span::DUMMY }
}

pub fn let_(dst: LocalId, rv: Rvalue) -> Stmt {
    stmt(StmtKind::Let { dst, rv })
}

pub fn bounds_check(dst: LocalId, index: Operand, place: Place) -> Stmt {
    stmt(StmtKind::BoundsCheck { dst, index, place })
}

pub fn assign(place: Place, src: Operand) -> Stmt {
    stmt(StmtKind::Assign { place, src })
}

pub fn call(dst: Option<LocalId>, callee: FnId, args: Vec<Arg>) -> Stmt {
    stmt(StmtKind::Call { dst, callee: Callee::Fn(callee), args, ghost_args: Vec::new() })
}

pub fn call_ghost(dst: Option<LocalId>, callee: FnId, args: Vec<Arg>, ghost_args: Vec<Spec>) -> Stmt {
    stmt(StmtKind::Call { dst, callee: Callee::Fn(callee), args, ghost_args })
}

/// `print_str(bytes)`; `f` is the `PrintStr` intrinsic.
pub fn print_str(f: FnId, bytes: &[u8]) -> Stmt {
    call(None, f, vec![Arg::Value(cbytes(bytes))])
}

pub fn if_(cond: Operand, then_block: Block, else_block: Block) -> Stmt {
    stmt(StmtKind::If { cond, then_block, else_block })
}

pub fn switch(scrutinee: Operand, arms: Vec<(Pattern, Block)>) -> Stmt {
    stmt(StmtKind::Switch {
        scrutinee,
        arms: arms.into_iter().map(|(pattern, body)| SwitchArm { pattern, body }).collect(),
    })
}

/// A loop whose invariants are inline clauses. If `head` never completes normally, use
/// [`while_exiting_head`] (the body must then be empty and the condition `false`).
pub fn while_(head: Block, cond: Operand, invariants: Vec<Spec>, decreases: Vec<Spec>, body: Block) -> Stmt {
    stmt(StmtKind::While {
        unroll: false,
        head,
        cond,
        invariants: invariants.into_iter().map(|p| clause(p, ClauseOrigin::Inline)).collect(),
        decreases,
        body,
    })
}

/// A loop whose head never completes normally (every path through it ends in `Return` or
/// `Unreachable`): its body is empty and its condition is `Const(Bool(false))`.
pub fn while_exiting_head(head: Block, invariants: Vec<Spec>, decreases: Vec<Spec>) -> Stmt {
    while_(head, cbool(false), invariants, decreases, Vec::new())
}

pub fn ret(value: Operand) -> Stmt {
    stmt(StmtKind::Return { value: Some(value) })
}

pub fn ret_unit() -> Stmt {
    stmt(StmtKind::Return { value: None })
}

pub fn unreachable() -> Stmt {
    stmt(StmtKind::Unreachable)
}

/// [0.2] `break` out of the `depth`-th enclosing loop (0 = innermost).
pub fn break_(depth: u32) -> Stmt {
    stmt(StmtKind::Break { depth })
}

/// [0.2] `continue` with the `depth`-th enclosing loop (0 = innermost).
pub fn continue_(depth: u32) -> Stmt {
    stmt(StmtKind::Continue { depth })
}

/// [0.2] Fault with class `variant` unless `place` holds variant `variant`.
pub fn variant_check(place: Place, variant: u32) -> Stmt {
    stmt(StmtKind::VariantCheck { place, variant })
}

/// [0.2] Check `lo <= hi <= len(place)` and bind the checked range ends `lo_dst`, `hi_dst`.
pub fn range_check(place: Place, lo: Operand, hi: Operand, lo_dst: LocalId, hi_dst: LocalId) -> Stmt {
    stmt(StmtKind::RangeCheck { place, lo, hi, lo_dst, hi_dst })
}

/// [0.2] Release the value at `place` and leave it uninitialised.
pub fn drop_(place: Place) -> Stmt {
    stmt(StmtKind::Drop { place })
}

/// [0.2] Start a task running `callee(args…)`; `dst` has type `Option<Task<R>>`.
pub fn spawn(dst: LocalId, callee: FnId, args: Vec<Operand>) -> Stmt {
    stmt(StmtKind::Spawn { dst, callee, args })
}

/// [0.2] Run `callee(&mut content, args…)` under the mutex at `mutex`.
pub fn with_lock(dst: Option<LocalId>, mutex: Place, callee: FnId, args: Vec<Arg>) -> Stmt {
    stmt(StmtKind::WithLock { dst, mutex, callee, args })
}

/// A ghost statement in an executable block.
pub fn ghost(kind: GhostKind) -> Stmt {
    stmt(StmtKind::Ghost(kind))
}

/// `assert prop;` in an executable block.
pub fn assert_(prop: Spec) -> Stmt {
    ghost(GhostKind::Assert { prop, hint: Hint::Auto })
}

/// A ghost step (inside a ghost statement or a lemma body).
pub fn step(kind: GhostKind) -> GhostStmt {
    GhostStmt { kind, site: Site(0), span: Span::DUMMY }
}

// ---------------------------------------------------------------------------------------------
// Specification expressions. Each helper computes the node's type from its operands where
// the typing rule determines it; the validator checks the result.

fn sp(kind: SpecKind, ty: Ty) -> Spec {
    Spec::new(kind, ty, Span::DUMMY)
}

/// A mathematical integer literal (`int`).
pub fn s_int(v: i128) -> Spec {
    sp(SpecKind::Int(v.to_string()), Ty::MathInt)
}

/// A `nat` literal. Panics if negative.
pub fn s_nat(v: i128) -> Spec {
    assert!(v >= 0, "nat literal {v} is negative");
    sp(SpecKind::Int(v.to_string()), Ty::MathNat)
}

/// A machine integer literal. Panics if out of range.
pub fn s_mint(v: i128, t: IntTy) -> Spec {
    assert!(t.contains(v), "literal {v} out of range of {t}");
    sp(SpecKind::Int(v.to_string()), Ty::Int(t))
}

pub fn s_bool(b: bool) -> Spec {
    sp(SpecKind::Bool(b), Ty::Bool)
}

pub fn s_unit() -> Spec {
    sp(SpecKind::Unit, Ty::Unit)
}

pub fn s_min(t: IntTy) -> Spec {
    sp(SpecKind::IntMin(t), Ty::Int(t))
}

pub fn s_max(t: IntTy) -> Spec {
    sp(SpecKind::IntMax(t), Ty::Int(t))
}

pub fn s_local(l: LocalId, ty: Ty) -> Spec {
    sp(SpecKind::Local(l), ty)
}

pub fn s_bound(b: &Binder) -> Spec {
    sp(SpecKind::Bound(b.id), b.ty.clone())
}

/// `self` in a refinement predicate over `base`.
pub fn s_self(base: Ty) -> Spec {
    sp(SpecKind::SelfValue, base)
}

pub fn s_result(ty: Ty) -> Spec {
    sp(SpecKind::Result, ty)
}

pub fn s_old(e: Spec) -> Spec {
    let ty = e.ty.clone();
    sp(SpecKind::Old(Box::new(e)), ty)
}

/// View a machine integer (or `nat`) as `int`.
pub fn s_lift(e: Spec) -> Spec {
    sp(SpecKind::Lift(Box::new(e)), Ty::MathInt)
}

/// Value-preserving change of refinement to `to`.
pub fn s_coerce(e: Spec, to: Ty) -> Spec {
    sp(SpecKind::Coerce(Box::new(e)), to)
}

pub fn s_not(e: Spec) -> Spec {
    sp(SpecKind::Not(Box::new(e)), Ty::Bool)
}

pub fn s_neg(e: Spec) -> Spec {
    sp(SpecKind::Neg(Box::new(e)), Ty::MathInt)
}

/// A binary specification operator; arithmetic has type `int`, everything else `bool`.
pub fn s_bin(op: SpecBinOp, a: Spec, b: Spec) -> Spec {
    let ty = match op {
        SpecBinOp::Add | SpecBinOp::Sub | SpecBinOp::Mul | SpecBinOp::Div | SpecBinOp::Mod => {
            Ty::MathInt
        }
        _ => Ty::Bool,
    };
    sp(SpecKind::Binary(op, Box::new(a), Box::new(b)), ty)
}

pub fn s_add(a: Spec, b: Spec) -> Spec {
    s_bin(SpecBinOp::Add, a, b)
}
pub fn s_sub(a: Spec, b: Spec) -> Spec {
    s_bin(SpecBinOp::Sub, a, b)
}
pub fn s_mul(a: Spec, b: Spec) -> Spec {
    s_bin(SpecBinOp::Mul, a, b)
}
pub fn s_div(a: Spec, b: Spec) -> Spec {
    s_bin(SpecBinOp::Div, a, b)
}
pub fn s_mod(a: Spec, b: Spec) -> Spec {
    s_bin(SpecBinOp::Mod, a, b)
}
pub fn s_eq(a: Spec, b: Spec) -> Spec {
    s_bin(SpecBinOp::Eq, a, b)
}
pub fn s_ne(a: Spec, b: Spec) -> Spec {
    s_bin(SpecBinOp::Ne, a, b)
}
pub fn s_lt(a: Spec, b: Spec) -> Spec {
    s_bin(SpecBinOp::Lt, a, b)
}
pub fn s_le(a: Spec, b: Spec) -> Spec {
    s_bin(SpecBinOp::Le, a, b)
}
pub fn s_gt(a: Spec, b: Spec) -> Spec {
    s_bin(SpecBinOp::Gt, a, b)
}
pub fn s_ge(a: Spec, b: Spec) -> Spec {
    s_bin(SpecBinOp::Ge, a, b)
}
pub fn s_and(a: Spec, b: Spec) -> Spec {
    s_bin(SpecBinOp::And, a, b)
}
pub fn s_or(a: Spec, b: Spec) -> Spec {
    s_bin(SpecBinOp::Or, a, b)
}
pub fn s_implies(a: Spec, b: Spec) -> Spec {
    s_bin(SpecBinOp::Implies, a, b)
}
pub fn s_iff(a: Spec, b: Spec) -> Spec {
    s_bin(SpecBinOp::Iff, a, b)
}

/// The conjunction of `es` in order, nested to the right as every list-built conjunction is
/// (`c1 ∧ (c2 ∧ (… ∧ cn))`); the sole element for one operand, `true` for none.
pub fn s_all(es: Vec<Spec>) -> Spec {
    let mut it = es.into_iter().rev();
    match it.next() {
        None => s_bool(true),
        Some(last) => it.fold(last, |acc, c| s_and(c, acc)),
    }
}

/// A machine-word operation at type `t`.
pub fn s_machine(op: MachineOp, t: IntTy, args: Vec<Spec>) -> Spec {
    sp(SpecKind::Machine(op, t, args), Ty::Int(t))
}

/// Field `index` of a struct-valued expression; `ty` is the field's type.
pub fn s_field(e: Spec, index: u32, ty: Ty) -> Spec {
    sp(SpecKind::Field(Box::new(e), index), ty)
}

/// View an array or slice as `Seq<T>`. Panics if `e` is not an array or slice.
pub fn s_view(e: Spec) -> Spec {
    let elem = match &e.ty {
        Ty::Array(t, _) | Ty::Slice(t) => (**t).clone(),
        other => panic!("s_view of a non-array type {other:?}"),
    };
    sp(SpecKind::View(Box::new(e)), Ty::Seq(Box::new(elem)))
}

fn seq_elem(e: &Spec) -> Ty {
    match &e.ty {
        Ty::Seq(t) => (**t).clone(),
        other => panic!("sequence operation on non-sequence type {other:?}"),
    }
}

/// `s.len()`, of type `int`.
pub fn s_len(s: Spec) -> Spec {
    sp(SpecKind::SeqLen(Box::new(s)), Ty::MathInt)
}

/// `s[i]`, `i: int`.
pub fn s_index(s: Spec, i: Spec) -> Spec {
    let t = seq_elem(&s);
    sp(SpecKind::SeqIndex(Box::new(s), Box::new(i)), t)
}

pub fn s_update(s: Spec, i: Spec, v: Spec) -> Spec {
    let t = s.ty.clone();
    sp(SpecKind::SeqUpdate(Box::new(s), Box::new(i), Box::new(v)), t)
}

pub fn s_subrange(s: Spec, a: Spec, b: Spec) -> Spec {
    let t = s.ty.clone();
    sp(SpecKind::SeqSubrange(Box::new(s), Box::new(a), Box::new(b)), t)
}

pub fn s_push(s: Spec, v: Spec) -> Spec {
    let t = s.ty.clone();
    sp(SpecKind::SeqPush(Box::new(s), Box::new(v)), t)
}

pub fn s_concat(s: Spec, t: Spec) -> Spec {
    let ty = s.ty.clone();
    sp(SpecKind::SeqConcat(Box::new(s), Box::new(t)), ty)
}

pub fn s_empty(elem: Ty) -> Spec {
    sp(SpecKind::SeqEmpty, Ty::Seq(Box::new(elem)))
}

pub fn s_seq(elem: Ty, es: Vec<Spec>) -> Spec {
    sp(SpecKind::SeqLit(es), Ty::Seq(Box::new(elem)))
}

pub fn s_call(f: SpecFnId, args: Vec<Spec>, ret: Ty) -> Spec {
    sp(SpecKind::Call(f, args), ret)
}

pub fn s_if(c: Spec, a: Spec, b: Spec) -> Spec {
    let ty = a.ty.clone();
    sp(SpecKind::If(Box::new(c), Box::new(a), Box::new(b)), ty)
}

/// A specification `match`; its type is that of the first arm. Panics on no arms.
pub fn s_match(scrutinee: Spec, arms: Vec<(SpecPattern, Spec)>) -> Spec {
    let ty = arms.first().expect("match with no arms").1.ty.clone();
    sp(
        SpecKind::Match(
            Box::new(scrutinee),
            arms.into_iter().map(|(pattern, body)| SpecArm { pattern, body }).collect(),
        ),
        ty,
    )
}

/// `let b = value; body`.
pub fn s_let(b: Binder, value: Spec, body: Spec) -> Spec {
    let ty = body.ty.clone();
    sp(SpecKind::Let(b, Box::new(value), Box::new(body)), ty)
}

pub fn s_forall(binders: Vec<Binder>, body: Spec) -> Spec {
    sp(SpecKind::Forall(binders, Box::new(body)), Ty::Bool)
}

pub fn s_exists(binders: Vec<Binder>, body: Spec) -> Spec {
    sp(SpecKind::Exists(binders, Box::new(body)), Ty::Bool)
}

pub fn s_struct(ty: TypeId, fields: Vec<Spec>) -> Spec {
    sp(SpecKind::Struct(ty, fields), Ty::Struct(ty))
}

/// An array value of element type `elem`.
pub fn s_array(elem: Ty, es: Vec<Spec>) -> Spec {
    let n = es.len() as u32;
    sp(SpecKind::Array(es), Ty::Array(Box::new(elem), n))
}

pub fn s_repeat(e: Spec, n: u32) -> Spec {
    let ty = Ty::Array(Box::new(e.ty.clone()), n);
    sp(SpecKind::Repeat(Box::new(e), n), ty)
}

pub fn s_some(e: Spec) -> Spec {
    let ty = Ty::Option(Box::new(e.ty.clone()));
    sp(SpecKind::Some(Box::new(e)), ty)
}

pub fn s_none(payload: Ty) -> Spec {
    sp(SpecKind::None, Ty::Option(Box::new(payload)))
}

pub fn s_variant(ty: TypeId, index: u32) -> Spec {
    sp(SpecKind::Variant(ty, index, Vec::new()), Ty::Enum(ty))
}

/// An array of machine integer literals of type `t` (a convenience for examples).
pub fn s_int_array(t: IntTy, values: &[i128]) -> Spec {
    s_array(Ty::Int(t), values.iter().map(|v| s_mint(*v, t)).collect())
}

/// An example argument for a by-value, shared or ghost parameter.
pub fn ex_arg(before: Spec) -> ExampleArg {
    ExampleArg { before, after: None }
}

/// An example argument `before => after` for a `&mut` parameter.
pub fn ex_mut(before: Spec, after: Spec) -> ExampleArg {
    ExampleArg { before, after: Some(after) }
}
