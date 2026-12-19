//! Release lowering for independent Metal work items. The input to the
//! driver is a proof-admitted Core program. Its device ABI uses unsigned
//! values and fixed, per-thread arrays. Generated names use Core IDs.

use makoto_core::{
    Arg, BinOp, Callee, ConstVal, FnId, Func, IntTy, LocalId, Operand, ParamMode, Place, Program,
    Proj, Rvalue, StmtKind, Ty, UnOp,
};
use std::collections::{BTreeMap, BTreeSet};
mod fixed;
mod schedule;
#[cfg(test)]
mod schedule_tests;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Rotation {
    Vector,
    Native,
    Swizzle,
    Scalar,
    Mixed {
        single: bool,
        half: Half,
        other: bool,
    },
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Half {
    Vector,
    Scalar,
    Shuffle,
}

// Only choose a lowering for nonzero shifts within a 32-bit word. Keep
// the whole-word exchange unchanged across all these policies. The table
// gives stable profile names without enumerating all 63 shift counts.
const MIXES: &[(&str, bool, Half, bool)] = &[
    ("funnel_single", true, Half::Vector, false),
    ("funnel_half", false, Half::Scalar, false),
    ("funnel_other", false, Half::Vector, true),
    ("funnel_single_half", true, Half::Scalar, false),
    ("funnel_single_other", true, Half::Vector, true),
    ("funnel_half_other", false, Half::Scalar, true),
    ("funnel_all", true, Half::Scalar, true),
    ("shuffle_half", false, Half::Shuffle, false),
    ("shuffle_half_single", true, Half::Shuffle, false),
    ("shuffle_half_other", false, Half::Shuffle, true),
    ("shuffle_half_both", true, Half::Shuffle, true),
];

/// Candidate family for profiling mixed rotations. The first candidate
/// always has the same source as ordinary release lowering.
pub fn mixed_rotation_policies() -> impl Iterator<Item = &'static str> {
    std::iter::once("default").chain(MIXES.iter().map(|m| m.0))
}

impl Rotation {
    fn for_distance(self, right: u32) -> Self {
        let Self::Mixed {
            single,
            half,
            other,
        } = self
        else {
            return self;
        };
        match right % 32 {
            0 => Self::Vector,
            16 => match half {
                Half::Vector => Self::Vector,
                Half::Scalar => Self::Scalar,
                Half::Shuffle => Self::Swizzle,
            },
            1 | 31 => {
                if single {
                    Self::Scalar
                } else {
                    Self::Vector
                }
            }
            _ => {
                if other {
                    Self::Scalar
                } else {
                    Self::Vector
                }
            }
        }
    }
}

/// A scalar by value, or a flat borrowed array of `len` scalar elements.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Parameter {
    pub ty: String,
    pub len: Option<usize>,
    pub mutable: bool,
}

#[derive(Debug)]
pub struct Emission {
    /// Device helpers followed by `mk_entry`, in dependency order.
    pub source: String,
    pub params: Vec<Parameter>,
    /// None for a procedure.
    pub result: Option<String>,
    /// Count of executable Core statements with calls expanded. Each loop
    /// body contributes once per emitted copy, irrespective of Metal hints.
    pub ops: usize,
}

fn scalar(ty: &Ty) -> Result<&'static str, String> {
    match ty {
        Ty::Bool => Ok("bool"),
        Ty::Int(IntTy::U8) => Ok("uchar"),
        Ty::Int(IntTy::U16) => Ok("ushort"),
        Ty::Int(IntTy::U32) => Ok("uint"),
        Ty::Int(IntTy::U64 | IntTy::Usize) => Ok("ulong"),
        _ => Err(format!("unsupported Metal scalar type {ty:?}")),
    }
}

fn parameters(f: &Func) -> Result<Vec<Parameter>, String> {
    f.params
        .iter()
        .map(|p| {
            let t = &f.locals[p.local.index()].ty;
            let (element, len) = match (p.mode, t) {
                (ParamMode::Ref | ParamMode::RefMut, Ty::Array(t, n)) if *n != 0 => {
                    (t.as_ref(), Some(*n as usize))
                }
                (ParamMode::Value, t) => (t, None),
                _ => {
                    return Err(format!(
                        "{} needs scalar values or fixed array references",
                        f.name
                    ))
                }
            };
            Ok(Parameter {
                ty: scalar(element)?.to_owned(),
                len,
                mutable: p.mode == ParamMode::RefMut,
            })
        })
        .collect()
}

fn return_type(f: &Func) -> Result<Option<String>, String> {
    if f.ret == Ty::Unit {
        Ok(None)
    } else {
        Ok(Some(scalar(&f.ret)?.to_owned()))
    }
}

fn binary(op: BinOp) -> &'static str {
    match op {
        BinOp::Add | BinOp::AddWrap => "+",
        BinOp::Sub | BinOp::SubWrap => "-",
        BinOp::Mul | BinOp::MulWrap => "*",
        BinOp::Div => "/",
        BinOp::Rem => "%",
        BinOp::Shl | BinOp::ShlWrap => "<<",
        BinOp::Shr => ">>",
        BinOp::BitAnd => "&",
        BinOp::BitOr => "|",
        BinOp::BitXor => "^",
        BinOp::Eq => "==",
        BinOp::Ne => "!=",
        BinOp::Lt => "<",
        BinOp::Le => "<=",
        BinOp::Gt => ">",
        BinOp::Ge => ">=",
    }
}

struct Function<'a> {
    func: &'a Func,
    code: String,
    depth: usize,
    ops: usize,
    program: &'a Program,
    calls: Vec<(FnId, usize)>,
    batch: usize,
    renamed: BTreeSet<LocalId>,
    lane: usize,
    unroll: bool,
    rotation: Rotation,
    interleave: usize,
    group: usize,
}

impl Function<'_> {
    fn line(&mut self, text: &str) {
        for _ in 0..self.depth {
            self.code.push_str("    ");
        }
        self.code.push_str(text);
        self.code.push('\n');
    }

    fn ty(&self, id: LocalId) -> &Ty {
        &self.func.locals[id.index()].ty
    }

    fn name(&self, id: LocalId) -> String {
        if self.lane != 0 && (self.batch > 1 || self.renamed.contains(&id)) {
            format!("l{}_v{}", self.lane, id.0)
        } else {
            format!("v{}", id.0)
        }
    }

    fn place(&self, p: &Place) -> Result<String, String> {
        match p.proj.as_slice() {
            [] => Ok(self.name(p.local)),
            [Proj::Index(i)] => Ok(format!("{}[{}]", self.name(p.local), self.name(*i))),
            _ => Err("unsupported Metal projection".into()),
        }
    }

    fn operand(&self, op: &Operand) -> Result<String, String> {
        match op {
            Operand::Copy(id) => Ok(self.name(*id)),
            Operand::Const(ConstVal::Int { value, ty }) => {
                let t = scalar(&Ty::Int(*ty))?;
                let n = value
                    .parse::<u64>()
                    .map_err(|_| "expected an unsigned literal")?;
                Ok(format!("{t}({n}ul)"))
            }
            Operand::Const(ConstVal::Bool(value)) => Ok(value.to_string()),
            _ => Err("unsupported Metal operand".into()),
        }
    }

    fn eval(&self, rv: &Rvalue) -> Result<String, String> {
        match rv {
            Rvalue::Use(x) => self.operand(x),
            Rvalue::Load(p) => self.place(p),
            Rvalue::Len(p) if p.proj.is_empty() => match self.ty(p.local) {
                Ty::Array(_, n) => Ok(format!("{n}ul")),
                _ => Err("Metal length requires a fixed array".into()),
            },
            Rvalue::Cast { arg, to, .. } => Ok(format!(
                "{}({})",
                scalar(&Ty::Int(*to))?,
                self.operand(arg)?
            )),
            Rvalue::Unary { op, arg } => {
                let symbol = match op {
                    UnOp::Not => "!",
                    UnOp::BitNot => "~",
                    UnOp::Neg => return Err("signed negation is unsupported on Metal".into()),
                };
                Ok(format!("{symbol}{}", self.operand(arg)?))
            }
            Rvalue::Binary { op, lhs, rhs } => {
                // Core compares arrays by value. An infix Metal comparison
                // would compare the two thread pointers instead.
                if matches!(lhs, Operand::Copy(id) if matches!(self.ty(*id), Ty::Array(..))) {
                    return Err("array comparison is unsupported on Metal".into());
                }
                // Prevent integer promotion to signed int, notably for
                // multiplication of two ushort values. Assignment narrows
                // back to the destination's declared width.
                let small = match lhs {
                    Operand::Copy(id) => matches!(self.ty(*id), Ty::Int(IntTy::U8 | IntTy::U16)),
                    Operand::Const(ConstVal::Int { ty, .. }) => {
                        matches!(ty, IntTy::U8 | IntTy::U16)
                    }
                    _ => false,
                };
                let mut left = self.operand(lhs)?;
                if small {
                    left = format!("uint({left})");
                }
                Ok(format!("{left} {} {}", binary(*op), self.operand(rhs)?))
            }
            _ => Err("unsupported Metal expression".into()),
        }
    }

    fn init_array(&mut self, dst: LocalId, rv: &Rvalue, n: u32) -> Result<(), String> {
        let name = format!("v{}", dst.0);
        let (value, copy) = match rv {
            Rvalue::Repeat { elem, .. } => (self.operand(elem)?, false),
            Rvalue::Array(values) => {
                for (i, value) in values.iter().enumerate() {
                    self.line(&format!("{name}[{i}] = {};", self.operand(value)?));
                }
                return Ok(());
            }
            Rvalue::Load(_) | Rvalue::Use(_) => (self.eval(rv)?, true),
            _ => return Err("unsupported Metal array initializer".into()),
        };
        let at = |index: &str| {
            if copy {
                format!("{value}[{index}]")
            } else {
                value.clone()
            }
        };
        if n <= 8 {
            for i in 0..n {
                self.line(&format!("{name}[{i}] = {};", at(&i.to_string())));
            }
            return Ok(());
        }
        if self.unroll && n <= 64 {
            self.line("#pragma unroll");
        }
        let elem = at("j");
        self.line(&format!(
            "for (uint j = 0u; j < {n}u; ++j) {name}[j] = {elem};"
        ));
        Ok(())
    }

    fn block(&mut self, block: &[makoto_core::Stmt]) -> Result<(), String> {
        let mut pos = 0;
        while pos < block.len() {
            if self.group > 1 && self.call_group(&block[pos..]).is_some() {
                pos += self.group;
                continue;
            }
            // A batched helper has only straight-line work and fixed
            // loops. Expand a loop once, interleaving its body at each
            // index. The single final return terminates the whole batch.
            if self.batch > 1
                && matches!(
                    block[pos].kind,
                    StmtKind::While { .. } | StmtKind::Return { .. }
                )
            {
                self.ops += self.batch - 1;
                self.statement(block, pos)?;
            } else {
                for lane in 0..self.batch {
                    self.lane = lane;
                    self.statement(block, pos)?;
                }
                self.lane = 0;
            }
            pos += 1;
        }
        Ok(())
    }

    fn statement(&mut self, block: &[makoto_core::Stmt], pos: usize) -> Result<(), String> {
        let stmt = &block[pos];
        use StmtKind::*;
        if matches!(stmt.kind, Ghost(_)) {
            return Ok(());
        }
        self.ops += 1;
        match &stmt.kind {
            Let { dst, rv } => {
                if let Ty::Array(_, n) = self.ty(*dst) {
                    self.init_array(*dst, rv, *n)?;
                } else if let Some(expr) =
                    fixed::rotation(self.func, &block[..pos], rv, self.rotation, |id| {
                        self.name(id)
                    })
                {
                    self.line(&format!("{} = {expr};", self.name(*dst)));
                } else {
                    self.line(&format!("{} = {};", self.name(*dst), self.eval(rv)?));
                }
            }
            // The proof replay justifies eliminating the fault path.
            // Still snapshot the index before evaluating the RHS.
            BoundsCheck { dst, index, .. } => {
                self.line(&format!("{} = {};", self.name(*dst), self.operand(index)?))
            }
            Assign { place: p, src } => {
                if let ([], Ty::Array(_, n)) = (p.proj.as_slice(), self.ty(p.local)) {
                    self.init_array(p.local, &Rvalue::Use(src.clone()), *n)?;
                } else {
                    self.line(&format!("{} = {};", self.place(p)?, self.operand(src)?));
                }
            }
            Call {
                dst,
                callee: Callee::Fn(id),
                args,
                ..
            } => {
                let args = args
                    .iter()
                    .map(|arg| match arg {
                        Arg::Value(x) => self.operand(x),
                        Arg::Mut(p) | Arg::Shared(p) if p.proj.is_empty() => self.place(p),
                        _ => Err("unsupported Metal argument".into()),
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                self.calls.push((*id, 1));
                let lhs = dst.map_or_else(String::new, |d| format!("v{} = ", d.0));
                self.line(&format!("{lhs}mk_device_{}({});", id.0, args.join(", ")));
            }
            If {
                cond,
                then_block,
                else_block,
            } => {
                self.line(&format!("if ({}) {{", self.operand(cond)?));
                self.depth += 1;
                self.block(then_block)?;
                self.depth -= 1;
                if !else_block.is_empty() {
                    self.line("} else {");
                    self.depth += 1;
                    self.block(else_block)?;
                    self.depth -= 1;
                }
                self.line("}");
            }
            While {
                head, cond, body, ..
            } => {
                if let Some(n) = fixed::trips(self.func, &block[..pos], head, cond, body) {
                    if self.interleave > 1 && self.schedule(head, body, n)? {
                        return Ok(());
                    }
                    // Include each update and the final test. The loop
                    // cursor may still be read after the loop.
                    for _ in 0..n {
                        self.block(head)?;
                        self.block(body)?;
                    }
                    self.block(head)?;
                    return Ok(());
                }
                if self.unroll {
                    self.line("#pragma unroll");
                }
                self.line("for (;;) {");
                self.depth += 1;
                self.block(head)?;
                self.line(&format!("if (!({})) break;", self.operand(cond)?));
                self.block(body)?;
                self.depth -= 1;
                self.line("}");
            }
            Break { depth: 0 } => self.line("break;"),
            Continue { depth: 0 } => self.line("continue;"),
            Return { value: Some(x) } => self.line(&format!("return {};", self.operand(x)?)),
            Return { value: None } => self.line("return;"),
            other => return Err(format!("unsupported Metal statement {}", other.kind_name())),
        }
        Ok(())
    }

    fn render(&mut self, name: &str) -> Result<(), String> {
        let f = self.func;
        if f.partial || !f.effects.is_empty() || f.intrinsic.is_some() {
            return Err("Metal requires total, effect-free functions".into());
        }
        let mut args = Vec::new();
        for lane in 0..self.batch {
            self.lane = lane;
            for (p, info) in f.params.iter().zip(parameters(f)?) {
                let var = self.name(p.local);
                let ty = info.ty;
                args.push(if info.len.is_some() {
                    let qualifier = if info.mutable { "" } else { "const " };
                    format!("thread {qualifier}{ty} *{var}")
                } else {
                    format!("{ty} {var}")
                });
            }
        }
        self.lane = 0;
        let ret = return_type(f)?.unwrap_or_else(|| "void".to_owned());
        self.line(&format!(
            "static inline __attribute__((always_inline)) {ret} {name}({}) {{",
            args.join(", ")
        ));
        self.depth += 1;
        // Core can initialize the same temporary in both arms of a branch.
        // Declare locals once and retain assignments at their original sites.
        for lane in 0..self.batch {
            self.lane = lane;
            for (i, decl) in f.locals.iter().enumerate().skip(f.params.len()) {
                if decl.ghost {
                    continue;
                }
                let var = self.name(LocalId(i as u32));
                match &decl.ty {
                    Ty::Array(t, n) if *n != 0 => self.line(&format!("{} {var}[{n}];", scalar(t)?)),
                    ty => self.line(&format!("{} {var};", scalar(ty)?)),
                }
            }
        }
        self.lane = 0;
        self.block(f.body.as_ref().ok_or("missing function body")?)?;
        self.depth -= 1;
        self.line("}");
        Ok(())
    }
}

struct Module<'a> {
    program: &'a Program,
    entry: FnId,
    unroll: bool,
    rotation: Rotation,
    interleave: usize,
    group: usize,
    code: String,
    visiting: BTreeSet<FnId>,
    costs: BTreeMap<(FnId, usize), usize>,
}

impl Module<'_> {
    fn emit(&mut self, id: FnId, batch: usize) -> Result<usize, String> {
        if let Some(&count) = self.costs.get(&(id, batch)) {
            return Ok(count);
        }
        if !self.visiting.insert(id) {
            return Err("Metal does not support recursion".into());
        }
        if self.visiting.len() > 128 {
            return Err("Metal call chain exceeds 128 functions".into());
        }
        let mut body = Function {
            func: self.program.func(id),
            program: self.program,
            group: if batch == 1 { self.group } else { 1 },
            batch,
            code: String::new(),
            depth: 0,
            ops: 0,
            calls: Vec::new(),
            renamed: BTreeSet::new(),
            lane: 0,
            interleave: self.interleave,
            unroll: self.unroll,
            rotation: self.rotation,
        };
        let name = if batch > 1 {
            format!("mk_batch{batch}_{}", id.0)
        } else if id == self.entry {
            "mk_entry".to_owned()
        } else {
            format!("mk_device_{}", id.0)
        };
        body.render(&name)
            .map_err(|why| format!("{}: {why}", body.func.name))?;
        for (target, width) in body.calls {
            body.ops = body.ops.saturating_add(self.emit(target, width)?);
        }
        self.visiting.remove(&id);
        self.costs.insert((id, batch), body.ops);
        self.code.push_str(&body.code);
        Ok(body.ops)
    }
}

/// Lower one public item and its transitive callees. As with release C,
/// callers must first discharge the full package's proof obligations.
/// All work items may be dispatched independently, so the entry point
/// must have no caller-side contract assumptions.
pub fn lower(program: &Program, item: &str, unroll: bool) -> Result<Emission, String> {
    lower_with_policy(program, item, unroll, "default")
}

/// Select a loop schedule or constant 64-bit rotation lowering for the entry
/// and all its callees. The same proof and ABI requirements as [`lower`] apply.
pub fn lower_with_policy(
    program: &Program,
    item: &str,
    unroll: bool,
    policy: &str,
) -> Result<Emission, String> {
    let group = match policy {
        "calls2" => 2,
        "calls4" => 4,
        _ => 1,
    };
    let interleave = match policy {
        "interleave2" => 2,
        "interleave4" => 4,
        _ => 1,
    };
    let rotation = match policy {
        "default" | "calls2" | "calls4" | "interleave2" | "interleave4" => Rotation::Vector,
        "native" => Rotation::Native,
        "swizzle" => Rotation::Swizzle,
        "scalar" => Rotation::Scalar,
        _ => {
            let &(_, single, half, other) = MIXES
                .iter()
                .find(|m| m.0 == policy)
                .ok_or_else(|| format!("unknown Metal policy {policy:?}"))?;
            Rotation::Mixed {
                single,
                half,
                other,
            }
        }
    };
    makoto_validate::validate(program).map_err(|_| "malformed Core program")?;
    let index = program
        .fns
        .iter()
        .position(|f| f.name.to_string() == item && f.public && !f.test)
        .ok_or_else(|| format!("unknown public Metal item {item}"))?;
    let entry = FnId(index as u32);
    let f = program.func(entry);
    if !f.requires.is_empty() || f.trait_contract.is_some() {
        return Err("Metal entry point requires unconditional input validity".into());
    }
    let mut module = Module {
        program,
        entry,
        unroll,
        rotation,
        interleave,
        group,
        code: String::new(),
        visiting: BTreeSet::new(),
        costs: BTreeMap::new(),
    };
    let ops = module.emit(entry, 1)?;
    Ok(Emission {
        source: module.code,
        params: parameters(f)?,
        result: return_type(f)?,
        ops,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::emission_tests::{function, program};

    #[test]
    fn arrays_and_shared_callee_are_emitted_in_dependency_order() {
        let p = program(
            r#"
            fn copy(input: &[u64; 4], out: &mut [u64; 4]) {
                let mut i: usize = 0;
                while i < 4
                    invariant i <= 4
                    decreases 4 - i
                {
                    out[i] = input[i];
                    i += 1;
                }
            }
            pub fn run(input: &[u64; 4], out: &mut [u64; 4]) {
                let mut scratch: [u64; 4] = [0; 4];
                copy(&input, &mut scratch);
                copy(&scratch, &mut out);
            }
            fn main() {}
        "#,
        );
        let item = p.func(function(&p, "run")).name.to_string();
        let rolled = lower(&p, &item, false).unwrap();
        let hinted = lower(&p, &item, true).unwrap();
        assert_eq!(hinted.source, rolled.source);
        assert!(!rolled.source.contains("#pragma unroll"));
        assert_eq!(rolled.ops, hinted.ops);
        assert_eq!(rolled.result, None);
        assert_eq!(rolled.params.len(), 2);
        assert_eq!(rolled.params[0].len, Some(4));
        assert!(!rolled.params[0].mutable);
        assert!(rolled.params[1].mutable);
        let (before, after) = rolled.source.split_once("void mk_entry(").unwrap();
        assert!(before.contains("void mk_device_"));
        assert_eq!(before.matches("void mk_device_").count(), 1);
        assert_eq!(after.matches("mk_device_").count(), 2);
        assert!(after.starts_with("thread const ulong *v0, thread ulong *v1)"));
        assert!(!before.contains("for (;;)"));
        assert!(!rolled.source.contains("#include"));
        assert!(lower(&p, &p.func(function(&p, "copy")).name.to_string(), false).is_err());
    }

    #[test]
    fn only_literal_unit_stride_loops_expand() {
        let p = program(
            r#"
            pub fn small() -> usize {
                let mut i: usize = 2;
                while i < 5 invariant i <= 5 decreases 5 - i { i += 1; }
                i
            }
            pub fn dynamic(n: usize) -> usize {
                let mut i: usize = 0;
                while i < n invariant i <= n decreases n - i { i += 1; }
                i
            }
            pub fn large() -> usize {
                let mut i: usize = 0;
                while i < 9 invariant i <= 9 decreases 9 - i { i += 1; }
                i
            }
            pub fn extra() -> usize {
                let mut i: usize = 0;
                while i < 4 invariant i <= 4 decreases 4 - i { i += 1; i += 1; }
                i
            }
            fn main() {}
            "#,
        );
        let source = |name, hint| {
            let item = p.func(function(&p, name)).name.to_string();
            lower(&p, &item, hint).unwrap().source
        };
        let small = source("small", false);
        assert!(!small.contains("for (;;)"));
        assert_eq!(small.matches(" + ulong(1ul)").count(), 3);
        assert_eq!(small.matches(" < ulong(5ul)").count(), 4);
        for name in ["dynamic", "large", "extra"] {
            assert!(source(name, false).contains("for (;;)"));
            assert!(source(name, true).contains("#pragma unroll"));
        }
    }

    #[test]
    fn rotations_require_complementary_shifts_of_one_word() {
        let p = program(
            r#"
            pub fn half(x: u64) -> u64 { (x >> 32) | (x <<% 32) }
            pub fn right(x: u64) -> u64 { (x >> 63) | (x <<% 1) }
            pub fn left(x: u64) -> u64 { (x <<% 48) | (x >> 16) }
            pub fn other(x: u64, y: u64) -> u64 { (x >> 16) | (y <<% 48) }
            pub fn gap(x: u64) -> u64 { (x >> 16) | (x <<% 49) }
            pub fn narrow(x: u32) -> u32 { (x >> 16) | (x <<% 16) }
            fn main() {}
            "#,
        );
        let source = |name| {
            let item = p.func(function(&p, name)).name.to_string();
            lower(&p, &item, false).unwrap().source
        };
        assert!(source("half").contains("as_type<ulong>(as_type<uint2>(v0).yx)"));
        assert!(source("right").contains("as_type<uint2>(v0).yx >> 31"));
        assert!(source("left").contains("as_type<uint2>(v0) >> 16"));
        for name in ["other", "gap", "narrow"] {
            assert!(!source(name).contains("as_type"));
        }
    }

    #[test]
    fn profiled_rotations_preserve_direction_and_fall_back_safely() {
        let p = program(
            r#"
            fn split(x: u64) -> u64 { (x >> 16) | (x <<% 48) }
            pub fn via_helper(x: u64) -> u64 { split(x) }
            pub fn half(x: u64) -> u64 { (x >> 32) | (x <<% 32) }
            pub fn inverse(x: u64) -> u64 { (x <<% 16) | (x >> 48) }
            pub fn short(x: u64) -> u64 { (x >> 1) | (x <<% 63) }
            pub fn long(x: u64) -> u64 { (x >> 63) | (x <<% 1) }
            pub fn mismatch(x: u64, y: u64) -> u64 { (x >> 16) | (y <<% 48) }
            fn main() {}
            "#,
        );
        let item = |name| p.func(function(&p, name)).name.to_string();
        let source = |name, policy| {
            lower_with_policy(&p, &item(name), false, policy)
                .unwrap()
                .source
        };
        let baseline = lower(&p, &item("via_helper"), false).unwrap();
        assert_eq!(baseline.source, source("via_helper", "default"));
        assert!(lower_with_policy(&p, &item("half"), false, "invalid").is_err());
        for policy in ["default", "swizzle", "scalar", "native"] {
            let em = lower_with_policy(&p, &item("via_helper"), false, policy).unwrap();
            assert_eq!(em.params, baseline.params);
            assert_eq!(em.result, baseline.result);
            assert_eq!(em.ops, baseline.ops);
            assert!(!source("mismatch", policy).contains("as_type"));
        }
        assert!(!source("via_helper", "native").contains("as_type"));
        for (name, order) in [
            ("via_helper", "yzwx"),
            ("half", "zwxy"),
            ("inverse", "wxyz"),
        ] {
            assert!(source(name, "swizzle").contains(&format!("as_type<ushort4>(v0).{order}")));
        }
        assert_eq!(source("short", "swizzle"), source("short", "default"));
        let half = source("half", "scalar");
        assert!(half.contains("uint2(as_type<uint2>(v0).y, as_type<uint2>(v0).x)"));
        assert!(!half.contains("<< 32"));
        assert!(source("short", "scalar")
            .contains("(as_type<uint2>(v0).x >> 1) | (as_type<uint2>(v0).y << 31)"));
        assert!(source("long", "scalar")
            .contains("(as_type<uint2>(v0).y >> 31) | (as_type<uint2>(v0).x << 1)"));
    }

    #[test]
    fn mixed_rotation_classes_are_independent_and_preserve_word_exchanges() {
        let p = program(
            r#"
            pub fn one(x: u64) -> u64 { (x >> 1) | (x <<% 63) }
            pub fn back(x: u64) -> u64 { (x >> 63) | (x <<% 1) }
            pub fn half(x: u64) -> u64 { (x >> 48) | (x <<% 16) }
            pub fn word(x: u64) -> u64 { (x >> 32) | (x <<% 32) }
            pub fn other(x: u64) -> u64 { (x >> 13) | (x <<% 51) }
            pub fn different(x: u64, y: u64) -> u64 { (x >> 13) | (y <<% 51) }
            fn main() {}
        "#,
        );
        let source = |name, policy| {
            let item = p.func(function(&p, name)).name.to_string();
            lower_with_policy(&p, &item, false, policy).unwrap().source
        };
        let mut choices = BTreeSet::new();
        for policy in mixed_rotation_policies() {
            assert_eq!(source("word", policy), source("word", "default"));
            assert_eq!(source("different", policy), source("different", "default"));
            let one = source("one", policy);
            let half = source("half", policy);
            let other = source("other", policy);
            let one_policy = if one == source("one", "scalar") {
                "scalar"
            } else {
                "default"
            };
            assert_eq!(one, source("one", one_policy));
            assert_eq!(source("back", policy), source("back", one_policy));
            assert!(["default", "scalar", "swizzle"]
                .iter()
                .any(|k| source("half", k) == half));
            assert!(["default", "scalar"]
                .iter()
                .any(|k| source("other", k) == other));
            assert!(choices.insert((one, half, other)));
        }
        assert_eq!(choices.len(), 12);
    }

    #[test]
    fn array_equality_never_decays_to_pointer_comparison() {
        let p = program(
            r#"
            pub fn equal(a: u32, b: u32) -> bool {
                let x: [u32; 2] = [a, 1];
                let y: [u32; 2] = [b, 1];
                x == y
            }
            pub fn different(a: u32, b: u32) -> bool {
                let x: [u32; 2] = [a, 1];
                let y: [u32; 2] = [b, 1];
                x != y
            }
            fn main() {}
        "#,
        );
        for name in ["equal", "different"] {
            let item = p.func(function(&p, name)).name.to_string();
            assert!(lower(&p, &item, false)
                .unwrap_err()
                .contains("array comparison"));
        }
    }

    #[test]
    fn narrow_products_avoid_signed_integer_promotion() {
        let p = program("pub fn product(x: u16, y: u16) -> u16 { x *% y } fn main() {}");
        let item = p.func(function(&p, "product")).name.to_string();
        let output = lower(&p, &item, false).unwrap();
        assert_eq!(output.result.as_deref(), Some("ushort"));
        assert_eq!(output.params[0].len, None);
        assert!(output.source.contains("uint(v0) * v1"));
    }

    #[test]
    fn unsupported_or_conditional_entries_fail_closed() {
        let p = program(
            r#"
            pub fn negative(x: i64) -> i64 { x }
            pub fn guarded(x: u32) -> u32 requires x > 0 { x - 1 }
            fn main() {}
        "#,
        );
        for (name, why) in [
            ("negative", "unsupported Metal scalar"),
            ("guarded", "unconditional"),
        ] {
            let item = p.func(function(&p, name)).name.to_string();
            assert!(lower(&p, &item, false).unwrap_err().contains(why));
        }
    }
}
