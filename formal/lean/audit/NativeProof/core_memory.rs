//! Audit adapter for the borrowed, initialized production interpreter.
//! kernel.rs is copied byte-for-byte with a read-only accessor appended.
mod kernel;

use makoto_core::{
    Arg, BinOp, Block, Callee, ConstVal, FnId, Func, IntTy, Operand, ParamMode, Place, Program,
    Proj, Rvalue, StmtKind, Ty, UnOp,
};
use makoto_interp::Interpreter;
use std::collections::{BTreeMap, BTreeSet};

type Result<T> = std::result::Result<T, String>;

fn list<T>(xs: &[T], print: impl FnMut(&T) -> Result<String>) -> Result<String> {
    let terms: Vec<_> = xs.iter().map(print).collect::<Result<_>>()?;
    Ok(format!("[{}]", terms.join(",")))
}

fn ty(t: &Ty) -> Result<String> {
    Ok(match t {
        Ty::Bool => ".flag".into(),
        Ty::Int(IntTy::U64) => ".word".into(),
        Ty::Int(IntTy::Usize) => ".size".into(),
        Ty::Int(IntTy::U32) => ".shift".into(),
        Ty::Array(element, n) if **element == Ty::Int(IntTy::U64) => format!("(.array {n})"),
        Ty::Slice(element) if **element == Ty::Int(IntTy::U64) => ".slice".into(),
        _ => return Err(format!("unsupported executable type {t:?}")),
    })
}

fn operand(o: &Operand) -> Result<String> {
    Ok(match o {
        Operand::Copy(n) => format!("(.copy {})", n.0),
        Operand::Const(ConstVal::Bool(b)) => format!("(.bool {b})"),
        Operand::Const(ConstVal::Int { ty: tag, value }) => {
            let n: u64 = value.parse().map_err(|_| "invalid machine literal")?;
            if !tag.contains(i128::from(n)) || n.to_string() != *value {
                return Err("noncanonical or out-of-range machine literal".into());
            }
            format!("(.number {} {n})", ty(&Ty::Int(*tag))?)
        }
        _ => return Err(format!("unsupported operand {o:?}")),
    })
}

fn place(p: &Place) -> Result<String> {
    let ix = match p.proj.as_slice() {
        [] => "none".into(),
        [Proj::Index(i)] => format!("(some {})", i.0),
        _ => return Err("unsupported place projection".into()),
    };
    Ok(format!("⟨{},{ix}⟩", p.local.0))
}

fn bin(o: BinOp) -> Result<&'static str> {
    Ok(match o {
        BinOp::Add => "add",
        BinOp::Sub => "sub",
        BinOp::Mul => "mul",
        BinOp::Div => "div",
        BinOp::Shr => "shr",
        BinOp::BitAnd => "mask",
        BinOp::Eq => "eq",
        BinOp::Ne => "ne",
        BinOp::Lt => "lt",
        BinOp::Le => "le",
        BinOp::Gt => "gt",
        _ => return Err(format!("unsupported binary operation {o:?}")),
    })
}

fn expr(e: &Rvalue) -> Result<String> {
    Ok(match e {
        Rvalue::Use(a) => format!("(.use {})", operand(a)?),
        Rvalue::Binary { op, lhs, rhs } => format!(
            "(.binary .{} {} {})",
            bin(*op)?,
            operand(lhs)?,
            operand(rhs)?
        ),
        Rvalue::Unary { op: UnOp::Not, arg } => format!("(.neg {})", operand(arg)?),
        Rvalue::Load(p) => format!("(.load {})", place(p)?),
        Rvalue::Len(p) => format!("(.len {})", place(p)?),
        Rvalue::Array(xs) => format!("(.array {})", list(xs, operand)?),
        Rvalue::Repeat { elem, len } => format!("(.repeat {} {len})", operand(elem)?),
        _ => return Err(format!("unsupported rvalue {e:?}")),
    })
}

fn arg(a: &Arg) -> Result<String> {
    Ok(match a {
        Arg::Value(v) => format!("(.value {})", operand(v)?),
        Arg::Shared(p) if p.proj.is_empty() => format!("(.shared {})", p.local.0),
        Arg::Mut(p) if p.proj.is_empty() => format!("(.mutable {})", p.local.0),
        _ => return Err("unsupported call argument".into()),
    })
}

fn block(b: &Block, calls: &mut BTreeSet<FnId>) -> Result<String> {
    list(b, |s| {
        Ok(match &s.kind {
            StmtKind::Let { dst, rv } => format!("(.letv {} {})", dst.0, expr(rv)?),
            StmtKind::Assign { place: p, src } => {
                format!("(.assign {} {})", place(p)?, operand(src)?)
            }
            StmtKind::BoundsCheck {
                dst,
                index,
                place: p,
            } => format!("(.bounds {} {} {})", dst.0, operand(index)?, place(p)?),
            StmtKind::If {
                cond,
                then_block,
                else_block,
            } => format!(
                "(.branch {} {} {})",
                operand(cond)?,
                block(then_block, calls)?,
                block(else_block, calls)?
            ),
            StmtKind::While {
                head, cond, body, ..
            } => format!(
                "(.loop {} {} {})",
                block(head, calls)?,
                operand(cond)?,
                block(body, calls)?
            ),
            StmtKind::Call {
                dst: Some(d),
                callee: Callee::Fn(f),
                args,
                ghost_args,
            } if ghost_args.is_empty() => {
                calls.insert(*f);
                format!("(.call {} {} {})", d.0, f.0, list(args, arg)?)
            }
            StmtKind::Return { value: Some(v) } => format!("(.ret {})", operand(v)?),
            _ => return Err(format!("unsupported executable statement at {:?}", s.site)),
        })
    })
}

fn function(f: &Func, calls: &mut BTreeSet<FnId>) -> Result<String> {
    if f.intrinsic.is_some() || !f.effects.is_empty() || f.locals.iter().any(|l| l.ghost) {
        return Err("unexpected effects, intrinsic or ghost local".into());
    }
    let locals = list(&f.locals, |l| ty(&l.ty))?;
    let mut params = Vec::new();
    for (index, p) in f.params.iter().enumerate() {
        if p.local.index() != index {
            return Err("parameter outside its positional frame slot".into());
        }
        let mode = match p.mode {
            ParamMode::Value => "value",
            ParamMode::Ref => "shared",
            ParamMode::RefMut => "mutable",
            ParamMode::Ghost => return Err("ghost parameter".into()),
        };
        let slot = f.locals.get(index).ok_or("undeclared parameter slot")?;
        params.push(format!("(.{mode},{})", ty(&slot.ty)?));
    }
    let body = block(f.body.as_ref().ok_or("missing body")?, calls)?;
    Ok(format!(
        "⟨{locals},⟨[{}],{}⟩,{body}⟩",
        params.join(","),
        ty(&f.ret)?
    ))
}

fn emit(program: &Program, entry: FnId) -> Result<String> {
    let mut waiting = BTreeSet::from([entry]);
    let mut seen = BTreeMap::new();
    let mut names = BTreeSet::new();
    while let Some(id) = waiting.pop_first() {
        if seen.contains_key(&id) {
            continue;
        }
        let f = program.fns.get(id.index()).ok_or("unknown function ID")?;
        let name = f.name.name.as_str();
        if f.name.module != "main"
            || !matches!(name, "contradiction" | "add_product" | "add_at" | "greater")
            || !names.insert(name)
        {
            return Err(format!("unexpected reachable function {}", f.name));
        }
        if id == entry && name != "contradiction" {
            return Err("unexpected actual entry".into());
        }
        seen.insert(id, function(f, &mut waiting)?);
    }
    if names.len() != 4 {
        return Err("incomplete reachable program".into());
    }
    let mut text = format!("def observedEntry : Nat := {}\n", entry.0);
    for (id, body) in &seen {
        text.push_str(&format!("def observedFn{} : TypedFn := {body}\n", id.0));
    }
    text.push_str("def observedProgram : RuntimeTrace.Program\n");
    for id in seen.keys() {
        text.push_str(&format!("  | {} => some observedFn{}\n", id.0, id.0));
    }
    text.push_str("  | _ => none\n");
    Ok(text)
}

fn mutate(b: &mut Block, variant: &str, alternate: FnId) -> bool {
    for s in b {
        match &mut s.kind {
            StmtKind::Let {
                rv: Rvalue::Binary { op, lhs, rhs },
                ..
            } => match variant {
                "opcode" if *op == BinOp::Add => {
                    *op = BinOp::Sub;
                    return true;
                }
                "operands"
                    if *op == BinOp::Gt
                        && matches!((&*lhs, &*rhs), (Operand::Copy(_), Operand::Copy(_)))
                        && lhs != rhs =>
                {
                    std::mem::swap(lhs, rhs);
                    return true;
                }
                _ => {}
            },
            StmtKind::Call {
                args,
                callee: Callee::Fn(f),
                ..
            } => {
                if variant == "arguments" && args.len() == 4 && args[1] != args[2] {
                    args.swap(1, 2);
                    return true;
                }
                if variant == "callee" && args.len() == 2 {
                    *f = alternate;
                    return true;
                }
            }
            StmtKind::If {
                cond,
                then_block,
                else_block,
            } => {
                if variant == "branch" && matches!(cond, Operand::Copy(_)) {
                    *cond = Operand::Const(ConstVal::Bool(false));
                    return true;
                }
                if mutate(then_block, variant, alternate) || mutate(else_block, variant, alternate)
                {
                    return true;
                }
            }
            StmtKind::While { head, body, .. } => {
                if mutate(head, variant, alternate) || mutate(body, variant, alternate) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn main() -> Result<()> {
    let (memory, entry) = kernel::borrow_live()?;
    let mode = std::env::args().nth(1).ok_or("missing mode")?;
    if mode == "original" {
        print!("{}", emit(memory, entry)?);
        return Ok(());
    }
    let target = match mode.as_str() {
        "opcode" => "add_at",
        "operands" | "branch" => "greater",
        "arguments" | "callee" => "contradiction",
        _ => return Err("unknown mutation".into()),
    };
    let mut altered = memory.clone();
    let alternate = FnId(altered.fns.len().try_into().unwrap());
    if mode == "callee" {
        let mut other = altered
            .fns
            .iter()
            .find(|f| f.name.name == "greater")
            .unwrap()
            .clone();
        other.name.name = "different_greater".into();
        altered.fns.push(other);
    }
    let f = altered
        .fns
        .iter_mut()
        .find(|f| f.name.name == target)
        .unwrap();
    if !mutate(f.body.as_mut().unwrap(), &mode, alternate) {
        return Err("missing mutation site".into());
    }
    let checked =
        Interpreter::new(&altered).map_err(|e| format!("mutation failed Core validation: {e}"))?;
    eprintln!("Core validator accepted {mode}");
    print!("{}", emit(checked.program(), entry)?);
    Ok(())
}
