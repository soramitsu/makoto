//! Translate each executable body independently. Straight-line code uses
//! immutable let bindings. Control flow passes its actual continuation through
//! each branch, skipping it on a jump. Child loops return a complete state
//! (or the final observation on return), never a guessed loop summary.
use super::{
    alignment::Hint,
    layout::{pack, unpack, var, Jump, Layout},
    values::{
        array_len, field, integer, load, operand, operand_ty, rvalue, store, tuple, ty,
        variant_pattern,
    },
};
use crate::{
    Arg, Callee, FnId, Func, LocalId, Operand, ParamMode, Pattern, Program, Stmt, StmtKind,
    SwitchArm, Ty, TypeDef,
};
use std::collections::BTreeSet;

pub(super) const LIMIT: usize = 2_000_000;

pub(super) struct Cut {
    pub(super) layout: Layout,
    pub(super) step: String,
    pub(super) induction: (String, String),
    pub(super) hint: Hint,
}

pub(super) struct Body<'a> {
    pub(super) p: &'a Program,
    pub(super) f: &'a Func,
    pub(super) cuts: Vec<Cut>,
    pub(super) calls: BTreeSet<FnId>,
    pub(super) constants: BTreeSet<u32>,
    side: char,
    traced: bool,
    left: usize,
}

fn jump(enclosing: Option<&Layout>, kind: Jump, answer: &str) -> Option<String> {
    Some(match (enclosing, kind) {
        (None, Jump::Return) => format!("some {answer}"),
        (None, _) => return None,
        (Some(_), Jump::Return) => format!("some (.inr (.ret {answer}))"),
        (Some(lp), Jump::Break(0)) => lp.finish(),
        (Some(lp), Jump::Continue(0)) => format!("some (.inl {})", lp.state()),
        (Some(lp), j) => format!("some (.inr (.{} {}))", j.name(), lp.state()),
    })
}

impl<'a> Body<'a> {
    pub(super) fn new(p: &'a Program, f: &'a Func, side: char, traced: bool) -> Self {
        Self {
            p,
            f,
            side,
            traced,
            cuts: vec![],
            calls: BTreeSet::new(),
            constants: BTreeSet::new(),
            left: LIMIT,
        }
    }

    pub(super) fn entry(&mut self) -> Option<String> {
        let args: Vec<_> = self.f.params.iter().map(|p| p.local).collect();
        let body = self.block(self.f.body.as_ref()?, None, "none")?;
        let start = if self.traced {
            "History := []"
        } else {
            "Nat := 0"
        };
        Some(format!("def {} (h : Helpers) (args : Inputs) : Option Answer :=\n  {}let tick : {start}; {body}\n", self.side, unpack(&args, false, "args")?))
    }

    fn call(&mut self, id: FnId, args: &[Arg], dst: Option<LocalId>) -> Option<String> {
        self.calls.insert(id);
        let f = self.p.fns.get(id.index())?;
        if f.params.len() != args.len() {
            return None;
        }
        let mut inputs = vec![];
        let mut writes = vec![];
        for (a, param) in args.iter().zip(&f.params) {
            inputs.push(match (a, param.mode) {
                (Arg::Value(x), ParamMode::Value) => operand(x)?,
                (Arg::Shared(p), ParamMode::Ref) => load(self.p, &self.f.locals, p)?,
                (Arg::Mut(p), ParamMode::RefMut) => {
                    writes.push(p);
                    load(self.p, &self.f.locals, p)?
                }
                (Arg::Const(i), ParamMode::Ref) => {
                    self.constants.insert(*i);
                    format!("h.const{i}")
                }
                _ => return None,
            });
        }
        // Evaluate all inputs in the same pre-state. Core loans are exclusive,
        // and a checked index is an immutable temporary. Apply sibling field
        // updates successively to retain the other fields of their shared root.
        let args = tuple(&inputs);
        let i = id.0;
        let mut out = if self.traced {
            // A reverse history retains every complete pre-call observation.
            // Even an unused result cannot hide an extra call or changed input.
            format!("let actual := {args}; let reply := h.f{i} tick.length actual; let tick := Event.call{i} actual :: tick; ")
        } else {
            format!("let reply := h.f{i} tick {args}; let tick := tick + 1; ")
        };
        for (i, p) in writes.iter().enumerate() {
            let post = field("reply", i + 1, writes.len() + 1)?;
            let root = store(self.p, &self.f.locals, p, &post)?;
            out.push_str(&format!("let {} := {root}; ", var(p.local)));
        }
        if let Some(dst) = dst {
            out.push_str(&format!(
                "let {} := {}; ",
                var(dst),
                field("reply", 0, writes.len() + 1)?
            ));
        }
        Some(out)
    }

    fn block(&mut self, block: &[Stmt], inside: Option<&Layout>, next: &str) -> Option<String> {
        if next.len() > LIMIT {
            return None;
        }
        let mut rest = next.to_owned();
        for (index, stmt) in block.iter().enumerate().rev() {
            let locals = &self.f.locals;
            let prefix = match &stmt.kind {
                StmtKind::Let { dst, rv } => {
                    let t = &locals.get(dst.index())?.ty;
                    format!(
                        "let {} : {} := {}; ",
                        var(*dst),
                        ty(self.p, t)?,
                        rvalue(self.p, locals, rv, t)?
                    )
                }
                StmtKind::BoundsCheck { dst, index, place } => {
                    let n = array_len(self.p, locals, place)?;
                    format!(
                        "let {} := {}; if {}.toNat ≥ {n} then none else ",
                        var(*dst),
                        operand(index)?,
                        var(*dst)
                    )
                }
                StmtKind::Assign { place, src } => format!(
                    "let {} := {}; ",
                    var(place.local),
                    store(self.p, locals, place, &operand(src)?)?
                ),
                StmtKind::Call {
                    dst,
                    callee: Callee::Fn(id),
                    args,
                    ..
                } => self.call(*id, args, *dst)?,
                StmtKind::If {
                    cond,
                    then_block,
                    else_block,
                } => {
                    let yes = self.block(then_block, inside, &rest)?;
                    let no = self.block(else_block, inside, &rest)?;
                    rest = format!("(if {} then ({yes}) else ({no}))", operand(cond)?);
                    String::new()
                }
                StmtKind::Switch { scrutinee, arms } => {
                    rest = self.switch(scrutinee, arms, inside, &rest)?;
                    String::new()
                }
                StmtKind::While {
                    head, cond, body, ..
                } => {
                    let mut lp = Layout::read(self.f, stmt)?;
                    let first_child = self.cuts.len();
                    let one = jump(Some(&lp), Jump::Continue(0), "")?;
                    let rendered = self.block(body, Some(&lp), &one)?;
                    let guard = format!(
                        "(if {} then ({rendered}) else ({}))",
                        operand(cond)?,
                        lp.finish()
                    );
                    let step = lp.bind()? + &self.block(head, Some(&lp), &guard)?;
                    lp.index = self.cuts.len();
                    let hint =
                        Hint::infer(&lp, &block[..index], head, body, lp.index - first_child);
                    let induction = lp.induction(self.f, stmt)?;
                    rest = self.enter(&lp, inside, &rest)?;
                    self.cuts.push(Cut {
                        layout: lp,
                        step,
                        induction,
                        hint,
                    });
                    String::new()
                }
                StmtKind::Return { value } => {
                    let mut answer = vec![
                        "tick".into(),
                        match value {
                            Some(v) => operand(v)?,
                            None => "()".into(),
                        },
                    ];
                    answer.extend(
                        self.f
                            .params
                            .iter()
                            .filter(|p| p.mode == ParamMode::RefMut)
                            .map(|p| var(p.local)),
                    );
                    rest = jump(inside, Jump::Return, &tuple(&answer))?;
                    String::new()
                }
                StmtKind::Break { depth } => {
                    rest = jump(inside, Jump::Break(*depth), "")?;
                    String::new()
                }
                StmtKind::Continue { depth } => {
                    rest = jump(inside, Jump::Continue(*depth), "")?;
                    String::new()
                }
                StmtKind::Ghost(_) => continue,
                StmtKind::Unreachable => {
                    rest = "none".into();
                    String::new()
                }
                _ => return None,
            };
            if prefix.is_empty() {
                self.left = self.left.checked_sub(rest.len())?;
            } else {
                self.left = self.left.checked_sub(prefix.len())?;
                rest.insert_str(0, &prefix);
            }
        }
        Some(rest)
    }

    fn enter(&self, lp: &Layout, inside: Option<&Layout>, rest: &str) -> Option<String> {
        let call = format!(
            "{}{} h {} {}",
            self.side,
            lp.index,
            pack(&lp.captures, false),
            lp.state()
        );
        let bind = unpack(&lp.carried, true, "z")?;
        if lp.jumps.is_empty() {
            return Some(format!("({call}).bind (fun z => {bind}{rest})"));
        }
        let mut cases = format!("| .done z => ({bind}{rest})");
        for j in &lp.jumps {
            let (unpack, next) = match j {
                Jump::Return => ("", Jump::Return),
                Jump::Break(n) => (bind.as_str(), Jump::Break(n.checked_sub(1)?)),
                Jump::Continue(n) => (bind.as_str(), Jump::Continue(n.checked_sub(1)?)),
            };
            cases.push_str(&format!(
                " | .{} z => ({unpack}{})",
                j.name(),
                jump(inside, next, "z")?
            ));
        }
        Some(format!(
            "({call}).bind (fun exit => (match exit with {cases}))"
        ))
    }

    fn switch(
        &mut self,
        x: &Operand,
        arms: &[SwitchArm],
        inside: Option<&Layout>,
        next: &str,
    ) -> Option<String> {
        let t = operand_ty(&self.f.locals, x)?;
        let v = operand(x)?;
        let mut cases = String::new();
        if let Ty::Int(i) = t {
            let mut fallback = "none".to_owned();
            for arm in arms.iter().rev() {
                let b = self.block(&arm.body, inside, next)?;
                fallback = match &arm.pattern {
                    Pattern::Int(n) => format!(
                        "(if {v} == {} then ({b}) else ({fallback}))",
                        integer(n, i)?
                    ),
                    Pattern::Wildcard => b,
                    _ => return None,
                };
                if fallback.len() > LIMIT {
                    return None;
                }
            }
            return Some(fallback);
        }
        for arm in arms {
            let name = |x: &Option<LocalId>| x.map(var).unwrap_or_else(|| "_".into());
            let pat = match &arm.pattern {
                Pattern::Bool(b) => b.to_string(),
                Pattern::Wildcard => "_".into(),
                Pattern::None => "none".into(),
                Pattern::Some(id) => format!("some {}", name(id)),
                Pattern::Bind { variant, binds } if matches!(t, Ty::Option(_)) => match *variant {
                    0 => "none".into(),
                    1 => format!("some {}", name(binds.first()?)),
                    _ => return None,
                },
                Pattern::Variant(index) | Pattern::Bind { variant: index, .. } => {
                    let Ty::Enum(id) = t else { return None };
                    let TypeDef::Enum(e) = self.p.types.get(id.index())? else {
                        return None;
                    };
                    let payload = match &arm.pattern {
                        Pattern::Bind { binds, .. } => {
                            tuple(&binds.iter().map(name).collect::<Vec<_>>())
                        }
                        _ => "_".into(),
                    };
                    variant_pattern(*index as usize, e.variants.len(), &payload)?
                }
                Pattern::Int(_) => return None,
            };
            cases.push_str(&format!(
                " | {pat} => ({})",
                self.block(&arm.body, inside, next)?
            ));
            if cases.len() > LIMIT {
                return None;
            }
        }
        Some(format!("(match {v} with{cases})"))
    }
}
