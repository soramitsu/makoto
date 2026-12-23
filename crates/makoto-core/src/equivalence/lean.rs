//! Kernel-checkable full-state comparisons of obligation-checked Core.
//!
//! The shared-step proof uses Core's symbolic comparison for call alignment.
//! If the loop shapes differ, check each body independently for fault freedom
//! and include the entire typed call history in the generated Lean theorem.
//! No inferred iteration count, opaque result or alignment is an axiom.
mod alignment;
mod emit;
mod layout;
mod values;

use crate::{FnId, Func, ParamMode, Program, StmtKind};
use alignment::{Action, Group};
use emit::{Body, Cut};
use layout::{shape, Jump};
use serde_json::{json, Value as Json};
use values::{product, ty};

pub const METHOD: &str = "core-lean-full-state-v1";

/// Produce an obligation, never a successful Lean certificate. A consumer
/// must kernel-check the entire returned module, including the axiom report,
/// and regenerate it from checked Core when replaying a claim.
pub fn generate(p: &Program, a: FnId, b: FnId) -> Result<(String, Json), String> {
    let mutable = super::inputs(p, a, b)?;
    let depth = nesting(p.func(a)).max(nesting(p.func(b)));
    // The typed syntax traversal (including Core's ghost erasure) is
    // recursive. Size its stack from the actual syntax without imposing a
    // separate nesting policy on the proof. Allocation failure stays open.
    let size = depth
        .checked_mul(64 * 1024)
        .and_then(|n| n.checked_add(2 * 1024 * 1024))
        .ok_or("Core traversal exceeds the available stack address space")?;
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size(size)
            .spawn_scoped(scope, || generate_checked(p, a, b, &mutable))
            .map_err(|e| format!("cannot allocate Lean translation stack: {e}"))?
            .join()
            .map_err(|_| "Lean translation aborted")?
    })
}

fn nesting(f: &Func) -> usize {
    let mut todo = vec![(0, f.body.as_deref().unwrap_or_default())];
    let mut max = 0;
    while let Some((level, block)) = todo.pop() {
        max = max.max(level);
        for stmt in block {
            match &stmt.kind {
                StmtKind::While { head, body, .. } => {
                    todo.extend([(level + 1, head.as_slice()), (level + 1, body.as_slice())])
                }
                StmtKind::If {
                    then_block,
                    else_block,
                    ..
                } => todo.extend([
                    (level + 1, then_block.as_slice()),
                    (level + 1, else_block.as_slice()),
                ]),
                StmtKind::Switch { arms, .. } => {
                    todo.extend(arms.iter().map(|a| (level + 1, a.body.as_slice())))
                }
                _ => (),
            }
        }
    }
    max
}

fn generate_checked(
    p: &Program,
    a: FnId,
    b: FnId,
    mutable: &[usize],
) -> Result<(String, Json), String> {
    use super::semantic::{prove, Scope::Full};
    if let Some(mut report) = super::symbolic(p, a, b, mutable, Full) {
        if let Some((source, n, _)) = module(p, p.func(a), p.func(b), false) {
            report["status"] = json!("pending");
            report["method"] = json!(METHOD);
            report["lean_loops"] = json!(n);
            return Ok((source, report));
        }
    }
    // Self-comparison explores every reachable path under arbitrary replies,
    // including possible faults, independently of the other entry. Only Lean
    // can establish the cross-entry claim on this path.
    let safety =
        |id| prove(p, id, id, Full).ok_or("could not establish full-state safety for each entry");
    let (l, r) = (safety(a)?, safety(b)?);
    let (source, n, alignment) = module(p, p.func(a), p.func(b), true).ok_or(
        "unsupported loop alignment, incompatible layouts, or exhausted translation budget",
    )?;
    let helpers: Vec<_> = l.helpers.union(&r.helpers).collect();
    let report = json!({
        "status":"pending","method":METHOD,"scope":super::STATE_SCOPE,"domain":"all",
        "input_coordinates":l.input_coordinates,"mutable_parameters":mutable,"opaque_helpers":helpers,
        "lean_loops":n,"alignment":alignment,"max_loop_depth":l.loop_depth.max(r.loop_depth),
        "safety_checks":[{"decision_nodes":l.decision_nodes,"return_paths":l.paths},
                         {"decision_nodes":r.decision_nodes,"return_paths":r.paths}]
    });
    Ok((source, report))
}

fn signature(p: &Program, f: &Func, clock: Option<&str>) -> Option<(String, String)> {
    let mut args = vec![];
    let mut outputs: Vec<_> = clock.map(str::to_owned).into_iter().collect();
    outputs.push(ty(p, &f.ret)?);
    for param in &f.params {
        let t = ty(p, &f.locals.get(param.local.index())?.ty)?;
        match param.mode {
            ParamMode::RefMut => outputs.push(t.clone()),
            ParamMode::Ghost => return None,
            ParamMode::Ref | ParamMode::Value => (),
        }
        args.push(t);
    }
    Some((product(&args), product(&outputs)))
}

fn module(p: &Program, a: &Func, b: &Func, traced: bool) -> Option<(String, usize, Json)> {
    let mut left = Body::new(p, a, 'L', traced);
    let mut right = Body::new(p, b, 'R', traced);
    let (l, r) = (left.entry()?, right.entry()?);
    let plan = alignment::plan(&left.cuts, &right.cuts, traced)?;
    let mut rules = Rules {
        traced,
        ..Rules::default()
    };
    let (inputs, answer) = signature(p, a, Some(rules.clock()))?;
    let mut out = include_str!("lean/Semantics.lean").to_owned();
    if traced {
        out.push_str(include_str!("lean/Alignment.lean"));
    }
    out.push_str(
        r#"
namespace MakotoProof
open MakotoLoop
noncomputable section
set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
local instance {α β : Type} [Inhabited α] : Inhabited (Sum α β) := ⟨Sum.inl default⟩

"#,
    );
    let mut fields = String::new();
    for i in left.constants.union(&right.constants) {
        fields.push_str(&format!(
            "  const{i} : {}\n",
            ty(p, &p.consts.get(*i as usize)?.ty)?
        ));
    }
    if traced {
        out.push_str("inductive Event where\n");
    }
    for id in left.calls.union(&right.calls) {
        let (args, result) = signature(p, p.fns.get(id.index())?, None)?;
        if traced {
            out.push_str(&format!("  | call{} (args : {args})\n", id.0));
        }
        fields.push_str(&format!("  f{} : Nat → {args} → {result}\n", id.0));
    }
    if traced {
        out.push_str("abbrev History := List Event\n");
    }
    out.push_str(&format!(
        "abbrev Inputs := {inputs}\nabbrev Answer := {answer}\nstructure Helpers where\n{fields}\n"
    ));
    let mut evidence = vec![];
    for action in &plan {
        match *action {
            Action::Expand(side, i, n) => {
                let entry = if side == 'L' { &left } else { &right };
                let cut = &entry.cuts[i];
                let key = format!("{side}{i}");
                out.push_str(&types(p, entry.f, cut, &key, rules.clock())?);
                let params = params(&key);
                out.push_str(&step(side, cut, &key));
                out.push_str(&format!("theorem expose{key} {params} : {key} h c s = peel ({side}step{i} h c) {n} s := (peel_eq _ _ _).symm\n"));
                rules
                    .lemmas
                    .extend([format!("expose{key}"), format!("{side}step{i}")]);
                evidence.push(json!({"expose":key,"steps":n}));
            }
            Action::Pair(i, j, group) => {
                out.push_str(&pair(
                    p,
                    [a, b],
                    [&left.cuts[i], &right.cuts[j]],
                    group,
                    &mut rules,
                )?);
                if traced {
                    evidence.push(
                        json!({"pair":[i,j],"steps":group.extra.map(|x|x+1),"prefix":group.prefix}),
                    );
                }
            }
        }
        if out.len() > emit::LIMIT {
            return None;
        }
    }
    out.push_str(&l);
    out.push_str(&r);
    out.push_str("\ntheorem equivalent (h : Helpers) (args : Inputs) :\n    ∃ o, L h args = some o ∧ R h args = some o := by\n");
    out.push_str(&rules.solve("L, R"));
    out.push_str("end\nend MakotoProof\n#print axioms MakotoProof.equivalent\n");
    (out.len() <= emit::LIMIT).then_some((
        out,
        plan.len(),
        json!({"left_loops":left.cuts.len(),"right_loops":right.cuts.len(),"proof":evidence}),
    ))
}

fn types(p: &Program, f: &Func, cut: &Cut, key: &str, clock: &str) -> Option<String> {
    let lp = &cut.layout;
    let c = shape(p, f, &lp.captures, None)?;
    let s = shape(p, f, &lp.carried, Some(clock))?;
    let mut out = format!("abbrev C{key} := {c}\nabbrev S{key} := {s}\n");
    if lp.jumps.is_empty() {
        out.push_str(&format!("abbrev O{key} := S{key}\n"));
    } else {
        out.push_str(&format!("inductive O{key} where\n  | done (s : S{key})\n"));
        for j in &lp.jumps {
            let t = if *j == Jump::Return {
                "Answer".into()
            } else {
                format!("S{key}")
            };
            out.push_str(&format!("  | {} (s : {t})\n", j.name()));
        }
        out.push_str("  deriving Inhabited\n");
    }
    Some(out)
}

fn params(key: &str) -> String {
    format!("(h : Helpers) (c : C{key}) (s : S{key})")
}

fn step(side: char, cut: &Cut, key: &str) -> String {
    let i = cut.layout.index;
    let params = params(key);
    format!("def {side}step{i} {params} : Option (Sum S{key} O{key}) :=\n  {}\ndef {side}{i} {params} := loop ({side}step{i} h c) s\n",cut.step)
}

fn pair(
    p: &Program,
    [a, b]: [&Func; 2],
    [x, y]: [&Cut; 2],
    group: Group,
    rules: &mut Rules,
) -> Option<String> {
    let (i, j) = (x.layout.index, y.layout.index);
    let key = i.to_string();
    let mut out = types(p, a, x, &key, rules.clock())?;
    if out != types(p, b, y, &key, rules.clock())? {
        return None;
    }
    let bind = x.layout.bind()?;
    let (inv, rank) = &x.induction;
    let params = params(&key);
    out.push_str(&format!("def inv{i} (c : C{i}) (s : S{i}) : Prop := {bind}{inv}\ndef rank{i} (c : C{i}) (s : S{i}) : Nat := {bind}{rank}\n"));
    out.push_str(&step('L', x, &key));
    out.push_str(&step('R', y, &key));
    let apply = if group.extra == [0; 2] {
        "paired _ _".into()
    } else {
        format!("pairedStride _ _ {} {}", group.extra[0], group.extra[1])
    };
    out.push_str(&format!(
        r#"theorem check{i} {params} (ok : inv{i} c s) :
    ∃ z, L{i} h c s = some z ∧ R{j} h c s = some z := by
  apply {apply} (inv{i} c) (rank{i} c) _ _ ok
  intro u hu
  simp only [inv{i}] at hu
"#
    ));
    out.push_str(&rules.solve(&format!("Lstep{i}, Rstep{j}, inv{i}, rank{i}")));
    out.push_str(&format!(
        "def total{i} {params} := (L{i} h c s).getD default\n"
    ));
    for (side, k, peel) in [('L', i, group.prefix[0]), ('R', j, group.prefix[1])] {
        let mut lhs = format!("{side}{k} h c s");
        if peel > 0 {
            out.push_str(&format!("theorem start{side}{k} {params} : {lhs} = resume ({side}step{k} h c) {peel} s := (resume_eq _ _ _).symm\n"));
            lhs = format!("loop ({side}step{k} h c) s");
            rules
                .lemmas
                .extend([format!("start{side}{k}"), format!("{side}step{k}")]);
        }
        out.push_str(&format!(
            r#"theorem norm{side}{k} {params} (ok : inv{i} c s) :
    {lhs} = some (total{i} h c s) := by
  obtain ⟨z, hl, hr⟩ := check{i} h c s ok
"#
        ));
        if peel > 0 {
            out.push_str(&format!("  change {side}{k} h c s = _\n"));
        }
        out.push_str(&format!("  simp [total{i}, hl, hr]\n"));
        rules.lemmas.push(format!("norm{side}{k}"));
    }
    rules.inv.push(format!("inv{i}"));
    Some(out)
}

#[derive(Default)]
struct Rules {
    traced: bool,
    lemmas: Vec<String>,
    inv: Vec<String>,
}

impl Rules {
    fn clock(&self) -> &'static str {
        if self.traced {
            "History"
        } else {
            "Nat"
        }
    }

    fn solve(&self, defs: &str) -> String {
        let mut lemmas = defs.to_owned();
        for name in &self.lemmas {
            lemmas.push_str(&format!(", {name}"));
        }
        let mut disch = "BitVec.le_def, BitVec.lt_def".to_owned();
        for name in &self.inv {
            disch.push_str(&format!(", {name}"));
        }
        let mut after_split = String::new();
        let split = if self.traced {
            lemmas.push_str(", peel, stride, resume");
            // A peeled step can establish the invariant of the remaining
            // loop only after the guard has been split into its two cases.
            let norms: Vec<_> = self
                .lemmas
                .iter()
                .filter(|l| l.starts_with("norm"))
                .map(String::as_str)
                .collect();
            if !norms.is_empty() {
                after_split=format!("  all_goals try simp (disch := first | assumption | (simp_all [{disch}] <;> omega) | fail) [{}, -Prod.exists]\n",norms.join(", "));
            }
            "  all_goals repeat' (split at * <;> (try simp_all [BitVec.add_comm, -Prod.exists]) <;> subst_vars)\n  all_goals try simp_all [BitVec.add_comm, -Prod.exists]"
        } else {
            "  all_goals repeat' (split <;> try simp_all [BitVec.add_comm, -Prod.exists])"
        };
        format!(
            r#"  simp (disch := first | assumption | (simp_all [{disch}] <;> omega) | fail) [{lemmas}, BitVec.add_comm, -Prod.exists]
{split}
  all_goals try simp_all [-Prod.exists, BitVec.le_def, BitVec.lt_def, BitVec.toNat_not, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_eq]
{after_split}  all_goals omega
"#
        )
    }
}

#[cfg(test)]
mod tests;
