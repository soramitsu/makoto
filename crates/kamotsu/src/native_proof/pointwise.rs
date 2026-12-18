//! Extend a pointwise invariant across one checked store. Number pure expressions
//! by their children, so unfolding a composed spec does not duplicate SSA trees.
use std::collections::{BTreeSet, HashMap, HashSet};
use ukehi::term::{app, int, Bid, Bv, Carrier, Op, Term};
use ukehi::{DefinitionBodies, Goal};

type Id = usize;

#[derive(Hash, PartialEq, Eq)]
enum Node {
    Atom(Term),
    Op(Op, Id, Id),
    App(Id, Vec<Id>),
    Probe,
}

struct Values<'a> {
    defs: &'a DefinitionBodies,
    nodes: HashMap<Node, Id>,
    vars: HashMap<Bid, Id>,
    facts: HashSet<Id>,
    updates: Vec<(Id, Id, Id, Id)>,
    fuel: usize,
    calls: usize,
}

impl Values<'_> {
    fn intern(&mut self, n: Node) -> Option<Id> {
        let next = self.nodes.len();
        if next >= 4096 {
            return None;
        }
        Some(*self.nodes.entry(n).or_insert(next))
    }
    fn app(&mut self, name: &'static str, args: Vec<Id>) -> Option<Id> {
        let f = self.intern(Node::Atom(Term::Const(name)))?;
        self.intern(Node::App(f, args))
    }
    fn value(&mut self, t: &Term, env: &[(Bid, Id)], expand: bool, depth: usize) -> Option<Id> {
        if depth > 64 {
            return None;
        }
        self.fuel = self.fuel.checked_sub(1)?;
        match t {
            Term::Var(i) => env
                .iter()
                .rev()
                .find(|(v, _)| v == i)
                .map(|x| x.1)
                .or_else(|| self.vars.get(i).copied()),
            Term::Int(_)
            | Term::Nat(_)
            | Term::BTrue
            | Term::BFalse
            | Term::Const(_)
            | Term::SpecFn { .. } => self.intern(Node::Atom(t.clone())),
            Term::Infix(op, a, b) => {
                let l = self.value(a, env, expand, depth + 1)?;
                let r = self.value(b, env, expand, depth + 1)?;
                self.intern(Node::Op(*op, l, r))
            }
            Term::Let(v, _, x, b) => {
                let x = self.value(x, env, expand, depth + 1)?;
                let mut nested = env.to_vec();
                nested.push((v.id, x));
                self.value(b, &nested, expand, depth + 1)
            }
            Term::App(f, xs) if xs.len() <= 8 => {
                let args = xs
                    .iter()
                    .map(|x| self.value(x, env, expand, depth + 1))
                    .collect::<Option<Vec<_>>>()?;
                if expand && matches!(f.as_ref(), Term::SpecFn { .. }) {
                    self.calls = self.calls.checked_sub(1)?;
                    // Fresh parameters stand for the values of complete arguments. The
                    // regenerated equation retains any precondition and default branch.
                    let vars: Vec<_> = args.iter().map(|_| Bv::new("pointwise_arg")).collect();
                    let outer = vars.iter().map(|p| p.id).collect::<BTreeSet<_>>();
                    let call = app(*f.clone(), vars.iter().map(Bv::var).collect());
                    let body = self.defs.observed_body(&call, &outer)?;
                    let locals = vars.iter().map(|p| p.id).zip(args).collect::<Vec<_>>();
                    return self.value(&body, &locals, true, depth + 1);
                }
                let head = self.value(f, env, expand, depth + 1)?;
                self.intern(Node::App(head, args))
            }
            _ => None,
        }
    }
    // Only unconditional top-level conjuncts supply equalities and bounds.
    fn assume(&mut self, t: &Term, depth: usize) -> Option<()> {
        if depth > 64 {
            return None;
        }
        self.fuel = self.fuel.checked_sub(1)?;
        match t {
            Term::Infix(Op::And, a, b) => {
                self.assume(a, depth + 1)?;
                self.assume(b, depth + 1)?;
            }
            Term::Infix(Op::Eq, l, r) => {
                let Term::Var(v) = l.as_ref() else {
                    return Some(());
                };
                if !self.vars.contains_key(v) {
                    return Some(());
                }
                if let Some(id) = self.value(r, &[], false, 0) {
                    self.vars.insert(*v, id);
                    if let Some([s, i, x]) = args(r, "Makoto.Seq.update") {
                        let source = self.value(s, &[], false, 0)?;
                        let index = self.value(i, &[], false, 0)?;
                        let word = self.value(x, &[], false, 0)?;
                        self.updates.push((id, source, index, word));
                    }
                }
            }
            Term::Infix(Op::Le | Op::Lt, _, _) => {
                if let Some(id) = self.value(t, &[], false, 0) {
                    self.facts.insert(id);
                }
            }
            _ => {}
        }
        Some(())
    }
}

fn args<'t>(t: &'t Term, name: &'static str) -> Option<&'t [Term]> {
    let Term::App(f, xs) = t else { return None };
    (f.as_ref() == &Term::Const(name)).then_some(xs)
}

struct Prefix<'a> {
    k: Bid,
    end: &'a Term,
    seq: &'a Term,
    value: &'a Term,
}
fn prefix(t: &Term) -> Option<Prefix<'_>> {
    let Term::Forall(v, Carrier::Int, p) = t else {
        return None;
    };
    let Term::Infix(Op::Imp, guard, body) = p.as_ref() else {
        return None;
    };
    let Term::Infix(Op::And, lo, hi) = guard.as_ref() else {
        return None;
    };
    let (Term::Infix(Op::Le, zero, i), Term::Infix(Op::Lt, j, end)) = (lo.as_ref(), hi.as_ref())
    else {
        return None;
    };
    let Term::Infix(Op::Eq, a, b) = body.as_ref() else {
        return None;
    };
    if **zero != int(0) || **i != v.var() || **j != v.var() {
        return None;
    }
    for (read, value) in [(a, b), (b, a)] {
        if let Some([seq, ix]) = args(read, "Makoto.Seq.get") {
            if ix == &v.var() {
                return Some(Prefix {
                    k: v.id,
                    end,
                    seq,
                    value,
                });
            }
        }
    }
    None
}

fn check(g: &Goal, defs: &DefinitionBodies) -> Option<()> {
    let post = prefix(&g.claim)?;
    if g.hyps.len() > 256 || g.binders.len() > 256 {
        return None;
    }
    let mut state = Values {
        defs,
        nodes: HashMap::new(),
        vars: HashMap::new(),
        facts: HashSet::new(),
        updates: Vec::new(),
        fuel: 16_384,
        calls: 32,
    };
    for b in &g.binders {
        let id = state.intern(Node::Atom(b.bv.var()))?;
        if state.vars.insert(b.bv.id, id).is_some() {
            return None;
        }
    }
    if state.vars.contains_key(&post.k) {
        return None;
    }
    for h in &g.hyps {
        state.assume(&h.term, 0)?;
    }
    let output = state.value(post.seq, &[], false, 0)?;
    let end = state.value(post.end, &[], false, 0)?;
    let probe = state.intern(Node::Probe)?;
    let target = state.value(post.value, &[(post.k, probe)], false, 0)?;
    let one = state.value(&int(1), &[], false, 0)?;
    for (result, source, index, word) in state.updates.clone() {
        if result != output || end != state.intern(Node::Op(Op::Add, index, one))? {
            continue;
        }
        let n = state.app("Makoto.Seq.len", vec![source])?;
        let inside = state.intern(Node::Op(Op::Lt, index, n))?;
        if !state.facts.contains(&inside) {
            continue;
        }
        for h in &g.hyps {
            let Some(old) = prefix(&h.term) else { continue };
            if state.vars.contains_key(&old.k)
                || state.value(old.seq, &[], false, 0) != Some(source)
                || state.value(old.end, &[], false, 0) != Some(index)
                || state.value(old.value, &[(old.k, probe)], false, 0) != Some(target)
            {
                continue;
            }
            // At k=index, the goal's own lower guard gives 0 <= index and
            // the checked upper bound makes the store observable. Every other
            // integer 0 <= k < index+1 is in the old invariant's range.
            if state.value(post.value, &[(post.k, index)], true, 0) == Some(word) {
                return Some(());
            }
        }
    }
    None
}

pub(super) fn establish(g: &Goal, defs: &DefinitionBodies) -> bool {
    check(g, defs).is_some()
}

#[cfg(test)]
mod tests {
    use super::*;

    const SOURCE: &str = r#"
spec fn step(x: u64) -> u64 { let a = x ^ (x >> 3); a *% 19 }
spec fn image(x: u64, seed: u64) -> u64 { step(step(x ^ seed)) }
fn map(out: &mut [u64], input: &[u64], seed: u64)
    requires out.len() == input.len()
{
    let mut i: usize = 0;
    while i < out.len()
        invariant i <= out.len() && out.len() == input.len()
        invariant forall |k in 0..i| out[k] == image(input[k], seed)
        decreases out.len() - i
    {
        let t = input[i] ^ seed;
        let u = (t ^ (t >> 3)) *% 19;
        out[i] = (u ^ (u >> 3)) *% 19;
        i += 1;
    }
}
fn main() {}
"#;

    fn generated(src: &str) -> (crate::prove::Generated, usize, DefinitionBodies) {
        let checked = makoto_front::check_package(
            &[("src/main.mkt", src.as_bytes())],
            &makoto_front::Options {
                package: "test_map".into(),
                granted: None,
            },
        )
        .unwrap();
        let defs = DefinitionBodies::from_program(&checked.program).unwrap();
        let obligations = ukehi::enumerate(&checked.program).unwrap();
        let bundle = ukehi::emit(&checked.program, &obligations).unwrap();
        let index = obligations
            .list
            .iter()
            .position(|o| o.id.ends_with(".invariant_preserved.2"))
            .unwrap();
        let generated = crate::prove::Generated {
            closed_tests: None,
            obligations,
            bundle,
            store: Default::default(),
            spec_fns: Vec::new(),
        };
        (generated, index, defs)
    }

    #[test]
    fn extends_the_checked_prefix_for_composed_definitions() {
        let (generated, index, d) = generated(SOURCE);
        let g = generated.obligations.list[index].goal.clone();
        assert!(establish(&g, &d));
        let mut no_history = g.clone();
        no_history.hyps.retain(|h| prefix(&h.term).is_none());
        assert!(!establish(&no_history, &d));
        let mut no_bound = g;
        no_bound
            .hyps
            .retain(|h| !matches!(h.term, Term::Infix(Op::Lt, _, _)));
        assert!(!establish(&no_bound, &d));
    }

    #[test]
    fn serialized_pointwise_store_is_checked_under_its_own_rule_and_profile() {
        use super::super::{base, identity, produce, replay, PROFILE};
        use crate::prove::Outcome;
        use serde_json::{json, Value};

        let (goals, i, defs) = generated(SOURCE);
        let root = base(&goals, &identity().kernel.build);
        let Outcome::Accepted { evidence, .. } = produce(&defs, &goals, root, i) else {
            panic!("the pointwise source invariant must produce a certificate");
        };
        let certificate: Value = serde_json::from_slice(&evidence).unwrap();
        assert_eq!(certificate["translation"], "pointwise_store");
        assert_eq!(certificate["profile"], PROFILE);
        assert!(replay(&defs, &goals, root, i, &evidence).accepted());
        for (field, replacement) in [
            ("translation", json!("congruence")),
            ("translation", json!("unknown_store")),
            ("profile", json!("makoto-linear/2")),
            ("weights", json!([[0]])),
        ] {
            let mut changed = certificate.clone();
            changed[field] = replacement;
            let bytes = makoto_base::to_canonical(&changed).unwrap();
            assert!(
                !replay(&defs, &goals, root, i, bytes.as_bytes()).accepted(),
                "{field}"
            );
        }

        let (mutant, j, mutant_defs) = generated(&SOURCE.replace("out[i] =", "out[0] ="));
        let mutant_root = base(&mutant, &identity().kernel.build);
        let mut forged = certificate;
        forged["base"] = json!(mutant_root);
        forged["goal"] = json!(mutant.bundle.goal_names[j].digest);
        let bytes = makoto_base::to_canonical(&forged).unwrap();
        assert!(!replay(&mutant_defs, &mutant, mutant_root, j, bytes.as_bytes()).accepted());
    }

    #[test]
    fn refuses_a_changed_store_definition_index_or_successor() {
        for (old, new) in [
            (
                "out[i] = (u ^ (u >> 3)) *% 19",
                "out[i] = (u ^ (u >> 3)) *% 17",
            ),
            ("let a = x ^ (x >> 3)", "let a = x ^ (x >> 4)"),
            ("out[i] =", "out[0] ="),
            ("i += 1", "i += 2"),
            ("input[i] ^ seed", "input[0] ^ seed"),
            ("step(step(x ^ seed))", "step(x ^ seed)"),
        ] {
            let (g, i, d) = generated(&SOURCE.replace(old, new));
            assert!(!establish(&g.obligations.list[i].goal, &d), "{new}");
        }
    }
}
