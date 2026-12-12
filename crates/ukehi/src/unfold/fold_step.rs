//! A single constructor equation of an admitted linked map fold.
//! The reduction is valid only on the declared domain. Instantiating the
//! Option domain at Some(n) reduces its universal premise to the payload
//! guard by constructor injectivity. No recursive call in the RHS is reduced.
use super::{structural::same_under, DefinitionBodies};
use crate::term::{app1, eq, Carrier, Op, Pat, Term};
use crate::Goal;

impl DefinitionBodies {
    /// Recognize the whole equation, including its domain hypotheses.
    /// No theorem about an arbitrary nonempty history is inferred here.
    pub fn fold_step(&self, g: &Goal) -> bool {
        let [m, n] = g.binders.as_slice() else {
            return false;
        };
        let [map, node] = g.hyps.as_slice() else {
            return false;
        };
        let Term::Infix(Op::Eq, lhs, rhs) = &g.claim else {
            return false;
        };
        let Term::App(head, args) = lhs.as_ref() else {
            return false;
        };
        let Term::SpecFn { module, name } = head.as_ref() else {
            return false;
        };
        if m.bv.id == n.bv.id
            || !matches!(m.carrier, Carrier::Map(..))
            || !matches!(n.carrier, Carrier::Named { .. })
            || args.as_slice() != [m.bv.var(), app1("some", n.bv.var())]
        {
            return false;
        }

        let Some(def) = self.recursive_body(module, name) else {
            return false;
        };
        let [(acc, ty), (history, option)] = def.params.as_slice() else {
            return false;
        };
        let Term::CDite(result, guard, domain, yes, _) = &def.term else {
            return false;
        };
        if *ty != m.carrier
            || result != ty
            || def.result != *ty
            || !matches!(option, Carrier::Option(t) if **t == n.carrier)
        {
            return false;
        }
        let Term::Infix(Op::And, map_guard, history_guard) = domain.as_ref() else {
            return false;
        };
        let Term::Forall(w, payload, premise) = history_guard.as_ref() else {
            return false;
        };
        let Term::Infix(Op::Imp, tag, facts) = premise.as_ref() else {
            return false;
        };
        if payload != &n.carrier || **tag != eq(Term::Var(*history), app1("some", w.var())) {
            return false;
        }

        let Term::Let(local, sort, value, body) = yes.as_ref() else {
            return false;
        };
        let Term::Match(subject, arms) = body.as_ref() else {
            return false;
        };
        let [(Pat::None, _), (Pat::Some(Some(b)), step)] = arms.as_slice() else {
            return false;
        };
        let ids = [*acc, *history, guard.id, w.id, local.id, b.id];
        if ids.iter().enumerate().any(|(i, v)| ids[..i].contains(v))
            || sort != option
            || **value != Term::Var(*history)
            || **subject != local.var()
            || !matches!(step, Term::App(f, _) if f == head)
        {
            return false;
        }

        // Only explicitly paired variables are available. In particular the
        // step cannot refer to the discarded guard or the let-bound history.
        let acc = (*acc, m.bv.id);
        same_under(map_guard, &map.term, &[acc])
            && same_under(facts, &node.term, &[acc, (w.id, n.bv.id)])
            && same_under(step, rhs, &[acc, (b.id, n.bv.id)])
    }
}
