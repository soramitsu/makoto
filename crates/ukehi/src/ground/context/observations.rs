//! Concrete assignments constrain repeated applications of the same pure
//! integer declaration. A speculative option arm has its own observations.
use super::*;

impl Known<'_> {
    pub(super) fn sequence_observation(
        &mut self,
        f: &Term,
        args: &[Term],
        ev: &mut Eval,
        d: usize,
    ) -> Option<V> {
        use crate::term::{seq_get, seq_len};
        let (Term::App(head, inner), rest) = args.split_first()? else {
            return None;
        };
        match (head.as_ref(), inner.as_slice()) {
            (Term::Const("Makoto.Seq.subrange"), [s, a, b]) => {
                let n = self.read(&seq_len(s.clone()), ev, d + 1)?.number()?;
                if n < 0 {
                    return None;
                }
                let lo = self.read(a, ev, d + 1)?.number()?.clamp(0, n);
                let hi = self.read(b, ev, d + 1)?.number()?.clamp(lo, n);
                match (f, rest) {
                    (Term::Const("Makoto.Seq.len"), []) => Some(V::Int(hi - lo)),
                    (Term::Const("Makoto.Seq.get"), [i]) => {
                        let i = self.read(i, ev, d + 1)?.number()?;
                        if i < 0 || i >= hi - lo {
                            return None;
                        }
                        self.read(&seq_get(s.clone(), int(lo + i)), ev, d + 1)
                    }
                    _ => None,
                }
            }
            (Term::Const("Makoto.Seq.update"), [s, k, value]) => match (f, rest) {
                (Term::Const("Makoto.Seq.len"), []) => self.read(&seq_len(s.clone()), ev, d + 1),
                (Term::Const("Makoto.Seq.get"), [i]) => {
                    let j = self.read(i, ev, d + 1)?.number()?;
                    let k = self.read(k, ev, d + 1)?.number()?;
                    if j == k
                        && j >= 0
                        && j < self.read(&seq_len(s.clone()), ev, d + 1)?.number()?
                    {
                        self.read(value, ev, d + 1)
                    } else {
                        self.read(&seq_get(s.clone(), int(j)), ev, d + 1)
                    }
                }
                _ => None,
            },
            _ => None,
        }
    }

    pub(super) fn observe_integer_call(&mut self, t: &Term, n: i128, ev: &mut Eval, d: usize) {
        if self.schemas.is_none() || self.integer_calls.len() >= 192 {
            return;
        }
        let Term::App(f, _) = t else { return };
        let Term::SpecFn { module, name } = f.as_ref() else {
            return;
        };
        if ev
            .defs
            .get(module, name)
            .is_none_or(|body| body.result != Carrier::Int)
            || !crate::equations::small_in(
                t,
                &|id| self.outer.contains_key(id) && !self.aliases.contains_key(id),
                &mut 96,
            )
        {
            return;
        }
        if let Some(old) = self.integer_calls.get(t) {
            self.conflict |= *old != n;
            return;
        }
        if self.branch_budget == 0 {
            if let Some((lo, hi)) = self.image(t, ev, d, &mut 192) {
                self.conflict |= n < lo || hi < n;
            }
        }
        self.integer_calls.insert(t.clone(), n);
        self.changed = true;
    }

    fn image(
        &mut self,
        t: &Term,
        ev: &mut Eval,
        d: usize,
        room: &mut usize,
    ) -> Option<(i128, i128)> {
        *room = room.checked_sub(1)?;
        if d > 72 || ev.fuel == 0 {
            return None;
        }
        if let Some(v) = ev
            .run(t, &mut self.env)
            .and_then(|v| v.number())
            .or_else(|| self.integer_calls.get(t).copied())
        {
            return Some((v, v));
        }
        if let Some(idx) = self.slot(t, ev) {
            if let Some(V::Int(v)) = self.cells.get(&idx) {
                return Some((*v, *v));
            }
            if let Some((Some(lo), Some(hi))) = self.bounds.get(&idx) {
                return Some((*lo, *hi));
            }
        }
        match t {
            Term::Infix(op, a, b) => {
                let left = self.image(a, ev, d + 1, room)?;
                let right = self.image(b, ev, d + 1, room)?;
                super::super::interval::arithmetic(*op, left, right)
            }
            Term::Ite(p, a, b) | Term::CIte(Carrier::Int, p, a, b) => {
                if let Some(V::Prop(selected)) = self.read(p, ev, d + 1) {
                    return self.image(if selected { a } else { b }, ev, d + 1, room);
                }
                let (lo, hi) = self.image(a, ev, d + 1, room)?;
                let (l, h) = self.image(b, ev, d + 1, room)?;
                Some((lo.min(l), hi.max(h)))
            }
            Term::App(f, args) => {
                let body = self.expanded_call(f, args, &Carrier::Int, ev)?;
                self.image(&body, ev, d + 1, room)
            }
            _ => None,
        }
    }
}
