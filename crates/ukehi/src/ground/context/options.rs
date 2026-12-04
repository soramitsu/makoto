//! An option with a forced Some constructor has one arbitrary, well-typed
//! payload. Keep its proven observations across contracts on the same value.
use super::*;

impl Known<'_> {
    pub(super) fn bind_some(&mut self, option: Bid, value: Bid) {
        let option = self.root(option);
        let value = self.root(value);
        let Some(Carrier::Option(c)) = self.outer.get(&option) else {
            return;
        };
        if self.outer.get(&value).copied() != Some(c.as_ref()) {
            return;
        }
        if let std::collections::btree_map::Entry::Vacant(e) = self.payloads.entry(option) {
            e.insert(value);
            self.changed = true;
        }
    }
    pub(super) fn some_payload(&mut self, id: Bid) -> Option<Bid> {
        let id = self.root(id);
        if let Some(i) = self.payloads.get(&id) {
            return Some(*i);
        }
        let &Carrier::Option(ref c) = *self.outer.get(&id)? else {
            return None;
        };
        let fresh = Bv::new("option_value").id;
        self.outer.insert(fresh, c);
        self.payloads.insert(id, fresh);
        self.changed = true;
        Some(fresh)
    }
    pub(super) fn assemble_options(&mut self) {
        let determined = self
            .payloads
            .iter()
            .filter_map(|(&i, &x)| {
                let value = self.env.get(&self.root(x))?.clone();
                Some((i, V::Option(value.carrier()?, Some(Arc::new(value)))))
            })
            .collect::<Vec<_>>();
        for (i, v) in determined {
            self.assign(i, v);
        }
    }
    pub(super) fn option_contract(
        &mut self,
        s: &Term,
        arms: &[(Pat, Term)],
        ev: &mut Eval,
        d: usize,
    ) -> bool {
        let Term::Var(id) = s else { return false };
        if self.env.contains_key(id) || arms.len() != 2 {
            return false;
        }
        let (binder, body, missing) = match arms {
            [(Pat::Some(b), p), (Pat::None, q)] | [(Pat::None, q), (Pat::Some(b), p)] => (b, p, q),
            _ => return false,
        };
        let known_some = self.payloads.contains_key(&self.root(*id));
        if !known_some && self.read(missing, ev, d + 1) != Some(V::Prop(false)) {
            if self.branch_budget == 0 {
                return false;
            }
            self.branch_budget -= 1;
            let mut probe = self.clone();
            probe.branch_budget = 0;
            let Some(value) = probe.some_payload(*id) else {
                return false;
            };
            // A later conjunct may determine a field observed by an earlier
            // conjunct. Repeat within this arm only, including the case where
            // all fields of a nested payload have just become concrete.
            for _ in 0..4 {
                probe.changed = false;
                probe.unfold_budget = 256;
                probe.payload_fact(binder, body, value, ev, d);
                probe.assemble_options();
                if probe.conflict || !probe.changed || ev.fuel == 0 {
                    break;
                }
            }
            if probe.read(&Term::Match(Box::new(s.clone()), arms.to_vec()), ev, d + 1)
                == Some(V::Prop(false))
            {
                probe.conflict = true;
            }
            if let Some(candidate) = probe.env.get(id).cloned() {
                // The original positive context may restrict a payload (such
                // as an unsigned record field) independently of this callee.
                for u in &self.universals {
                    let Term::Forall(_, _, body) = u else {
                        continue;
                    };
                    let Term::Infix(Op::Imp, guard, _) = body.as_ref() else {
                        continue;
                    };
                    let Term::Infix(Op::Eq, l, r) = guard.as_ref() else {
                        continue;
                    };
                    if [l, r]
                        .iter()
                        .any(|v| matches!(v.as_ref(),Term::Var(i) if self.root(*i)==self.root(*id)))
                        && ev.run(u, &mut probe.env) == Some(V::Prop(false))
                    {
                        probe.conflict = true;
                        break;
                    }
                }
                // An unrelated alias can already have fixed this option.
                if self
                    .env
                    .get(&self.root(*id))
                    .is_some_and(|old| old != &candidate)
                {
                    probe.conflict = true;
                }
            }
            if probe.conflict {
                if let Some(Carrier::Option(c)) = self.outer.get(id) {
                    self.assign(*id, V::Option((**c).clone(), None));
                }
                self.fact(missing, ev, d + 1);
                return true;
            }
            // The None arm can itself constrain an output (e.g. on failure
            // the in-out iterator equals its input). Test its full contract.
            let mut absent = self.clone();
            absent.branch_budget = 0;
            if let Some(Carrier::Option(c)) = self.outer.get(id) {
                absent.assign(*id, V::Option((**c).clone(), None));
            }
            absent.fact(missing, ev, d + 1);
            if !absent.conflict && absent.read(missing, ev, d + 1) != Some(V::Prop(false)) {
                return false;
            }
        }
        let Some(value) = self.some_payload(*id) else {
            return false;
        };
        self.payload_fact(binder, body, value, ev, d)
    }
    fn payload_fact(
        &mut self,
        binder: &Option<Bv>,
        body: &Term,
        value: Bid,
        ev: &mut Eval,
        d: usize,
    ) -> bool {
        let Some(local) = binder else {
            self.fact(body, ev, d + 1);
            return true;
        };
        if self.outer.contains_key(&local.id) || self.env.contains_key(&local.id) {
            return false;
        }
        // The alias exists only in this selected pattern arm. Its target
        // denotes the same payload every time this outer option is observed.
        let ty = self.outer[&value];
        self.outer.insert(local.id, ty);
        self.aliases.insert(local.id, value);
        if let Some(v) = self.env.get(&value).cloned() {
            self.env.insert(local.id, v);
        }
        self.fact(body, ev, d + 1);
        self.env.remove(&local.id);
        self.aliases.remove(&local.id);
        self.outer.remove(&local.id);
        true
    }
    pub(super) fn codec_fact(&mut self, f: &Term, args: &[Term], ev: &mut Eval, depth: usize) {
        let Term::SpecFn { module, name } = f else {
            return;
        };
        if !matches!(args.len(), 3 | 5) {
            return;
        }
        let Some(defs) = self.schemas else {
            return;
        };
        let radix = *self
            .codecs
            .entry((module.clone(), name.clone(), args.len()))
            .or_insert_with(|| {
                if args.len() == 3 {
                    defs.radix_codec_radix(module, name)
                } else {
                    let (m, n) = defs.prefix_codec(module, name)?;
                    defs.radix_codec_radix(&m, &n)
                }
            });
        let Some(radix) = radix else {
            return;
        };
        let Some(V::Int(at)) = self.read(&args[1], ev, depth + 1) else {
            return;
        };
        let compact = if args.len() == 3 {
            true
        } else if let Some(V::Bool(b)) = self.read(&args[3], ev, depth + 1) {
            b
        } else {
            return;
        };
        if at < 0 {
            return;
        }
        let length = self
            .read(&crate::term::seq_len(args[0].clone()), ev, depth + 1)
            .and_then(|v| v.number());
        if compact {
            if let Some(mut v) = self
                .read(&args[args.len() - 1], ev, depth + 1)
                .and_then(|v| v.number())
            {
                // The checked value-driven recurrence fixes every digit. Its
                // default for a negative value is False.
                if v < 0 {
                    self.conflict = true;
                    return;
                }
                for j in 0..128 {
                    let Some(i) = at.checked_add(j) else { return };
                    if length.is_some_and(|n| i >= n) {
                        self.conflict = true;
                        return;
                    }
                    let byte = if v < radix {
                        v
                    } else {
                        let Some(marked) = radix.checked_add(v % radix) else {
                            return;
                        };
                        marked
                    };
                    let cell = crate::term::seq_get(args[0].clone(), int(i));
                    self.value_at(&cell, V::Int(byte), ev, depth + 1);
                    self.conflict |= self
                        .read(&cell, ev, depth + 1)
                        .is_some_and(|x| x != V::Int(byte));
                    if self.conflict || v < radix {
                        break;
                    }
                    v /= radix;
                }
            }
        }
        let (mut value, mut scale) = (0i128, 1i128);
        for n in 0..16 {
            let Some(i) = at.checked_add(n) else {
                return;
            };
            if compact && length.is_some_and(|n| i >= n) {
                // Every recursively selected code requires an in-range cell.
                self.conflict = true;
                return;
            }
            let Some(V::Int(byte)) = self.read(
                &crate::term::seq_get(args[0].clone(), int(i)),
                ev,
                depth + 1,
            ) else {
                return;
            };
            if byte < 0 || (compact && (byte / radix >= 2 || (n > 0 && byte == 0))) {
                // A marked digit is r+v%r. Its recursive quotient is positive,
                // so a multi-digit word cannot terminate in a zero high digit.
                if compact {
                    self.conflict = true;
                }
                return;
            }
            let digit = if compact { byte % radix } else { byte };
            let Some(next) = scale.checked_mul(digit).and_then(|v| value.checked_add(v)) else {
                return;
            };
            value = next;
            if (compact && byte < radix) || (!compact && n == 7) {
                let Some(end) = i.checked_add(1) else {
                    return;
                };
                let mut candidate = args.to_vec();
                let vi = candidate.len() - 1;
                candidate[vi] = int(value);
                if candidate.len() == 5 {
                    candidate[2] = int(end);
                }
                // Digits only propose the candidate. Require the exact admitted
                // predicate (including the list domain) before using uniqueness.
                if self.read(&crate::term::app(f.clone(), candidate), ev, depth + 1)
                    == Some(V::Prop(true))
                {
                    self.value_at(&args[vi], V::Int(value), ev, depth + 1);
                    if args.len() == 5 {
                        self.value_at(&args[2], V::Int(end), ev, depth + 1);
                    }
                }
                return;
            }
            let Some(next) = scale.checked_mul(if compact { radix } else { 256 }) else {
                return;
            };
            scale = next;
        }
    }
}
