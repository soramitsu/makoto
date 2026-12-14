//! A long integer replicate with a bounded, canonical collection of edits.
//! Only non-fill cells are stored. The fill occupies a strict majority, so
//! equal sequences have the same fill, even after clipping or overwriting.
//! Empty edits and short slices always use the ordinary representations.

use super::{int, nat, Arc, BTreeMap, Carrier, Term, MAX_SIZE, V};
use crate::term::app;

const MAX_CHANGES: usize = 64;
const _: () = assert!(2 * MAX_CHANGES < MAX_SIZE);

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(super) struct Sparse {
    n: u32,
    fill: i128,
    edits: Arc<BTreeMap<u32, i128>>,
}

impl Sparse {
    pub(super) fn new(n: u32, fill: i128) -> Self {
        debug_assert!(n as usize >= MAX_SIZE);
        Self {
            n,
            fill,
            edits: Arc::default(),
        }
    }

    fn finish(self) -> V {
        if self.edits.is_empty() {
            V::Repeat(Carrier::Int, self.n, Arc::new(V::Int(self.fill)))
        } else {
            V::Sparse(self)
        }
    }

    pub(super) fn len(&self) -> u32 {
        self.n
    }

    pub(super) fn changes(&self) -> usize {
        self.edits.len()
    }

    pub(super) fn within(&self, lo: i128, hi: i128) -> bool {
        let range = lo..=hi;
        range.contains(&self.fill) && self.edits.values().all(|x| range.contains(x))
    }

    pub(super) fn get(&self, i: i128) -> i128 {
        if !(0..i128::from(self.n)).contains(&i) {
            return 0;
        }
        *self.edits.get(&(i as u32)).unwrap_or(&self.fill)
    }

    pub(super) fn update(mut self, i: i128, x: i128) -> Option<V> {
        if (0..i128::from(self.n)).contains(&i) {
            let i = i as u32;
            if x == self.fill {
                Arc::make_mut(&mut self.edits).remove(&i);
            } else {
                if self.changes() == MAX_CHANGES && !self.edits.contains_key(&i) {
                    return None;
                }
                Arc::make_mut(&mut self.edits).insert(i, x);
            }
        }
        Some(self.finish())
    }

    pub(super) fn subrange(&self, start: i128, end: i128) -> V {
        let lo = start.clamp(0, i128::from(self.n)) as u32;
        let hi = end.clamp(i128::from(lo), i128::from(self.n)) as u32;
        let n = hi - lo;
        let edits = self.edits.range(lo..hi).map(|(&k, &v)| (k - lo, v));
        if (n as usize) < MAX_SIZE {
            let mut cells = vec![V::Int(self.fill); n as usize];
            for (k, v) in edits {
                cells[k as usize] = V::Int(v);
            }
            return V::List(Carrier::Int, cells.into());
        }
        Self {
            n,
            fill: self.fill,
            edits: Arc::new(edits.collect()),
        }
        .finish()
    }

    pub(super) fn term(&self) -> Term {
        let base = app(
            Term::Const("List.replicate"),
            vec![nat(self.n), int(self.fill)],
        );
        self.edits.iter().fold(base, |s, (&k, &v)| {
            app(
                Term::Const("Makoto.Seq.update"),
                vec![s, int(i128::from(k)), int(v)],
            )
        })
    }
}
