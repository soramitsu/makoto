// Compiled by runner/worklist.sh with the unchanged two production methods.
// Method bodies can observe only the identifiers and side effects below.
mod ports {
    use std::ops::{Index, IndexMut};

    #[derive(Clone, Copy)]
    pub struct Id(usize);
    #[derive(Clone, Copy)]
    pub struct Marker;

    #[derive(Clone, Copy)]
    pub enum Formula {
        Constant(Marker),
        Nonnegative(Marker),
        Not(Id),
        And(Id, Id),
        Or(Id, Id),
        Iff(Id, Id),
    }
    #[derive(Clone)]
    pub struct Known([Option<bool>; 3]);
    impl Index<Id> for Known {
        type Output = Option<bool>;
        fn index(&self, id: Id) -> &Option<bool> {
            &self.0[id.0]
        }
    }
    impl IndexMut<Id> for Known {
        fn index_mut(&mut self, id: Id) -> &mut Option<bool> {
            &mut self.0[id.0]
        }
    }
    #[derive(Clone)]
    pub struct Changes;
    impl Changes {
        pub fn push(&mut self, _: Id) {}
    }
    #[derive(Clone)]
    pub struct Splits;
    impl Splits {
        pub fn push_back(&mut self, _: Id) {}
    }
    pub struct Formulas(Formula);
    impl Index<Id> for Formulas {
        type Output = Formula;
        fn index(&self, id: Id) -> &Formula {
            assert_eq!(id.0, 0);
            &self.0
        }
    }

    fn unpack(d: usize) -> Option<bool> {
        match d {
            0 => None,
            1 => Some(false),
            2 => Some(true),
            _ => unreachable!(),
        }
    }
    fn pack(v: Option<bool>) -> usize {
        v.map_or(0, |b| 1 + usize::from(b))
    }

    pub fn table() {
        use super::Case;
        for kind in 0..6 {
            for (left, right) in [(0, 0), (0, 2), (1, 0), (1, 1), (1, 2)] {
                let (a, b) = (Id(left), Id(right));
                let gate = match kind {
                    0 => Formula::Constant(Marker),
                    1 => Formula::Nonnegative(Marker),
                    2 => Formula::Not(a),
                    3 => Formula::And(a, b),
                    4 => Formula::Or(a, b),
                    5 => Formula::Iff(a, b),
                    _ => unreachable!(),
                };
                let formulas = Formulas(gate);
                let mut row = Vec::new();
                for input in 0..27 {
                    let known =
                        Known([unpack(input % 3), unpack(input / 3 % 3), unpack(input / 9)]);
                    let mut case = Case {
                        known,
                        changed: Changes,
                        splits: Splits,
                    };
                    let ok = case.propagate(Id(0), &formulas);
                    let [x, y, z] = case.known.0.map(pack);
                    row.push(if ok { 1 + x + 3 * y + 9 * z } else { 0 });
                }
                println!("{:?}", row);
            }
        }
        let mut outcomes = Vec::new();
        for old in 0..3 {
            for first in [false, true] {
                let case = Case {
                    known: Known([unpack(old), None, None]),
                    changed: Changes,
                    splits: Splits,
                };
                let (one, other) = super::fork(case, Id(0), first);
                outcomes.push(pack(one.known.0[0]) + 3 * pack(other.known.0[0]));
            }
        }
        println!("{:?}", outcomes);
    }
}
use ports::{Changes, Formula, Formulas, Id, Known, Splits};
#[derive(Clone)]
struct Case {
    known: Known,
    changed: Changes,
    splits: Splits,
}
include!(env!("MAKOTO_WORKLIST_METHODS"));
fn main() {
    ports::table();
}
