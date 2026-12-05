// Compare the production HashMap and formula vector to a structural linear scan.
mod check {
    use std::collections::HashMap;
    include!(env!("MAKOTO_INTERN_METHOD"));

    fn same(a: &Formula, b: &Formula) -> bool {
        use Formula::*;
        match (a, b) {
            (Constant(x), Constant(y)) => x == y,
            (Nonnegative(x), Nonnegative(y)) => x.as_slice() == y.as_slice(),
            (Not(x), Not(y)) => x == y,
            (And(a, b), And(c, d)) | (Or(a, b), Or(c, d)) | (Iff(a, b), Iff(c, d)) => {
                a == c && b == d
            }
            _ => false,
        }
    }

    enum Expected {
        Keep(Id),
        Intern(Formula),
    }

    struct Check {
        lowering: Lowering,
        nodes: Vec<Formula>,
        steps: usize,
        kept: usize,
        hits: usize,
    }

    impl Check {
        fn step(&mut self, requested: Formula, expected: Expected) -> Id {
            let want = match expected {
                Expected::Keep(id) => {
                    assert!(id < self.nodes.len());
                    self.kept += 1;
                    id
                }
                Expected::Intern(node) => {
                    if let Some(id) = self.nodes.iter().position(|old| same(old, &node)) {
                        self.hits += 1;
                        id
                    } else {
                        let id = self.nodes.len();
                        self.nodes.push(node);
                        id
                    }
                }
            };
            self.steps += 1;
            let got = self.lowering.insert(requested);
            assert_eq!(got, want, "returned ID at operation {}", self.steps);
            assert_eq!(self.nodes.len(), self.lowering.formulas.len(), "node count");
            assert_eq!(self.nodes.len(), self.lowering.interned.len(), "key count");
            for (id, expected) in self.nodes.iter().enumerate() {
                assert!(
                    same(expected, &self.lowering.formulas[id]),
                    "node at ID {id}"
                );
                assert_eq!(
                    self.lowering.interned.get(expected),
                    Some(&id),
                    "cache at ID {id}"
                );
            }
            got
        }

        fn unchanged(&mut self, node: Formula) -> Id {
            self.step(node.clone(), Expected::Intern(node))
        }
    }

    pub(super) fn run() {
        use Expected::{Intern, Keep};
        use Formula::*;
        let mut c = Check {
            lowering: Lowering {
                formulas: Vec::new(),
                interned: HashMap::new(),
            },
            nodes: Vec::new(),
            steps: 0,
            kept: 0,
            hits: 0,
        };
        let f = c.unchanged(Constant(false));
        let t = c.unchanged(Constant(true));
        let mut atoms = Vec::new();
        for cells in [
            [2, 1, -1, 0],
            [2, -1, 1, 0],
            [-2, 1, -1, 0],
            [2, 1, 0, -1],
            [i128::MIN, 1, 0, 1],
            [i128::MAX, -1, 0, 1],
        ] {
            let id = c.unchanged(Nonnegative(cells.to_vec()));
            assert_eq!(c.unchanged(Nonnegative(cells.to_vec())), id);
            atoms.push(id);
        }
        c.step(Not(f), Intern(Constant(true)));
        c.step(Not(t), Intern(Constant(false)));
        for &a in &atoms {
            // This first Iff allocates Not(a) through the recursive insert.
            let na = c.step(Iff(f, a), Intern(Not(a)));
            c.step(Iff(a, f), Intern(Not(a)));
            c.step(Not(na), Keep(a));
            c.step(Iff(f, na), Keep(a));
            c.step(And(a, a), Keep(a));
            c.step(Or(a, a), Keep(a));
            c.step(Iff(a, a), Intern(Constant(true)));
            for (left, right) in [(a, na), (na, a)] {
                c.step(And(left, right), Intern(Constant(false)));
                c.step(Or(left, right), Intern(Constant(true)));
                c.step(Iff(left, right), Intern(Constant(false)));
            }
            for (left, right) in [(a, t), (t, a)] {
                c.step(And(left, right), Keep(a));
                c.step(Or(left, right), Intern(Constant(true)));
                c.step(Iff(left, right), Keep(a));
            }
            for (left, right) in [(a, f), (f, a)] {
                c.step(And(left, right), Intern(Constant(false)));
                c.step(Or(left, right), Keep(a));
            }
        }
        // Different operand order and different gate kinds have distinct keys.
        for &a in &atoms {
            for &b in atoms.iter().filter(|b| **b != a) {
                for node in [And(a, b), Or(a, b), Iff(a, b)] {
                    let id = c.unchanged(node.clone());
                    assert_eq!(id, c.unchanged(node));
                }
            }
        }
        println!(
            "Observed {} insertions, {} fresh nodes, {} structural hits and {} retained IDs.",
            c.steps,
            c.nodes.len(),
            c.hits,
            c.kept
        );
    }
}

fn main() {
    check::run();
}
