// Explore every path through the selected Rust interpreter methods using
// symbolic integer operands. Only the overloaded primitives below construct
// arithmetic terms or introduce branch conditions.
use std::{
    cell::RefCell,
    cmp::Ordering,
    ops::{Add, Sub},
};

mod bounds {
    #[allow(dead_code)]
    #[derive(Clone, Copy)]
    pub enum IntTy {
        U8,
        U16,
        U32,
        U64,
        U128,
        Usize,
        I8,
        I16,
        I32,
        I64,
        I128,
    }
    include!(env!("MAKOTO_ARITH_BOUNDS"));
}
#[derive(Clone, Copy)]
pub struct Ty(bounds::IntTy);
impl Ty {
    fn min(self) -> Word {
        Word::new(self.0.min().to_string())
    }
    fn max(self) -> Word {
        Word::new(self.0.max().to_string())
    }
}
#[derive(Clone, Copy)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
}
pub enum FaultClass {
    Overflow,
}

struct Path {
    choices: Vec<bool>,
    tests: Vec<String>,
    host: Vec<String>,
}
thread_local! { static PATH: RefCell<Path> = const { RefCell::new(Path { choices: Vec::new(), tests: Vec::new(), host: Vec::new() }) }; }
fn branch(condition: String) -> bool {
    PATH.with_borrow_mut(|p| {
        assert!(p.tests.len() < 8, "unrecognized arithmetic path");
        let i = p.tests.len();
        p.tests.push(condition);
        p.choices.get(i).copied().unwrap_or(false)
    })
}

#[derive(Clone, Copy)]
pub struct Word(&'static str);
impl Word {
    // Each run explores a bounded number of paths in a short-lived process.
    fn new(s: String) -> Self {
        Word(s.leak())
    }
    fn unchecked(s: String) -> Self {
        PATH.with_borrow_mut(|p| p.host.push(format!("(-2^127 ≤ {s} ∧ {s} < 2^127)")));
        Self::new(s)
    }
    fn checked_mul(self, rhs: Self) -> Option<Self> {
        let z = Word::new(format!("({} * {})", self.0, rhs.0));
        branch(format!("(-2^127 ≤ {} ∧ {} < 2^127)", z.0, z.0)).then_some(z)
    }
}
impl PartialEq for Word {
    fn eq(&self, rhs: &Self) -> bool {
        branch(format!("({} = {})", self.0, rhs.0))
    }
}
impl PartialOrd for Word {
    fn partial_cmp(&self, _: &Self) -> Option<Ordering> {
        panic!("unsupported comparison")
    }
    fn le(&self, rhs: &Self) -> bool {
        branch(format!("({} ≤ {})", self.0, rhs.0))
    }
}
impl Add for Word {
    type Output = Word;
    fn add(self, rhs: Self) -> Self {
        Word::unchecked(format!("({} + {})", self.0, rhs.0))
    }
}
impl Sub for Word {
    type Output = Word;
    fn sub(self, rhs: Self) -> Self {
        Word::unchecked(format!("({} - {})", self.0, rhs.0))
    }
}
include!(env!("MAKOTO_ARITH_WORDS"));

fn explore(kind: BinOp, ty: Ty, choices: &mut Vec<bool>, host: &mut Option<Vec<String>>) -> String {
    PATH.with_borrow_mut(|p| {
        p.choices.clone_from(choices);
        p.tests.clear();
        p.host.clear();
    });
    let result = arith(kind, ty, Word("a"), Word("b"));
    let next = PATH.with_borrow(|p| p.tests.get(choices.len()).cloned());
    if let Some(condition) = next {
        choices.push(true);
        let yes = explore(kind, ty, choices, host);
        *choices.last_mut().unwrap() = false;
        let no = explore(kind, ty, choices, host);
        choices.pop();
        format!("(if {condition} then {yes} else {no})")
    } else {
        let conditions = PATH.with_borrow(|p| p.host.clone());
        assert_eq!(
            host.get_or_insert_with(|| conditions.clone()),
            &conditions,
            "unsupported branch-specific unchecked host arithmetic"
        );
        match result {
            Ok(z) => format!("some {}", z.0),
            Err(_) => "none".into(),
        }
    }
}
fn main() {
    for ty in [bounds::IntTy::U64, bounds::IntTy::Usize] {
        for k in [BinOp::Add, BinOp::Sub, BinOp::Mul] {
            let mut host = None;
            println!("{}", explore(k, Ty(ty), &mut Vec::new(), &mut host));
            let conditions = host.unwrap();
            println!(
                "{}",
                if conditions.is_empty() {
                    "True".into()
                } else {
                    conditions.join(" ∧ ")
                }
            );
        }
    }
}
