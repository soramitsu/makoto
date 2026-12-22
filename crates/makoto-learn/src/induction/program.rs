//! Typed whole-value instructions. Their meanings come from the interpreter.
//! Only rendering needs the correspondence between Core and surface syntax.
use makoto_core::{BinOp, IntTy, UnOp};
use makoto_syntax::ast::{BinaryOp, UnaryOp};

#[derive(Clone, Copy, Debug)]
pub enum Op {
    Field(usize),
    Literal(u64),
    Unary(UnOp),
    Binary(BinOp, IntTy),
    Cast { wrapping: bool },
    If,
}

#[derive(Clone, Debug)]
pub struct Step {
    pub op: Op,
    pub width: u32,
    pub args: Vec<usize>,
}

pub(super) fn integer(width: u32) -> Option<IntTy> {
    IntTy::ALL
        .into_iter()
        .find(|t| !t.signed() && t.bits() == width)
}

impl Op {
    pub fn name(self) -> &'static str {
        match self {
            Self::Field(_) => "field",
            Self::Literal(_) => "literal",
            Self::If => "if",
            Self::Cast { wrapping: true } => "as%",
            Self::Cast { wrapping: false } => "as",
            Self::Unary(UnOp::Not | UnOp::BitNot) => UnaryOp::Not.as_str(),
            Self::Unary(UnOp::Neg) => UnaryOp::Neg.as_str(),
            Self::Binary(op, _) => match op {
                BinOp::Add => BinaryOp::Add,
                BinOp::Sub => BinaryOp::Sub,
                BinOp::Mul => BinaryOp::Mul,
                BinOp::AddWrap => BinaryOp::AddWrap,
                BinOp::SubWrap => BinaryOp::SubWrap,
                BinOp::MulWrap => BinaryOp::MulWrap,
                BinOp::Div => BinaryOp::Div,
                BinOp::Rem => BinaryOp::Rem,
                BinOp::Shl => BinaryOp::Shl,
                BinOp::ShlWrap => BinaryOp::ShlWrap,
                BinOp::Shr => BinaryOp::Shr,
                BinOp::BitAnd => BinaryOp::BitAnd,
                BinOp::BitOr => BinaryOp::BitOr,
                BinOp::BitXor => BinaryOp::BitXor,
                BinOp::Eq => BinaryOp::Eq,
                BinOp::Ne => BinaryOp::Ne,
                BinOp::Lt => BinaryOp::Lt,
                BinOp::Le => BinaryOp::Le,
                BinOp::Gt => BinaryOp::Gt,
                BinOp::Ge => BinaryOp::Ge,
            }
            .as_str(),
        }
    }
}

impl Step {
    // A fault is different from every scalar, and propagates only through
    // evaluated arguments. In particular, an untaken arm may be undefined.
    pub(super) fn eval(&self, row: &[u64], get: impl Fn(usize) -> Option<u64>) -> Option<u64> {
        let arg = |n: usize| get(self.args[n]);
        match self.op {
            Op::Field(i) => row
                .get(i)
                .copied()
                .filter(|x| *x <= u64::MAX >> (64 - self.width)),
            Op::Literal(x) => Some(x),
            Op::If => arg(if arg(0)? == 1 { 1 } else { 2 }),
            Op::Cast { wrapping } => {
                makoto_interp::cast(arg(0)?.into(), integer(self.width)?, wrapping)
                    .ok()?
                    .try_into()
                    .ok()
            }
            Op::Unary(UnOp::Not) => Some(u64::from(arg(0)? == 0)),
            Op::Unary(UnOp::BitNot) => makoto_interp::bitnot(integer(self.width)?, arg(0)?.into())
                .try_into()
                .ok(),
            Op::Unary(UnOp::Neg) => None, // Signed types are outside this layout.
            Op::Binary(op, ty) => makoto_interp::arith(op, ty, arg(0)?.into(), arg(1)?.into())
                .ok()?
                .try_into()
                .ok(),
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
pub struct Round {
    pub witnesses: usize,
    pub candidates: usize,
    pub classes: usize,
    pub instructions: usize,
}

#[derive(Debug)]
pub struct Program {
    pub(super) code: Vec<Step>,
    pub queries: usize,
    pub rounds: Vec<Round>,
}

impl Program {
    pub fn steps(&self) -> &[Step] {
        &self.code
    }

    pub fn predict(&self, row: &[u64]) -> Option<u64> {
        let mut values = Vec::with_capacity(self.code.len());
        for step in &self.code {
            values.push(step.eval(row, |i| values[i]));
        }
        values.pop().flatten()
    }

    pub fn expression(&self, names: &[String]) -> Result<String, String> {
        let mut text = Vec::new();
        let mut left = 1usize << 18;
        for step in &self.code {
            let op = step.op.name();
            let arg = |n: usize| -> &String { &text[step.args[n]] };
            let value = match step.op {
                Op::Field(j) => names.get(j).ok_or("missing input field")?.clone(),
                Op::Literal(x) if step.width == 1 => (x != 0).to_string(),
                Op::Literal(x) => format!("{x}u{}", step.width),
                Op::Cast { .. } => format!("({} {op} u{})", arg(0), step.width),
                Op::Unary(_) => format!("({op}{})", arg(0)),
                Op::Binary(..) => format!("({} {op} {})", arg(0), arg(1)),
                Op::If => {
                    let x = format!("if {} {{ {} }} else {{ {} }}", arg(0), arg(1), arg(2));
                    if text.len() + 1 == self.code.len() {
                        x
                    } else {
                        format!("({x})")
                    }
                }
            };
            left = left
                .checked_sub(value.len())
                .ok_or("induced expression exceeds source budget")?;
            text.push(value);
        }
        text.pop().ok_or_else(|| "empty induced program".into())
    }
}
