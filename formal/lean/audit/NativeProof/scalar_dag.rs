// Only the two binary dispatcher bodies are production Rust. Arithmetic has
// symbolic coefficients: a computed row cannot be inspected as concrete data.
use std::fmt::Write as _;
use std::ops::{Index, RangeFrom};
#[derive(Clone, Copy, PartialEq, Eq)]
enum Op {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
    Imp,
    Iff,
}
#[derive(Clone, Copy)]
enum Scalar {
    Left,
    Right,
    Literal(i128),
}
impl From<i128> for Scalar {
    fn from(n: i128) -> Self {
        Self::Literal(n)
    }
}
#[derive(Clone)]
struct Row {
    syntax: String,
    head: Scalar,
    slope: i128,
}
impl Index<usize> for Row {
    type Output = Scalar;
    fn index(&self, i: usize) -> &Scalar {
        assert_eq!(i, 0);
        &self.head
    }
}
impl Index<RangeFrom<usize>> for Row {
    type Output = [i128];
    fn index(&self, i: RangeFrom<usize>) -> &[i128] {
        assert_eq!(i.start, 1);
        std::slice::from_ref(&self.slope)
    }
}
#[derive(Clone)]
enum Value {
    Int(Row),
    Bool(usize),
    Prop(usize),
    Sequence { element: u8 },
}
enum Formula {
    Not(usize),
    And(usize, usize),
    Or(usize, usize),
    Iff(usize, usize),
}
type Result<T> = std::result::Result<T, &'static str>;
const TYPE: &str = "type";
const DIVISION: &str = "division";
fn unsupported<T>(e: &'static str) -> Result<T> {
    Err(e)
}
fn combine(a: Row, b: &Row, op: fn(i128, i128) -> Option<i128>) -> Result<Row> {
    let name = match op(10, 3) {
        Some(13) => "add",
        Some(7) => "sub",
        _ => unreachable!(),
    };
    Ok(Row {
        syntax: format!("(.{name} {} {})", a.syntax, b.syntax),
        head: Scalar::Literal(0),
        slope: 2,
    })
}
fn scale(a: Row, n: impl Into<Scalar>) -> Result<Row> {
    let m = match n.into() {
        Scalar::Left => ".leftHead".into(),
        Scalar::Right => ".rightHead".into(),
        Scalar::Literal(n) => format!("(.literal ({n}))"),
    };
    Ok(Row {
        syntax: format!("(.scale {m} {})", a.syntax),
        head: Scalar::Literal(0),
        slope: 2,
    })
}
struct Lower {
    graph: Vec<String>,
}
impl Lower {
    fn insert(&mut self, f: Formula) -> usize {
        let n = self.graph.len();
        let t = match f {
            Formula::Not(x) => format!("(.neg {})", self.graph[x]),
            Formula::And(x, y) => format!("(.both {} {})", self.graph[x], self.graph[y]),
            Formula::Or(x, y) => format!("(.either {} {})", self.graph[x], self.graph[y]),
            Formula::Iff(x, y) => format!("(.iff {} {})", self.graph[x], self.graph[y]),
        };
        self.graph.push(t);
        n
    }
    fn nonnegative(&mut self, r: Row) -> usize {
        let n = self.graph.len();
        self.graph.push(format!("(.nonnegative {})", r.syntax));
        n
    }
    // METHODS
}
fn main() {
    let ops = [
        Op::Add,
        Op::Sub,
        Op::Mul,
        Op::Div,
        Op::Mod,
        Op::Eq,
        Op::Ne,
        Op::Lt,
        Op::Le,
        Op::Gt,
        Op::Ge,
        Op::And,
        Op::Or,
        Op::Imp,
        Op::Iff,
    ];
    for (i, op) in ops.into_iter().enumerate() {
        for a in 0..3 {
            for b in 0..3 {
                for x in [false, true] {
                    for y in [false, true] {
                        let mut ctx = Lower {
                            graph: vec![".left".into(), ".right".into()],
                        };
                        let input = |k, first, flat: bool| {
                            let (id, syntax, head) = if first {
                                (0, ".left", Scalar::Left)
                            } else {
                                (1, ".right", Scalar::Right)
                            };
                            match k {
                                0 => Value::Int(Row {
                                    syntax: syntax.into(),
                                    head,
                                    slope: if flat { 0 } else { 1 },
                                }),
                                1 => Value::Bool(id),
                                2 => Value::Prop(id),
                                _ => Value::Sequence { element: 0 },
                            }
                        };
                        let out = match ctx.binary(op, input(a, true, x), input(b, false, y)) {
                            Ok(Value::Int(r)) => format!(".num {}", r.syntax),
                            Ok(Value::Prop(id)) => format!(".prop {}", ctx.graph[id]),
                            Ok(Value::Bool(id)) => format!(".bool {}", ctx.graph[id]),
                            Ok(Value::Sequence { .. }) => unreachable!(),
                            Err(_) => ".reject".into(),
                        };
                        let mut line = String::new();
                        write!(line, "{i},{a},{b},{x},{y},{out}").unwrap();
                        println!("{line}");
                    }
                }
            }
        }
    }
}
