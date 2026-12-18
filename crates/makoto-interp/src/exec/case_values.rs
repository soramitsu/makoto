//! Canonical finite contract values. Cases are typed by the callee signature,
//! independent of local Core indices and the order of linked modules.
use super::*;
use std::fmt::Write;

fn tuple(out: &mut String, xs: &[Value]) -> Option<()> {
    out.push('(');
    for (k, x) in xs.iter().enumerate() {
        if k != 0 {
            out.push(',');
        }
        write_value(out, x)?;
    }
    out.push(')');
    Some(())
}

fn write_value(out: &mut String, value: &Value) -> Option<()> {
    match value {
        Value::Int(i, _) => write!(out, "{i}").ok()?,
        Value::Big(i, _) => write!(out, "{i}").ok()?,
        Value::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        Value::Unit => out.push_str("()"),
        Value::Option(None) => out.push_str("None"),
        Value::Option(Some(v)) => {
            out.push_str("Some(");
            write_value(out, v)?;
            out.push(')');
        }
        Value::Enum(_, k) => write!(out, "#{k}").ok()?,
        Value::Variant(_, k, fields) => {
            write!(out, "#{k}").ok()?;
            tuple(out, fields)?;
        }
        Value::Struct(_, fields) => tuple(out, fields)?,
        Value::Array(xs) => {
            out.push('[');
            let mut i = 0;
            while i < xs.len() {
                if i != 0 {
                    out.push(',');
                }
                let mut j = i + 1;
                while j < xs.len() && xs[i] == xs[j] {
                    j += 1;
                }
                write_value(out, &xs[i])?;
                if j - i > 1 {
                    write!(out, ";{}", j - i).ok()?;
                }
                i = j;
            }
            out.push(']');
        }
        _ => return None,
    }
    Some(())
}

pub(super) fn encode(xs: &[Value]) -> Option<String> {
    let mut result = String::new();
    tuple(&mut result, xs)?;
    Some(result)
}

struct Reader<'a> {
    s: &'a str,
    room: usize,
}

impl Reader<'_> {
    fn take(&mut self, text: &str) -> Option<()> {
        self.s = self.s.strip_prefix(text)?;
        Some(())
    }

    fn number<T: std::str::FromStr>(&mut self) -> Option<T> {
        let n = self
            .s
            .bytes()
            .take_while(|c| *c == b'-' || c.is_ascii_digit())
            .count();
        if n > 40 {
            return None;
        }
        let (num, tail) = self.s.split_at(n);
        self.s = tail;
        num.parse().ok()
    }

    fn tuple<'a>(
        &mut self,
        p: &Program,
        types: impl Iterator<Item = &'a Ty>,
        depth: usize,
    ) -> Option<Vec<Value>> {
        self.take("(")?;
        let mut values = Vec::new();
        for (k, t) in types.enumerate() {
            if k != 0 {
                self.take(",")?;
            }
            values.push(self.value(p, t, depth)?);
        }
        self.take(")")?;
        Some(values)
    }

    fn value(&mut self, p: &Program, t: &Ty, d: usize) -> Option<Value> {
        self.room = self.room.checked_sub(1)?;
        if d > 64 {
            return None;
        }
        Some(match t.base(p) {
            Ty::Unit => {
                self.take("()")?;
                Value::Unit
            }
            Ty::Bool => Value::Bool(if self.take("true").is_some() {
                true
            } else {
                self.take("false")?;
                false
            }),
            Ty::Int(i) => Value::int_big(self.number()?, *i),
            Ty::Option(ty) => Value::Option(if self.take("None").is_some() {
                None
            } else {
                self.take("Some(")?;
                let v = self.value(p, ty, d + 1)?;
                self.take(")")?;
                Some(Box::new(v))
            }),
            Ty::Struct(id) => {
                let TypeDef::Struct(s) = p.ty(*id) else {
                    return None;
                };
                Value::Struct(*id, self.tuple(p, s.fields.iter().map(|f| &f.ty), d + 1)?)
            }
            Ty::Enum(id) => {
                let TypeDef::Enum(e) = p.ty(*id) else {
                    return None;
                };
                self.take("#")?;
                let k: u32 = self.number()?;
                e.variants.get(k as usize)?;
                let types = e.payload(k);
                let fields = if types.is_empty() {
                    vec![]
                } else {
                    self.tuple(p, types.iter(), d + 1)?
                };
                Value::variant(*id, k, fields)
            }
            Ty::Array(ty, _) | Ty::Slice(ty) => {
                self.take("[")?;
                let mut xs = Vec::new();
                while !self.s.starts_with(']') {
                    if !xs.is_empty() {
                        self.take(",")?;
                    }
                    let before = self.room;
                    let x = self.value(p, ty, d + 1)?;
                    let n: usize = if self.take(";").is_some() {
                        self.number()?
                    } else {
                        1
                    };
                    self.room = before.checked_sub((before - self.room).checked_mul(n)?)?;
                    if n == 0 || xs.len() + n > 65535 {
                        return None;
                    }
                    xs.extend(std::iter::repeat_n(x, n));
                }
                self.take("]")?;
                Value::Array(xs)
            }
            _ => return None,
        })
    }
}

pub(super) fn decode(p: &Program, f: &Func, s: &str) -> Option<Vec<Value>> {
    let mut reader = Reader { s, room: 262_144 };
    let inputs = reader.tuple(
        p,
        f.params.iter().map(|prm| &f.locals[prm.local.index()].ty),
        0,
    )?;
    (reader.s.is_empty() && encode(&inputs)? == s).then_some(inputs)
}
