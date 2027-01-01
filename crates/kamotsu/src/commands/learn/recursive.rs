//! Encode borrowed 0.2 records with one or two direct Option<Box<Self>>
//! links. A presence bit distinguishes an absent node from a zero payload.
//! The generated function defers to its teacher outside the observed paths.
use super::dynamic::{input_digest, read_json, Encoding};
use makoto_core::{FnId, ParamMode, Program, Ty, TypeDef, TypeId};
use makoto_interp::Value;
use makoto_learn::Bounds;
use serde_json::Value as Json;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::path::Path;

const LIMIT: usize = 16;

// Field indices in declaration order. Lexicographic ordering visits a node
// before its children, matching the traversal of the generated Makoto code.
type Route = Vec<usize>;
type Observations = BTreeMap<Route, Vec<i64>>;

#[derive(Clone, Copy, PartialEq)]
pub(super) enum Root {
    Direct,
    Boxed,
    Optional,
}

pub(super) struct Layout {
    pub id: TypeId,
    pub root: Root,
    pub links: Vec<usize>,
    pub fields: Vec<(String, Ty)>,
}

fn boxed(t: &Ty) -> Option<TypeId> {
    let Ty::Box(b) = t else { return None };
    let Ty::Struct(id) = **b else { return None };
    Some(id)
}

pub(super) fn layout(p: &Program, teacher: FnId) -> Option<Layout> {
    record_layout(p, teacher, false)
}

pub(super) fn record_layout(p: &Program, teacher: FnId, steps: bool) -> Option<Layout> {
    let f = p.func(teacher);
    let [param] = &f.params[..f.params.len().checked_sub(usize::from(steps))?] else {
        return None;
    };
    if param.mode != ParamMode::Ref {
        return None;
    }
    let (id, root) = match &f.locals[param.local.index()].ty {
        Ty::Struct(id) => (*id, Root::Direct),
        Ty::Option(inner) => (boxed(inner)?, Root::Optional),
        t => (boxed(t)?, Root::Boxed),
    };
    let TypeDef::Struct(def) = p.ty(id) else {
        return None;
    };
    let links: Vec<_> = def
        .fields
        .iter()
        .enumerate()
        .filter_map(|(i, f)| {
            matches!(&f.ty, Ty::Option(inner) if boxed(inner) == Some(id)).then_some(i)
        })
        .collect();
    if !(1..=2).contains(&links.len()) {
        return None;
    }
    let fields = def
        .fields
        .iter()
        .map(|f| (f.name.clone(), f.ty.clone()))
        .collect();
    Some(Layout {
        id,
        root,
        links,
        fields,
    })
}

pub(super) fn accepts(p: &Program, teacher: FnId) -> bool {
    layout(p, teacher).is_some()
}

pub(super) fn load(p: &Program, teacher: FnId, path: &Path) -> Result<Encoding, String> {
    let Json::Array(items) = read_json(path)? else {
        return Err("expected an array of records".into());
    };
    let layout = layout(p, teacher).ok_or("expected a shared recursive record")?;
    layout.encode(&items, p.func(teacher).name.name.clone())
}

impl Layout {
    fn optional(&self, path: &[usize]) -> bool {
        !path.is_empty() || self.root == Root::Optional
    }

    // Every optional node uses one presence bit in addition to its payload.
    // Even a record containing only links therefore has bounded depth.
    fn check_width(&self, nodes: usize) -> Result<(), String> {
        let width = 1 + self.fields.len() - self.links.len();
        let limit = LIMIT + usize::from(self.root != Root::Optional);
        if nodes * width > limit {
            return Err(format!(
                "recursive records exceed {LIMIT} coordinates across their observed paths"
            ));
        }
        Ok(())
    }

    fn encode(self, items: &[Json], teacher: String) -> Result<Encoding, String> {
        for (i, (name, ty)) in self.fields.iter().enumerate() {
            if !self.links.contains(&i)
                && !matches!(ty, Ty::Bool)
                && !matches!(ty, Ty::Int(t) if t.bits() <= 32)
            {
                return Err(format!(
                    "recursive field {name} must be bool or an 8/16/32-bit integer"
                ));
            }
        }
        let mut paths = BTreeSet::new();
        let mut arguments = vec![];
        let mut observations = vec![];
        for (i, item) in items.iter().enumerate() {
            let (value, row) = self
                .decode(item)
                .map_err(|e| format!("recursive input row {i}: {e}"))?;
            paths.extend(row.keys().cloned());
            self.check_width(paths.len())?;
            arguments.push(vec![value]);
            observations.push(row);
        }

        let mut names = vec![];
        let mut bounds = vec![];
        let mut rows = vec![Vec::new(); items.len()];
        for route in &paths {
            let mut path = String::from("root");
            for index in route {
                write!(path, ".{}", self.fields[*index].0).unwrap();
            }
            if self.optional(route) {
                names.push(format!("{path}?"));
                bounds.push(Bounds { min: 0, max: 1 });
            }
            for (j, (name, ty)) in self.fields.iter().enumerate() {
                if self.links.contains(&j) {
                    continue;
                }
                names.push(format!("{path}.{name}"));
                bounds.push(match ty {
                    Ty::Int(t) => Bounds {
                        min: (*t).min() as i64,
                        max: (*t).max() as i64,
                    },
                    _ => Bounds { min: 0, max: 1 },
                });
            }
            for (row, nodes) in rows.iter_mut().zip(&observations) {
                if let Some(payload) = nodes.get(route) {
                    row.extend_from_slice(payload);
                } else {
                    row.resize(names.len(), 0);
                }
            }
        }
        if names.is_empty() {
            return Err("recursive samples expose no fields".into());
        }
        Ok(Encoding {
            input_digest: input_digest(items),
            arguments,
            rows,
            bounds,
            names,
            emitter: Box::new(move |args, prefix, used, direct| {
                let mut emit = Emitter {
                    layout: &self,
                    paths: &paths,
                    arg: args[0],
                    teacher: &teacher,
                    prefix,
                    used,
                    direct,
                    setup: String::new(),
                    body: String::new(),
                    columns: vec![],
                };
                let root = if self.root == Root::Boxed {
                    format!("(*{})", args[0])
                } else {
                    args[0].to_owned()
                };
                emit.node(&mut vec![], root);
                emit.setup.push_str(&emit.body);
                (emit.setup, emit.columns)
            }),
        })
    }

    fn decode(&self, item: &Json) -> Result<(Value, Observations), String> {
        let mut row = BTreeMap::new();
        let value = self.node(item, &mut vec![], &mut row, true)?;
        Ok((value, row))
    }

    pub(super) fn fold_input(&self, item: &Json) -> Result<Value, String> {
        self.node(item, &mut vec![], &mut BTreeMap::new(), false)
    }

    fn node(
        &self,
        item: &Json,
        path: &mut Route,
        row: &mut Observations,
        bounded: bool,
    ) -> Result<Value, String> {
        let optional = self.optional(path);
        if optional && item.is_null() {
            return Ok(Value::Option(None));
        }
        if bounded {
            self.check_width(row.len() + 1)?;
        } else if row.len() >= 8192 {
            return Err("tree exceeds the 8192-node observation budget".into());
        }
        let map = item.as_object().ok_or("expected a node object")?;
        if map.len() != self.fields.len() {
            return Err("wrong number of node fields".into());
        }
        // Reserve this node before descending so the limit applies even on
        // a single deep branch, including records with no scalar payload.
        row.insert(path.clone(), vec![]);
        let mut payload = vec![];
        if optional {
            payload.push(1);
        }
        let mut fields = vec![];
        for (i, (name, ty)) in self.fields.iter().enumerate() {
            let input = map
                .get(name)
                .ok_or_else(|| format!("missing field {name}"))?;
            if self.links.contains(&i) {
                path.push(i);
                fields.push(self.node(input, path, row, bounded)?);
                path.pop();
            } else if let Ty::Int(t) = ty {
                let x = input
                    .as_i64()
                    .filter(|&x| ((*t).min()..=(*t).max()).contains(&i128::from(x)))
                    .ok_or_else(|| format!("expected {t} for field {name}"))?;
                payload.push(x);
                fields.push(Value::int(x.into(), *t));
            } else {
                let b = input
                    .as_bool()
                    .ok_or_else(|| format!("expected bool for field {name}"))?;
                payload.push(i64::from(b));
                fields.push(Value::Bool(b));
            }
        }
        row.insert(path.clone(), payload);
        let record = Value::Struct(self.id, fields);
        if optional {
            let boxed = Value::Box(Box::new(record));
            Ok(Value::Option(Some(Box::new(boxed))))
        } else if self.root == Root::Boxed {
            Ok(Value::Box(Box::new(record)))
        } else {
            Ok(record)
        }
    }
}

struct Emitter<'a> {
    layout: &'a Layout,
    paths: &'a BTreeSet<Route>,
    arg: &'a str,
    teacher: &'a str,
    prefix: &'a str,
    used: &'a [bool],
    direct: bool,
    setup: String,
    body: String,
    columns: Vec<String>,
}

impl Emitter<'_> {
    fn column(&mut self, optional: bool, expr: String) {
        let j = self.columns.len();
        if optional {
            let var = format!("{}column{j}", self.prefix);
            if self.used[j] {
                writeln!(self.setup, "let mut {var} = 0i64;").unwrap();
                writeln!(self.body, "{var} = {expr};").unwrap();
            }
            self.columns.push(var);
        } else {
            self.columns.push(expr);
        }
    }

    fn node(&mut self, path: &mut Route, link: String) {
        if !self.paths.contains(path) {
            if self.direct {
                return;
            }
            // This edge has always been absent. A new subtree would be
            // invisible to the model, so preserve the original behavior.
            writeln!(
                self.body,
                "match {link} {{ Some(_) => {{ return {}(&{}); }} None => {{}} }}",
                self.teacher, self.arg
            )
            .unwrap();
            return;
        }
        let optional = self.layout.optional(path);
        let node = if optional {
            let name = format!("{}node{}", self.prefix, self.columns.len());
            writeln!(self.body, "match {link} {{ Some({name}) => {{").unwrap();
            self.column(true, "1i64".into());
            format!("(*{name})")
        } else {
            link
        };
        for (i, (name, ty)) in self.layout.fields.iter().enumerate() {
            if self.layout.links.contains(&i) {
                continue;
            }
            let expr = if *ty == Ty::Bool {
                format!("(if {node}.{name} {{ 1i64 }} else {{ 0i64 }})")
            } else {
                format!("({node}.{name} as i64)")
            };
            self.column(optional, expr);
        }
        for &i in &self.layout.links {
            path.push(i);
            self.node(path, format!("{node}.{}", self.layout.fields[i].0));
            path.pop();
        }
        if optional {
            self.body.push_str("} None => {} }\n");
        }
    }
}
