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

#[cfg(test)]
mod tests {
    use super::*;
    use makoto_core::IntTy;
    use makoto_front::{check_linked_package_as, LanguageProfile, Options};
    use makoto_interp::{Interpreter, Outcome};
    use serde_json::json;

    fn program(body: &str) -> Program {
        with_tree(body, "0")
    }

    fn with_tree(body: &str, tree: &str) -> Program {
        let source = format!(
            "
            struct Node {{ next: Option<Box<Node>>, sample: i8, active: bool }}
            fn history(n: &Option<Box<Node>>) -> i64 {{ 700 }}
            fn required(n: &Node) -> i64 {{ 0 }}
            fn fitted(arg: &Option<Box<Node>>) -> i64 {{ {body} }}
            struct Tree {{ left: Option<Box<Tree>>, sample: u8, right: Option<Box<Tree>> }}
            fn branch(x: &Box<Tree>) -> i64 {{ 900 }}
            fn fitted_tree(x: &Box<Tree>) -> i64 {{ {tree} }}
            fn main() {{}}
        "
        );
        check_linked_package_as(
            LanguageProfile::V0_2,
            &[("src/main.mkt", source.as_bytes())],
            &Options::default(),
            &[],
        )
        .unwrap()
        .program
    }

    fn id(p: &Program, name: &str) -> FnId {
        FnId(p.fns.iter().position(|f| f.name.name == name).unwrap() as u32)
    }

    #[test]
    fn optional_nodes_preserve_zero_presence_and_fall_back_at_depth() {
        let samples = [
            Json::Null,
            json!({"next":null,"sample":0,"active":false}),
            json!({"next":{"sample":7,"active":true,"next":null},"sample":-8,"active":false}),
        ];
        let p = program("0");
        let spec = layout(&p, id(&p, "history")).unwrap();
        let encoded = spec.encode(&samples, "history".into()).unwrap();
        assert_eq!(
            encoded.rows,
            vec![vec![0; 6], vec![1, 0, 0, 0, 0, 0], vec![1, -8, 0, 1, 7, 1]]
        );
        let (setup, values) = (encoded.emitter)(&["arg"], "learn", &[true; 6], false);
        let p = program(&format!("{setup} {}", values.join(" + ")));
        let interpreter = Interpreter::new(&p).unwrap();
        let execute = |args: &[Value]| {
            interpreter
                .run_function(id(&p, "fitted"), args, &[], &mut std::io::sink())
                .unwrap()
                .outcome
        };
        for (args, row) in encoded.arguments.iter().zip(&encoded.rows) {
            assert_eq!(
                execute(args),
                Outcome::Returned(Value::int(row.iter().sum::<i64>().into(), IntTy::I64))
            );
        }
        // A novel length must reach the teacher instead of reading a prefix.
        let longer = json!({"sample":2,"active":false,"next":samples[2]});
        let (value, _) = layout(&p, id(&p, "history"))
            .unwrap()
            .decode(&longer)
            .unwrap();
        assert_eq!(
            execute(&[value]),
            Outcome::Returned(Value::int(700, IntTy::I64))
        );
    }

    #[test]
    fn branches_keep_their_positions_and_guard_unobserved_paths() {
        let leaf = json!({"sample":4,"left":null,"right":null});
        let left = json!({"sample":2,"left":leaf,"right":null});
        let right = json!({"sample":7,"left":null,"right":leaf});
        let samples = [
            leaf.clone(),
            left.clone(),
            right.clone(),
            json!({"sample":1,"left":left,"right":leaf}),
        ];
        let p = program("0");
        let spec = layout(&p, id(&p, "branch")).unwrap();
        let encoded = spec.encode(&samples, "branch".into()).unwrap();
        assert_eq!(
            encoded.names,
            [
                "root.sample",
                "root.left?",
                "root.left.sample",
                "root.left.left?",
                "root.left.left.sample",
                "root.right?",
                "root.right.sample",
            ]
        );
        assert_eq!(
            encoded.rows,
            vec![
                vec![4, 0, 0, 0, 0, 0, 0],
                vec![2, 1, 4, 0, 0, 0, 0],
                vec![7, 0, 0, 0, 0, 1, 4],
                vec![1, 1, 2, 1, 4, 1, 4],
            ]
        );
        let (setup, values) = (encoded.emitter)(
            &["x"],
            "learn",
            &[true, false, true, false, true, false, true],
            false,
        );
        let p = with_tree(
            "0",
            &format!(
                "{setup} {} + {} * 2 + {} * 3 + {} * 4",
                values[0], values[2], values[4], values[6]
            ),
        );
        let interpreter = Interpreter::new(&p).unwrap();
        let execute = |args: &[Value]| {
            interpreter
                .run_function(id(&p, "fitted_tree"), args, &[], &mut std::io::sink())
                .unwrap()
                .outcome
        };
        for (args, y) in encoded.arguments.iter().zip([4, 10, 23, 33]) {
            assert_eq!(execute(args), Outcome::Returned(Value::int(y, IntTy::I64)));
        }
        // Same depth as a training row but an unseen left.right edge.
        let other = json!({"sample":1,"left":right,"right":leaf});
        let (value, _) = layout(&p, id(&p, "branch"))
            .unwrap()
            .decode(&other)
            .unwrap();
        assert_eq!(
            execute(&[value]),
            Outcome::Returned(Value::int(900, IntTy::I64))
        );
    }

    #[test]
    fn coordinate_budget_applies_to_the_union_of_observed_paths() {
        let mut left = Json::Null;
        let mut right = Json::Null;
        for _ in 0..5 {
            left = json!({"sample":0,"left":left,"right":null});
            right = json!({"sample":0,"left":null,"right":right});
        }
        let p = program("0");
        let spec = layout(&p, id(&p, "branch")).unwrap();
        assert!(spec.decode(&left).is_ok() && spec.decode(&right).is_ok());
        let err = spec.encode(&[left, right], "branch".into()).err().unwrap();
        assert!(err.contains("16 coordinates"));
    }

    #[test]
    fn malformed_or_unrepresentable_nodes_are_rejected_before_training() {
        let p = program("0");
        let spec = layout(&p, id(&p, "required")).unwrap();
        for bad in [
            Json::Null,
            json!({"next":null,"sample":128,"active":false}),
            json!({"next":null,"sample":5,"unknown":false}),
            json!({"next":[],"sample":5,"active":false}),
            json!({"next":null,"sample":5,"active":4}),
            json!({"next":null,"sample":5}),
        ] {
            assert!(spec.decode(&bad).is_err(), "{bad}");
        }
        let mut node = Json::Null;
        for _ in 0..5 {
            node = json!({"next":node,"sample":-128,"active":true});
        }
        assert!(spec.decode(&node).is_ok());
        let too_long = json!({"next":node,"sample":1,"active":true});
        assert!(spec.decode(&too_long).is_err());
    }
}
