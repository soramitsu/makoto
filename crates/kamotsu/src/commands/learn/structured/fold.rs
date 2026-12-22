//! Learn one bottom-up rule on borrowed linked records or binary trees.
//! Query the teacher on each subtree. Verify the composed predictions using
//! real recursive calls from the generated preview, independently of training.
mod vector;
use super::super::{
    dynamic,
    numeric::{mark_columns, parameters},
    recursive::{record_layout, Layout, Root},
};
use super::*;
use makoto_core::{Callee, StmtKind, TypeDef};
use makoto_learn::{
    fold::{self, Node},
    Model,
};
use std::{collections::BTreeSet, fmt::Write};

fn layout(p: &Program, id: FnId) -> Option<Layout> {
    let f = p.func(id);
    record_layout(
        p,
        id,
        super::super::sequence::has_steps(f) && super::super::rows::Rows::read(p, &f.ret).is_some(),
    )
}

pub(super) fn accepts(p: &Program, id: FnId) -> bool {
    (matches!(p.func(id).ret,Ty::Int(i) if i.bits()<=32)
        || OutputLayout::tree(p, p.func(id)).is_some())
        && layout(p, id).is_some_and(|l| l.root == Root::Direct)
}

// Public wrappers typically delegate to a private recursive helper with an
// explicit termination measure. Ignore recursive functions outside the call graph.
pub(super) fn recursive_teacher(p: &Program, root: FnId) -> bool {
    let mut pending = vec![root];
    let mut seen = BTreeSet::new();
    while let Some(id) = pending.pop() {
        if !seen.insert(id) {
            continue;
        }
        let f = p.func(id);
        if !f.decreases.is_empty() {
            return true;
        }
        let mut blocks: Vec<_> = f.body.iter().collect();
        while let Some(b) = blocks.pop() {
            for stmt in b {
                match &stmt.kind {
                    StmtKind::Call {
                        callee: Callee::Fn(target),
                        ..
                    } => pending.push(*target),
                    StmtKind::If {
                        then_block,
                        else_block,
                        ..
                    } => blocks.extend([then_block, else_block]),
                    StmtKind::While { head, body, .. } => blocks.extend([head, body]),
                    StmtKind::Switch { arms, .. } => blocks.extend(arms.iter().map(|a| &a.body)),
                    _ => {}
                }
            }
        }
    }
    false
}

#[derive(Default)]
struct Forest {
    nodes: Vec<Node>,
    queries: Vec<Vec<Value>>,
    roots: Vec<usize>,
    work: usize,
}

impl Forest {
    fn visit(&mut self, layout: &Layout, value: &Value, query: bool) -> Result<usize, String> {
        let Value::Struct(_, fields) = value else {
            return Err("expected a record".into());
        };
        let mut payload = vec![];
        let mut children = vec![];
        let start = self.nodes.len();
        for (i, x) in fields.iter().enumerate() {
            if layout.links.contains(&i) {
                let child = match x {
                    Value::Option(Some(boxed)) => {
                        let Value::Box(record) = boxed.as_ref() else {
                            unreachable!()
                        };
                        Some(self.visit(layout, record, query)?)
                    }
                    Value::Option(None) => None,
                    _ => unreachable!(),
                };
                children.push(child);
            } else {
                payload.push(match x {
                    Value::Int(x, _) => *x as i64,
                    Value::Bool(x) => i64::from(*x),
                    _ => return Err("expected a scalar payload".into()),
                });
            }
        }
        // Bound the total materialized subtree volume, not the learned depth.
        let index = self.nodes.len();
        if query {
            self.work += index + 1 - start;
        }
        if index >= 8192 || self.work > 131072 {
            return Err("fold training exceeds 8192 nodes or 131072 subtree visits".into());
        }
        self.nodes.push(Node { payload, children });
        if query {
            self.queries.push(vec![value.clone()]);
        }
        Ok(index)
    }
}

fn schema(layout: &Layout, output: Bounds) -> Result<(Vec<String>, Vec<Bounds>), String> {
    let bit = Bounds { min: 0, max: 1 };
    let mut names = vec![];
    let mut bounds = vec![];
    for (i, (name, ty)) in layout.fields.iter().enumerate() {
        if layout.links.contains(&i) {
            continue;
        }
        names.push(name.clone());
        bounds.push(match ty {
            Ty::Bool => bit,
            Ty::Int(t) if t.bits() <= 32 => Bounds {
                min: (*t).min() as i64,
                max: (*t).max() as i64,
            },
            _ => return Err("fold fields must be boolean or 8/16/32-bit integers".into()),
        });
    }
    for &i in &layout.links {
        names.push(format!("{}.result", layout.fields[i].0));
        bounds.push(output);
    }
    for &i in &layout.links {
        names.push(format!("{}?", layout.fields[i].0));
        bounds.push(bit);
    }
    Ok((names, bounds))
}

pub(super) fn train(t: &Training<'_>) -> Result<Structured, String> {
    let Sampling::Provided(path) = t.sampling else {
        return Err("tree folds need --inputs FILE".into());
    };
    let Json::Array(items) = dynamic::read_json(path)? else {
        unreachable!()
    };
    let layout = layout(t.program, t.teacher).ok_or("expected a recursive record")?;
    let (names, bounds) = schema(&layout, t.output)?;
    let output = OutputLayout::tree(t.program, t.program.func(t.teacher));
    let per_node = output.is_some_and(|o| o.rows.is_some());
    let mut forest = Forest::default();
    let mut args = vec![];
    let steps = super::super::sequence::has_steps(t.program.func(t.teacher));
    for (i, item) in items.iter().enumerate() {
        let tree = if steps {
            if item
                .as_object()
                .is_none_or(|obj| obj.len() != 2 || !obj.contains_key("tree"))
            {
                return Err(format!("tree row {i}: expected tree and steps"));
            }
            &item["tree"]
        } else {
            item
        };
        let value = layout
            .fold_input(tree)
            .map_err(|e| format!("tree row {i}: {e}"))?;
        let root = forest.visit(&layout, &value, !per_node)?;
        forest.roots.push(root);
        let mut row = vec![value];
        if steps {
            row.push(super::super::sequence::steps(item, i)?);
        }
        args.push(row);
    }
    let mut fit = Structured::new_with_output(t, args, dynamic::input_digest(&items), output)?;
    if let Some(out) = output {
        vector::multi(t, &layout, &forest, out, &mut fit)?;
        return Ok(fit);
    }
    let (labels, steps) = observe(t.program, t.teacher, &forest.queries)?;
    // Scalar rules count both a result and a presence bit per link
    // against the feature budget. Vector folds take child states separately.
    if t.hidden.scalar() && bounds.len() <= 16 {
        let rules = fold::fit(&forest.nodes, &labels, &bounds, t.output, t.config)?;
        for rule in rules {
            let mut used = vec![false; names.len()];
            mark_columns(&rule.model, &mut used);
            let Some((body, helper)) = emit(t, &layout, &rule.model, &bounds, &used) else {
                continue;
            };
            let predictions = forest.roots.iter().map(|&i| rule.predictions[i]).collect();
            let params = json!({"architecture":if t.structure==Structure::Fold{"fold"}else{"auto"},
            "family":"fold","encoder":"postorder","features":names,"hidden_width":1,
            "active_features":names.iter().zip(used).filter_map(|(k,b)|b.then_some(k)).collect::<Vec<_>>(),
            "rule_family":rule.architecture.name(),"rule":parameters(&rule.model),
            "training_nodes":labels.len(),"subtree_teacher_steps":steps,
            "subtree_max_error":rule.predictions.iter().zip(&labels).map(|(a,b)|a.abs_diff(*b)).max()});
            let alternative = short_circuit(t, &layout, &rule.model, &body);
            fit.propose(
                params,
                rule.capacity,
                predictions,
                body,
                helper,
                alternative,
            )?;
        }
    } else if matches!(t.hidden, HiddenWidth::Fixed(1)) {
        return Err("scalar tree folds support at most 16 features including child results and presence bits".into());
    }
    let fields = layout.fields.len() - layout.links.len();
    if t.program.func(t.teacher).ret == Ty::Int(IntTy::U8) && (1..=16).contains(&fields) {
        vector::propose(t, &layout, &forest, &labels, steps, &mut fit)?;
    } else if !t.hidden.scalar() || bounds.len() > 16 {
        return Err("vector tree folds need 1..=16 payload fields and a u8 result".into());
    }
    Ok(fit)
}

// A nonnegative additive fold cannot decrease a saturated payload. Only
// skip the root's children when every other term is nonnegative over its
// entire type. Keep the original implementation for native comparison.
fn short_circuit(
    t: &Training<'_>,
    layout: &Layout,
    model: &Model,
    body: &str,
) -> Option<(&'static str, String)> {
    let Model::Affine { linear, divisor: 1 } = model else {
        return None;
    };
    if t.output.min != 0 || linear.bias < 0 || linear.weights.iter().any(|&w| w < 0) {
        return None;
    }
    let fields = layout
        .fields
        .iter()
        .enumerate()
        .filter(|(i, _)| !layout.links.contains(i))
        .map(|(_, f)| f)
        .collect::<Vec<_>>();
    if fields
        .iter()
        .any(|(_, ty)| matches!(ty,Ty::Int(i) if (*i).min()<0))
    {
        return None;
    }
    let ty = &t.program.func(t.teacher).ret;
    let index = fields
        .iter()
        .enumerate()
        .position(|(i, (_, x))| x == ty && linear.weights[i] > 0)?;
    if !linear.weights[fields.len()..fields.len() + layout.links.len()]
        .iter()
        .any(|&w| w > 0)
    {
        return None;
    }
    let arg = t.args[0];
    let field = &fields[index].0;
    let max = t.output.max;
    Some((
        "saturated-root",
        format!("if {arg}.{field} == {max} {{ return {max}; }} {body}"),
    ))
}

// The wrapper inlines one step, exposing the root's fields to its sealed
// postcondition. The private helper repeats the same learned rule. Every
// recursive call consumes an owned child, with a decreasing u64 measure
// larger than the number of addressable nodes on supported hosts.
fn emit(
    t: &Training<'_>,
    layout: &Layout,
    model: &Model,
    bounds: &[Bounds],
    used: &[bool],
) -> Option<(String, Option<String>)> {
    let TypeDef::Struct(record) = t.program.ty(layout.id) else {
        return None;
    };
    let Ty::Int(result) = t.program.func(t.teacher).ret else {
        return None;
    };
    let p = &t.prefix;
    let helper = format!("{p}fold");
    let links = layout.links.len();
    let payload = layout.fields.len() - links;
    let step = |arg: &str, fuel: &str| -> Option<String> {
        let mut body = String::new();
        let mut features = vec![];
        for (i, (name, ty)) in layout.fields.iter().enumerate() {
            if layout.links.contains(&i) {
                continue;
            }
            features.push(if *ty == Ty::Bool {
                format!("(if {arg}.{name} {{ 1i64 }} else {{ 0i64 }})")
            } else {
                format!("({arg}.{name} as i64)")
            });
        }
        for (j, &i) in layout.links.iter().enumerate() {
            let link = &layout.fields[i].0;
            let child = format!("{p}value{j}");
            if used[payload + j] {
                writeln!(
                    body,
                    "let {child} = match {arg}.{link} {{
                    Some({p}child) => {helper}(&(*{p}child), {fuel}), None => 0{result},
                }};"
                )
                .ok()?;
            }
            features.push(format!("({child} as i64)"));
        }
        for &i in &layout.links {
            let link = &layout.fields[i].0;
            features.push(format!(
                "(match {arg}.{link} {{ Some(_) => 1i64, None => 0i64, }})"
            ));
        }
        let code = model.emit(&features, bounds, t.output, &format!("{p}out"))?;
        write!(body, "{}({}) as {result}", code.statements, code.value).ok()?;
        Some(body)
    };
    let wrapper = step(t.args[0], "u64::MAX")?;
    if !used[payload..payload + links].contains(&true) {
        return Some((wrapper, None));
    }
    let recursive = step("node", "remaining - 1")?;
    let name = &record.name.name;
    let source = format!(
        "fn {helper}(node: &{name}, remaining: u64) -> {result}
        decreases remaining
    {{
        if remaining == 0 {{ return 0{result}; }}
        {recursive}
    }}"
    );
    Some((wrapper, Some(source)))
}
