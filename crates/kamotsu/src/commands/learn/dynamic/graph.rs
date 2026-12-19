//! A directed multigraph is a node-value slice and two parallel endpoint
//! slices. A one-hop aggregation keeps separate messages for each direction.
use super::*;
use serde_json::json;
use std::fmt::Write;

pub(super) fn load(sampling: &Sampling, t: Scalar, teacher: String) -> Result<Encoding, String> {
    let data = examples(sampling, |i, rng| {
        let n = if i == 0 { 1 } else { 2 + rng.index(14) };
        let nodes: Vec<_> = (0..n).map(|_| rng.scalar(t)).collect();
        let root = rng.index(n);
        let count = if i == 0 { 0 } else { rng.index(2 * n + 1) };
        let edges: Vec<_> = (0..count)
            .map(|j| match j % 4 {
                0 => [root, rng.index(n)],
                1 => [rng.index(n), root],
                _ => [rng.index(n), rng.index(n)],
            })
            .collect();
        json!({"nodes":nodes,"root":root,"edges":edges})
    })?;
    let mut names = vec![
        "node_count",
        "edge_count",
        "root_value",
        "out_degree",
        "in_degree",
        "self_loops",
    ];
    let mut bounds = vec![LENGTH, LENGTH, t.bounds(), LENGTH, LENGTH, LENGTH];
    if let Some(sum) = t.sum() {
        names.extend(["out_sum", "in_sum"]);
        bounds.extend([sum, sum]);
    }
    let input_digest = input_digest(&data);
    let mut rows = vec![];
    let mut arguments = vec![];
    let mut remaining = MAX_VALUES;
    for (i, g) in data.into_iter().enumerate() {
        if g.as_object().map(|g| g.len()) != Some(3) {
            return Err(format!("expected nodes, edges and root on graph row {i}"));
        }
        let nodes = values(t, &g["nodes"], &mut remaining)?;
        let index = |v: &Json| {
            v.as_u64()
                .filter(|&n| n < nodes.len() as u64)
                .map(|n| n as usize)
                .ok_or_else(|| format!("invalid vertex on graph row {i}"))
        };
        let root = index(&g["root"])?;
        let edges = g["edges"]
            .as_array()
            .ok_or("expected an array of directed edges")?;
        if edges.len() > MAX_LEN || edges.len() * 2 > remaining {
            return Err("graph exceeds edge or total input limit".into());
        }
        remaining -= 2 * edges.len();
        let mut row = vec![
            nodes.len() as i64,
            edges.len() as i64,
            nodes[root],
            0,
            0,
            0,
            0,
            0,
        ];
        let mut from = vec![];
        let mut to = vec![];
        let id = |index: usize| Value::int(index as i128, IntTy::U32);
        for edge in edges {
            let pair = edge
                .as_array()
                .filter(|s| s.len() == 2)
                .ok_or("expected [source, destination] for each edge")?;
            let (u, v) = (index(&pair[0])?, index(&pair[1])?);
            from.push(id(u));
            to.push(id(v));
            if u == root {
                row[3] += 1;
                row[6] += nodes[v];
            }
            if v == root {
                row[4] += 1;
                row[7] += nodes[u];
            }
            if u == root && v == root {
                row[5] += 1;
            }
        }
        row.truncate(bounds.len());
        rows.push(row);
        arguments.push(vec![
            Value::Array(nodes.into_iter().map(|x| t.value(x)).collect()),
            Value::Array(from),
            Value::Array(to),
            id(root),
        ]);
    }
    Ok(Encoding {
        input_digest,
        arguments,
        rows,
        bounds,
        names: names.into_iter().map(String::from).collect(),
        emitter: Box::new(move |names, p, used, fused| emit(t, names, p, used, &teacher, fused)),
    })
}

fn emit(
    t: Scalar,
    args: &[&str],
    p: &str,
    used: &[bool],
    teacher: &str,
    fused: bool,
) -> (String, Vec<String>) {
    let [nodes, src, dst, root] = args else {
        unreachable!("checked graph signature")
    };
    let fallback = format!("return {teacher}(&{nodes}, &{src}, &{dst}, {root});");
    let mut code = format!(
        "if {nodes}.len() > {MAX_LEN} || {src}.len() > {MAX_LEN}
        || {src}.len() != {dst}.len() || ({root} as usize) >= {nodes}.len() {{ {fallback} }}\n"
    );
    let mut col = vec![
        format!("({nodes}.len() as i64)"),
        format!("({src}.len() as i64)"),
        t.expression(&format!("{nodes}[{root} as usize]")),
    ];
    let mut invariants = String::new();
    let mut updates = String::new();
    let (i, u, v) = (format!("{p}i"), format!("{p}u"), format!("{p}v"));
    let b = t.bounds();
    // For two equally weighted nonnegative reductions one running sum
    // suffices. The affine readout sees that sum followed by a zero column.
    let mut limit = 0;
    for (j, &needed) in used.iter().enumerate().skip(3) {
        let var = if fused {
            format!("{p}total")
        } else {
            format!("{p}f{j}")
        };
        col.push(if fused && limit > 0 {
            "0i64".into()
        } else {
            format!("({var} as i64)")
        });
        if !needed {
            continue;
        }
        if !fused || limit == 0 {
            writeln!(code, "let mut {var} = 0i32;").unwrap();
        }
        let test = match j {
            3 | 6 => format!("{u} == {root}"),
            4 | 7 => format!("{v} == {root}"),
            _ => format!("{u} == {root} && {v} == {root}"),
        };
        let message = if j < 6 {
            if fused {
                limit += 1;
            } else {
                writeln!(invariants, "invariant 0 <= {var} <= {i}").unwrap();
            }
            "1i32".to_string()
        } else {
            if fused {
                limit += b.max;
            } else {
                writeln!(
                    invariants,
                    "invariant {i} * ({}) <= {var} <= {i} * {}",
                    b.min, b.max
                )
                .unwrap();
            }
            let neighbor = if j == 6 { &v } else { &u };
            let value = t.expression(&format!("{nodes}[{neighbor} as usize]"));
            format!("({value} as i32)")
        };
        writeln!(updates, "if {test} {{ {var} = {var} + {message}; }}").unwrap();
    }
    if fused {
        writeln!(invariants, "invariant 0 <= {p}total <= {i} * {limit}").unwrap();
    }
    writeln!(
        code,
        "let mut {i}: usize = 0;
        while {i} < {src}.len()
            invariant {i} <= {src}.len()
            {invariants}
            decreases {src}.len() - {i}
        {{
            let {u} = {src}[{i}];
            let {v} = {dst}[{i}];
            if ({u} as usize) >= {nodes}.len() || ({v} as usize) >= {nodes}.len() {{ {fallback} }}
            {updates}
            {i} = {i} + 1;
        }}"
    )
    .unwrap();
    (code, col)
}
