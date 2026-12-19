//! Feedback chooses compiler-generated implementations. A profile cannot
//! supply code, change the program or discharge proof obligations.
use super::{map, records::Layout, Emission};
use makoto_base::{digest, DigestKind};
use makoto_cgen::metal::lower_with_policy;
use makoto_core::Program;
use serde_json::{json, Value};
use std::collections::BTreeSet;
use std::fmt::Write;
use std::io::Read;

const LIMIT: u64 = 4 * 1024 * 1024;

// An optional alternate entry for read-only arrays already in a constant
// buffer. Literal indices allow Metal to forward loads through the inliner.
fn constant_entry(em: &Emission) -> Option<String> {
    let mut params = vec![];
    let mut args = vec![];
    let mut setup = String::new();
    let mut total = 0;
    for (i, p) in em.params.iter().enumerate() {
        let ty = &p.ty;
        let arg = format!("a{i}");
        match p.len {
            Some(n) if !p.mutable => {
                total += n;
                if total > 64 {
                    return None;
                }
                params.push(format!("constant const {ty} *{arg}"));
                writeln!(setup, "    {ty} copy{i}[{n}];").unwrap();
                for j in 0..n {
                    writeln!(setup, "    copy{i}[{j}] = {arg}[{j}];").unwrap();
                }
                args.push(format!("copy{i}"));
                continue;
            }
            Some(_) => params.push(format!("thread {ty} *{arg}")),
            None => params.push(format!("{ty} {arg}")),
        }
        args.push(arg);
    }
    if total == 0 {
        return None;
    }
    let mut code = em.source.clone();
    let ret = em.result.as_deref().unwrap_or("void");
    writeln!(
        code,
        "static inline __attribute__((always_inline)) {ret} mk_constant({}) {{",
        params.join(", ")
    )
    .unwrap();
    code.push_str(&setup);
    let prefix = if em.result.is_some() { "return " } else { "" };
    writeln!(code, "    {prefix}mk_entry({});\n}}", args.join(", ")).unwrap();
    Some(code)
}

#[derive(Clone, Copy)]
pub(super) enum Mode {
    Uniform,
    Schedule,
    Mixed,
}

fn variants(
    program: &Program,
    item: &str,
    device: bool,
    layout: Option<Layout>,
    mode: Mode,
) -> Result<Value, String> {
    let mut variants = Vec::new();
    let mut seen = BTreeSet::new();
    // Profile one dimension at a time. Preserve the original variant set
    // and its digest for callers replaying a rotation profile.
    let policies: Vec<_> = match mode {
        Mode::Uniform => vec!["default", "swizzle", "scalar", "native"],
        Mode::Schedule => vec!["default", "interleave2", "interleave4", "calls2", "calls4"],
        Mode::Mixed => makoto_cgen::metal::mixed_rotation_policies().collect(),
    };
    for policy in policies {
        for unroll in [false, true] {
            let em = lower_with_policy(program, item, unroll, policy)?;
            let params: Vec<_> = em
                .params
                .iter()
                .map(|p| json!({"type":p.ty,"length":p.len,"mutable":p.mutable}))
                .collect();
            for flat in [false, true] {
                for &factor in if device { &[1u32][..] } else { &[1, 2, 4][..] } {
                    let (mut source, entry, stride) = if device {
                        if flat {
                            let Some(code) = constant_entry(&em) else {
                                continue;
                            };
                            (code, "mk_constant", None)
                        } else {
                            (em.source.clone(), "mk_entry", None)
                        }
                    } else {
                        let (code, stride) = map(&em, factor, flat)?;
                        (code, "mk_map", Some(stride))
                    };
                    if let Some(layout) = layout {
                        layout.append(&mut source);
                    }
                    let id = digest(DigestKind::Artifact, source.as_bytes()).to_hex();
                    if !seen.insert(id.clone()) {
                        continue;
                    }
                    variants.push(json!({
                        "format":"makoto-metal-1","source":source,"entry":entry,"item":item,
                        "id":id,"policy":policy,"unroll":unroll,"flat":flat,
                        "items_per_thread":stride.map(|_|factor),"input_words":stride,
                        "params":params,"result":em.result,"ops":em.ops
                    }));
                }
            }
        }
    }
    let core = program.digest().map_err(|e| e.to_string())?.to_string();
    let set = digest(
        DigestKind::Recipe,
        &serde_json::to_vec(&variants).map_err(|e| e.to_string())?,
    )
    .to_hex();
    Ok(
        json!({"format":"makoto-metal-variants-1","core":core,"item":item,
        "device_function":device,"set":set,"variants":variants}),
    )
}

fn hex(x: &Value) -> bool {
    x.as_str()
        .is_some_and(|s| s.len() == 64 && s.bytes().all(|c| c.is_ascii_hexdigit()))
}

fn median2(samples: &Value, n: usize) -> Result<u128, String> {
    let mut ns: Vec<_> = samples
        .as_array()
        .filter(|v| v.len() == n)
        .ok_or("incomplete timing")?
        .iter()
        .map(|x| x.as_u64().filter(|&t| t > 0).ok_or("invalid duration"))
        .collect::<Result<_, _>>()?;
    ns.sort_unstable();
    Ok(u128::from(ns[n / 2]) + u128::from(ns[(n - 1) / 2]))
}

fn select(bundle: &Value, data: &Value) -> Result<Value, String> {
    if data["format"] != "makoto-metal-pgo-1"
        || ["item", "core", "device_function", "set"]
            .iter()
            .any(|k| data[*k] != bundle[*k])
        || !hex(&data["workload"])
        || !data["device"]["registry_id"]
            .as_str()
            .is_some_and(|s| !s.is_empty())
    {
        return Err("stale or incompatible Metal profile".into());
    }
    let variants = bundle["variants"].as_array().ok_or("empty variant set")?;
    let records = data["records"]
        .as_array()
        .filter(|r| !r.is_empty() && r.len() <= 512)
        .ok_or("invalid record count")?;
    let expected = data["checks"]
        .as_array()
        .filter(|v| (3..=256).contains(&v.len()) && v.iter().all(hex))
        .ok_or("missing reference checks")?;
    let mut seen = BTreeSet::new();
    let mut best = None;
    for (i, r) in records.iter().enumerate() {
        let id = r["id"].as_str().ok_or("missing variant")?;
        let v = variants
            .iter()
            .position(|v| v["id"] == id)
            .ok_or("unknown variant")?;
        let w = r["width"]
            .as_u64()
            .filter(|&w| (1..=1024).contains(&w))
            .ok_or("bad width")?;
        if !seen.insert((v, w))
            || r["checks"] != data["checks"]
            || !hex(&r["library"])
            || !r["air"]["instructions"].as_u64().is_some_and(|n| n > 0)
        {
            return Err("invalid or unmatched Metal measurements".into());
        }
        let score = (median2(&r["ns"], expected.len())?, i, v);
        best = Some(best.map_or(score, |s| score.min(s)));
    }
    if !seen.iter().any(|(v, _)| *v == 0) {
        return Err("profile lacks baseline".into());
    }
    let (time2, i, v) = best.ok_or("no candidate")?;
    let mut result = variants[v].clone();
    result["profile"] = json!({"record":i,"median_ns":time2 as f64 / 2.0,"width":records[i]["width"],
        "workload":data["workload"],"device":data["device"],"library":records[i]["library"]});
    Ok(result)
}

pub(super) fn compile(
    program: &Program,
    item: &str,
    device: bool,
    path: Option<&str>,
    json_out: bool,
    layout: Option<Layout>,
    mode: Mode,
) -> Result<String, String> {
    let bundle = variants(program, item, device, layout, mode)?;
    let Some(path) = path else {
        return Ok(bundle.to_string() + "\n");
    };
    let mut bytes = Vec::new();
    std::fs::File::open(path)
        .and_then(|f| f.take(LIMIT + 1).read_to_end(&mut bytes))
        .map_err(|e| format!("cannot read Metal profile: {e}"))?;
    if bytes.len() as u64 > LIMIT {
        return Err("oversize Metal profile".into());
    }
    let data: Value =
        serde_json::from_slice(&bytes).map_err(|e| format!("bad Metal profile: {e}"))?;
    let chosen = select(&bundle, &data)?;
    if json_out {
        Ok(chosen.to_string() + "\n")
    } else {
        Ok(chosen["source"]
            .as_str()
            .ok_or("missing source")?
            .to_owned())
    }
}
