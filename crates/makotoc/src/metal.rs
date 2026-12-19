//! Command and packed ABI for independent parallel calls.
use super::{print_out, usage, Ctx, Diagnostic, Span, FAILURE};
use makoto_cgen::metal::{lower, Emission};
use serde_json::json;
use std::fmt::Write;
mod profile;
mod records;

fn read(ty: &str, offset: &str) -> String {
    if ty == "ulong" {
        format!("(ulong(src[{offset}]) | (ulong(src[({offset}) + 1]) << 32))")
    } else {
        format!("{ty}(src[{offset}])")
    }
}

fn map(em: &Emission, factor: u32, flat: bool) -> Result<(String, usize), String> {
    let Some("bool" | "uchar" | "ushort" | "uint") = em.result.as_deref() else {
        return Err("maps return an unsigned value up to 32 bits or bool. Use --device-function for a custom ABI".into());
    };
    let mut source = String::from("#include <metal_stdlib>\nusing namespace metal;\n");
    source.push_str(&em.source);
    source.push_str(
        r#"
kernel void mk_map(device const uint *input [[buffer(0)]],
                   device uint *output [[buffer(1)]],
                   constant uint &count [[buffer(2)]],
                   uint gid [[thread_position_in_grid]]) {
"#,
    );
    writeln!(source, "    const ulong first = ulong(gid) * {factor}u;").unwrap();
    writeln!(
        source,
        "    #pragma unroll\n    for (uint k=0; k<{factor}u; ++k) {{"
    )
    .unwrap();
    source.push_str("        const ulong i = first + k;\n        if (i >= count) break;\n");
    let mut offset = 0usize;
    let mut setup = String::new();
    let mut args = Vec::new();
    for (j, p) in em.params.iter().enumerate() {
        if p.mutable {
            return Err("maps cannot mutate inputs. Use --device-function for a custom ABI".into());
        }
        let words = match p.ty.as_str() {
            "uint" | "uchar" | "ushort" | "bool" => 1,
            "ulong" => 2,
            _ => return Err(format!("unsupported map type {}", p.ty)),
        };
        if let Some(n) = p.len {
            if n == 0 || n > 4096 {
                return Err("map arrays require 1 to 4096 elements".into());
            }
            writeln!(setup, "        {} a{j}[{n}];", p.ty).unwrap();
            if flat && n <= 64 {
                for i in 0..n {
                    let value = read(&p.ty, &(offset + i * words).to_string());
                    writeln!(setup, "        a{j}[{i}] = {value};").unwrap();
                }
            } else {
                let value = read(&p.ty, &format!("{offset}u + t*{words}u"));
                writeln!(
                    setup,
                    "        for (uint t=0; t<{n}u; ++t) a{j}[t] = {value};"
                )
                .unwrap();
            }
            args.push(format!("a{j}"));
            offset += n * words;
        } else {
            args.push(read(&p.ty, &offset.to_string()));
            offset += words;
        }
        if offset > 4096 {
            return Err("map record exceeds 4096 words".into());
        }
    }
    let stride = offset.max(1);
    writeln!(
        source,
        "        device const uint *src = input + i * {stride}u;"
    )
    .unwrap();
    source.push_str(&setup);
    writeln!(
        source,
        "        output[i] = uint(mk_entry({}));",
        args.join(", ")
    )
    .unwrap();
    source.push_str("    }\n}\n");
    Ok((source, stride))
}

pub fn run(
    ctx: &Ctx<'_>,
    flags: &[String],
    item: Option<&str>,
    factor: Option<u32>,
    profile_path: Option<&str>,
    record_sink: Option<&str>,
) -> i32 {
    let Some(item) = item else {
        return usage("emit-metal requires --item module::function");
    };
    let has = |flag: &str| flags.iter().any(|s| s == flag);
    if !has("--release") {
        return usage("emit-metal requires --release");
    }
    let device = has("--device-function");
    let layout = match record_sink {
        None => None,
        Some(_) if !device => return usage("--record-sink requires --device-function"),
        Some(shape) => match records::Layout::parse(shape) {
            Some(layout) => Some(layout),
            None => {
                return usage("--record-sink expects positive ROWSxWORDS, at most 64 words total")
            }
        },
    };
    if device && factor.is_some() {
        return usage("--items-per-thread is for standalone maps only");
    }
    let generate = has("--profile-generate");
    let mode = match (has("--schedule-arithmetic"), has("--mixed-rotations")) {
        (false, false) => profile::Mode::Uniform,
        (true, false) => profile::Mode::Schedule,
        (false, true) => profile::Mode::Mixed,
        (true, true) => return usage("choose --schedule-arithmetic or --mixed-rotations"),
    };
    if !matches!(mode, profile::Mode::Uniform) && !generate && profile_path.is_none() {
        return usage("Metal policy selection requires --profile-generate or --profile-use");
    }
    if generate && profile_path.is_some() {
        return usage("choose --profile-generate or --profile-use");
    }
    if (generate || profile_path.is_some()) && (has("--unroll") || factor.is_some()) {
        return usage("Metal profiling controls --unroll and --items-per-thread");
    }
    let Some(pkg) = ctx.load() else {
        return FAILURE;
    };
    let verified = match kamotsu::compiler::check(ctx, &pkg) {
        Ok(verified) => verified,
        Err(status) => return status,
    };
    let compile = || -> Result<String, String> {
        if generate || profile_path.is_some() {
            return profile::compile(
                verified.program(),
                item,
                device,
                profile_path,
                has("--library-json"),
                layout,
                mode,
            );
        }
        let em = lower(verified.program(), item, has("--unroll"))?;
        let (mut source, stride) = if device {
            (em.source.clone(), None)
        } else {
            let (code, stride) = map(&em, factor.unwrap_or(1), false)?;
            (code, Some(stride))
        };
        if let Some(layout) = layout {
            layout.append(&mut source);
        }
        if !has("--library-json") {
            return Ok(source);
        }
        let params: Vec<_> = em
            .params
            .iter()
            .map(|p| json!({"type":p.ty,"length":p.len,"mutable":p.mutable}))
            .collect();
        Ok(json!({
            "format":"makoto-metal-1", "item":item, "source":source,
            "entry":if device { "mk_entry" } else { "mk_map" },
            "params":params, "result":em.result, "ops":em.ops,
            "input_words":stride, "items_per_thread":stride.map(|_|factor.unwrap_or(1)),
            "unroll":has("--unroll")
        })
        .to_string()
            + "\n")
    };
    match compile() {
        Ok(output) => print_out(&output),
        Err(msg) => {
            ctx.reporter.diagnostic(
                &Diagnostic::error("K0104", Span::DUMMY, format!("Metal emission: {msg}")),
                &pkg.map,
            );
            FAILURE
        }
    }
}
