use super::{codes, required_string, toml_doc, Cx, Entry};
use std::collections::BTreeSet;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Generator {
    pub tool: String,
    pub tool_sha256: String,
    pub inputs: Vec<String>,
    pub inputs_sha256: String,
    pub outputs: Vec<String>,
}

fn check_digest(s: &str) -> Result<(), String> {
    if s.len() == 64
        && s.bytes()
            .all(|b| b.is_ascii_digit() || matches!(b, b'a'..=b'f'))
    {
        Ok(())
    } else {
        Err("expected 64 lowercase hex digits for a raw SHA-256".into())
    }
}

fn check_path(path: &str) -> Result<(), String> {
    if path.split('/').all(|part| {
        !part.is_empty()
            && !part.starts_with('.')
            && part
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'-' | b'_'))
    }) {
        Ok(())
    } else {
        Err(format!("invalid generator path `{path}`: expected a package-relative path with ordinary ASCII components"))
    }
}

fn paths(cx: &mut Cx, table: &[Entry], entry: &Entry, key: &str) -> Option<Vec<String>> {
    let Some(list) = toml_doc::find(table, key) else {
        cx.missing(&entry.key_span, &format!("`{key}` in [generator]"));
        return None;
    };
    let values = cx.string_array(list, &format!("generator.{key}"))?;
    let mut result = Vec::new();
    for (path, span) in values {
        if let Err(error) = check_path(path) {
            cx.error(codes::INVALID_VALUE, &span, error);
        } else if key == "outputs" && !crate::inventory::is_module_source_path(path) {
            cx.error(
                codes::INVALID_VALUE,
                &span,
                format!(
                    "generator output `{path}` must be a module, spec or proof source under src/"
                ),
            );
        }
        result.push(path.to_owned());
    }
    if key == "outputs" && result.is_empty() {
        cx.value_error(
            codes::INVALID_VALUE,
            list,
            "a generator must declare at least one output",
        );
    }
    result.sort();
    Some(result)
}

pub(super) fn parse(cx: &mut Cx, entry: &Entry) -> Option<Generator> {
    let toml_doc::Value::Table(table) = &entry.item.value else {
        return None;
    };
    cx.check_keys(
        table,
        &["tool", "tool_sha256", "inputs", "inputs_sha256", "outputs"],
        codes::UNKNOWN_KEY,
        "[generator]",
    );
    let tool = required_string(cx, table, &entry.key_span, "generator", "tool", check_path);
    let tool_sha256 = required_string(
        cx,
        table,
        &entry.key_span,
        "generator",
        "tool_sha256",
        check_digest,
    );
    let inputs_sha256 = required_string(
        cx,
        table,
        &entry.key_span,
        "generator",
        "inputs_sha256",
        check_digest,
    );
    let inputs = paths(cx, table, entry, "inputs");
    let outputs = paths(cx, table, entry, "outputs");
    let recipe = Generator {
        tool: tool?,
        tool_sha256: tool_sha256?,
        inputs: inputs?,
        inputs_sha256: inputs_sha256?,
        outputs: outputs?,
    };
    let mut used = BTreeSet::new();
    for path in std::iter::once(&recipe.tool)
        .chain(&recipe.inputs)
        .chain(&recipe.outputs)
    {
        if !used.insert(path.to_ascii_lowercase()) {
            cx.value_error(
                codes::INVALID_VALUE,
                entry,
                format!("overlapping generator paths at `{path}`"),
            );
        }
    }
    Some(recipe)
}

#[cfg(test)]
mod tests {
    use crate::parse_manifest;
    use makoto_base::{FileId, SourceMap};

    fn recipe() -> String {
        format!(
            r#"[package]
name = "generated"
version = "1.0.0"
edition = "2027"
[toolchain]
makoto = "0.1.0"
[generator]
tool = "tools/generate.wasm"
tool_sha256 = "{}"
inputs = ["data/one"]
inputs_sha256 = "{}"
outputs = ["src/example.spec.mkt", "src/example.mkt"]
"#,
            "1".repeat(64),
            "2".repeat(64)
        )
    }

    #[test]
    fn exact_generator_paths_and_pins_are_required() {
        let valid = recipe();
        let parsed = parse_manifest(&valid, FileId(0))
            .unwrap()
            .generator
            .unwrap();
        assert_eq!(parsed.outputs, ["src/example.mkt", "src/example.spec.mkt"]);
        for bad in [
            valid.replace("data/one", "../one"),
            valid.replace("tools/generate.wasm", "/tmp/generate.wasm"),
            valid.replace("data/one", "data//one"),
            valid.replace("data/one", "src/Example.mkt"),
            valid.replace("data/one", "tools/generate.wasm"),
            valid.replace("src/example.mkt", "other/example.mkt"),
            valid.replace("src/example.mkt", "src/sub/example.mkt"),
            valid.replace("src/example.mkt", "Kamotsu.toml"),
            valid.replace("inputs_sha256 =", "inputs_hash ="),
            valid.replace(&"1".repeat(64), "unpinned"),
            valid.replace(r#"["src/example.spec.mkt", "src/example.mkt"]"#, "[]"),
        ] {
            let mut map = SourceMap::new();
            let file = map.add("Kamotsu.toml", &*bad);
            assert!(parse_manifest(&bad, file).is_err(), "{bad}");
        }
    }
}
