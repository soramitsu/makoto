"""Check the certificate encoder against expanded serde derives and the locked Value serializer."""

import argparse
import hashlib
import json
import os
import re
import subprocess
import tempfile
from unittest.mock import patch
from pathlib import Path

import evidence_decoder as rust

HERE = Path(__file__).resolve().parent
TARGET = HERE / "SerdeCertificateSource.lean"


def build_artifacts():
    output = subprocess.check_output(
        ["cargo", "build", "--locked", "--offline", "-p", "kamotsu", "--lib", "--message-format=json"],
        cwd=rust.ROOT, text=True,
    )
    artifacts = {}
    for line in output.splitlines():
        msg = json.loads(line)
        if msg.get("reason") == "compiler-artifact":
            lib = next((Path(p) for p in msg["filenames"] if p.endswith(".rlib")), None)
            if lib:
                artifacts[msg["target"]["name"]] = (lib, Path(msg["manifest_path"]).parent, msg["features"])
    for lib in ["serde", "serde_core", "serde_json", "makoto_base"]:
        if lib not in artifacts:
            raise ValueError(f"missing locked Cargo artifact for {lib}")
    if set(artifacts["serde_json"][2]) & {"raw_value", "arbitrary_precision"}:
        raise ValueError("unaudited serde_json number or object representation")
    return artifacts


def expanded(rust_source, work, artifacts):
    src = work / "schema.rs"
    src.write_text(rust_source)
    cmd = [os.environ.get("RUSTC", "rustc"), "--edition=2021", "--crate-type", "lib", "-Zunpretty=expanded"]
    for name in ["serde", "serde_json", "makoto_base"]:
        lib = artifacts[name][0]
        cmd += ["--extern", f"{name}={lib}", "-L", f"dependency={lib.parent}"]
    # Request the compiler's expanded source only. The existing locked proc
    # macros and dependency rlibs above were built normally by Cargo.
    return subprocess.check_output(cmd + [str(src)], env={**os.environ, "RUSTC_BOOTSTRAP": "1"}, text=True)


def check_impl(program, name, body):
    decl = rust.block(program, f"impl _serde::Serialize for {name} {{")
    result = re.search(r"_serde::__private[0-9]+::Result", decl)
    if result is None:
        raise ValueError(f"missing serde result in {name}")
    rust.require(rust.inner(decl), f"fn serialize<__S>(&self,__serializer:__S)->{result[0]}"
                 "<__S::Ok,__S::Error> where __S:_serde::Serializer {" + body + "}")


def variants(decl):
    found = []
    for line in rust.inner(decl).strip().splitlines():
        m = re.fullmatch(r"\s*([A-Z]\w*)(?:\(([^()]*)\))?,", line)
        if not m:
            raise ValueError("unknown variant: " + line)
        found.append((m[1], m[2].split(", ") if m[2] else []))
    return found


def check_enum(program, ty, choices):
    arms = []
    for index, (name, types) in enumerate(choices):
        fields = [f"__field{i}" for i in range(len(types))]
        pat = ty + "::" + name
        if fields:
            pat += "(" + ",".join("ref " + arg for arg in fields) + ")"
        tag = rust.snake(name)
        params = f'__serializer,"{ty}",{index}u32,"{tag}"'
        if len(fields) < 2:
            method = "unit" if not fields else "newtype"
            body = f"_serde::Serializer::serialize_{method}_variant({','.join([params, *fields])}),"
        else:
            state = "_serde::ser::SerializeTupleVariant"
            body = ("{let mut __serde_state=_serde::Serializer::serialize_tuple_variant("
                    + params + ",0" + "+1"*len(fields) + ")?;"
                    + "".join(f"{state}::serialize_field(&mut __serde_state,{arg})?;" for arg in fields)
                    + state + "::end(__serde_state)}")
        arms.append(pat + "=>" + body)
    check_impl(program, ty, "match *self {" + "".join(arms) + "}")


def fields(decl):
    pattern = (r'(?:#\[serde\(default,\s*skip_serializing_if\s*=\s*"(?:Vec::is_empty|std::ops::Not::not)"\)\]\s*)?'
               r'([a-z]+):\s*([\w:<>]+),')
    return [(m[1], m[2], m[0].startswith("#")) for m in re.finditer(pattern, rust.inner(decl))]


def check_struct(program, members):
    trait = "_serde::ser::SerializeStruct"
    length = "false as usize"
    writes = []
    for name, _, optional in members:
        empty = f"std::ops::Not::not(&self.{name})" if name == "prepared" else f"Vec::is_empty(&self.{name})"
        length += f"+if {empty}{{0}}else{{1}}" if optional else "+1"
        call = f'{trait}::serialize_field(&mut __serde_state,"{name}",&self.{name})?;'
        if optional:
            call = f'if !{empty}{{{call}}}else{{{trait}::skip_field(&mut __serde_state,"{name}")?;}}'
        writes.append(call)
    check_impl(program, "Certificate", 'let mut __serde_state=_serde::Serializer::serialize_struct('
               '__serializer,"Certificate",' + length + ')?;' + "".join(writes) + trait + "::end(__serde_state)")


def value(ty, expr, depth=0):
    if ty.startswith("Vec<") and ty.endswith(">"):
        arg = f"x{depth}"
        return f".array ({expr}.map (fun {arg} => {value(ty[4:-1], arg, depth+1)}))"
    if ty in {"u16", "u32", "u64"}:
        return f"uint {expr}.toNat"
    if ty == "bool":
        return f".bool {expr}"
    if ty == "i16":
        return f"sint {expr}.toInt"
    if ty == "Translation":
        return f".string (selector {expr})"
    if ty == "derivation::Step":
        return f"stepValue {expr}"
    if ty == "Digest":
        return f".string (EvidenceDigest.spelling {expr})"
    if ty == "String":
        return f".string {expr}"
    raise ValueError(f"unsupported serde type {ty}")


def lean_source(selectors, steps, members):
    lines = [
        "-- Generated from the expanded serde Serialize implementations by serde_certificate.py.",
        "import audit.NativeProof.SerdeValueWriter", "", "namespace NativeProof.SerdeCertificateSource",
        "open SerdeValueWriter EvidenceSource EvidenceReplay EvidenceObjectOrder", "",
        "def uint (n : Nat) : Value := .number (.nonnegative n)",
        "def sint : Int → Value", "  | .ofNat n => uint n",
        "  | .negSucc n => .number (.negative (.negSucc n))", "",
        "def selector : Selector → String",
    ]
    for name, types in selectors:
        if types:
            raise ValueError("payload on selector")
        lines.append(f'  | .{rust.ident(name)} => "{rust.snake(name)}"')
    lines += ["", "def stepValue : Step → Value"]
    for name, types in steps:
        args = [f"p{i}" for i in range(len(types))]
        tag = json.dumps(rust.snake(name))
        payloads = [value(t, p) for t, p in zip(types, args)]
        if not payloads:
            result = ".string " + tag
        else:
            payload = payloads[0] if len(args) == 1 else ".array [" + ",".join(payloads) + "]"
            result = f".object [({tag},{payload})]"
        lines.append("  | ." + " ".join([rust.ident(name), *args]) + " => " + result)
    lines += ["", "def fieldValue (c : Cert) : Key → Value"]
    keys = []
    for name, ty, optional in members:
        field = "c." + ("parts" if name == "components" else name)
        lines.append(f"  | .{name} => {value(ty, field)}")
        if name == "prepared" and optional:
            keys.append(f"(if {field} then [.{name}] else [])")
        else:
            keys.append(f"(if {field}.isEmpty then [] else [.{name}])" if optional else f"[.{name}]")
    lines += ["", "def structKeys (c : Cert) : List Key :=", "  " + " ++\n  ".join(keys), "",
              "def members (c : Cert) := (structKeys c).map (fun k => (name k,fieldValue c k))", "",
              "end NativeProof.SerdeCertificateSource", ""]
    return "\n".join(lines)


# These locked implementations supply Value's number representation, its map,
# Serialize for Vec/scalars, field skipping and Value's Serializer methods.
# Re-review these operations together when upgrading either dependency.
REVIEWED = {
    ("serde_json", "src/value/mod.rs"): "6331d59ea362a74b6cd3d302d08114a63a73a384ff56fef737de29edea2f8d91",
    ("serde_json", "src/value/ser.rs"): "11f2b7daa1eba826d4086d5497f73729478dd7647bff77deccde5e47b0f126f2",
    ("serde_json", "src/number.rs"): "1730b1c1a9b2a75f9e52b165191ca77cb3dbd82fec3b23f41f097f4f07f3410e",
    ("serde_json", "src/map.rs"): "1ba8afd6c643740462171713fd523966920bd726af37963cb8f21e76e9beb69f",
    ("serde_core", "src/ser/mod.rs"): "ec097d92c8545356961e977a4c9650361cadd1d3a243d805ae7b0e0e589ae803",
    ("serde_core", "src/ser/impls.rs"): "5ee7efc439345e8665da0bd79bc06c02a0506e5fd0f3a4cf11af0c7197eaa643",
}


def changed(source, old, new):
    if old not in source:
        raise ValueError("missing mutation site: " + old)
    return source.replace(old, new, 1)


def validate_dependencies(artifacts):
    for (package, file), expected in REVIEWED.items():
        actual = (artifacts[package][1] / file).read_bytes()
        if hashlib.sha256(actual).hexdigest() != expected:
            raise ValueError(f"review the locked {package}/{file} serializer before qualifying")


def check_derives(program, selectors, steps, members):
    check_enum(program, "Translation", selectors)
    check_enum(program, "Step", steps)
    check_struct(program, members)


def mutations(program, selectors, steps, members, module, derivation, work):
    # Change actual expanded serializer operations. Ignore pretty-printer spacing
    # when locating the call but still compare the entire resulting Serialize impl.
    for old, new in [
        (r'0u32,\s*"direct"', '0u32,"expanded"'),
        (r'10u32,\s*"exists",\s*__field0', '10u32,"exists",__field1'),
        (r'(::serialize_field\(&mut __serde_state,\s*)__field1', r'\g<1>__field0'),
        (r'if !Vec::is_empty\(&self.components\)', 'if Vec::is_empty(&self.components)'),
        (r'if !std::ops::Not::not\(&self.prepared\)', 'if std::ops::Not::not(&self.prepared)'),
        (r'("base",\s*)&self.base', r'\g<1>&self.goal'),
        (r'(::skip_field\(&mut __serde_state,\s*)"cuts"', r'\g<1>"steps"'),
    ]:
        mutant, count = re.subn(old, new, program, count=1)
        if count != 1:
            raise ValueError("missing serde implementation mutation: " + old)
        refuse(lambda: check_derives(mutant, selectors, steps, members))
    # A sign reinterpretation preserves Step's Rust tag and method. The typed
    # source and generated Lean serializer must distinguish the two payloads.
    unsigned = changed(derivation, "Exists(i16)", "Exists(u16)")
    altered = variants(rust.declaration(unsigned, "enum", "Step"))
    if lean_source(selectors, altered, members) == lean_source(selectors, steps, members):
        raise ValueError("i16/u16 schema mutation did not change the bound serializer")
    unbounded = changed(module, "bytes.len() > MAX_EVIDENCE_BYTES", "bytes.len() >= MAX_EVIDENCE_BYTES")
    refuse(lambda: rust.extract(unbounded, derivation))

    source_dir = rust.ROOT / "crates/makoto-base/src"
    copy_dir = work / "crates/makoto-base/src"
    copy_dir.mkdir(parents=True)
    (copy_dir / "digest.rs").write_bytes((source_dir / "digest.rs").read_bytes())
    writer = (source_dir / "canon.rs").read_text()
    for old, new in [
        ("n.as_i64()", "n.as_u64()"),
        ("if i > 0", "if i > 1"),
        ("a.cmp(b)", "b.cmp(a)"),
        ("write_value(out, value)?;", "write_value(out, &Value::Null)?;"),
    ]:
        (copy_dir / "canon.rs").write_text(changed(writer, old, new))
        with patch.object(rust, "ROOT", work):
            refuse(rust.source_writer)


def refuse(check):
    try:
        check()
    except ValueError:
        return
    raise ValueError("unexpectedly qualified an altered Rust operation")


def runtime(work, schema, artifacts, selectors, steps):
    # Check the active serde implementation and the production Certificate::encode
    # body, including the exact byte limit. Use typed deserialization just to
    # construct the inputs. The oracle spells the expected bytes independently.
    src = work / "observe.rs"
    src.write_text(schema + """
use std::io::{self, BufRead};
fn main() {
    for line in io::stdin().lock().lines() {
        let c: Certificate = serde_json::from_str(&line.unwrap()).unwrap();
        match c.encode() {
            Ok(bytes) => println!("{}", String::from_utf8(bytes).unwrap()),
            Err(_) => println!("REFUSED"),
        }
    }
}
""")
    exe = work / "observe"
    cmd = [os.environ.get("RUSTC", "rustc"), "--edition=2021", str(src), "-o", str(exe)]
    for name in ["serde", "serde_json", "makoto_base"]:
        lib = artifacts[name][0]
        cmd += ["--extern", f"{name}={lib}", "-L", f"dependency={lib.parent}"]
    subprocess.run(cmd, check=True)
    digest = "sha256:" + bytes(range(32)).hex()
    base = dict(profile='a\n"\\é', base=digest, id="zero\u0000語", goal=digest, translation="direct", weights=[])
    cases = []
    def add(fields, accepts=True):
        sample = {**base, **fields}
        want = {k: v for k, v in sample.items() if k not in {"steps","components","cuts","prepared"} or v}
        cases.append((sample, compact(want) if accepts else b"REFUSED"))
    arms = []
    for name, types in steps:
        tag = rust.snake(name)
        if types == ["Translation"]:
            arms += [{tag: rust.snake(s)} for s, _ in selectors]
        elif types == ["u16","u16"]:
            arms.append({tag: [65535, 0]})
        elif types:
            arms.append({tag: -32768 if types == ["i16"] else 65535})
        else:
            arms.append(tag)
    for mask in range(16):
        add(dict(prepared=bool(mask & 8), components=[rust.snake(s) for s, _ in selectors] if mask & 1 else [],
                 cuts=[0, 2**32-1] if mask & 2 else [], steps=arms if mask & 4 else []))
    for start in range(-32768,32768,8192):
        add(dict(steps=[{"exists": x} for x in range(start,start+8192)]))
    for row, ok in [([0,2**63-1],True),([2**63],False),([2**64-1],False)]:
        add(dict(weights=[[],row,[]]), ok)
    size = 1 << 20
    overhead = len(compact({**base,"id": ""}))
    add(dict(id="x"*(size-overhead)))
    add(dict(id="x"*(size-overhead+1)), False)
    output = subprocess.check_output([exe], input=b"\n".join(compact(c) for c,_ in cases) + b"\n")
    if output.split(b"\n") != [*(want for _,want in cases), b""]:
        raise ValueError("compiled Certificate::encode verdict or bytes differ from the oracle")
    return len(cases)


def compact(value):
    return json.dumps(value, sort_keys=True, ensure_ascii=False, separators=(",", ":")).encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate SerdeCertificateSource.lean")
    parser.add_argument("--mutations", action="store_true", help="exercise the altered serde operations and encoder limit")
    args = parser.parse_args()
    module = rust.MODULE.read_text()
    derivation = rust.DERIVATION.read_text()
    _, (tr, st, cert, encode, _, _, cap, _), _, _ = rust.extract(module, derivation)
    rust.source_writer()
    selectors, steps, members = variants(tr), variants(st), fields(cert)
    artifacts = build_artifacts()
    validate_dependencies(artifacts)
    schema = ("use serde::{Serialize,Deserialize};\nuse makoto_base::{Digest,to_canonical};\n"
              + tr + "\nmod derivation { use super::*;\n" + st + "\n}\n" + cert + "\n" + cap + "\n" + encode)
    with tempfile.TemporaryDirectory(prefix="makoto-serde-certificate-") as tmp:
        work = Path(tmp)
        program = expanded(schema, work, artifacts)
        check_derives(program, selectors, steps, members)
        source = lean_source(selectors, steps, members)
        if args.write:
            TARGET.write_text(source)
        elif TARGET.read_text() != source:
            raise ValueError("generated serde serializer differs from SerdeCertificateSource.lean")
        if args.mutations:
            mutations(program, selectors, steps, members, module, derivation, work)
        count = runtime(work, schema, artifacts, selectors, steps)
    print(f"Matched {len(selectors)} selector, {len(steps)} step and {len(members)} field serializers. "
          f"Checked {count} compiled encoder cases with all 65,536 i16 values."
          + (" Rejected thirteen source mutations." if args.mutations else ""))


if __name__ == "__main__":
    main()
