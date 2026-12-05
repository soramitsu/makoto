"""Qualify Ukehi's emitted and evaluated carrier defaults and fresh option payloads."""

import argparse
import hashlib
import json
import os
import re
import subprocess
import tempfile
from pathlib import Path

from assumption_ledger import item
from source_mutations import check_mutations

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
OUTPUT = HERE / "CarrierDefaultSource.lean"
SHAPE = "1c9e19212d2b59f3c5eb63acfc56d93e6a96862a9e0ef4581881787253115bde"
ITEMS = {
    "makoto-core/src/ty.rs": ["Ty"],
    "ukehi/src/term.rs": ["Carrier", "carrier", "term"],
    "makoto-validate/src/validate.rs": ["type_table"],
    "ukehi/src/render.rs": ["named", "refine_def", "struct_def", "enum_def", "carrier", "field_name",
                            "variant_term", "default_term"],
    "ukehi/src/defs.rs": ["type_deps", "ready_order", "defs_text", "struct_block", "enum_block"],
    "ukehi/src/datatype.rs": ["from_program", "fields", "variants"],
    "ukehi/src/ground.rs": ["default", "carrier", "term"],
    "kamotsu/src/native_proof/records.rs": ["parts", "field", "tag", "fresh"],
}
CASES = [
    ("termBool", "Bool", "false", "true", "Ty::Bool => Term::BFalse,", "Ty::Bool => Term::BTrue,"),
    ("termInt", "Int", "0", "1", "Ty::MathInt | Ty::MathNat => int(0),", "Ty::MathInt | Ty::MathNat => int(1),"),
    ("groundBool", "Bool", "false", "true", "Carrier::Bool => V::Bool(false),", "Carrier::Bool => V::Bool(true),"),
    ("groundInt", "Int", "0", "1", "Carrier::Int => V::Int(0),", "Carrier::Int => V::Int(1),"),
    ("groundFirst", "Bool", "true", "false", "vs.first()?.clone()", "vs.last()?.clone()"),
    ("instanceFirst", "Bool", "true", "false", "first.get_or_insert(v);", "first = Some(v);"),
    ("payloadCarrier", "Bool", "true", "false", 'self.fresh("option_element", element.clone())?',
     'self.fresh("option_element", Carrier::Int)?'),
]


def sources():
    chunks = []
    for rel, items in ITEMS.items():
        text = (ROOT / "crates" / rel).read_text()
        if rel == "ukehi/src/render.rs":
            text = text.split("/// A refinement predicate", 1)[0]
        chunks.extend(f"// {rel}::{name}\n" + item(text, name) for name in items)
    return "\n".join(chunks)


def translate(source):
    output = ["-- Generated from the production emitters, datatype table, evaluator and selector.",
              "namespace NativeProof.CarrierDefaults.Source", ""]
    for name, ty, normal, changed, old, new in CASES:
        if new in source:
            value, source = changed, source.replace(new, old, 1)
        else:
            value = normal
        if source.count(old) != 1:
            raise ValueError(f"unrecognized {name} source choice")
        output.append(f"def {name} : {ty} := {value}")
    depth = re.findall(r"if d > (\d+) \{", source)
    if len(depth) != 1:
        raise ValueError("unrecognized ground-default depth check")
    output.append(f"def maxDepth : Nat := {depth[0]}")
    if hashlib.sha256(source.encode()).hexdigest() != SHAPE:
        raise ValueError("unrecognized carrier, schema projection, default or option implementation")
    return "\n".join([*output, "", "end NativeProof.CarrierDefaults.Source", ""])


def declarations():
    formal = HERE.parents[1]
    cargo = subprocess.check_output(
        ["cargo", "build", "--locked", "--offline", "-p", "ukehi", "--message-format=json"],
        cwd=ROOT, text=True,
    )
    libs = {}
    for msg in map(json.loads, cargo.splitlines()):
        if msg["reason"] == "compiler-artifact":
            for file in msg["filenames"]:
                if file.endswith(".rlib"):
                    libs[msg["target"]["name"]] = Path(file)
    lean, checker = [subprocess.check_output(["lake", "env", "which", cmd], cwd=formal, text=True).strip()
                     for cmd in ("lean", "leanchecker")]
    with tempfile.TemporaryDirectory(prefix="makoto-emitted-defaults-") as directory:
        where = Path(directory)
        cmd = ["rustc", "--edition=2021", "-Dwarnings", str(HERE / "carrier_defaults.rs"), "-o", str(where / "fixture"),
               "-L", "dependency=" + str(libs["makoto_base"].parent)]
        for name in ["ukehi", "makoto_base", "makoto_validate", "makoto_core"]:
            cmd += ["--extern", f"{name}={libs[name]}"]
        subprocess.run(cmd, check=True)
        subprocess.run([where / "fixture", where], check=True)
        instantiated = where / "Instantiated.lean"
        text = instantiated.read_text().replace("import audit.NativeProof.CarrierDefaults",
                                                 "import audit.NativeProof.CarrierDeclarations\nimport audit.NativeProof.Axioms")
        instantiated.write_text(text + (HERE / "CarrierFixture.lean.inc").read_text())
        env = {**os.environ, "LEAN_PATH": os.pathsep.join([str(where), str(formal / ".lake/build/lib/lean")])}
        for name in ["Definitions", "Instantiated"]:
            subprocess.run([lean, "-DwarningAsError=true", "-o", f"{name}.olean", f"{name}.lean"], cwd=where, env=env, check=True)
            subprocess.run([checker, name], cwd=where, env=env, check=True)
        original = (where / "Definitions.lean").read_text()
        for old, new in [("⟨MakotoPkg.m_sample.T_Phase.v_Zulu⟩", "⟨MakotoPkg.m_sample.T_Phase.v_Alpha⟩"),
                         ("f_flag := false", "f_flag := true")]:
            if old not in original:
                raise ValueError(f"missing emitted default mutation site: {old}")
            (where / "Definitions.lean").write_text(original.replace(old, new))
            subprocess.run([lean, "-DwarningAsError=true", "-o", "Definitions.olean", "Definitions.lean"], cwd=where, env=env, check=True)
            bad = subprocess.run([lean, "-DwarningAsError=true", "Instantiated.lean"], cwd=where, env=env, capture_output=True, text=True)
            if bad.returncode == 0 or not re.search(r"Instantiated.lean:\d+:\d+: error", bad.stdout):
                raise ValueError("expected the semantic witness to reject altered emitted declarations")
    print("Checked nine production ground defaults and the emitted Lean instances, including nested records, "
          "fresh absent payloads, two well-typed declaration mutations and rejection of an empty enum.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write", action="store_true")
    p.add_argument("--mutations", action="store_true")
    p.add_argument("--declarations", action="store_true")
    args = p.parse_args()
    src = sources()
    output = translate(src)
    if args.write:
        OUTPUT.write_text(output)
    elif output != OUTPUT.read_text():
        raise ValueError("carrier default projection changed")
    if args.mutations:
        controls = [
            ("Ty::Enum(id) => variant_term(p, *id, 0, span)?", "Ty::Enum(id) => variant_term(p, *id, 1, span)?"),
            ("for j in 0..s.fields.len() {", "for j in (0..s.fields.len()).rev() {"),
            ("for j in 0..e.variants.len() {", "for j in (0..e.variants.len()).rev() {"),
            ("default_term(p, &f.ty, span)?", "Term::Unit"),
            ("Ty::Option(e) => Carrier::Option(Box::new(carrier(p, e, span)?))", "Ty::Option(_) => Carrier::Int"),
        ]
        for old, new in controls:
            if src.count(old) != 1:
                raise ValueError(f"ambiguous mutation site: {old}")
            try:
                translate(src.replace(old, new))
            except ValueError as e:
                if "unrecognized carrier" not in str(e):
                    raise
            else:
                raise ValueError(f"expected rejection of: {new}")
        check_mutations(src, translate, OUTPUT.name, ["CarrierDefaultSource", "CarrierDefaults"],
                        [(old, new, "CarrierDefaults") for _, _, _, _, old, new in CASES])
        print("Rejected seven changed semantic choices and five altered datatype/term shapes.")
    if args.declarations:
        declarations()


if __name__ == "__main__":
    main()
