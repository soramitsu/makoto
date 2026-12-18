"""Bind proof-admitted canonical Core to the terms used in PE entry theorems."""

import json
import os
from pathlib import Path
import subprocess

import core_translate
import receipt
import writer_translate


DIAGNOSTICS = ("octet", "pair", "workspace")
WRITERS = ("mask", "codec", "ledger", "fill", "search", "divrem", "transfer")
FIXTURES = DIAGNOSTICS + WRITERS
DECODERS = ("CoreJson", "CoreBytes", "DecodeCommon")


def release_modules(writers, *, programs=True):
    model = "Writer" if writers else "Source"
    common = (*DECODERS, "Decode" + model, "CoreRefinement", model + "Refinement", "Sealed", "Interfaces")
    return (*common, model + "Contracts", model + "Correct") if programs else common


def theorems(writers):
    return {name: name + "_core" for name in (WRITERS if writers else DIAGNOSTICS)}


def release_theorems(writers):
    return {name: name + "_release" for name in theorems(writers)}


def contract_theorems(writers):
    return {name: name + "_certified" for name in theorems(writers)}


def spec_literal(files):
    # Preserve the final newline, blank lines and all UTF-8 bytes, including
    # comments. Lean checks the declaration spelling using this same literal.
    lines = ((string(path), [list(line) for line in raw.split(b"\n")]) for path, raw in sorted(files.items()))
    return "[" + ", ".join(f"({path}, {data})" for path, data in lines) + "]"


def contract_proof(name, raw):
    model = "Writer" if name in WRITERS else "Source"
    witness = {
        "octet": "Source.octet_boundary",
        "pair": "Source.pair_difference",
        "workspace": "And.intro Source.workspace_accumulate Source.workspace_visit",
    }.get(name, f"Writer.{name}_contract")
    return f"""import {model}Correct
open NativeProof.CoreJson Windows
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000

private def tree : J := {tree(json.loads(raw))}
def releasedCore : CoreBytes.Bytes := ({len(raw)}, 0x{raw[::-1].hex()})
def sealedFiles : Sealed.Files := {spec_literal(receipt.specifications(name))}

private theorem encoded : CoreBytes.encode 128 tree = some releasedCore := by decide +kernel
private theorem decoded : {model}.decode tree = some {name}Source := by core_refl

theorem {name}_contract_checked : {model}.Correct .{name} sealedFiles releasedCore :=
  Sealed.check encoded decoded (by core_refl) ⟨by core_refl, by core_refl, by core_refl, by core_refl⟩
    ({witness})

#print axioms {name}_contract_checked
"""


def string(s):
    if any(not 32 <= ord(c) <= 126 or c in '"\\' for c in s):
        raise ValueError("unsupported Core JSON string")
    return f'"{s}"'


def tree(value):
    """Supply a candidate JSON tree. Lean checks its complete serialization."""
    if isinstance(value, dict):
        fields = (f"({string(key)}, {tree(child)})" for key, child in value.items())
        return ".obj [" + ", ".join(fields) + "]"
    if isinstance(value, list):
        return ".arr [" + ", ".join(map(tree, value)) + "]"
    if value is None:
        return ".nil"
    if type(value) is bool:
        return ".bool " + str(value).lower()
    if type(value) is int and 0 <= value < 10**20:
        return f".nat {value}"
    if isinstance(value, str):
        return ".str " + string(value)
    raise ValueError("unsupported Core JSON value")


def release_proof(name, raw):
    if name in WRITERS:
        model = "Writer"
        agreement = "Writer.RefinesEntry p program chunks"
        validation = "Writer.Validated releasedCore program chunks"
        proof = f"{name}_core.refinement"
        # Reduce the Boolean validator in pieces. This keeps the expensive
        # frame checks shared with the independently checked machine proof.
        validator = f"""Writer.checkTranslation_sound (depth := 128) (tree := tree) (frames := frames) (by
    simp only [Writer.checkTranslation, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨encoded,
      Option.bind_eq_some_iff.mpr ⟨{name}Source, decoded, by decide +kernel⟩⟩, closed_graph⟩)"""
    else:
        model = "Source"
        reads = {"octet": 1, "workspace": 0, "pair": 2}[name]
        stream = "pairStream" if name == "pair" else "fromStream"
        agreement = f"∀ input, Source.RefinesEntry p program input ({stream} input) {reads}"
        validation = f"Source.Validated releasedCore program {stream} {reads}"
        proof = f"fun input => ({name}_core input).refinement"
        if reads == 0:
            validator = """Source.checkTranslation_sound (depth := 128) (tree := tree) (suffix := [.eof])
    (by decide +kernel)"""
        else:
            suffix = "[.eof, .eof]" if reads == 2 else "[.eof]"
            validator = f"""Source.validatePrefixes (tree := tree) (depth := 128) (suffix := {suffix})
    (p := {name}Source) encoded decoded (fun input _ => {name}_core input)"""
    # The conclusion names the original bytes. The candidate tree and the
    # Python projection appear only in the proof, never as assumptions.
    return f"""import {name.capitalize()}Source
{contract_proof(name, raw)}

theorem {name}_release :
    ∃ j p, CoreBytes.encode 128 j = some releasedCore ∧
      {model}.decode j = some p ∧ ({agreement}) :=
  ⟨tree, {name}Source, encoded, decoded, {proof}⟩

#print axioms {name}_release

theorem {name}_validated : {validation} :=
  {validator}

#print axioms {name}_validated

theorem {name}_certified :
    {model}.Correct .{name} sealedFiles releasedCore ∧ {validation} :=
  ⟨{name}_contract_checked, {name}_validated⟩

#print axioms {name}_certified
"""


def export(makotoc, directory, entries):
    """Run the checked frontend with no witness cache and archive its exact Core."""
    root = directory / "core"
    root.mkdir()
    here = Path(__file__).resolve().parent
    for name in FIXTURES:
        package = (here / "fixtures" if name in DIAGNOSTICS else here.parents[2] / "examples") / name
        result = subprocess.run([makotoc.resolve(), "emit-core", package], cwd=package,
                                env=dict(os.environ, PATH="", KAMOTSU_EVIDENCE_CACHE="off"),
                                stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, check=True)
        raw = result.stdout.removesuffix(b"\n")
        if receipt.digest("core", raw) != entries[name]["core"]:
            raise ValueError(f"emitted Core differs from the Windows release for {name}")
        (root / f"{name}.json").write_bytes(raw)


def read_core(directory, entries, name):
    path = directory / "core" / f"{name}.json"
    if path.is_symlink() or not path.is_file():
        raise ValueError(f"missing or invalid Core for {name}")
    raw = path.read_bytes()
    if receipt.digest("core", raw) != entries[name]["core"]:
        raise ValueError(f"wrong Windows Core digest for {name}")
    return raw


def programs(directory, entries, *, writers=False):
    root = directory / "core"
    if (root.is_symlink() or not root.is_dir()
            or {p.name for p in root.iterdir()} != {name + ".json" for name in FIXTURES}):
        raise ValueError("wrong Windows Core inventory")
    model = "Writer" if writers else "Source"
    translate = writer_translate.translate if writers else core_translate.translate
    lines = ["import Core" + model, "", "open Windows", ""]
    for name in theorems(writers):
        term = translate(read_core(directory, entries, name))
        lines.append(f"def {name}Source : {model}.Program := {term}\n")
    return "\n".join(lines)
