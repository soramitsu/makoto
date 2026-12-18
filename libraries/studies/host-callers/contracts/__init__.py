"""Strengthen the trial declarations after verifying both upstream patch layers."""
from collections import defaultdict
import json
from pathlib import Path
import re
import shutil
import subprocess


HERE = Path(__file__).resolve().parent


def inventory():
    return json.loads((HERE / "inventory.json").read_bytes())


def equations():
    """Historical independent vectors. These are never used by a catalog export."""
    from . import frame_reference, ledger_reference, operator_reference, stream_blake2, stream_blake3
    result = defaultdict(set)
    for generator in (stream_blake2, stream_blake3, operator_reference, ledger_reference, frame_reference):
        for name, rows in generator.equations().items():
            if name in result or not rows:
                raise ValueError(f"Repeated or empty equation family for {name}")
            result[name].update(rows)
    for line in (HERE / "equations.tsv").read_text(encoding="utf-8").splitlines():
        name, row = line.split("\t")
        if not re.fullmatch(r"\w+::\w+", name) or not re.fullmatch(r"[-A-Za-z0-9(),;#\[\]]+ => [-A-Za-z0-9(),;#\[\]]+", row):
            raise ValueError(f"Invalid contract syntax for {name}")
        if row in result[name]:
            raise ValueError(f"Duplicate equation for {name}")
        result[name].add(row)
    return result


def models():
    """Read reviewed commitments. Never derive them from the current implementation."""
    result = {}
    for line in (HERE / "models.tsv").read_text(encoding="utf-8").splitlines():
        name, pin = line.split("\t")
        if not re.fullmatch(r"\w+::\w+", name) or not re.fullmatch(r"sha256:[a-f0-9]{64}", pin):
            raise ValueError(f"Invalid contract model for {name}")
        if name in result:
            raise ValueError(f"Repeated contract model for {name}")
        result[name] = pin
    return result


def attach(directory, families):
    """Install legacy equations only when explicitly reproducing the vector checks."""
    def legacy(rows):
        cases = ",\n".join(f'    "{row}"' for row in sorted(rows))
        return f"#[contract_cases(\n{cases}\n)]\n", len(rows)
    return _attach(directory, families, legacy)


def attach_models(directory, pins):
    return _attach(directory, pins, lambda pin: (f'#[contract_model("{pin}")]\n', 1))[0]


def _attach(directory, families, attribute):
    """Prefer the sealed spec, falling back to an implementation-local declaration."""
    modules = {f.stem: f for f in directory.glob("*/src/*.mkt")
               if not f.name.endswith((".spec.mkt", ".proof.mkt"))}
    count = functions = 0
    for name, rows in sorted(families.items()):
        module, item = name.split("::")
        if module not in modules:
            continue
        implementation = modules[module]
        signature = re.compile(rf"^(?:pub )?fn {re.escape(item)}\s*\(", re.MULTILINE)
        for target in (implementation.with_suffix(".spec.mkt"), implementation):
            if target.is_file():
                text = target.read_text(encoding="utf-8")
                match = signature.search(text)
                if match:
                    break
        else:
            raise ValueError(f"Missing declaration for {name}")
        declaration, size = attribute(rows)
        offset = match.start()
        target.write_text(f"{text[:offset]}{declaration}{text[offset:]}", encoding="utf-8")
        count += size
        functions += 1
    return functions, count


def strengthen(directory, package, source_inventory):
    """Only called on a fresh, private export. Check each intermediate source tree."""
    expected = inventory()[package]

    def require_stage(key):
        name, _, digest = source_inventory(directory)
        if name != package or digest != expected[key]:
            raise ValueError(f"Unexpected {key} source tree for {package}: {digest}")

    require_stage("original")
    apply_patches(directory, HERE)
    require_stage("general")
    apply_patches(directory, HERE / "scratch")
    if attach_models(directory, models()) != expected["functions"]:
        raise ValueError(f"Unexpected contract model count for {package}")
    require_stage("strengthened")


def apply_patches(directory, patches):
    # An isolated Git root keeps patch interpretation independent of the destination.
    subprocess.run(["git", "init", "-q"], cwd=directory, check=True)
    for patch in sorted(patches.glob("*.patch")):
        if (directory / patch.stem).is_dir():
            result = subprocess.run(["git", "apply", "--whitespace=error", "-"], cwd=directory,
                                    input=patch.read_bytes(), capture_output=True)
            if result.returncode:
                raise ValueError(f"Cannot apply {patch.name}: {result.stderr.decode()}")
    shutil.rmtree(directory / ".git")
