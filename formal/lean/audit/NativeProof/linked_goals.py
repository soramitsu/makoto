"""Bind Lean theorem types to the original rules-2 statements of linked sources."""
import atexit
from collections import Counter
from functools import lru_cache
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from receipt_identity import PRELUDE, canonical, tagged


# Projects that inspect generated symbols and layouts independently pin
# this complete reviewed store translation before calling any operation.
PROCESS = "0b1d661903f9b920cd7ada510ecce5d59b502ffa397a91c71dd834b232a49dbc"


def require(ok, message):
    if not ok:
        raise ValueError(message)


@lru_cache(maxsize=None)
def native_tool(name):
    """Build each Makoto observer once, outside the retained evidence."""
    source = Path(__file__).resolve().parent / name
    tmp = tempfile.TemporaryDirectory(prefix=name + "-")
    atexit.register(tmp.cleanup)
    work = Path(tmp.name)
    shutil.copyfile(source / "Kamotsu.toml", work / "Kamotsu.toml")
    shutil.copytree(source / "src", work / "src")
    subprocess.run([os.environ.get("KAMOTSU", "kamotsu"), "--package", work, "build"],
                   check=True, stdout=subprocess.DEVNULL)
    return work / "target/debug" / name


def reserve_check(mode, *args):
    script = Path(__file__).resolve().parent / "reserve_audit/check.sh"
    env = dict(os.environ, RESERVE_AUDIT=str(native_tool("reserve_audit")))
    subprocess.run(["bash", script, mode, *args], env=env, check=True)


def project_table(work, *arguments):
    script = Path(__file__).resolve().parent / "table_projection/check.sh"
    env = os.environ.copy()
    if not env.get("TABLE_PROJECTION"):
        env["TABLE_PROJECTION"] = str(native_tool("table_projection"))
    return subprocess.check_output(
        ["bash", script, "--core", work / "core.json", *arguments], env=env, text=True)


def project_demo(work, module=None):
    script = Path(__file__).resolve().parent / "demo_projection/check.sh"
    env = os.environ.copy()
    if not env.get("DEMO_PROJECTION"):
        env["DEMO_PROJECTION"] = str(native_tool("demo_projection"))
    if module == "DemoTable" and not env.get("TABLE_REPLAY"):
        env["TABLE_REPLAY"] = str(native_tool("table_replay"))
    arguments = ["--module", module] if module else ["--traces"]
    return subprocess.check_output(["bash", script, "--history", work, *arguments], env=env)


def observer(work, source, release, *, execution=False, root=None, extra_crates=()):
    if root is None:
        root = source.parents[4]
    cargo = ["cargo", "build", "--locked", "--offline", "--message-format=json",
             "-p", "makoto-front", "-p", "ukehi"]
    externs = ["makoto_front", "makoto_validate", "ukehi", *extra_crates]
    if execution:
        cargo.extend(["-p", "makoto-interp", "-p", "makoto-cgen"])
        externs.extend(["makoto_core", "makoto_interp", "makoto_cgen", "serde_json"])
    if release:
        cargo.append("--release")
    output = subprocess.check_output(cargo, cwd=root, text=True)
    libs = {m["target"]["name"]: Path(f) for m in map(json.loads, output.splitlines())
            if m["reason"] == "compiler-artifact" for f in m["filenames"] if f.endswith(".rlib")}
    exe = work / "observe"
    cmd = ["rustc", "--edition=2021", "-Dwarnings", source,
           "-o", exe, "-L", f'dependency={libs["makoto_validate"].parent}']
    for name in externs:
        cmd += ["--extern", f"{name}={libs[name]}"]
    subprocess.run(cmd, cwd=root, check=True)
    return exe


def verified_statements(definitions, rows):
    prelude = tagged("prelude", PRELUDE.read_bytes())
    defs = tagged("definitions", definitions.encode("utf-8"))
    statements = {}
    for name, digest, statement in rows:
        if name in statements:
            raise ValueError(f"duplicate obligation {name}")
        payload = {"definitions": defs, "prelude": prelude, "rules": 2, "statement": statement}
        if digest != tagged("goal", canonical(payload)):
            raise ValueError(f"incorrect goal digest for {name}")
        statements[name] = statement
    return statements


def read_inventory(directory, package, expected):
    """Check the declaration pin and each rules-2 digest before selecting any subset."""
    definitions = (directory / "Defs.lean").read_bytes()
    if hashlib.sha256(definitions).hexdigest() != expected:
        raise ValueError(f"review the changed {package} declarations")
    rows = (directory / "inventory.tsv").read_text(encoding="utf-8").splitlines()
    # An emitted statement can contain many lines. The exporter rejects
    # embedded NULs before writing this separator after every statement.
    raw = (directory / "statements").read_bytes().split(b"\0")
    if len(raw) != len(rows) + 1 or raw[-1] != b"":
        raise ValueError(f"incorrect statement count for {package}")
    goals, classes = [], {}
    for row, statement in zip(rows, raw[:-1]):
        name, kind, digest = row.split("\t")
        goals.append((name, digest, statement.decode("utf-8")))
        classes[name] = kind
    declarations = definitions.decode("utf-8")
    checked = verified_statements(declarations, goals)
    return declarations, {name: (classes[name], statement) for name, statement in checked.items()}


SLOT = re.compile(r"^theorem (\w+) : @(\S+)@ := by$", re.MULTILINE)
AXIOM_CHECK = re.compile(r"  checkNativeProofAxioms ``(\w+)")


def fill_theorems(template, statements):
    source = template.read_text(encoding="utf-8")
    # Slot matching is line based. A block comment or a multiline string
    # could hide a whole theorem and its check from the Lean elaborator.
    code = "\n".join(line.partition("--")[0] for line in source.splitlines())
    if "/-" in code or '"' in code:
        raise ValueError(f"block comments and string literals are unsupported in {template.name}")
    # A section variable can silently extend the type of a declaration.
    if re.search(r"\b(?:variable|include|omit)\b", code):
        raise ValueError(f"unexpected section parameters in {template.name}")
    # Recognize the checks only as a sequence of commands executed by Lean.
    # An unused definition containing the same calls would check nothing.
    checks = Counter()
    running = False
    for line in source.splitlines():
        if running and (check := AXIOM_CHECK.fullmatch(line)):
            checks[check[1]] += 1
        else:
            running = line == "run_cmd do"
    # Inspect only the template. Inserting a long proposition must neither
    # introduce new slots nor cause the next match to scan the expanded file.
    pending = dict(statements)

    def instantiate(match):
        theorem, name = match.groups()
        if name not in pending or source.count(f"@{name}@") != 1:
            raise ValueError(f"missing unique theorem type for {name}")
        if checks[theorem] != 1:
            raise ValueError(f"missing checkNativeProofAxioms for {name}")
        return f"theorem {theorem} : {pending.pop(name)} := by"

    filled = SLOT.sub(instantiate, source)
    if pending:
        raise ValueError(f"missing unique theorem type for {next(iter(pending))}")
    return filled


def family_proofs(goals, templates, family, parts):
    pending = {name: statement for name, (_, statement) in goals.items()}
    checks = []
    for part in parts:
        path = templates / f"{family}{part}.lean.inc"
        slots = {}
        source = path.read_text(encoding="utf-8")
        for _, name in SLOT.findall(source):
            if name not in pending:
                raise ValueError(f"unknown or repeated {family.lower()} obligation {name} in {path.name}")
            slots[name] = pending.pop(name)
        checks.append(fill_theorems(path, slots))
    if pending:
        raise ValueError(f"missing {family.lower()} proof for {next(iter(pending))}")
    return "\n".join(checks)


def prove_module(directory, module, declarations, checks, env):
    source = "import Makoto.V2\nimport Makoto.Proof.Seq\nimport audit.NativeProof.AxiomCheck\n"
    (directory / f"{module}.lean").write_text(source + declarations + "\n" + checks, encoding="utf-8")
    commands = [["lean", "-DautoImplicit=false", "-DwarningAsError=true", "-Dlinter.unusedVariables=false",
                 "-DmaxRecDepth=4096", "-o", f"{module}.olean", f"{module}.lean"], ["leanchecker", module]]
    for cmd in commands:
        subprocess.run(cmd, cwd=directory, env=env, check=True)


def prove_models(work, env, *modules):
    """Build the named audit dependencies in order in the isolated Lean directory."""
    for module in modules:
        path = Path("audit/NativeProof") / (module + ".lean")
        (work / path).write_bytes(Path(__file__).with_name(path.name).read_bytes())
        subprocess.run(["lean", "-DautoImplicit=false", "-DwarningAsError=true",
                        "-o", path.with_suffix(".olean"), path], cwd=work, env=env, check=True)
        subprocess.run(["leanchecker", "audit.NativeProof." + module], cwd=work, env=env, check=True)


def lean_environment(work):
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work), os.environ["LEAN_PATH"]]))
    axioms = Path("audit/NativeProof/AxiomCheck.lean")
    (work / axioms).parent.mkdir(parents=True)
    (work / axioms).write_bytes(Path(__file__).with_name(axioms.name).read_bytes())
    subprocess.run(["lean", "-DwarningAsError=true", "-o", axioms.with_suffix(".olean"), axioms],
                   cwd=work, env=env, check=True)
    return env


def compare_coverage(work, path, package, *, kamotsu, controls=False):
    script = Path(__file__).resolve().parent / "linked_coverage/check.sh"
    command = ["bash", script, package, work, kamotsu.resolve(strict=True), path]
    if controls:
        command.append("--controls")
    tools = os.environ.copy()
    for name in ("linked_coverage", "evidence_schema"):
        if not tools.get(name.upper()):
            tools[name.upper()] = str(native_tool(name))
    subprocess.run(command, env=tools, check=True)
