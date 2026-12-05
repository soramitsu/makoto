"""Elaborate independent packages and check the declarations their proofs reach."""

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os
import re
import subprocess
import sys
import tempfile
import textwrap


ROOT = Path.cwd()
GENERATED = ROOT / "tests/generated"
REAL = ROOT / "tests/real"
AUDIT = (ROOT / "tests/audit.lean.in").read_text(encoding="utf-8")
APPENDIX = (ROOT / "../../kotowari/A1-logic-encoding.md").read_bytes()
PACKAGES = {"Search", "Transfer", "Codec", "Fill", "Divrem", "Mask", "Ledger"}


def frontend_options(driver_args):
    section = APPENDIX.split(b"fixed frontend options", 1)[1].split(b"set by the driver", 1)[0]
    expected = [f"-D{name}={value}" for name, value in
                re.findall(r"([\w.]+) := (\w+)", section.decode())]
    if driver_args and driver_args != expected:
        raise SystemExit(f"expected the A1 §1 frontend options: {' '.join(expected)}")
    return driver_args or expected


FIXED = frontend_options(sys.argv[1:] if __name__ == "__main__" else [])


def lean(scratch, args, *, quiet=False, rejection=()):
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(scratch), env["LEAN_PATH"]])
    result = subprocess.run(
        ["lean", "-j1", *args], env=env,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
    )
    if rejection:
        if (result.returncode and all(part in result.stdout for part in rejection) and
                result.stdout.count("error:") == 1 and "warning:" not in result.stdout):
            return f"{args[-1]}: {rejection[-1]}\n"
        raise ValueError(f"expected {rejection!r} from {args}\n{result.stdout}")
    if result.returncode or (quiet and result.stdout):
        raise ValueError(f"lean {' '.join(map(str, args))}\n{result.stdout}")
    return result.stdout


def audit(scratch, module, base):
    source = scratch / "Audit.lean"
    source.write_text(AUDIT.replace("TEST_MODULE", module).replace("BASE_MODULE", base))
    return lean(scratch, ["-DwarningAsError=true", source])


def check_goal_layout(source):
    # Numerical defaulting and lost hypotheses can both elaborate successfully.
    # Check the observable line grammar in addition to asking Lean for a proof.
    code = source.read_text(encoding="utf-8")
    for decl in re.finditer(r"^def G[1-9][0-9]* : Prop :=", code, re.MULTILINE):
        lines = code[decl.end():].split("\n\n", 1)[0].splitlines()
        if len(lines) < 2 or lines[0]:
            raise ValueError(f"{source}: expected the goal body on the next line")
        lines = lines[1:]
        if re.search(r"(?<!\w)\d+\b", re.sub(r"\(-?\d+ : (Int|Nat)\)", "", " ".join(lines))):
            raise ValueError(f"{source}: numeral without a carrier in {decl.group()}")
        has_binders = lines[0].startswith("  ∀ (")
        if has_binders:
            if not re.fullmatch(r"  ∀ (?:\(\w+ : [^,]+?\) )*\(\w+ : [^,]+?\),", lines.pop(0)):
                raise ValueError(f"{source}: malformed goal binders in {decl.group()}")
        indent = "    " if has_binders else "  "
        for i, h in enumerate(lines[:-1], 1):
            if not h.startswith(f"{indent}(h{i} : ") or not h.endswith(") →"):
                raise ValueError(f"{source}: expected one h{i} fact in {decl.group()}")
        if not lines or not lines[-1].startswith(indent) or lines[-1][len(indent):].startswith(" "):
            raise ValueError(f"{source}: malformed claim in {decl.group()}")


def package(scratch, fixture):
    check_goal_layout(fixture)
    module = ".".join(fixture.with_suffix("").parts)
    compiled = scratch / fixture.with_suffix(".olean")
    compiled.parent.mkdir(parents=True)
    lean(scratch, [*FIXED, "-o", compiled, fixture], quiet=True)
    return audit(scratch, module, "Makoto.Proof.Termination")


def wrapper(goal, script):
    return (
        "import Makoto.Proof.Auto\n"
        "import MakotoPkg.Defs\n"
        "import MakotoPkg.Goals\n"
        f"theorem MakotoEvidence.ev : MakotoPkg.Goals.G{goal} := by\n"
        f"  unfold MakotoPkg.Goals.G{goal}\n"
        + textwrap.indent(script, "  ") + "\n"
    )


def module_frame(stem):
    # §1 quotes these chunks with literal backslash-n escapes.
    paragraph = APPENDIX.split(f"- `{stem}`: the prologue".encode(), 1)[1].split(b"\n- ", 1)[0]
    prologue, footer = re.match(rb"\s*`([^`]+)`.*?the footer `([^`]+)`",
                                paragraph, re.DOTALL).groups()
    return prologue.replace(rb"\n", b"\n"), footer.replace(rb"\n", b"\n")


def check_module_text(source, stem):
    code = source.read_bytes()
    prologue, footer = module_frame(stem)
    middle = code[len(prologue):-len(footer)]
    # A carrier and its instance form one block. Find declarations independently
    # of their separators, then compare the entire module, including its last LF.
    starts = [m.start() for m in re.finditer(rb"^(?:structure |inductive |def )", middle, re.M)]
    ends = starts[1:] + [len(middle)]
    blocks = [middle[i:j].rstrip(b"\n") + b"\n" for i, j in zip(starts, ends)]
    if code != b"\n".join([prologue, *blocks, footer]):
        raise ValueError(f"{source} differs from the A1 §1 module text")
    if any(syntax in code for syntax in [b"/-", b"--", b"set_option", b"\r"]):
        raise ValueError(f"unexpected generated source in {source}")
    return code


def compile_generated(scratch, root, stem):
    source = root / "MakotoPkg" / (stem + ".lean")
    out = scratch / "MakotoPkg" / (stem + ".olean")
    out.parent.mkdir(exist_ok=True)
    lean(scratch, [*FIXED, "--root", root, "-o", out, source], quiet=True)


def empty_package(scratch):
    pkg = scratch / "MakotoPkg"
    pkg.mkdir()
    for stem in ("Defs", "Goals"):
        source = pkg / (stem + ".lean")
        source.write_bytes(b"\n".join(module_frame(stem)))
        check_module_text(source, stem)
        compile_generated(scratch, scratch, stem)
    return "Empty Defs and Goals elaborated with the A1 §1 separator.\n"


def generated_package(scratch):
    # Catch even whitespace drift in the normative examples. Read their bytes
    # before compiling so Python's newline translation cannot hide a difference.
    blocks = re.findall(rb"```lean\n(.*?)```", APPENDIX, re.DOTALL)
    for stem, starts in [("Defs", (b"structure m_geo", b"def m_search", b"def m_ledger")),
                         ("Goals", (b"def G2 ", b"def G3 "))]:
        source = GENERATED / "MakotoPkg" / (stem + ".lean")
        check_goal_layout(source)
        code = check_module_text(source, stem)
        for start in starts:
            golden, = [block for block in blocks if block.startswith(start)]
            if b"\n" + golden + b"\n" not in code:
                raise ValueError(f"{source} differs from A1 ({start.decode()})")
        compile_generated(scratch, GENERATED, stem)

    template, = [block for block in blocks if block.startswith(b"import Makoto.Proof.Auto")]
    if wrapper("<n>", "<script, each line indented by two spaces>").encode() != template:
        raise ValueError("producer wrapper differs from A1")
    scripts = [(1, "ukehi_arith"), (2, "ukehi_auto"), (3, "ukehi_auto"), (4, "ukehi_auto"),
               (5, "ukehi_auto"), (6, "ukehi_auto"), (7, "ukehi_bits"), (7, "ukehi_compute"),
               (8, "ukehi_unfold [MakotoPkg.m_geo.sf_origin]"),
               (3, "intro x0_a x0_i t0_0 t1_0 t2_0 t3_0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11\nintro\nsimpa only [h7] using h10")]
    output = ""
    for module in ("Descent", "Unfolding"):
        source = GENERATED / (module + ".lean")
        lean(scratch, ["--root", GENERATED, "-o", scratch / (module + ".olean"),
                       source], quiet=True)
        output += audit(scratch, module, "MakotoPkg.Goals")
    for index, (goal, script) in enumerate(scripts, 1):
        # Each selected goal has the very same theorem name in a fresh environment.
        module = f"Wrapper{index}"
        source = scratch / (module + ".lean")
        source.write_text(wrapper(goal, script), encoding="utf-8")
        lean(scratch, ["--root", scratch, "-o", source.with_suffix(".olean"), source], quiet=True)
        output += audit(scratch, module, "MakotoPkg.Goals")
    return output


def rejected_definition(scratch, source):
    check_module_text(source, "Defs")
    expected = ["makoto_decreasing could not establish a raw source decrease"]
    if source.name in ("TerminationRejectedLet.lean.in", "TerminationRejectedMatch.lean.in"):
        expected.append("⊢ 0 ≤ x0_n ∧ x0_n < x0_n")
    return lean(scratch, [*FIXED, source], rejection=expected)


def exhaustive_word_match(scratch):
    # §6.2 tests every u8 arm and spells out the raw Int default.
    body = "(0 : Int)"
    for n in reversed(range(256)):
        otherwise = body if n == 255 else f"({body})"
        body = f"if x0_x = ({n} : Int) then ({n + 1} : Int) else {otherwise}"
    pkg = scratch / "MakotoPkg"
    pkg.mkdir()
    defs = pkg / "Defs.lean"
    prologue, footer = module_frame("Defs")
    block = f"def m_match.sf_byte (x0_x : Int) : Int :=\n  {body}\n".encode()
    defs.write_bytes(b"\n".join([prologue, block, footer]))
    compile_generated(scratch, scratch, "Defs")
    probe = scratch / "MatchProbe.lean"
    probe.write_text("import MakotoPkg.Defs\n" + "".join(
        f"example : MakotoPkg.m_match.sf_byte ({n} : Int) = ({value} : Int) := by decide +kernel\n"
        for n, value in [(-1, 0), (0, 1), (255, 256), (256, 0)]
    ))
    lean(scratch, [*FIXED, probe], quiet=True)
    return "Exhaustive u8 match and raw fallback verified under fixed options.\n"


def check(job, *args):
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake", prefix="check-") as tmp:
        try:
            return True, job(Path(tmp), *args)
        except ValueError as error:
            return False, f"{error}\n"


def main():
    # tests/real holds refutations of Ukehi's golden goals; tests/real/run.py checks them.
    fixtures = sorted(f for f in Path("tests").rglob("*.lean")
                      if GENERATED not in f.resolve().parents and REAL not in f.resolve().parents)
    missing = PACKAGES - {fixture.stem for fixture in fixtures}
    if missing:
        raise SystemExit(f"missing conformance suites: {sorted(missing)}")
    success = True
    with ThreadPoolExecutor(max_workers=2) as workers:
        jobs = [workers.submit(check, job) for job in (empty_package, exhaustive_word_match, generated_package)]
        for name in ("TerminationRejected", "TerminationRejectedLet", "TerminationRejectedMatch"):
            jobs.append(workers.submit(check, rejected_definition, Path("tests") / (name + ".lean.in")))
        jobs += [workers.submit(check, package, fixture) for fixture in fixtures]
        for job in jobs:
            passed, output = job.result()
            print(output, end="", flush=True)
            success = success and passed
    raise SystemExit(0 if success else 1)


if __name__ == "__main__":
    main()
