#!/usr/bin/env python3
"""Bind the measured NiuePay Darwin ARM64 timing closure and record_batch adapter.

Read archived executables as data. The adaptive chains also admit a
standalone Lean replay of the caller binding. Neither check interprets the
batch implementation, the assertion handler, or any performance result.
"""
import argparse
from dataclasses import dataclass, replace
from hashlib import sha256
import json
import os
from pathlib import Path
import struct
import subprocess
import tempfile

if __package__:
    from . import arm
else:
    import arm

HERE = Path(__file__).resolve().parent
require = arm.require
DEFERRED = "61b09af387cde41e7e63abfae5aa5bdc12e86409abc4313c2f09a13fead815c2"
ORIGINAL = "b2d62bfa628084d23e615bc08874a09f99018aab9abc3c8a5853b52ab8f99426"
GUARDED = "11f2ab8bf5d8b3e06aee609b7ccefc01f9f9307f8c274ab1b715f56f5a94c8bc"
OPTIMIZED = "c5933ac35ad5e54bf46adfb3937af27d4b5ddf22109d44f1760ce740cedd1644"
PAYMENT_FIRST = "7ad0eb7915a529374aa2e46547edee2d56fe479d8a5eeaac6c41d181a68e15ef"
RESIDUAL = "6ed1ba9ee33c19c0bc461e68286f27493caf2a75333586ff72831f9a99062c59"
COLLECTED = "d2b003f65dc8477d59f9f1b4d179100ed50fc7d04dda65b5062df362cf4d5180"
LEADING = "9baf39932e17a3bc5dd23e142d7857de4ec81f5c544c26f7792f59b8c6a367e1"
CANDIDATE = ("4ea61a36ffec2455b3194595c0035a083b5d1fd3d8075ba0c5c91e051dab661f", OPTIMIZED, 544)
BEFORE, AFTER = "adaptive-matched/chain", "faster-chain"
# Pin the complete measured executables as well as the batch served by each.
# base/measure is byte-identical to the deferred caller qualification image.
FIXTURES = {
    "base": ("cea9b2c584fb741a0e71c08842b9c76380147afa6ac92c78cbd01bd8e2e50561", DEFERRED, 144),
    "delta-current-chain": ("cbb99484d22da34ccfe6baa05c34c698568fefc248e07a9a81936ef0442a8b61", DEFERRED, 144),
    "adaptive-run": ("7690da7957b79fb8fb9c0358e976257738b82c6fe8764b34af443ab681ecfe71", ORIGINAL, 672),
    BEFORE: ("096ea2a7d2c05a458ac770cab02b08964acb162f3866d3527d755b50a3c3cc3d", ORIGINAL, 672),
    AFTER: ("665ccc4cd813bba28a32d1de64ee3e92f42c7b704f666ecd45b432b5a4bb21af", GUARDED, 560),
}
SITES = (19, 33, 47, 62, 77, 93, 109, 124, 139, 155, 171, 187, 203, 219, 235, 251)
RANGES = [(lo, min(lo + 65535, 1000000)) for lo in range(0, 1000000, 65535)]


@dataclass(frozen=True)
class Caller:
    first: int
    adapter: int
    batch: int
    panic: int
    closure: bytes
    bridge: bytes


def digest(data):
    return sha256(data).hexdigest()


def extract(path, fixture):
    image = arm.Image(path)
    full, body, frame = fixture
    require(digest(image.data) == full, f"different measured executable in {path}")

    def entry(suffix):
        pc, code = arm.unique(image, suffix)
        require(not any(pc - 8 < p < pc + len(code) for p in image.patches),
                f"runtime patch overlaps {suffix}")
        return pc, code

    first, closure = entry("_4main6corpus3runs_0B5_")
    adapter, bridge = entry(arm.WRAPPER)
    batch, kernel = entry(arm.SYMBOL)
    require((batch, kernel) == image.symbol(arm.SYMBOL), "wrong linked batch symbol")
    handlers = [s for s in image._symbols if "4core9panicking13assert_failedTyhE" in s]
    require(len(handlers) == 1, "ambiguous or absent assertion handler")
    panic, _ = entry(handlers[0])
    require(digest(kernel) == body and arm.batch_frame(kernel) == frame, "changed batch or stack")
    require(len(closure) == 281 * 4 and len(bridge) == 77 * 4, "changed caller extent")
    return Caller(first, adapter, batch, panic, closure, bridge)


def bind(words, c):
    # An individually correct expected count does not imply a complete schedule.
    calls = arm.timing_calls(struct.pack("<281I", *words), c.first, c.adapter, c.panic)
    require([pc for pc, _, _ in calls] == list(SITES), "different adapter call sites")
    require([(lo, hi) for _, lo, hi in calls] == RANGES, "different million-row partition")


def relocate(data, start, links):
    """Re-encode each BL from its own PC. No masked or ignored relocation fields."""
    out = bytearray(data)
    for pc, dest in links.items():
        delta = dest - (start + 4 * pc)
        require(delta % 4 == 0 and -(1 << 27) <= delta < (1 << 27), "BL out of range")
        struct.pack_into("<I", out, 4 * pc, 0x94000000 | ((delta // 4) & 0x3ffffff))
    return bytes(out)


def compare(c, reference):
    links = {site: c.adapter for site in SITES}
    links[280] = c.panic
    require(c.closure == relocate(reference.closure, c.first, links), "noncanonical timing closure")
    require(c.bridge == relocate(reference.bridge, c.adapter, {71: c.batch}), "noncanonical adapter")


def rejected(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise ValueError(f"{fn.__name__} accepted a changed caller")


def controls(c, reference):
    """Keep the semantic reader separate from the canonical byte comparison."""
    def edits(data):
        for i in range(8 * len(data)):
            edit = bytearray(data)
            edit[i // 8] ^= 1 << (i % 8)
            yield i // 32, i % 32, bytes(edit)

    for _, _, raw in edits(c.bridge):
        rejected(compare, replace(c, bridge=raw), reference)
    checks = arm.adapter_project(c.adapter, c.batch, c.bridge, controls=True)
    require(checks["wrapper_bit_mutations"] == 8 * len(c.bridge), "adapter mutation coverage")
    words = list(struct.unpack("<281I", c.closure))
    for _, _, raw in edits(c.closure):
        rejected(compare, replace(c, closure=raw), reference)
    # Classify the same 8,992 edits in one native invocation. The reader
    # also checks the schedule at every accepted MOVZ width change.
    alternate, report = arm.timing_reader("controls", c.closure, c.first, c.adapter, c.panic)
    widths = report["movz_widths"]
    require(len(widths) == 42 and report["rejected"] == 8950, "changed MOVZ equivalences")
    bind(alternate, c)
    gap = words.copy()
    gap[14] ^= 32
    gap[18] ^= 32
    arm.timing_calls(struct.pack("<281I", *gap), c.first, c.adapter, c.panic)
    rejected(bind, gap, c)
    # A correct opcode pointing one word inside the callee must still fail.
    for key in ("first", "adapter", "batch", "panic"):
        changed = replace(c, **{key: getattr(c, key) + 4})
        rejected(compare, changed, reference)
        if key == "batch":
            rejected(arm.adapter_project, changed.adapter, changed.batch, changed.bridge)
        else:
            rejected(bind, words, changed)
    return {"canonical_bit_rejections": 8 * (len(c.closure) + len(c.bridge)),
            "adapter_bit_rejections": checks["wrapper_bit_mutations"],
            "closure_bit_rejections": 8 * len(c.closure) - len(widths),
            "equivalent_movz_width_sites": widths, "wrong_addresses": 4, "consistent_gap": 1}


def audit(study, mutations, candidate=None):
    fixtures = FIXTURES.copy()
    family = {name: extract(study / name / "measure", fixture) for name, fixture in fixtures.items()}
    if candidate is not None:
        fixtures["candidate"] = CANDIDATE
        path = candidate / "measure" if candidate.is_dir() else candidate
        family["candidate"] = extract(path, CANDIDATE)
    records, plans = {}, {}
    for name, c in family.items():
        bind(struct.unpack("<281I", c.closure), c)
        plan = plans[name] = arm.adapter_project(c.adapter, c.batch, c.bridge)
        compare(c, family["base"])
        full, kernel, stack = fixtures[name]
        records[name] = {
            "image_sha256": full, "batch_sha256": kernel, "closure_sha256": digest(c.closure),
            "adapter_sha256": plan["sha256"], "first": hex(c.first), "assertion": hex(c.panic),
            "adapter": plan["start"], "batch_call": plan["call"], "batch": plan["target"],
            "batch_frame": stack, "stack_bytes": 176 + plan["frame_bytes"] + stack,
        }
    new = family[AFTER]
    offsets = {BEFORE: 328, AFTER: 0}
    if candidate is not None:
        offsets["candidate"] = 28
    for name, offset in offsets.items():
        c = family[name]
        require((c.first, c.adapter, c.batch, c.bridge, c.closure[:-4]) ==
                (new.first, new.adapter, new.batch, new.bridge, new.closure[:-4])
                and c.panic - new.panic == offset, f"unexpected adaptive relocation in {name}")
    plan = plans[AFTER]
    report = {
        "images": records, "closure_words": 281, "adapter_words": plan["instructions"],
        "closure_frame": 176, "adapter_frame": plan["frame_bytes"],
        "assertion_offsets_from_guarded": offsets,
        "calls": [[pc, lo, hi] for pc, (lo, hi) in zip(SITES, RANGES, strict=True)],
        "assertion_word": 278, "assertion_call_word": 280, "adapter_paths": plan["paths"],
        "descriptors": plan["descriptors"], "return_order": arm.RESULT,
        "requires": plan["requires"] + [
            "Darwin ARM64 closure x0 points to a Columns reference, x8 to a disjoint 96-byte result",
            "Aligned private stack for closure (176), adapter (160) and the listed batch frame",
            "Batch respects the ABI and memory separation, returns count in x0 and code in w1 low byte",
            "Execution stops at the assertion handler entry. Batch semantics are outside this check.",
        ],
    }
    if mutations:
        report["controls"] = {key: controls(family[key], family["base"]) for key in offsets}
    return report, family


def check(study: Path, mutations=False):
    """Return a JSON-compatible caller binding report without executing archived code."""
    return audit(study, mutations)[0]


def check_candidate(study: Path, candidate: Path, mutations=False):
    """Also bind the optimized 1,008-word kernel's measured caller."""
    return audit(study, mutations, candidate)[0]


def lean_source(family, *, reader_only=False):
    """Specialize the caller-only readers without importing a previous callee."""
    def part(name, begin, end):
        src = (HERE / name).read_text(encoding="utf-8")
        require(src.count(begin) == src.count(end) == 1 and src.index(begin) < src.index(end),
                f"changed shared reader in {name}")
        return src[src.index(begin):src.index(end)].rstrip()

    new = family[AFTER]
    template = (HERE / "AdaptiveCaller.lean.in").read_text(encoding="utf-8")
    calls = (HERE / "ClosureCalls.lean").read_text(encoding="utf-8")
    imports = "import AdapterCall\nimport Timed\n"
    require(calls.startswith(imports), "changed closure imports")
    fields = {
        "RANGES": ", ".join(f"({lo}, {hi})" for lo, hi in RANGES),
        "COVERS": part("Wrapper.lean.in", "def covers :", "variable {ranges :"),
        "READ": part("Machine.lean", "def readWords :", "/-- A failed read"),
        "SETUP": part("DescriptorMemory.lean", "def adapterWords :", "structure Arguments where"),
        "GUARD": part("AdapterGuard.lean", "def guardWords :", "inductive Decision where"),
        "EXIT": part("AdapterExit.lean", "def returnWords :", "variable {x : Regs}"),
        "ADAPTER": part("AdapterCall.lean.in", "def signedImmediate", "structure Handoff where"),
        "SINGLE": part("AdapterCall.lean.in", "theorem singleBit", "example (z : Regs)"),
        "FRAME": part("ClosureFrame.lean", "def prefixWords :", "def sp (x : Regs)"),
        "CALLS": calls.removeprefix(imports),
        "FIRST": hex(new.first), "PANIC": hex(new.panic),
        "START": hex(new.adapter), "BATCH": hex(new.batch),
        "WORD": hex(int.from_bytes(new.bridge[284:288], "little")),
    }
    # BYTES occurs once for each routine, so substitute the adapter first.
    fields["ADAPTER"] = fields["ADAPTER"].replace("@BYTES@", ", ".join(map(str, new.bridge)))
    if reader_only:
        # The linked proof obtains the closure from Mach.closureWords.
        # Keep its decoder separate from the historical caller comparisons.
        template, boundary, _ = template.partition("def priorPanic :")
        require(boundary and set(family) == {AFTER}, "ambiguous caller reader")
        template += "end NiuePay.A64.AdaptiveCaller\n"
    else:
        old = family[BEFORE]
        fields.update({
            "BYTES": ", ".join(map(str, new.closure)),
            "WORDS": ", ".join(map(hex, struct.unpack("<281I", new.closure))),
            "OLD_PANIC": hex(old.panic),
            "OLD_TAIL": ", ".join(map(str, old.closure[-4:])),
            "OLD_WORD": hex(int.from_bytes(old.closure[-4:], "little")),
        })
    extra = ""
    if "candidate" in family:
        optimized = family["candidate"]
        extra = (HERE / "AdaptiveCallerCandidate.lean.in").read_text(encoding="utf-8")
        fields.update({
            "CANDIDATE_PANIC": hex(optimized.panic),
            "CANDIDATE_TAIL": ", ".join(map(str, optimized.closure[-4:])),
            "CANDIDATE_WORD": hex(int.from_bytes(optimized.closure[-4:], "little")),
        })
    template = template.replace("@CANDIDATE@\n", extra)
    for key, value in fields.items():
        token = f"@{key}@"
        require(template.count(token) == 1, "ambiguous template token " + key)
        template = template.replace(token, value)
    if reader_only:
        lines = [line for line in template.splitlines() if not line.startswith("#print ")]
        template = ("\n".join(lines) + "\n").replace("NiuePay.", "CallerInput.")
    return template.encode()


def replay(source, tools, candidate=False):
    """Build and kernel-check a fresh Std-only module with trusted local tools."""
    tools = tools.resolve()
    with tempfile.TemporaryDirectory(prefix="adaptive-caller-") as tmp:
        env = dict(os.environ, LEAN_PATH=tmp, PATH=str(tools) + os.pathsep + os.environ["PATH"])
        (Path(tmp) / "AdaptiveCaller.lean").write_bytes(source)

        def run(*command):
            result = subprocess.run([tools / command[0], *command[1:]], cwd=tmp, env=env,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            require(result.returncode == 0, result.stdout)
            return result.stdout

        log = run("lean", "-j1", "-s65536", "-DautoImplicit=false", "-DwarningAsError=true",
                  "-o", "AdaptiveCaller.olean", "AdaptiveCaller.lean")
        run("leanchecker", "AdaptiveCaller")
    expected = {
        "AdapterCall": "signedExact relocate endian binding singleBit",
        "ClosureCalls": "ranges linked arguments lowByte checked rejected firstFailure stop",
        "AdaptiveCaller": "guarded baseline partition links tests frames splitStack missedRow wrongTarget",
    }
    if candidate:
        expected["AdaptiveCaller"] += " optimized distinctTargets"
    names = [f"NiuePay.A64.{ns}.{name}" for ns, group in expected.items() for name in group.split()]
    lines = log.replace(",\n ", ", ").splitlines()
    require(len(lines) == len(names), "unexpected Lean reports: " + log)
    for name, line in zip(names, lines, strict=True):
        heading = f"'{name}' "
        allowed = ("does not depend on any axioms", "depends on axioms: [propext]",
                   "depends on axioms: [propext, Quot.sound]",
                   "depends on axioms: [propext, Classical.choice, Quot.sound]")
        require(line.startswith(heading) and line[len(heading):] in allowed, "unexpected axioms: " + line)
    return {"source_sha256": digest(source), "axiom_reports": len(names), "leanchecker": True}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("study", type=Path, help="niuepay-range-checks root")
    p.add_argument("--candidate", type=Path, help="optimized chain/measure image or chain directory")
    p.add_argument("--mutations", action="store_true", help="flip every bit in each adaptive caller")
    p.add_argument("--lean-bin", type=Path, help="fresh replay with trusted Lean 4.30.0 and leanchecker")
    args = p.parse_args()
    report, family = audit(args.study, args.mutations, args.candidate)
    if args.lean_bin:
        report["lean"] = replay(lean_source(family), args.lean_bin, args.candidate is not None)
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
