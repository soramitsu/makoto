"""Tie the linked history destructors, free stub and observed releases to Lean."""
import hashlib
import os
from pathlib import Path
import struct
import subprocess

from linked import require
from machine import STACK


HERE = Path(__file__).resolve().parent
MODULES = ("DropCode", "DropMemory", "DropMachine", "DropExecution", "DropSafety", "DropImage",
           "DropCallers", "DetachedChain", "StackStore", "DropDetach")


def words(image, section, pc, count):
    offset = pc - section.addr
    require(offset % 4 == 0 and 0 <= offset and offset + 4 * count <= section.size,
            "instruction range outside linked section")
    return list(struct.unpack_from(f"<{count}I", image.data, section.offset + offset))


def extract(image):
    box = image.symbols["_mk_drop_mk_box_mk_s0"]
    node = image.symbols["_mk_drop_mk_s0"]
    end = image.symbols["_mk_intrinsic_fault"]
    require(node == box + 44 and end == node + 100, "review changed destructor boundaries")
    # The instruction decoder independently resolves every direct branch
    # and the GOT address used by the three-word veneer.
    stub = image.stubs.addr + 0x30
    slot, = (addr for addr, name in image.imports.items() if name == "_free")
    return dict(box=box, node=node, stub=stub, binding=slot,
                code=words(image, image.text, box, 36), veneer=words(image, image.stubs, stub, 3))


def literal(value):
    require(type(value) is int and 0 <= value < 2**64, "invalid unsigned field")
    return hex(value)


def numbers(row):
    return "[" + ", ".join(map(literal, row)) + "]"


def callers(image, raw):
    """Scan raw text for direct BLs to either helper. No LLVM operand strings."""
    text = image.text
    outer, inner = [], []
    for i, word in enumerate(words(image, text, text.addr, text.size // 4)):
        if word >> 26 != 0x25:
            continue
        pc = text.addr + 4 * i
        delta = (word & 0x3ffffff) - ((word & 0x2000000) << 1)
        if pc + 4 * delta not in (raw["box"], raw["node"]):
            continue
        if raw["box"] <= pc < raw["node"] + 100:
            inner.append([pc, word])
        else:
            before, call, *after = words(image, text, pc - 4, 6)
            outer.append([pc, before, call, after])
    shared, = (pc + 8 for pc, *_ in outer if pc == image.entry + 0xa4)
    return dict(outer=outer, inner=inner, shared=shared, word=words(image, text, shared, 1)[0])


def render_callers(data):
    outer = [f"⟨{literal(pc)}, {literal(before)}, {literal(call)}, {numbers(rest)}⟩"
             for pc, before, call, rest in data["outer"]]
    inner = [f"({literal(pc)}, {literal(word)})" for pc, word in data["inner"]]
    source = "\n".join([
        "def external : List Site :=\n  [" + ",\n   ".join(outer) + "]",
        "def internal : List (Nat × Word) := [" + ", ".join(inner) + "]",
        "def sharedPC : Nat := " + literal(data["shared"]),
        "def sharedWord : Word := " + literal(data["word"]),
    ])
    template = (HERE / "DropCallers.lean.inc").read_text(encoding="utf-8")
    require(template.count("@sites@") == 1, "missing linked call sites")
    return template.replace("@sites@", source).encode()


def render_detach(image, edges, runs):
    pc = edges["outer"][4][0]
    code = words(image, image.text, pc - 16, 3)
    cuts = [(run["fail_at"], row) for run in runs for row in run["drops"] if "detach" in row]
    require([fault for fault, _ in cuts] == [None, 27, 28], "changed undo schedule")
    before = cuts[0][1]["detach"]
    for _, row in cuts:
        require(row["detach"] == before and row["call_pc"] == hex(pc) and
                before["load_pc"] == hex(pc - 16), "wrong undo call or input")
    nodes = [bytes.fromhex(data) for data in before["node_bytes"]]
    require(len(nodes) == 3 and all(len(b) == 72 for b in nodes), "incomplete undo history")
    packed = ", ".join(hex(int.from_bytes(b, "little")) for b in nodes)
    source = (HERE / "DropDetach.lean.inc").read_text(encoding="utf-8")
    for marker, replacement in [("@detach@", numbers(code)), ("@before@", "[" + packed + "]")]:
        require(source.count(marker) == 1, f"missing undo site {marker}")
        source = source.replace(marker, replacement)
    return code, source.encode()


def render(raw, runs):
    fields = [literal(raw[k]) for k in ("box", "node", "stub", "binding")]
    fields.extend(numbers(raw[k]) for k in ("code", "veneer"))
    body = "def linked : Image :=\n  ⟨" + ",\n   ".join(fields) + "⟩"

    # Deduplicate the data, not the observed results. The trace index lists
    # every call in order, including repeated and recursive invocations.
    unique, indices = {}, []
    for run in runs:
        order = []
        for row in run["drops"]:
            require(row["helper"] in ("box", "node"), "unknown helper")
            nodes = []
            for ptr, key, cap, tag, value, size, _depth in row["nodes"]:
                fields = (ptr, key, cap, tag, value, size)
                nodes.append("⟨" + ", ".join(map(literal, fields)) + "⟩")
            inputs = ["true" if row["helper"] == "box" else "false",
                      "[" + ", ".join(nodes) + "]", literal(STACK - row["stack_bytes"]),
                      literal(row["peak_bytes"]), numbers(row["released"])]
            raw_nodes = [bytes.fromhex(data) for data in row["node_bytes"]]
            require(len(raw_nodes) == len(nodes) and all(len(data) == 72 for data in raw_nodes),
                    "incomplete node memory")
            packed = ", ".join(hex(int.from_bytes(data, "little")) for data in raw_nodes)
            term = "⟨⟨" + ", ".join(inputs) + "⟩, [" + packed + "]⟩"
            order.append(unique.setdefault(term, len(unique)))
        indices.append(order)
    require(len(indices) == 29 and sum(map(len, indices)) == 50, "changed release schedule")
    cases = "def snapshots : List Capture :=\n  [" + ",\n   ".join(unique) + "]\n"
    cases += "\ndef calls : List (List Nat) :=\n  [" + ",\n   ".join(map(numbers, indices)) + "]"
    source = (HERE / "DropImage.lean.inc").read_text(encoding="utf-8")
    for site, value in [("@image@", body), ("@calls@", cases)]:
        require(source.count(site) == 1, f"missing history drop site {site}")
        source = source.replace(site, value)
    return source.encode(), indices, len(unique)


def check(image, work, runs):
    raw = extract(image)
    source, indices, count = render(raw, runs)
    edges = callers(image, raw)
    detach, proof = render_detach(image, edges, runs)
    generated = {"DropImage": source, "DropCallers": render_callers(edges), "DropDetach": proof}
    env = dict(os.environ, LEAN_PATH=str(work))
    sources = {}
    # ReadSites already built the shared axiom checker in this directory.
    require((work / "audit/NativeProof/AxiomCheck.olean").is_file(), "missing axiom checker")
    for module in MODULES:
        data = generated[module] if module in generated else (HERE / (module + ".lean.inc")).read_bytes()
        file = module + ".lean"
        (work / file).write_bytes(data)
        sources[module] = hashlib.sha256(data).hexdigest()
        subprocess.run(["lean", "-DautoImplicit=false", "-DwarningAsError=true", "-DmaxRecDepth=4096",
                        "-o", module + ".olean", file], cwd=work, env=env, check=True)
        subprocess.run(["leanchecker", module], cwd=work, env=env, check=True)
    return dict(image=raw, callers=edges, detach=detach, sha256=sources, calls=indices, snapshots=count)
