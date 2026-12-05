"""Check the linked checked-fault diagnostics against certified Norito Core statement spans."""

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import linkage, signed, words
from macho import Image, require
from norito import digest, sha, write_json
from faults import format_faults, utf_entry_faults, literal_parse_fault, frame_copy_windows, header_write_faults, crc_window, prefix_write_faults, writer_callers, field_windows, iterator_windows, open_windows, remaining, scalar_windows, selection, utf_path, word_windows

FORMAL = HERE.parents[1] / "lean"
STATUS = {"bounds": 101, "overflow": 102, "div_zero": 103, "shift": 104, "unreachable": 105}


def dictionaries(node):
    if isinstance(node, list):
        for child in node:
            yield from dictionaries(child)
    elif isinstance(node, dict):
        yield node
        for child in node.values():
            yield from dictionaries(child)


def catalog(core, cert):
    sites, graph = {}, {}
    for i, fn in enumerate(core["fns"]):
        name = fn["name"]["module"] + "::" + fn["name"]["name"]
        graph[i] = set()
        for d in dictionaries(fn["body"]):
            if d.keys() == {"site", "kind", "span"}:
                kind = d["kind"]
                if isinstance(kind, dict) and "Call" in kind:
                    graph[i].add(kind["Call"]["callee"]["Fn"])
                key = (name, d["site"])
                require(key not in sites, "duplicate Core statement site")
                sites[key] = (i, d["span"])
    records = {}
    for ob in cert["obligations"]:
        kind = ob["class"]
        if kind not in STATUS:
            continue
        match = re.fullmatch(r"(.+)#s(\d+)\.(\w+)\.1", ob["id"])
        if not match:  # contracts can have safety obligations outside executable statement sites
            continue
        name, n, cls = match.groups()
        if (name, int(n)) not in sites:
            continue
        require(ob["status"] == "proved" and kind == cls, "invalid certified statement obligation")
        owner, s = sites[name, int(n)]
        span = f"{core['files'][s['file']]}:{s['lo']}..{s['hi']}"
        text = (ob["id"] + " " + span + "\n").encode()
        require(text not in records, "duplicate diagnostic")
        records[text] = (owner, ob["id"], STATUS[kind])
    return records, graph


def closure(start, graph):
    seen, todo = set(), [start]
    while todo:
        node = todo.pop()
        if node not in seen:
            seen.add(node)
            todo.extend(graph[node] - seen)
    return seen


def addr_page(pc, w):
    return (pc & ~4095) + 4096 * signed(((w >> 5) & 0x7FFFF) * 4 + ((w >> 29) & 3), 21)


def transfers(img, imports):
    """Enumerate all explicit incoming edges, including branches over cold blocks."""
    incoming, writes, exits = set(img.starts), {}, set()
    for start in img.starts:
        for n, w in enumerate(words(img._function_bytes(start))):
            pc = start + 4 * n
            if w & 0x7C000000 == 0x14000000:
                dst = pc + 4 * signed(w & 0x3FFFFFF, 26)
                incoming.add(dst)
                if imports.get(dst) in {"_fwrite", "_exit"}:
                    require(w >> 31 == 1, "unexpected tail transfer to diagnostic import")
                    if imports[dst] == "_fwrite":
                        writes[pc] = start
                    else:
                        exits.add(pc)
            elif w & 0xFF000010 == 0x54000000 or w & 0x7E000000 in {0x34000000, 0x36000000}:
                width = 14 if w & 0x7E000000 == 0x36000000 else 19
                incoming.add(pc + 4 * signed((w >> 5) % (1 << width), width))
    require(writes and exits == {w + 8 for w in writes}, "unpaired diagnostic write or exit")
    return incoming, writes


def rotate_sites(fn):
    # Link the guard theorem to the exact executable Core operands and source
    # order, including the non-wrapping subtraction at the intermediate site.
    ty = fn["ret"]["Int"]
    require(ty in {"U32", "U64"}, "unexpected rotate carrier")
    width = int(ty[1:])

    def cp(local):
        return {"Copy": local}

    def binary(dst, op, lhs, rhs):
        return {"Let": {"dst": dst, "rv": {"Binary": {"lhs": lhs, "op": op, "rhs": rhs}}}}

    nodes = fn["body"]
    operands = [
        binary(2, "Shr", cp(0), cp(1)),
        binary(3, "Sub", {"Const": {"Int": {"ty": "U32", "value": str(width)}}}, cp(1)),
        binary(4, "ShlWrap", cp(0), cp(3)),
        binary(5, "BitOr", cp(2), cp(4)),
        {"Return": {"value": cp(5)}},
    ]
    require(
        fn["params"] == [{"local": 0, "mode": "Value"}, {"local": 1, "mode": "Value"}]
        and [loc["ty"] for loc in fn["locals"]] == [{"Int": t} for t in [ty, "U32", ty, "U32", ty, ty]]
        and [node["kind"] for node in nodes] == operands,
        "unexpected executable rotate Core",
    )
    name = fn["name"]["module"] + "::" + fn["name"]["name"]
    return width, [f"{name}#s{nodes[n]['site']}.shift.1" for n in (0, 2)]


def proof(image, corefile, ofuda, out):
    img = Image(image)
    core_bytes, cert_bytes = corefile.read_bytes().removesuffix(b"\n"), ofuda.read_bytes()
    core, cert = json.loads(core_bytes), json.loads(cert_bytes)
    require(
        cert["core"] == digest("core", core_bytes)
        and cert["summary"]["proved"] == cert["summary"]["total"]
        and not cert["assumptions"]
        and not any(cert["capabilities"].values()),
        "unqualified Core",
    )
    records, graph = catalog(core, cert)
    imports, _ = linkage(img)
    incoming, writes = transfers(img, imports)
    stderr = [ptr for ptr, target in img.bind_names.items() if target == ("___stderrp", 1, 0)]
    require(len(stderr) == 1, "ambiguous stderr binding")
    stubs = {name: address for address, name in imports.items()}
    entries = {a: fid for fid, (a, _) in img.core_entries(core).items()}
    owners = dict(entries)
    for entry, fid in entries.items():
        if core["fns"][fid]["name"] == {"module": "literal", "name": "format"}:
            helper = img.address(f"_mk_reuse_fn{fid}")
            code = words(img._function_bytes(entry))
            require(
                any(
                    w >> 26 == 37 and entry + 4 * (j + signed(w % (1 << 26), 26)) == helper
                    for j, w in enumerate(code)
                ),
                "unbound private formatter",
            )
            owners[helper] = fid
    cstr = img._section("__TEXT", "__cstring")
    lines = ["import FormatFaults", "import UtfEntryFaults", "import LiteralParseFault", "import FrameCopyFaults", "import HeaderWriteFaults", "import SpanWriteFaults", "import PrefixWriteFaults", "import SpanReadFaults", "import CrcWindow", "import OpenWindows", "import FieldWindows", "import IteratorWindows", "import ArrayGuards", "import UtfPath", "import WordWindows", "import Lean", "open Norito.Native.Diagnostics", "namespace Candidate"]
    addresses, blocks = {}, []
    for write, start in sorted(writes.items()):
        pc = write - 28
        require(start <= pc and write + 12 <= start + len(img._function_bytes(start)), "cross-routine block")
        require(not incoming.intersection(range(pc + 4, pc + 40, 4)), "branch enters a partial diagnostic")
        code = words(img.read(pc, 40))
        loc = addr_page(pc + 12, code[3]) + ((code[4] >> 10) & 4095)
        length = (code[6] >> 5) & 65535
        require(cstr.addr <= loc and loc + length <= cstr.addr + cstr.size, "message outside constants")
        actual = bytes(img.read(loc, length))
        record = records.get(actual)
        require(record is not None, "emitted diagnostic differs from every certified Core record")
        owner, ident, status = record
        # Duplicated inlined blocks may name a source callee.
        require(
            start in owners and owner in closure(owners[start], graph),
            f"diagnostic {ident} outside source call graph of {img.function(start)[0]}",
        )
        lines.append(
            f"theorem block{pc} : decode {pc} {code} = some "
            f"⟨{stderr[0]}, {loc}, {length}, {stubs['_fwrite']}, {status}, {stubs['_exit']}⟩ := by decide +kernel"
        )
        addresses.setdefault(start, {})[pc] = ident
        blocks.append(
            {"address": pc, "site": ident, "message": actual.decode().rstrip("\n"), "status": status}
        )
    pcs = sorted(writes)
    lines.extend(
        [
            f"def writes : List Nat := {pcs}",
            f"def statuses : List Nat := {[pc + 4 for pc in pcs]}",
            f"def exits : List Nat := {[pc + 8 for pc in pcs]}",
            "def op := classify writes statuses exits",
            "theorem allTraces {pc events result} (t : Trace op pc events result) :",
            "    events.length ≤ 1 ∧ (result = .returned → events = []) :=",
            "  terminalDiagnostic (pairedFromTable writes statuses exits (by decide +kernel)) t",
        ]
    )
    rotates = []
    for start, fid in entries.items():
        fn = core["fns"][fid]
        if fn["name"]["module"] not in {"sha2", "sha512"} or fn["name"]["name"] != "rotate_right":
            continue
        width, identities = rotate_sites(fn)
        own = addresses[start]
        require(len(own) == 2 and set(own.values()) == set(identities), "incorrect rotate fault sites")
        first, left = [next(pc for pc, goal in own.items() if goal == ident) for ident in identities]
        code = words(img.read(start, 20))
        lines.extend(
            [
                f"theorem guard{fid} : guards {start} {code} = some ⟨{width}, {first}, {left}⟩ := by decide +kernel",
                f"theorem fault{fid} (n : BitVec 32) (sub : Nat) :",
                f"    (guards {start} {code}).bind (fun g => selected g n.toNat) =",
                f"      source {width} n.toNat {first} sub {left} := by",
                f"  rw [guard{fid}]",
                f"  exact select_eq_source {width} n.toNat {first} sub {left}",
            ]
        )
        rotates.append(fn["name"]["module"] + "::rotate_right")
    require(len(rotates) == 2, "missing rotate entry")
    extra, selected = selection.generate(img, core, entries, addresses)
    lines.extend(extra)
    composite, entry_more = remaining.entry_proofs(img, core, entries, addresses)
    selected += entry_more
    lines.extend(composite)
    scalars, scalar_sites = scalar_windows.proof(img,core,entries,addresses)
    lines.extend(scalars)
    selected += scalar_sites
    iterators, iterator_sites = iterator_windows.proof(img,core,entries,addresses)
    lines.extend(iterators)
    selected += iterator_sites
    crc, crc_sites = crc_window.proof(img,core,entries,addresses)
    lines.extend(crc)
    selected += crc_sites
    prefix, prefix_sites = prefix_write_faults.proof(img,core,entries,addresses)
    lines.extend(prefix)
    selected += prefix_sites
    writers, writer_sites = writer_callers.proof(img,core,entries,addresses,stubs)
    lines.extend(writers)
    selected += writer_sites
    frame_copy, frame_copy_sites = frame_copy_windows.proof(img,core,entries,addresses,stubs)
    lines.extend(frame_copy)
    selected += frame_copy_sites
    header, header_sites = header_write_faults.proof(img,core,entries,addresses,stubs)
    lines.extend(header)
    selected += header_sites
    valid, valid_sites = utf_entry_faults.proof(img,core,entries,addresses,stubs)
    lines.extend(valid)
    selected += valid_sites
    parser, parse_sites = literal_parse_fault.proof(img,core,entries,addresses)
    lines.extend(parser)
    selected += parse_sites
    formatter, formatter_sites = format_faults.proof(img,core,entries,addresses,stubs)
    lines.extend(formatter)
    selected += formatter_sites
    openings, open_sites = open_windows.proof(img,core,entries,addresses)
    lines.extend(openings)
    selected += open_sites
    fields, field_sites = field_windows.proof(img,core,entries,addresses,stubs)
    lines.extend(fields)
    selected += field_sites
    scalar_words, word_sites = word_windows.proof(img,core,entries,addresses)
    lines.extend(scalar_words)
    selected += word_sites
    utf, utf_linked = utf_path.proof(img,core,entries,addresses)
    lines.extend(utf)
    selected += utf_linked
    arithmetic, local = selection.arithmetic(img, core, entries, addresses, incoming)
    lines.extend(arithmetic)
    bound_steps, local_bounds = selection.bounds(img, core, entries, addresses, incoming)
    lines.extend(bound_steps)
    constants, local_immediates = selection.immediate(img, core, entries, addresses, incoming)
    lines.extend(constants)
    derived, local_derived = remaining.live_proofs(img,core,entries,addresses,incoming)
    lines.extend(derived)
    selected_pcs = {p for row in selected+local+local_bounds+local_immediates+local_derived for p in row["diagnostic_pcs"]}
    selected_pcs.update(p for entry, own in addresses.items() for p, ident in own.items()
                        if ident.split("#")[0] in rotates)
    require(selected_pcs == {b["address"] for b in blocks}, "unchecked native fault selection")
    # The extents of entry, loop-head and local correspondence are intentionally counted
    # separately. A local result can overlap a stronger, entry-based result.
    abi_pcs = {pc for row in selected if row["caller"] != "simdutf8::utf8_words" or row.get("from_abi")
               for pc in row["diagnostic_pcs"]}
    utf_pcs = {pc for row in selected if row["caller"] == "simdutf8::utf8_words" for pc in row["diagnostic_pcs"]} - abi_pcs
    abi_pcs.update(p for own in addresses.values() for p, ident in own.items() if ident.split("#")[0] in rotates)
    names = [r["theorem"] for r in selected]
    names += [g["theorem"] for r in local+local_bounds+local_immediates+local_derived for g in r["guards"]]
    names += [f"fault{fid}" for fid in entries.values() if
              core["fns"][fid]["name"]["module"] + "::" + core["fns"][fid]["name"]["name"] in rotates]
    lines += ["open Lean in", "run_cmd do", "  for th in [" + ",".join("``"+name for name in names) + "] do",
              "    for ax in ← collectAxioms th do",
              '      unless #[`Classical.choice,`Quot.sound,`propext].contains ax do throwError "unexpected proof dependency {ax}"']
    lines.append("end Candidate")
    out.mkdir()
    for source in ("Diagnostics.lean","Decisions.lean","FieldWindows.lean","ArrayGuards.lean","UtfPath.lean","ScalarWindows.lean","FormatFaults.lean","IteratorWindows.lean","OpenWindows.lean","CrcWindow.lean","SpanReadFaults.lean","PrefixWriteFaults.lean","SpanWriteFaults.lean","HeaderWriteFaults.lean","FrameCopyFaults.lean","UtfEntryFaults.lean","LiteralParseFault.lean","WordWindows.lean"):
        shutil.copyfile(HERE / source, out / source)
    (out / "Candidate.lean").write_text("\n".join(lines) + "\n")
    env = dict(os.environ, LEAN_PATH=str(out))
    for mod in ("Diagnostics", "Decisions", "FieldWindows", "ArrayGuards", "UtfPath", "ScalarWindows", "FormatFaults", "IteratorWindows", "OpenWindows", "CrcWindow", "SpanReadFaults", "PrefixWriteFaults", "SpanWriteFaults", "HeaderWriteFaults", "FrameCopyFaults", "UtfEntryFaults", "LiteralParseFault", "WordWindows", "Candidate"):
        subprocess.run(
            ["lean", "-j1", "-DwarningAsError=true", "-R", out, "-o", out / (mod + ".olean"), out / (mod + ".lean")],
            cwd=FORMAL,
            env=env,
            check=True,
        )
        subprocess.run(["leanchecker", mod], cwd=FORMAL, env=env, check=True)
    return {
        "image_sha256": sha(img.data),
        "core": cert["core"],
        "source_certificate": digest("ofuda", cert_bytes),
        "write_exit_pairs": len(blocks),
        "finite_traces": "every normal return issues zero diagnostic writes; every finite trace issues at most one",
        "distinct_faults": len({r["site"] for r in blocks}),
        "fault_selection_all_u32_counts": sorted(rotates),
        "source_guard_families": selected,
        "source_local_arithmetic": local,
        "source_local_bounds": local_bounds,
        "source_local_immediates": local_immediates,
        "source_local_control": local_derived,
        "diagnostics_with_guard_correspondence": len(selected_pcs),
        "source_sites_with_guard_correspondence": len({b["site"] for b in blocks if b["address"] in selected_pcs}),
        "guard_correspondence_scope": {"from_entry_or_entry_prefix":len(abi_pcs), "at_UTF_loop_head":len(utf_pcs),
                                      "at_other_typed_operand_states_only":len(selected_pcs-abi_pcs-utf_pcs)},
        "guard_rule_sha256": {f.name:sha(f.read_bytes()) for f in (HERE/"Diagnostics.lean",HERE/"Decisions.lean",HERE/"FieldWindows.lean",HERE/"field_windows.py",HERE/"IteratorWindows.lean",HERE/"iterator_windows.py",HERE/"open_windows.py",HERE/"OpenWindows.lean",HERE/"CrcWindow.lean",HERE/"crc_window.py",HERE/"SpanReadFaults.lean",HERE/"PrefixWriteFaults.lean",HERE/"prefix_write_faults.py",HERE/"SpanWriteFaults.lean",HERE/"writer_callers.py",HERE/"FrameCopyFaults.lean",HERE/"frame_copy_windows.py",HERE/"HeaderWriteFaults.lean",HERE/"UtfEntryFaults.lean",HERE/"utf_entry_faults.py",HERE/"LiteralParseFault.lean",HERE/"literal_parse_fault.py",HERE/"header_write_faults.py",HERE.parent/"length_read.py",HERE/"ArrayGuards.lean",HERE/"UtfPath.lean",HERE/"ScalarWindows.lean",HERE/"scalar_windows.py",HERE/"FormatFaults.lean",HERE/"format_faults.py",HERE/"WordWindows.lean",HERE/"word_windows.py",HERE/"utf_path.py",HERE/"remaining.py",HERE/"selection.py",HERE/"verify.py")},
        "generated_proof_sha256":sha((out/"Candidate.lean").read_bytes()),
        "diagnostics_without_guard_correspondence": [b for b in blocks if b["address"] not in selected_pcs],
        "blocks": blocks,
    }


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for key in ("image", "core", "ofuda", "out"):
        cli.add_argument("--" + key, type=Path, required=True)
    args = cli.parse_args()
    args.out = args.out.resolve()
    args.out.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=args.out, prefix="building-") as tmp:
        stage = Path(tmp) / "proof"
        result = proof(args.image, args.core, args.ofuda, stage)
        # A unique completed directory keeps independent and concurrent reruns separate.
        finished = Path(tempfile.mkdtemp(dir=args.out, prefix="proofs-"))
        stage.replace(finished)
        result["proof_directory"] = finished.name
        write_json(finished / "diagnostics.json", result)
        write_json(args.out / "diagnostics.json", result)
    print(
        f"Checked {result['write_exit_pairs']} write/exit blocks for {result['distinct_faults']} source faults"
    )
