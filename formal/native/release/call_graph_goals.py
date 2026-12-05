"""Generate a rank witness and lift all linked text bytes for the separate Saniwa goal base."""

from graphlib import TopologicalSorter
import hashlib
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import bound_pointer, linkage, signed, words
from macho import Image, require


def lookup(name, table, result_type, default):
    def tree(rows):
        if not rows:
            return default
        mid = len(rows) // 2
        key, result = rows[mid]
        return (f"(if pc == {key} then {result} else if pc < {key} then {tree(rows[:mid])}"
                f" else {tree(rows[mid+1:])})")
    return f"def m_call.sf_{name} (pc : Nat) : {result_type} :=\n  {tree(sorted(table.items()))}"


def generate(image):
    imports, probes = linkage(image)
    boundaries = {pc: words(image._function_bytes(pc)) for pc in image.starts}
    require(min(boundaries) == image.text.addr
            and sum(map(len, boundaries.values())) * 4 == image.text.size,
            "call graph does not cover the complete text section")
    graph = {start: set() for start in boundaries}
    edge_count = 0
    for start, code in boundaries.items():
        for i, w in enumerate(code):
            if w & 0x7c000000 != 0x14000000:
                continue
            dst = start + 4 * (i + signed(w % 2**26, 26))
            if w >> 31 or not start <= dst < start + 4 * len(code):
                edge_count += 1
                if dst in boundaries:
                    graph[start].add(dst)
    ranks = {}
    for pc in TopologicalSorter(graph).static_order():
        ranks[pc] = 1 + max((ranks[callee] for callee in graph[pc]), default=0)

    declarations = [(HERE / "call_graph.lean.inc").read_text().strip(),
                    lookup("rank", ranks, "Nat", "0"),
                    lookup("import", {pc: 2 if name in ("_exit", "___stack_chk_fail") else 1
                                      for pc, name in imports.items()}, "Nat", "0"),
                    lookup("protected", {p-d: "true" for p in probes for d in (0, 4)}, "Bool", "false"),
                    lookup("probe", {p: "true" for p in probes}, "Bool", "false")]
    terms = []
    for start, code in boundaries.items():
        hi = start + 4 * len(code)
        for i in range(0, len(code), 16):
            chunk = code[i:i+16]
            packed = sum(w << (32*j) for j, w in enumerate(chunk))
            terms.append(f"m_call.sf_chunk m_call.sf_rank m_call.sf_import m_call.sf_protected m_call.sf_probe "
                         f"{start} {hi} {start+4*i} {len(chunk)} 0x{packed:x}")
    # Authenticate stubs and the protected Darwin stack probe sequences against
    # relocation-resolved libSystem slots. The Lean decoder checks the addressing
    # instructions and the final indirect transfer in each three-word sequence.
    for pc in [*imports, *(p-8 for p in sorted(probes))]:
        adrp, ldr, transfer = words(image.read(pc, 12))
        slot = bound_pointer(pc, adrp, ldr)
        symbol = imports.get(pc, "___chkstk_darwin")
        require(image.bind_names.get(slot) == (symbol, 1, 0), "incorrect Darwin binding")
        ret = 0xd61f0200 if pc in imports else 0xd63f0200
        terms.append(f"(m_call.sf_link {pc} {adrp} {ldr} {slot} && ({transfer} : Nat) == {ret})")

    return {"image_sha256": hashlib.sha256(image.data).hexdigest(),
            "definitions": "\n\n".join(declarations),
            "checks": [" && ".join(f"({t})" for t in terms[i:i+8]) + " = true"
                       for i in range(0, len(terms), 8)],
            "routines": len(graph), "instructions": sum(map(len, boundaries.values())),
            "transfers": edge_count, "max_rank": max(ranks.values()), "probes": len(probes),
            "imports": sorted(imports.values())}


if __name__ == "__main__":
    print(json.dumps(generate(Image(Path(sys.argv[1])))))
