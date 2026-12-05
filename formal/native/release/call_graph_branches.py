"""Cross-check every reachable unconditional B against Norito.Native.Flow.eval."""

from collections import Counter
import os
from pathlib import Path
import subprocess
import tempfile

from call_graph_goals import HERE, Image, generate, linkage, require, signed, words
from flow import annotate


def check(image_path):
    image = Image(image_path)
    imports, probes = linkage(image)
    starts = set(image.starts)
    lines = [
        "import Flow",
        "open Norito.Native.Flow",
        generate(image)["definitions"],
        """def agrees (lo hi pc w depth expected : Nat) (internal : Bool) : Bool :=
  let target := m_call.sf_target pc (w % 2^26) 26
  let event := if internal then Event.localStep ⟨expected, depth⟩ else Event.tailCall expected depth
  w >>> 26 == 5 && target == (expected : Int) &&
    m_call.sf_word m_call.sf_rank m_call.sf_import m_call.sf_protected m_call.sf_probe lo hi pc w &&
    !m_call.sf_protected expected && (internal == (lo ≤ expected && expected < hi)) &&
    (internal || (depth == 0 && 0 < m_call.sf_rank expected && m_call.sf_rank expected < m_call.sf_rank lo)) &&
    decide (eval ⟨#[], #[], #[], #[]⟩ lo hi w ⟨pc, depth⟩ = some [event])""",
    ]
    counts = Counter()
    goals = []
    for start in image.starts:
        code = words(image._function_bytes(start))
        depths, _ = annotate(start, code, starts, imports, probes)
        for index, word in enumerate(code):
            if word >> 26 != 5:
                continue
            depth = depths[index]
            require(depth is not None, "unreachable unconditional branch")
            pc = start + 4 * index
            target = pc + 4 * signed(word & 0x3ffffff, 26)
            hi = start + 4 * len(code)
            local = start <= target < hi
            if not local:
                kind = "tail"
            elif target < pc:
                kind = "backward"
            elif target > pc:
                kind = "forward"
            else:
                kind = "self"
            counts[kind] += 1
            goals.append(f"agrees {start} {hi} {pc} {word} {depth} {target} {str(local).lower()}")
    for start in range(0, len(goals), 12):
        claim = " && ".join(f"({g})" for g in goals[start:start+12])
        lines.append(f"theorem branch{start} : ({claim}) = true := by decide +kernel")
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        source = folder / "Branches.lean"
        source.write_text("\n\n".join(lines) + "\n")
        env = dict(os.environ, LEAN_PATH=str(folder))
        formal = HERE.parents[1] / "lean"
        for path, root in ((HERE.parent / "Flow.lean", HERE.parent), (source, folder)):
            subprocess.run(["lean", "-DwarningAsError=true", "-R", root, "-o", folder / (path.stem + ".olean"), path],
                           env=env, cwd=formal, check=True)
        subprocess.run(["leanchecker", "Branches"], env=env, cwd=formal, check=True)
    return dict(sorted(counts.items()))


if __name__ == "__main__":
    import argparse
    import json
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("image", type=Path)
    print(json.dumps(check(parser.parse_args().image), sort_keys=True))
