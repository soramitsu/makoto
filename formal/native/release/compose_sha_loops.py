"""Prove finite progress of the byte-ingestion loops in linked SHA callers."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import PIN, signed, words
from macho import Image, require
from norito import sha, write_json
from release.compose_sha import compressors


def loop_candidate(code, i):
    # A compressor call in the byte loop returns to MOV X8,#0; B backedge.
    if i + 2 >= len(code) or code[i+1] != 0xd2800008:
        return None
    edge = code[i+2]
    if edge >> 26 != 5:
        return None
    start = i+2+signed(edge % 2**26, 26)
    require(0 <= start < i, "unexpected SHA ingestion backedge")
    return start


def run(image, core, out):
    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    targets = compressors(image, core)
    entries = image.core_entries(core)
    sources = {
        address: "::".join(core["fns"][i]["name"][k] for k in ("module", "name"))
        for i, (address, _) in entries.items()
    }
    lines = ["import ShaLoopModel", "open Norito.Native.ShaStream", "set_option maxRecDepth 32768"]
    rows = []
    for address in image.starts:
        body = words(image._function_bytes(address))
        for i, w in enumerate(body):
            if w >> 26 != 0x25:
                continue
            target = address + 4*(i+signed(w % 2**26, 26))
            if target not in targets:
                continue
            start = loop_candidate(body, i)
            if start is None:
                continue
            pc = address + 4*start
            data = body[start:i+3]
            reg = data[0] & 31
            mode = data[0] & 0xffc00000
            require(mode in (0xf1000000, 0x91000000), "unknown iteration counter")
            down = mode == 0xf1000000
            bound = (data[1] >> 10) & 4095 if not down else None
            prog = "down" if down else f"(up {bound})"
            source = sources[address]
            expected = "13*n+11" if down else f"14*({bound}-n)+11"
            lines.extend([
                f"def raw{pc} : List Nat := {data}",
                f"def decoded{pc} := lift {pc} {reg} {target} raw{pc}",
                f"theorem lifted{pc} : decoded{pc} = some {prog} := by decide +kernel",
                f"theorem bound{pc} (n : Nat) (z : Bool) " +
                ("(live : 0 < n) (fits : n < W)" if down else f"(live : n < {bound})") + " :",
                f"    ∀ ops, decoded{pc} = some ops → ExitWithin ops ({expected}) ⟨{2 if down else 3},n,z⟩ := by",
                f"  simp only [lifted{pc}, Option.some.injEq, forall_eq']",
                "  exact down_bound n z live fits" if down else
                f"  exact up_bound {bound} n z live (by decide +kernel)",
            ])
            if source == "sha2::update":
                forged = [*data[:-1], 0x14000000]
                tail = len(data)-1
                lines.extend([
                    f"def selfWords : List Nat := {forged}",
                    f"def broken := down.set {tail} (.jump {tail})",
                    f"theorem alteredDecode : lift {pc} {reg} {target} selfWords = some broken := by decide +kernel",
                    f"theorem noBound (n : Nat) (z : Bool) : ∀ fuel, ¬ExitWithin broken fuel ⟨{tail},n,z⟩ :=",
                    f"  self_loop broken {tail} n z (by decide +kernel) (by decide +kernel)",
                ])
            rows.append({"caller": source, "compressor": target, "compressor_pc": address+4*i,
                         "byte_phase_entry_pc": pc+(8 if down else 12), "exit_pc": address+4*(i+3),
                         "counter_register": reg, "mode": "countdown" if down else "countup",
                         "exclusive_limit": bound, "max_caller_instructions": expected})
    countdown = {"sha2::update", "sha2::digest", "sha2::digest224", "sha512::update",
                 "sha512::digest", "sha256::schema_hash"}
    if "sha512::update_prefix" in sources.values():
        countdown.add("sha512::update_prefix")
    observed = [(row["caller"], row["exclusive_limit"]) for row in rows if row["mode"] == "countdown"]
    require(sorted(observed) == sorted((name, None) for name in countdown), "missing production SHA byte loop")
    countups = sorted((row["caller"], row["exclusive_limit"]) for row in rows if row["mode"] == "countup")
    require(countups == sorted([("sha2::known_answers_and_padding", n) for n in (55,56,63,64,65,128)]
                              + [("sha2::incremental_across_blocks",63), ("sha512::split_message_and_bad_width",127)]),
            "unexpected fixed SHA byte loop inventory")
    (out / "ShaLoopModel.lean").write_text("import Flow\n" + (HERE / "compose_sha_loops.lean.inc").read_text())
    (out / "ShaStreamLoops.lean").write_text("\n".join(lines) + "\n")
    env = dict(os.environ, LEAN_PATH=str(out))
    for name, root in (("Flow", HERE.parent), ("ShaLoopModel", out), ("ShaStreamLoops", out)):
        src = root / (name + ".lean")
        subprocess.run(["lean", "-j1", "-DwarningAsError=true", "-R", root, "-o", out / (name+".olean"),
                        src], cwd=PIN, env=env, check=True)
        subprocess.run(["leanchecker", name], cwd=PIN, env=env, check=True)
    result = {"image_sha256": sha(image.data), "sites": rows,
              "domain": "at the byte phase with a live 64-bit count, valid memory and returning Darwin ABI calls",
              "projection": "caller instructions; both outcomes of each block-full branch; callee execution excluded",
              "mutation": "linked B backedge changed to a self-loop; no finite bound after reaching it",
              "lean_sha256": {name: sha((out / name).read_bytes())
                              for name in ("ShaStreamLoops.lean", "ShaLoopModel.lean")}}
    write_json(out / "loop-progress.json", result)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("image","core","out"):
        parser.add_argument(key, type=Path)
    args = parser.parse_args()
    result = run(Image(args.image), json.loads(args.core.read_bytes()), args.out)
    print(f"Checked {len(result['sites'])} SHA byte loops")
