"""Compose actual ARM64 SHA byte phases with their compression routines' instruction bounds."""

import argparse
import json
import shutil
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import signed
from macho import Image, require
from norito import sha, write_json
from release import compose_sha_loops, fixed_rounds
from release.control_bounds import lean_module


def run(image, core, out):
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    fixed_rounds.run(image, core, out)
    compose_sha_loops.run(image, core, out)
    return compose(image, out)


def compose_replays(image, out, sha256, sha512, byte_loops):
    """Join independent per-algorithm proofs, requiring the same image and shared model."""
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    image_hash = sha(image.data)
    fixed = {}
    common = None

    def copy_file(src):
        dest = out / src.name
        if dest.exists():
            require(dest.read_bytes() == src.read_bytes(), f"inconsistent SHA proof module {src.name}")
        else:
            shutil.copyfile(src, dest)

    for name, directory in (("sha2", sha256), ("sha512", sha512)):
        report = json.loads((directory / "fixed-rounds.json").read_bytes())
        require(report["image_sha256"] == image_hash, "compressor checked a different library")
        row, = report["entries"].items()
        require(row[0] == name + "::compress", "wrong standalone compressor")
        fixed[row[0]] = row[1]
        metadata = {key: value for key, value in report.items() if key != "entries"}
        require(common is None or metadata == common, "inconsistent fixed-round model")
        common = metadata
        require(sha((directory / "FixedRounds.lean").read_bytes()) == report["model_sha256"],
                "changed compressor model")
        for module in ("FixedRounds", "Compressor" + name.capitalize()):
            for extension in (".lean", ".olean"):
                copy_file(directory / (module + extension))
    counted = json.loads((byte_loops / "loop-progress.json").read_bytes())
    require(counted["image_sha256"] == image_hash, "byte loops checked a different library")
    for module in ("ShaLoopModel", "ShaStreamLoops"):
        for extension in (".lean", ".olean"):
            copy_file(byte_loops / (module + extension))
    copy_file(byte_loops / "Flow.olean")
    copy_file(byte_loops / "loop-progress.json")
    write_json(out / "fixed-rounds.json", {**common, "entries":fixed})
    return compose(image, out)


def compose(image, out):
    """Compose same-image compressor and byte-loop proofs from this directory."""
    out = out.resolve()
    digest = sha(image.data)
    fixed = json.loads((out/"fixed-rounds.json").read_bytes())
    counted = json.loads((out/"loop-progress.json").read_bytes())
    require(fixed["image_sha256"] == counted["image_sha256"] == digest, "mixed SHA component images")
    compressors, loops = fixed["entries"], counted["sites"]
    require(compressors.keys() == {"sha2::compress","sha512::compress"}, "missing SHA compressor")
    for name, row in compressors.items():
        module = "Compressor" + name.split("::")[0].capitalize()
        require(sha((out / (module+".lean")).read_bytes()) == row["proof_sha256"] and
                sha(image._function_bytes(row["pc"])) == row["machine_sha256"], "mismatched SHA compressor proof")
    for name, expected in counted["lean_sha256"].items():
        require(sha((out/name).read_bytes()) == expected, "mismatched byte-loop proof")
    lean_module(out, "StreamBounds", (HERE/"StreamBounds.lean.inc").read_text())
    by_pc = {row["pc"]: (name, row) for name,row in compressors.items()}
    source = ["import StreamBounds", "import ShaStreamLoops", "import CompressorSha2",
              "import CompressorSha512", "open Norito.Native.ShaStream Norito.Native.StreamBounds",
              "set_option maxRecDepth 65536"]
    sites = []
    for row in loops:
        name, compressor = by_pc[row["compressor"]]
        pc = row["byte_phase_entry_pc"]
        down = row["mode"] == "countdown"
        first = 2 if down else 3
        start = pc-first*4
        bl = row["compressor_pc"]
        index = (bl-start)//4
        word = int.from_bytes(image.read(bl, 4), "little")
        require(word >> 26 == 37 and bl + 4*signed(word % 2**26, 26) == compressor["pc"],
                "byte phase calls another function")
        cost = compressor["instructions_including_ret"]
        namespace = "Compressor" + name.split("::")[0].capitalize()
        params = "(live : 0 < n) (fits : n < W)" if down else f"(live : n < {row['exclusive_limit']})"
        evidence = f"bound{start} n z live" + (" fits" if down else "")
        caller = row["max_caller_instructions"]
        source.extend([
            f"theorem callWord{start} : raw{start}[{index}]? = some {word} ∧",
            f"  {word} >>> 26 = 37 ∧ Norito.Native.Flow.target {bl} ({word}%2^26) 26 = some {compressor['pc']} := by decide +kernel",
            f"theorem complete{start} (n : Nat) (z : Bool) {params} (ops : List Op) (dec : decoded{start} = some ops) :",
            f"    Finishes ops {index} {namespace}.machine (({caller})*({cost}+1)) ⟨{first},n,z⟩ :=",
            f"  compose _ {cost} _ _ {namespace}.allInputs ({evidence} ops dec) (Nat.le_refl _)",
        ])
        sites.append({**row, "callee_name":name, "callee_instructions":cost,
                      "inclusive_instruction_bound":f"({caller})*{cost+1}"})
    proof = "\n".join(source)+"\n"
    lean_module(out, "ShaStreamCost", proof)
    report = {"image_sha256":sha(image.data), "entries":compressors, "sites":sites,
              "domain":"live byte phase on valid loans; compressor preserves the caller's callee-saved byte counter",
              "bound":"caller and callee instructions through the byte-phase exit, including each BL and RET",
              "proof_sha256":sha(proof.encode()), "model_sha256":sha((out/"StreamBounds.lean").read_bytes())}
    write_json(out/"stream-bounds.json",report)
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("image","core","out"):
        parser.add_argument(key,type=Path)
    args = parser.parse_args()
    report = run(Image(args.image),json.loads(args.core.read_bytes()),args.out)
    print(f"Checked {len(report['sites'])} byte phases including the linked compressors")
