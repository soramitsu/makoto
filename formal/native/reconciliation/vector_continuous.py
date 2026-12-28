#!/usr/bin/env python3
"""One uninterrupted Sail execution of the pinned one-million-row chain.

Only a boot image is sent to the child. The independent schedule and
the other emulator's state proposals are verifier inputs. No responses
are ever used as new machine inputs. Archive mode only checks records.
"""
import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

if __package__:
    from . import vector_segmented as split, vector_hidden
else:
    import vector_segmented as split
    import vector_hidden

sail, seg = split.sail, split.seg
check, read, digest, write = split.check, split.read, split.digest, split.write
HERE = Path(__file__).resolve().parent
STEPS = 20_069_979
ADAPTER = {
    "vector_continuous.h": "69c30023f42df30ea2dc4464d68ebbaa06281aef2200915b40776f07cf031dae",
    "vector_sail.c": "c50ff8af5cc1263b7157d8cb05e4157419c914093966e54917d9c92a59619ba8",
    "vector_trace.h": "d62369f2f4740f281a79bece878ebcb6db4e9b9aa2b2ecc2bab92492f5d07ba3",
}
FIELDS = ("A ALLINT BTYPE D DIT E EL EXLOCK F GE I IL IT J M PAN PM PPEND Q SM SP SS SSBS "
          "T TCO UAO ZA nRW SCR_EL3 HCR_EL2 CPTR_EL3 CPTR_EL2 CPACR_EL1 MAIR_EL1 "
          "TCR_EL1 SCTLR_EL1 ID_AA64MMFR0_EL1 FPCR FPSR TTBR0_EL1_len TTBR0_EL1_lo "
          "TTBR0_EL1_hi Z_count have_exception").split()
CONTROLS = dict.fromkeys(FIELDS, 0)
CONTROLS.update(A=1, D=1, F=1, I=1, SCR_EL3=0x501, HCR_EL2=1 << 31,
                CPTR_EL2=0x33ff, CPACR_EL1=3 << 20, MAIR_EL1=0xff, TCR_EL1=0x0280993519,
                SCTLR_EL1=0x30d00805, ID_AA64MMFR0_EL1=0x2200132310201127,
                TTBR0_EL1_len=128, TTBR0_EL1_lo=0x40000000, Z_count=32)
PRINTS = {
    "ContinuousRetail": ("ContinuousRetail",
                         "offsets advance through unique rejectReset consecutive preserved "
                         "unpublished inputs checkpoint reached joined retail"),
    "HiddenState": ("HiddenState", "append assign evaluate frame one replay untouched admissible "
                    "noninterference localStep along evidence partition disjoint dependencies "
                    "registers unmodified branch scope descriptors overwritten indirect controlFault"),
    "HiddenRegisters": ("HiddenRegisters", ""),
    "HiddenSupport": ("HiddenSupport", "inventory totals subset omittedSubset layout unique "
                      "unfiltered restricted publication"),
    "HiddenGraph": ("HiddenGraph", ""),
    "HiddenClosure": ("HiddenClosure", "bit extract propagate rootBits edges reachable references "
                      "retained support bounds dispatch unfiltered restricted publication controls"),
    "ContinuousHidden": ("ContinuousHidden", "actual agreement observations changes inputs unpublished retail"),
}


def boot_image(live, columns):
    """Produce the single command and independently expected boot observation."""
    initial = seg.opening()
    regs = initial.registers
    spans = [(seg.STACK, initial.stack), (seg.ce.RESULT, initial.result), *live,
             *zip(seg.ce.BASES, columns, strict=True)]
    check(len(spans) == 13 and len(columns) == 8, "wrong boot image")
    desc = b"".join(sail.pack(addr, len(data)) for addr, data in spans)
    body = b"".join(data for _, data in spans)
    bank = sail.pack(*(regs[k] for k in sail.SCALAR))+b"".join(
        regs[k].to_bytes(16, "little") for k in sail.Q)
    return (sail.pack(regs["pc"], seg.ce.RETURN, STEPS, 13, 0)+bank+desc+body,
            sail.pack(0x5341494c, 0, regs["pc"])+bank+body)


def check_controls(raw):
    """Require the configured profile at boot and zero transitions away from it."""
    check(len(FIELDS) == len(CONTROLS) == 44, "wrong control profile")
    expected = sail.pack(STEPS+1, *(CONTROLS[k] for k in FIELDS), *([0]*len(FIELDS)))
    check(len(raw) == len(expected), "wrong control file size")
    for i, name in enumerate(["samples", *FIELDS, *("changed "+k for k in FIELDS)]):
        check(raw[i*8:i*8+8] == expected[i*8:i*8+8], "wrong control observation "+name)
    return dict(samples=STEPS+1, initial=CONTROLS, deviations=0, sha256=digest(raw))


def check_stops(plan, raw):
    records = []
    elapsed = 0
    for i, s in enumerate(plan["segments"]):
        elapsed += s["steps"]
        records.append(f"{i} {elapsed} {s['stop']:#x}\n")
    check(elapsed == STEPS and len(records) == split.N and raw == "".join(records).encode(),
          "wrong cumulative checkpoint offsets")


def prepare(work, snapshot, runtime):
    split.prepare(work, snapshot, runtime)
    (work/"vector_continuous.h").write_bytes((HERE/"vector_continuous.h").read_bytes())


def execute(prog, folder, request):
    folder.mkdir()
    for i in range(split.N):
        (folder/str(i)).mkdir()
    with (folder/"control.bin").open("xb") as out, (folder/"steps.log").open("xb") as progress:
        subprocess.run([prog.resolve()], input=request, stdout=out, stderr=progress,
                       cwd=folder, check=True)


def verify(trial, folder):
    request, opening = boot_image(trial.live, trial.columns)
    check(read(folder/"opening.bin", len(opening), "missing boot image") == opening,
          "initial register or memory mismatch")
    controls = check_controls(read(folder/"control.bin", 712, "invalid control observations"))
    stops = read(folder/"steps.log", 4096, "missing checkpoint offsets")
    check_stops(trial.plan, stops)
    # The segment checker already verifies every PC, boundary byte, ledger,
    # access count, read/write mask and the full ordered stream. Its individual
    # request hashes are hypothetical here. Keep only the actual boot request.
    result = split.verify(trial, folder)
    for part in result["segments"]:
        del part["request_sha256"]
    result.update(request_sha256=digest(request), opening_sha256=digest(opening),
                  controls=controls, stops_sha256=digest(stops),
                  scope="single boot, uninterrupted Sail retail execution with passive checkpoints")
    return result


def proof_inputs(evidence, trial, support):
    sources, prints = split.proof_inputs(evidence, trial)
    check(support["image"] == trial.plan["image_sha256"] and
          support["pc_sha256"] == trial.plan["sha256"], "unbound register support")
    generated = {"HiddenRegisters": vector_hidden.lean_source(support),
                 "HiddenGraph": vector_hidden.graph_source(support)}
    check(digest(generated["HiddenRegisters"]) == vector_hidden.REGISTERS_SHA and
          digest(generated["HiddenGraph"]) == vector_hidden.GRAPH_SHA, "wrong hidden state graph")
    for name, spec in PRINTS.items():
        sources[name] = generated[name] if name in generated else (HERE/(name+".lean")).read_bytes()
        prints[name] = spec
    return sources, prints


def prove(evidence, trial, support, out, lean_bin):
    sources, prints = proof_inputs(evidence, trial, support)
    out.mkdir()
    version, modules = split.vector_verify.residual_verify.prove(sources, out, lean_bin, prints=prints)
    check(list(modules) == list(prints), "missing continuous proof")
    return dict(version=version, modules=modules, reports=sum(len(m["theorems"]) for m in modules.values()))


def register_record(support, sha256):
    return dict(total=len(support["registers"]), sites=len(support["sites"]),
                excluded=len(support["excluded"]), excluded_all=len(support["excluded_all"]),
                sha256=sha256)


def qualify(evidence, output, snapshot, runtime, gmp, archive, lean_bin, sail_source):
    if archive is None:
        check(snapshot and runtime and gmp, "fresh execution requires --snapshot --runtime --gmp")
    else:
        check(not (runtime or gmp), "choose fresh execution or archived responses")
    check(snapshot and sail_source, "snapshot and Sail decoder required for register analysis")
    output.mkdir()
    source = split.vector_verify.source(evidence)
    trial = split.propose(evidence)
    write(output/"schedule.json", trial.plan)
    if archive is None:
        folder = output/"run"
        with TemporaryDirectory(prefix="sail-whole-") as tmp:
            work = Path(tmp)
            prepare(work, snapshot, runtime)
            prog = sail.build(work, gmp, continuous=True)
            request, _ = boot_image(trial.live, trial.columns)
            execute(prog, folder, request)
        mode = "fresh uninterrupted Sail execution"
    else:
        folder = archive
        mode = "archive consistency only"
    result = verify(trial, folder)
    support = vector_hidden.audit(snapshot, sail_source, evidence/"niuepay-vector/chain/measure", folder)
    write(output/"support.json", support)
    lean = prove(evidence, trial, support, output/"lean", lean_bin)
    result["registers"] = register_record(support, digest((output/"support.json").read_bytes()))
    return split.report(output, result, mode, source, lean)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("evidence", "output", "snapshot", "runtime", "gmp", "archive", "lean-bin", "sail-source"):
        parser.add_argument("--"+key, type=Path, required=key not in ("runtime", "gmp", "archive"))
    print(json.dumps(qualify(**vars(parser.parse_args())), indent=2))
