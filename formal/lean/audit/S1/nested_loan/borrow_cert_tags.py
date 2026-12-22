"""Generate the kernel-reduced tagged evidence identities for all loan witnesses."""
from contextlib import redirect_stdout
from hashlib import sha256
import json
import subprocess

import borrow_chain as chain
import borrow_cert_emit as emit
import borrow_cert_observe as obs
import borrow_cert_replay as proof

NS = emit.NS + ".Tags"
OPEN = f"""
namespace {NS}
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
"""
END = f"end {NS}\n"


def generate(cases):
    modules = {"BorrowCertTags": (chain.HERE / "BorrowCertTags.lean").read_text()}
    audit = ["position", "count"]
    summary = []
    imports = []
    catalog = []
    ordered = []
    for k, record in cases.items():
        keys = [obs.identity.file_key(obs.tagged("evidence", r["data"])) for r in record["rows"]]
        if len(keys) != 16:
            raise ValueError("expected sixteen named receipts")
        for start in (0, 8):
            module = f"BorrowCertTags{k}Part{start // 8}"
            imports.append("import " + module)
            code = ["import BorrowCertTags\n", OPEN]
            for i in range(start, start+8):
                name = f"file{k}_{i+1}"
                audit.append(name)
                code.append(f'theorem {name} : Identity.hash "evidence" Index{k}.files.g{i+1} =\n'
                            f'    label "{keys[i]}" := by decide +kernel\n')
            modules[module] = "".join(code) + END
        rewrites = ", ".join(f"file{k}_{j}" for j in range(1, 17))
        summary.append(f"""
def names{k} : List String := {emit.ARR(map(json.dumps, keys))}
theorem ordered{k} : Named Index{k}.files names{k} := by
  simp only [Named,Identity.ordered,names{k},List.map_cons,List.map_nil,{rewrites}]
""")
        audit.append(f"ordered{k}")
        catalog.append(f"  | {k} => some names{k}")
        ordered.append(f"  · cases pub; exact ⟨_,_,rfl,rfl,valid,ordered{k}⟩")
    summary.append(f"""
def catalog : Nat → Option (List String)
{chr(10).join(catalog)}
  | _ => none

theorem authenticated {{k : Nat}} (small : k < 6) :
    ∃ r labels, published k = some r ∧ catalog k = some labels ∧ Proven k r ∧
      Named r.files labels := by
  obtain ⟨record,pub,valid⟩ := allIndices small
  have range : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases range with rfl | rfl | rfl | rfl | rfl | rfl
{chr(10).join(ordered)}

theorem trailing :
    Identity.hash "evidence" (Index1.files.g12 ++ [32]) ≠
    Identity.hash "evidence" Index1.files.g12 := by
  rw [file1_12]
  decide +kernel

theorem domain :
    Identity.hash "core" Index1.files.g12 ≠ Identity.hash "evidence" Index1.files.g12 := by
  rw [file1_12]
  decide +kernel
""")
    audit.extend(("authenticated", "trailing", "domain"))
    modules["BorrowCertTagged"] = "\n".join(imports) + "\n" + OPEN + "".join(summary) + END
    names = [NS + "." + n for n in audit]
    modules["BorrowCertTagAudit"] = ("import AxiomCheck\nimport BorrowCertTagged\n" +
        "".join(f"run_cmd checkNativeProofAxioms ``{n}\n" for n in names))
    return modules, names


def check(tree, modules, jobs, save):
    if save:
        save.mkdir()
        obs.write(save / "version.log", subprocess.check_output(["lean", "--version"]))
        print(f"Replaying {len(modules)} evidence digest modules", flush=True)
        with (save / "modules.log").open("x") as out, redirect_stdout(out):
            proof.check(tree, modules, jobs)
    else:
        proof.check(tree, modules, jobs)


def validate(folder, base, modules, names, validate_log, save):
    validate_log(folder / "modules.log", modules)
    if not (folder / "version.log").read_text().startswith("Lean (version 4.30.0,"):
        raise ValueError("wrong evidence digest toolchain")
    expected_files = {"version.log", "modules.log"} if save else {"version.log", "modules.log", "report.json"}
    if {path.name for path in folder.iterdir()} != expected_files:
        raise ValueError("unexpected evidence digest files")
    roots = {entry["index"]: [r["evidence"] for r in entry["receipts"]] for entry in base["indices"]}
    payload = sum(r["bytes"] for entry in base["indices"] for r in entry["receipts"])
    count = sum(map(len, roots.values()))
    if count != 96 or len(set(names)) != len(names):
        raise ValueError("missing file digest or repeated name")
    report = {"base_modules_sha256": sha256(obs.canonical(base["modules"])).hexdigest(),
              "base_conclusions_sha256": sha256(obs.canonical(base["conclusions"])).hexdigest(),
              "modules": {proof.file(n): proof.digest(text) for n, text in modules.items()},
              "conclusions": names, "ordered_labels": roots, "payload_bytes": payload,
              "framed_bytes": payload + count * len(b"makoto.evidence.v1\0"),
              "files": {n: obs.sha(folder / n) for n in ("modules.log", "version.log")}}
    raw = (json.dumps(report, sort_keys=True, indent=2) + "\n").encode()
    dest = folder / "report.json"
    if save:
        obs.write(dest, raw)
    elif dest.read_bytes() != raw:
        raise ValueError("altered tagged evidence proofs or release labels")
    print(f"Matched {count} ordered evidence SHA-256 bindings over {payload} witness bytes, "
          f"{len(modules)} additional modules and {len(names)} audited conclusions.")
