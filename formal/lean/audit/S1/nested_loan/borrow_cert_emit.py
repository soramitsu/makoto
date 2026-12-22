"""Emit the exact signed rows and ordered canonical witness files as Lean values."""
import json

import borrow_chain as chain
from borrow_cert_observe import mixed, field, identity

NS = "Makoto.S1.Loans.Nested.Borrow.Sequence.Certificates"
LEAVES = ("aPos", "dPos", "firstLower", "firstUpper", "within", "nextLower", "nextUpper",
          "fan", None, None, "firstWrite", "(finalWrite {k})", "readBack", "initial", "empty", "same")
ARR = mixed.dag.arr
HEADER = f"""
namespace {NS}
open NativeProof EvidenceReplay FieldSlice
open Demo Windows
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000
"""


def kernel_module(kernel):
    bodies, ids = mixed.core.declaration(kernel["fns"])
    header = mixed.CORE_HEADER.replace("open NativeProof",
        f"import audit.NativeProof.MixedReceipt\nnamespace {NS}\nopen NativeProof")
    return header + bodies + f"""
def kernel : DirectAffineGoal.Kernel :=
  ⟨actual,{ids['contradiction']},{ids['add_at']},{ids['add_product']},{ids['greater']},rfl,rfl,rfl,rfl⟩
end {NS}
"""


def replay(i, k, e, b):
    if i in (9, 10):
        flag = "false" if i == 9 else "true"
        return f"Receipt.replay {flag} kernel {e} {b}"
    return f"replay {LEAVES[i-1].format(k=k)} {e} {b}"


def signed_rows(rows):
    imports = "".join(f"import BorrowCertRun{i}\n" for i in range(len(GROUPS)))
    parts = [imports, HEADER,
             f"theorem ordered : ({field.projected(rows[8]['goal']['hyps'])} : List Hyp) = "
             "Bounds.hypotheses := rfl\n"]
    for i, row in enumerate(rows, 1):
        branches = ARR(ARR(ARR(map(str, r)) for r in m) for m in row["matrices"])
        if i in (9, 10):
            flag = "false" if i == 9 else "true"
            expression = f"MixedReceipt.pack 5 (Bounds.branches {flag} 6)"
        else:
            leaf = LEAVES[i-1].format(k=1)
            expression = f"MixedReceipt.pack {leaf}.width {leaf}.rows"
        calls = ARR(f".invoke {ARR(map(str, c['cells']))} {ARR(map(str, c['weights']))} "
                    f"{c['columns']}" for c in row["calls"])
        parts.append(f"""
def traced{i} : List Matrix := {branches}
theorem rows{i} : {expression} = some traced{i} := by decide +kernel
theorem host{i} : (traced{i}.zip witness{i}.weights).map (fun (m,w) =>
    HostMatrixSource.build m w) = {calls} := by decide +kernel
""")
    parts.append(f"end {NS}\n")
    return "".join(parts)


def raw_case(k, raw):
    name = f"Index{k}"
    body = chain.observed(name, raw, f"series {k}",
                          {name: chain.sha256(raw).hexdigest()})
    return "import BorrowCertJudgment\n" + HEADER + "open NativeProof.CoreJson\n" + body + f"end {NS}\n"


def expected(row):
    profile = "fieldSlice" if row["cert"]["profile"] == identity.FIELD_SLICE else "profile4"
    g = row["goal"]
    return f'⟨EvidenceSource.{profile},base,{json.dumps(g["id"])},{mixed.digest(g["digest"])}⟩'


def observed(k, rows, base):
    name = f"Index{k}"
    values = ",\n  ".join(expected(r) for r in rows)
    raw = ",\n  ".join(ARR(map(str, r["data"])) for r in rows)
    parts = [f"import BorrowCertCore{k}\nimport BorrowCertSigned\n", HEADER,
             f"namespace {name}\n",
             f"private def base : Bytes := {mixed.digest(base)}\n",
             f"def identities : Bundle Expected := ⟨\n  {values}⟩\n",
             f"def files : Bundle Bytes := ⟨\n  {raw}⟩\n"]
    for i, row in enumerate(rows, 1):
        e, b = f"identities.g{i}", f"files.g{i}"
        expression = replay(i, k, e, b)
        if i in (9, 10):
            side = "false" if i == 9 else "true"
            check = f"sliceAccepted (second := {side})"
            proof = f"(R := sliceRoute) (g := some (5,Bounds.branches {side} 6))"
            profile = "sliceProfile"
        else:
            check = f"leafAccepted (leaf := {LEAVES[i-1].format(k=k)})"
            proof = f"(R := route) (g := {LEAVES[i-1].format(k=1)})"
            profile = "plainProfile"
        parts.append(f"""
private def c{i} : Cert := {{witness{i} with toExpected := {e}}}
theorem canonical{i} : EvidenceWire.canonical c{i} = some {b} :=
  canonicalOfData (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem decoded{i} : EvidenceRead.read {b} = some c{i} :=
  EvidenceRoundtrip.read_canonical c{i} {b} rfl rfl canonical{i}
theorem accepted{i} : {expression} = some () :=
  {check} (bytes := {b}) (c := c{i}) decoded{i} canonical{i} {profile}
    (runRebind {proof} (c := witness{i}) {e} ran{i})
""")
    statements = " ∧\n".join(f'({r["goal"]["statement"]})' for r in rows)
    accepted = ",".join(f"accepted{i}" for i in range(1, 17))
    parts.append(f"""
theorem issued : Issued {k} identities files := ⟨{accepted}⟩
def actualInventory : Prop :=
{statements}
theorem exactInventory : actualInventory = Claims.Obligations {k} := rfl
theorem original : actualInventory := exactInventory.symm ▸ checked issued
theorem execution : Sound raw {k} := sound received issued
end {name}
end {NS}
""")
    return "".join(parts)


GROUPS = (range(1, 8), range(8, 10), range(10, 15), range(15, 17))


def runs(group, rows):
    parts = ["import BorrowCertReuse\n", HEADER]
    for i in group:
        cert = rows[i - 1]["cert"]
        prepared = "true" if cert.get("prepared") else "false"
        weights = ARR(ARR(map(str, ws)) for ws in cert["weights"])
        if i in (9, 10):
            side = "false" if i == 9 else "true"
            source = f"sliceRoute (some (5,Bounds.branches {side} 6))"
        else:
            source = "route " + LEAVES[i-1].format(k=1)
        parts.append(f"""
def witness{i} : Cert := ⟨⟨"",[],"",[]⟩,.{cert["translation"]},[],[],[],{weights},{prepared}⟩
theorem ran{i} : run {source} witness{i} = some () := by decide +kernel
""")
    parts.append(f"end {NS}\n")
    return "".join(parts)


HAND = ("BorrowCertReplay", "BorrowCertRows", "BorrowCertJudgment", "BorrowCertReuse",
        "BorrowCertControls", "BorrowCertFamily")


def extension(kernel, cases):
    sources = {"BorrowCertKernel": kernel_module(kernel)}
    for name in HAND:
        sources[name] = (chain.HERE / f"{name}.lean").read_text()
    for n, group in enumerate(GROUPS):
        sources[f"BorrowCertRun{n}"] = runs(group, cases[0]["rows"])
    sources["BorrowCertSigned"] = signed_rows(cases[0]["rows"])
    for k, case in cases.items():
        sources[f"BorrowCertCore{k}"] = raw_case(k, case["raw"])
        sources[f"BorrowCertIndex{k}"] = observed(k, case["rows"], case["base"])
    names = """routed contents side refutes fanDisjoint firstSlice secondSlice
        dispatchBound dispatchDisjoint checked outside destinationRefused sound
        finish runRebind leafAccepted sliceAccepted ordered changedDecodes
        zeroWeights altered trailing wrongSide reordered allIndices exactDomain wrongBase""".split()
    for i in range(1, 17):
        names.extend(f"{n}{i}" for n in ("rows", "host", "ran"))
    for k in cases:
        names.extend(f"Index{k}.{n}" for n in
                     ("received", "issued", "exactInventory", "original", "execution"))
        for i in range(1, 17):
            names.extend(f"Index{k}.{n}{i}" for n in ("canonical", "decoded", "accepted"))
    names = [NS + "." + name for name in names]
    if len(set(names)) != len(names):
        raise ValueError("duplicate conclusion")
    sources["BorrowCertAudit"] = ("import AxiomCheck\nimport BorrowCertFamily\nimport BorrowCertControls\n"
        + "".join(f"run_cmd checkNativeProofAxioms ``{name}\n" for name in names))
    return sources, names


IDENTITY = NS + ".Identity.linked"


def identity_modules():
    return {
        "CoreVCNativeSHA": (chain.nested.HERE / "CoreVCNativeSHA.lean").read_text(),
        "BorrowCertIdentity": (chain.HERE / "BorrowCertIdentity.lean").read_text(),
        "BorrowCertIdentityCheck": (chain.HERE / "BorrowCertIdentityCheck.lean").read_text(),
        "BorrowCertIdentityAudit": "import AxiomCheck\nimport BorrowCertIdentity\n"
                                   + f"run_cmd checkNativeProofAxioms ``{IDENTITY}\n",
    }
