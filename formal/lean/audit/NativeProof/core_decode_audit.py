"""Independently decode the byte-pinned Core and use its program in the matrix theorem."""

from copy import deepcopy
import json
import subprocess

import core_chunks

HEADER = """open NativeProof CoreJson CoreChunks
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
"""


def change(fn, which):
    todo = [fn["body"]]
    while todo:
        item = todo.pop()
        if isinstance(item, list):
            todo.extend(reversed(item))
        elif isinstance(item, dict):
            node = item.get("Binary", {})
            if not isinstance(node, dict):
                node = {}
            if which == "tag" and node.get("op") in ("Eq", "Ne"):
                constant = node["rhs"].get("Const", {}).get("Int", {})
                if constant.get("ty") == "U64":
                    constant["ty"] = "Usize"
                    return
            if which == "body" and node.get("op") == "Add":
                node["op"] = "Sub"
                return
            todo.extend(reversed(item.values()))
    raise ValueError(f"missing mutation point for {which}")


def changed_instruction(before, after, path=()):
    for i, (old, new) in enumerate(zip(before, after, strict=True)):
        if old == new:
            continue
        tag, fields = next(iter(old["kind"].items()))
        revised = new["kind"][tag]
        if tag == "Let":
            return path, i
        for child, arm in (
            ("head", "head"), ("body", "body"),
            ("then_block", "yes"), ("else_block", "no"),
        ):
            if child in fields and fields[child] != revised[child]:
                return changed_instruction(fields[child], revised[child], (*path, (i, arm)))
    raise ValueError("cannot locate changed typed instruction")


def generate(where, raw, ids, matches="Control"):
    source = json.loads(raw)
    state, root = core_chunks.reductions(raw)
    variants = []
    for which in ["tag", "body"]:
        bad = deepcopy(source)
        change(bad["fns"][ids["add_at"]], which)
        mutated = core_chunks.literal(bad).encode()
        state, alt = core_chunks.reductions(mutated, state)
        variants.append((which, alt, bad))
    proposals, _, index, _ = state
    # Split the static kernel work so each independent replay has bounded
    # space. Chunks inherit the prior checked declarations, never an oracle.
    batch_size = 128
    names = []
    for start in range(0, len(proposals), batch_size):
        name = f"CoreBytes{start // batch_size}"
        dep = names[-1] if names else "audit.NativeProof.CoreGroups"
        names.append(name)
        (where / (name + ".lean")).write_text(
            "import "
            + dep
            + "\n"
            + HEADER
            + "\n".join(proposals[start : start + batch_size])
        )

    def node(obj):
        return "v" + str(index[core_chunks.literal(obj)])

    xs = [node(f) for f in source["fns"]]
    values = [
        f"(some typed{i})" if i in ids.values() else "none" for i in range(len(xs))
    ]
    declarations = [
        "import " + names[-1],
        f"import {matches}",
        "import audit.NativeProof.CoreMatch",
        HEADER,
        "def expectedSlots : List (Option TypeErasure.TypedFn) := ["
        + ",".join(values)
        + "]",
    ]
    for i, (x, wanted) in enumerate(zip(xs, values, strict=True)):
        declarations.append(
            f"theorem function{i} : CoreDecode.function {x} = some {wanted} := rfl"
        )
    declarations += [
        f"theorem decodedCore : CoreChunks.decode b{root} = some expectedSlots := by",
        f"  unfold CoreChunks.decode; rw [read{root}]",
        f"  change [{','.join(xs)}].mapM CoreDecode.function = some expectedSlots",
        "  simp only [List.mapM_cons,List.mapM_nil,"
        + ",".join(f"function{i}" for i in range(len(xs)))
        + "]",
        "  rfl",
        "theorem decodedProgram : CoreDecode.program expectedSlots = actualTyped := by",
        "  funext i",
    ]
    for _ in range(len(xs)):
        declarations += ["  rcases i with _ | i", "  · rfl"]
    declarations += [
        "  rfl",
        "def fromBytes (rows : List (List HostMatrixSource.Coeff)) (ws : List HostMatrixSource.Weight) : Option Bool := do",
        f"  let fs ← CoreChunks.decode b{root}",
        f"  RuntimeVerdict.defaultCheck (CoreDecode.program fs) {ids['contradiction']} rows ws",
        "theorem canonicalInvocation (rows : List (List HostMatrixSource.Coeff)) (ws : List HostMatrixSource.Weight)",
        "    (xs : List Int) (width : ∀ r ∈ rows, r.length=xs.length+1) (yes : fromBytes rows ws=some true) :",
        "    ¬ (∀ r ∈ rows, 0 ≤ value (HostMatrix.sourceRow r) xs) := by",
        "  apply defaultInvocation rows ws xs width",
        "  simpa [fromBytes,decodedCore,decodedProgram] using yes",
        "run_cmd checkNativeProofAxioms `decodedCore",
        "run_cmd checkNativeProofAxioms `canonicalInvocation",
    ]
    # Project the altered instruction from each entire changed function table.
    # The typed projection witnesses that the decoded tables differ.
    fnid = ids["add_at"]
    for kind, alt, bad in variants:
        path, instruction_index = changed_instruction(
            source["fns"][fnid]["body"], bad["fns"][fnid]["body"]
        )
        route = "[" + ",".join(f"({i},.{arm})" for i, arm in path) + "]"
        feature = {"tag": "wordConstant", "body": "addition"}[kind]
        declarations += [
            f"theorem {kind}Refused : CoreChunks.decode b{alt} ≠ some expectedSlots := by",
            f"  apply CoreMatch.refused (id := {fnid}) (path := {route}) (index := {instruction_index}) (which := .{feature})",
            "  · rfl",
            f"  · unfold CoreChunks.decode; rw [read{alt}]; rfl",
            f"run_cmd checkNativeProofAxioms `{kind}Refused",
        ]
    captures = [
        ("original", root, raw),
        *[
            (kind, alt, core_chunks.literal(bad).encode())
            for kind, alt, bad in variants
        ],
    ]
    for label, part, _ in captures:
        declarations.append(
            f'run_cmd Lean.Elab.Command.liftIO (IO.FS.writeFile "audit-{label}.json" (CoreChunks.original b{part}))'
        )
    (where / "DecodedCore.lean").write_text("\n".join(declarations) + "\n")
    return names + ["DecodedCore"], captures


def check(where, raw, ids, lean, checker, env, matches="Control"):
    names, captures = generate(where, raw, ids, matches)
    for name in names:
        subprocess.run(
            [
                lean,
                "-j2",
                "-DwarningAsError=true",
                "-o",
                name + ".olean",
                name + ".lean",
            ],
            cwd=where,
            env=env,
            check=True,
        )
        subprocess.run([checker, name], cwd=where, env=env, check=True)
    for label, _, expected in captures:
        if (where / ("audit-" + label + ".json")).read_bytes() != expected:
            raise ValueError(
                f"Lean's decoded input bytes differ from the {label} capture"
            )
    print(
        "Independently decoded the captured Core bytes, matched all four typed bodies and their function IDs, "
        "proved the signed matrix theorem from the decoded program, and rejected both serialized mutations.",
        flush=True,
    )
