"""Lift the kernel's runtime type tags before erasure into the Lean Core evaluator."""

from copy import deepcopy

SIGNATURES = {
    "add_at": ["(.array 7)", ".size", ".word"],
    "add_product": ["(.array 7)", ".word", ".word", ".word"],
    "greater": ["(.array 7)", "(.array 7)"],
    "contradiction": [".slice", ".slice", ".size"],
}
TAGS = {"Usize": ".size", "U64": ".word", "U32": ".shift"}
MODES = {"RefMut": ".mutable", "Value": ".value", "Ref": ".shared"}


def ty(raw):
    if raw == "Bool":
        return ".flag"
    if "Int" in raw:
        return TAGS[raw["Int"]]
    if raw == {"Slice": {"Int": "U64"}}:
        return ".slice"
    if "Array" in raw:
        element, n = raw["Array"]
        if element == {"Int": "U64"} and type(n) is int and n > 0:
            return f"(.array {n})"
    raise ValueError(f"unsupported local type {raw}")


def prepare(program, ids, block):
    # Use precisely the same body translation as CoreExec for control flow.
    # Only integer and Boolean literals change constructors to retain their
    # runtime tags in the typed tree. Lean checks the erasure independently.
    out = ["open NativeProof.TypeErasure"]
    signatures = []
    for name, i in ids.items():
        fn = program[i]
        slots = [ty(slot["ty"]) for slot in fn["locals"]]
        params = [f"({MODES[p['mode']]}, {slots[p['local']]})" for p in fn["params"]]
        expected = [
            f"({MODES[p['mode']]}, {t})"
            for p, t in zip(fn["params"], SIGNATURES[name], strict=True)
        ]
        out.append(
            f"def typed{i} : TypedFn := ⟨[{', '.join(slots)}], ⟨[{', '.join(params)}], {ty(fn['ret'])}⟩,"
            + block(fn["body"], program, True)
            + "⟩"
        )
        out.append(f"theorem abi{i} : typed{i}.signature.params = [{', '.join(expected)}] := rfl")
        signatures.append(f"  | {i} => some typed{i}.signature")
    out += ["def actualSignatures : Signatures", *signatures, "  | _ => none"]
    for i in ids.values():
        out += [
            f"theorem checkedTypes{i} : typed{i}.valid actualSignatures = true := by decide +kernel",
            f"theorem checkedErasure{i} : actual {i} = some typed{i}.erase := rfl",
            f"run_cmd checkNativeProofAxioms `checkedTypes{i}",
            f"run_cmd checkNativeProofAxioms `checkedErasure{i}",
        ]

    out += [
        "def actualTyped : RuntimeTrace.Program",
        *[f"  | {i} => some typed{i}" for i in ids.values()],
        "  | _ => none",
    ]
    out += ["theorem programErasure : RuntimeTrace.erased actualTyped = actual := by", "  funext i"]
    for _ in range(max(ids.values()) + 1):
        out += ["  rcases i with _ | i", "  · rfl"]
    out += ["  rfl", "run_cmd checkNativeProofAxioms `programErasure"]

    # Perturb only the tag of a constant in a word equality. The erasure
    # still gives the exact production function, but the typed check rejects.
    i = ids["add_at"]
    changed = deepcopy(program[i]["body"])

    def wrong_tag(term):
        if isinstance(term, list):
            return any(wrong_tag(x) for x in term)
        if isinstance(term, dict):
            binary = term.get("Binary")
            if isinstance(binary, dict) and binary.get("op") in ("Eq", "Ne"):
                word = binary["rhs"].get("Const", {}).get("Int", {})
                if word.get("ty") == "U64":
                    word["ty"] = "Usize"
                    return True
            return any(wrong_tag(x) for x in term.values())
        return False

    if not wrong_tag(changed):
        raise ValueError("expected a u64 equality for the runtime-tag mutation")
    out += [
        f"def wrongTag : TypedFn := {{ typed{i} with body := {block(changed, program, True)} }}",
        f"theorem wrongTagErasure : actual {i} = some wrongTag.erase := rfl",
        "theorem wrongTagRejected : wrongTag.valid actualSignatures = false := by decide +kernel",
        "run_cmd checkNativeProofAxioms `wrongTagErasure",
        "run_cmd checkNativeProofAxioms `wrongTagRejected",
    ]
    return "\n".join(out)
