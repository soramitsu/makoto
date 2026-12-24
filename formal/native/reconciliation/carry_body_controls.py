"""Derive changed Lean inputs from the pinned text after identity checks.

Each semantic control requires a successful parse with a specific wrong
answer. A structural control must fail the body reader itself. The alpha
renaming checks that identifiers are resolved by data flow.
"""
import json

if __package__:
    from . import carry_body as audit
else:
    import carry_body as audit


# The final tuple gives x, y, carry, original pair and changed pair for
# 32-bit operands. None means the mutation must reject in the reader.
CASES = (
    ("wrongSignedInput", "source", "SInt(x) + SInt(y)", "SInt(x) + UInt(y)",
     (0, 0xffffffff, 0, (0xffffffff, 8), (0xffffffff, 9))),
    ("negativeCarry", "source", "SInt(y) + UInt(carry_in)", "SInt(y) + SInt(carry_in)",
     (0, 0, 1, (1, 0), (1, 1))),
    ("reorderedFlags", "source", "((n @ z) @ c)", "((z @ n) @ c)",
     (0, 0, 0, (0, 4), (0, 8))),
    ("wrongSlice", "source", "unsigned_sum['N - 1 .. 0]", "unsigned_sum['N - 2 .. 0]", None),
    ("differentPrelude", "helpers", "hi - lo + 1", "hi - lo + 2", None),
    ("wrongUnsignedOperand", "zAddWithCarry", "sail_unsigned(&zghz35355, zy)",
     "sail_unsigned(&zghz35355, zx)", (1, 2, 0, (3, 0), (2, 1))),
    ("wrongSignedCast", "zAddWithCarry", "sail_signed(&zghz35349, zy)",
     "sail_unsigned(&zghz35349, zy)", (0, 0xffffffff, 0, (0xffffffff, 8), (0xffffffff, 9))),
    ("invertedCarry", "zAddWithCarry", "zc = UINT64_C(0b0)", "zc = UINT64_C(0b1)",
     (0, 0, 0, (0, 4), (0, 6))),
    ("packedFlags", "zAddWithCarry", "(zn << 1) | zzz", "(zzz << 1) | zn",
     (0, 0, 0, (0, 4), (0, 8))),
    ("badZeroHelper", "zIsZero", "eq_bits(zx, zghz3152)", "eq_bits(zx, zx)",
     (1, 0, 0, (1, 0), (1, 4))),
    ("badOffsetHelper", "zinteger_subrange", "zghz3156, zi, zlo", "zghz3156, zi, zhi",
     (1, 0, 0, (1, 0), (0, 7))),
    ("fallbackJump", "zAddWithCarry", "goto cleanup_7437;", "goto finish_match_7434;", None),
    ("missingCleanup", "zAddWithCarry", "goto cleanup_7437;", "goto end_function_7436;", None),
    ("missingRecreate", "zAddWithCarry", "RECREATE(sail_int)(&zghz35349);",
     "RECREATE(sail_int)(&zghz35348);", None),
    ("aliasStartup", "zAddWithCarry", "\n  CREATE(sail_int)(&zghz35355);",
     "\n  CREATE(sail_int)(&zghz35354);", None),
    ("tupleFlags", "layout", "rop->ztup1 = op.ztup1;", "rop->ztup1 = 0;", None),
    ("renamedLocal", "zAddWithCarry", "zgaz35271", "zgaz99271", "same"),
)


def patch(name, before, after):
    """Emit each modified row in full, never a verdict in place of the row."""
    audit.check(len(before) == len(after), "control changed framing")
    expr = name
    for i, (a, b) in enumerate(zip(before, after, strict=True)):
        if a != b:
            expr = f"({expr}.set {i} {json.dumps(b)})"
    audit.check(expr != name, "control made no change")
    return expr


def changed(name, first, second):
    if name not in audit.PROTOTYPES:
        return patch(name, first, second)
    fields = [key for key in first if first[key] != second[key]]
    audit.check(len(fields) == 1, "multiple changed sections")
    field = fields[0]
    return f"{{ {name} with {field} := {patch(name+'.'+field, first[field], second[field])} }}"


def render(parts, observed):
    lines = ["import CarryBodyChecked", "namespace NiuePay.CarryBody", "open Observed",
             "set_option maxHeartbeats 100000000", "set_option maxRecDepth 65536"]
    names = []
    for key, section, old, new, expected in CASES:
        count = 3 if key == "renamedLocal" else 1
        audit.check(parts[section].count(old) == count, f"unexpected occurrences for {key}")
        altered = parts | {section: parts[section].replace(old, new)}
        mutated = audit.project(altered)
        arg = changed(section, observed[section], mutated[section])
        c = section not in ("source", "helpers")
        origin = "true" if c else "false"
        keys = ["layout", *audit.PROTOTYPES] if c else ["helpers", "source"]
        read = ("generated " if c else "Source.read ") + " ".join(
            arg if name == section else name for name in keys)
        if expected is None:
            statement = f"{read} = none"
        elif expected == "same":
            statement = f"{read} = some (form {origin})"
        else:
            a, b, ci, base, bad = expected
            args = f"⟨32,{a},{b},{ci}⟩"
            audit.check(base != bad, "no semantic difference")
            statement = (f"run {origin} {args} = some {base} ∧\n    "
                         f"({read}).bind (output {origin} {args}) = some {bad}")
        lines += [f"theorem {key} :\n    {statement} := by decide +kernel", f"#print axioms {key}"]
        names.append(key)
    return "\n".join(lines + ["end NiuePay.CarryBody", ""]), names
