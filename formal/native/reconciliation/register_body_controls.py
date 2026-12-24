"""Changed sections after pin checks. Each successful change of meaning
has a Lean witness of the original and altered result on the same input."""
if __package__:
    from .path_evidence import check
else:
    from path_evidence import check


REJECT = {
    "wrongDirection": ("zX_read", "zghz310514, true", "zghz310514, false"),
    "signedExtend": ("zX_set", "zero_extend(", "sign_extend("),
    "uninitialized": ("zV_read", "RECREATE(lbits)(&zghz310521);", ""),
    "aliased": ("zX_set", "RECREATE(lbits)(&zghz32164);", "RECREATE(lbits)(&zghz32162);"),
    "type": ("zX_read", "uint64_t zgaz310615;", "bool zgaz310615;"),
    "jump": ("zX_read", "goto cleanup_11208;", "goto end_cleanup_11207;"),
    "badRelease": ("zVpart_read", "KILL(sail_int)(&zghz310551);", ""),
    "wrongBase": ("access", "op.data[m]", "op.data[0]"),
    "sideEffect": ("update", "(rop->data) + m, elem);\n  } else",
                   "(rop->data) + 1, elem);\n  } else"),
    "wrongWrapper": ("zget_R", "zread_gpr(zn)", "zread_gpr(0)"),
    "wrongAlias": ("dispatch", "get_R, set_R,", "set_R, get_R,"),
    "wrongChoice": ("unpredictable", "__UNKNOWN_boolean()", "true"),
    "wrongMax": ("cMax", "INT64_C(2048)", "INT64_C(128)"),
    "streamingFlag": ("cCurrent", "zPSTATE.zSM", "zPSTATE.zC"),
    "enabledBranch": ("cEnabled", "zIsOriginalSVEEnabled(zel)", "zIsSMEEnabled(zel)"),
    "zeroFill": ("zZeros", "zeros((*(&zcbz356)), zn)", "ones((*(&zcbz356)), zn)"),
    "startup": ("zX_read", "\n  CREATE(lbits)(&zghz310510);", "\n  CREATE(lbits)(&zghz310511);"),
    "globalAlias": ("zV_set", "zghz32151", "zghz32162"),
}

# Register inputs are n, width and optional part. Use the slot number
# plus one as its initial value except for the two upper-vector checks.
CASES = {
    "readTarget": ("read_gpr", "1 => R1,", "1 => R2,", "xRead", 1, 64, 0,
                   ".result ⟨64,2⟩", ".result ⟨64,3⟩"),
    "writeTarget": ("write_gpr", "_ => R30 = v", "_ => R29 = v", "xSet", 30, 32, 0,
                    ".r 30 7", ".r 29 7"),
    "cReadTarget": ("zread_gpr", "zcbz3186 = zR30;", "zcbz3186 = zR28;", "xRead", 30, 32, 0,
                    ".result ⟨32,31⟩", ".result ⟨32,29⟩"),
    "cWriteTarget": ("zwrite_gpr", "zR13 = zv;", "zR11 = zv;", "xSet", 13, 64, 0,
                     ".r 13 7", ".r 11 7"),
    "sailZero": ("X_read", "if n != 31", "if n != 30", "xRead", 31, 32, 0,
                 ".result ⟨32,0⟩", ".result ⟨32,31⟩"),
    "cZero": ("zX_set", "zneq_int(zn, zghz32165)", "eq_int(zn, zghz32165)", "xSet", 31, 32, 0,
              ".skip", ".r 30 7"),
    "cNarrow": ("zX_set", "INT64_C(64));\n        RECREATE(lbits)", "INT64_C(32));\n        RECREATE(lbits)",
                "xSet", 3, 32, 0, ".r 3 7", None),
    "leftGuard": ("X_set", "width == 32", "width == 16", "xSet", 0, 32, 0, ".r 0 7", None),
    "highBit": ("zX_read", "zghz310516, INT64_C(1)", "zghz310516, INT64_C(2)", "xRead", 3, 8, 0,
                ".result ⟨8,4⟩", ".result ⟨7,4⟩"),
    "vectorIndex": ("zV_read", "zghz310526, INT64_C(1)", "zghz310526, INT64_C(3)", "vRead", 0, 16, 0,
                    ".result ⟨16,34⟩", ".result ⟨14,34⟩"),
    "partChoice": ("Vpart_read", "if part == 0", "if part == 1", "vPart", 0, 32, 1,
                   ".result ⟨32,0⟩", ".result ⟨32,34⟩"),
    "partSlice": ("zVpart_read", "zghz310536, INT64_C(2)", "zghz310536, INT64_C(1)",
                  "vPart", 3, 64, 1, ".result ⟨64,0⟩", None),
    "sourceVL": ("V_set", "then VL else 128", "then VL else 256", "vSet", 5, 128, 0,
                 ".z 5 (2^128+7)", ".z 5 7"),
    "generatedVL": ("zV_set", "zgaz32175 = INT64_C(128)", "zgaz32175 = INT64_C(256)",
                    "vSet", 5, 128, 0, ".z 5 (2^128+7)", ".z 5 7"),
}


def render(project, parts, bodies):
    def change(name, key, before, after):
        check(parts[key].count(before) == (6 if name == "globalAlias" else 1),
              "changed mutation anchor " + name)
        return parts | {key: parts[key].replace(before, after)}

    for name, spec in REJECT.items():
        altered = change(name, *spec)
        try:
            project(altered)
        except ValueError:
            continue
        raise ValueError("structural edit accepted " + name)
    renamed = parts | {"zX_read": parts["zX_read"].replace("zgaz310615", "zgaz999999")}
    check(parts != renamed and project(renamed)[0] == bodies, "local renaming broke projection")
    lines = ["import RegisterBodyObserved", "namespace NiuePay.RegisterBody", "open Observed"]
    names = []
    for name, (key, before, after, fn, n, w, part, good, bad) in CASES.items():
        altered = project(change(name, key, before, after))[0]
        label = "generated" if key.startswith("z") else "sail"
        field, = [k for k in bodies[label] if altered[label][k] != bodies[label][k]]
        reg = "(fun _ => 2^128)" if fn == "vSet" else "(fun i => i+1)"
        args = f"{{n := {n},width := {w},part := {part},value := 7}}"
        expr = f"{reg} {args} Model.{fn}"
        expected = f"some ({bad})" if bad else "none"
        names.append(name)
        lines += [f"theorem {name} :",
                  f"    let changed := {{ {label} with {field} := {altered[label][field]} }}",
                  f"    run {label} {expr} = some ({good}) ∧",
                  f"    run changed {expr} = {expected} := by decide +kernel",
                  f"#print axioms {name}"]
    lines.append("end NiuePay.RegisterBody")
    return "\n".join(lines)+"\n", names, list(REJECT), ["renamedLocal"]
