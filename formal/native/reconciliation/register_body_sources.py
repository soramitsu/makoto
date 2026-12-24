"""Restricted reader of the pinned Arm register helpers and register maps."""
from hashlib import sha256
import re

if __package__:
    from .carry_body import (PRELUDE, check, hidden_dispatch, read_regular,
                             sail_correspondence, section, unique)
else:
    from carry_body import (PRELUDE, check, hidden_dispatch, read_regular,
                            sail_correspondence, section, unique)

PROCS = {
    "X_read": ("sbits", "sail_int zn, int64_t zwidth"),
    "X_set": ("unit", "sail_int zn, int64_t zwidth, sbits zvalue_name"),
    "V_read": ("void", "lbits *OUT, sail_int zn, int64_t zwidth"),
    "Vpart_read": ("void", "lbits *OUT, sail_int zn, sail_int zpart, sail_int zwidth"),
    "V_set": ("unit", "sail_int zn, int64_t zwidth, lbits zvalue_name"),
}
VEC = "zz5vecz8z5bvz9"
STUBS = "8398ea2afc1a73d3b30c6a4106475986c65482eaa2b362c41027b2ae936cc494"


def prototype(name):
    typ, params = PROCS[name]
    argtypes = [p.split()[0] if "*" not in p else "lbits *rop" for p in params.split(", ")]
    return f"{typ} z{name}({', '.join(argtypes)});"


def extract(sail, snapshot):
    decoder = read_regular(sail, 3 << 20, "bad Sail decoder")
    check(sha256(decoder).hexdigest() == sail_correspondence.isa_sail.SHA256,
          "different Sail decoder")
    base = read_regular(sail.with_name("v8_base.sail"), 2 << 20, "bad Sail base")
    prelude = read_regular(sail.with_name("prelude.sail"), 1 << 20, "bad Sail prelude")
    check(sha256(base).hexdigest() == sail_correspondence.BASE and
          sha256(prelude).hexdigest() == PRELUDE, "different Sail sources")
    stubs = read_regular(sail.with_name("stubs.sail"), 1 << 20, "bad Sail stubs")
    check(sha256(stubs).hexdigest() == STUBS, "different Sail stubs")
    c = hidden_dispatch.model(snapshot)
    check(b"zConstrainUnpredictableBool" not in c, "new C choice routine")

    def between(data, start, stop):
        i, j = unique(data, start.encode()), unique(data, stop.encode())
        check(i < j, "wrong ordering")
        return data[i:j].decode("ascii").strip()

    def line(data, start):
        i = unique(data, ("\n" + start).encode()) + 1
        return data[i:data.index(b"\n", i)].decode("ascii")

    result = {
        "unknown": line(prelude, "function __UNKNOWN_boolean("),
        "unpredictable": section(stubs, b"function ConstrainUnpredictableBool which",
                                 b"function ConstrainUnpredictableBool which"),
        "lengths": line(prelude, "type is_VL(") + "\n" + line(prelude, "type vector_length ="),
        "current": section(base, b"val CurrentVL_read :", b"function CurrentVL_read ("),
        "enabled": section(base, b"val IsSVEEnabled :", b"function IsSVEEnabled el"),
        "cCurrent": section(c, b"int64_t zCurrentVL_read(unit);", b"int64_t zCurrentVL_read(unit z"),
        "cEnabled": section(c, b"bool zIsSVEEnabled(uint64_t);", b"bool zIsSVEEnabled(uint64_t z"),
        "cMax": section(c, b"\nint64_t zMAX_VL;", b"\nstatic void create_letbind_72(void)"),
        "registers": between(base, "\nregister R0 : bits(64)", "\nval read_gpr :"),
        "zregister": line(base, "register _Z :"),
        "max": line(base, "let MAX_VL :") + "\n" + line(base, "type MAX_VL :"),
        "dispatch": between(base, "\n$else\nval get_R :", "\nval register_ref :"),
        "zero": line(prelude, "function Zeros("),
        "extend": between(prelude, "\nval ZeroExtend0 =", "\nval Slice_int :"),
        "cRegisters": between(c, "\n// register R0\n", "\nuint64_t zread_gpr(int64_t);"),
        "cZ": line(c, VEC + " z_Z;"),
        "layout": between(c, "\nstruct " + VEC + " {", "\nstatic void CREATE(" + VEC + ")("),
        "access": section(c, ("static void vector_access_" + VEC + "(").encode(),
                          ("static void vector_access_" + VEC + "(").encode()),
        "update": section(c, ("static void vector_update_" + VEC + "(").encode(),
                          ("static void vector_update_" + VEC + "(").encode()),
        "zZeros": section(c, b"void zZeros(lbits *rop, sail_int);", b"void zZeros(lbits *zcb"),
    }
    for k in ("read_gpr", "write_gpr"):
        result[k] = section(base, f"val {k} :".encode(), f"function {k}(".encode())
    for k in ("get_R", "set_R", "read_gpr", "write_gpr"):
        typ = "uint64_t" if k in ("get_R", "read_gpr") else "unit"
        proto = "int64_t" if typ == "uint64_t" else "int64_t, uint64_t"
        result["z"+k] = section(c, f"{typ} z{k}({proto});".encode(),
                                f"\n{typ} z{k}(int64_t zn".encode())
    for name in PROCS:
        result[name] = section(base, f"val {name} :".encode(), f"function {name} (".encode())
        result["z"+name] = section(c, prototype(name).encode(), f"\nvoid finish_z{name}(void)".encode())
    return result


def flat(s):
    return " ".join(s.split())


def exact(actual, expected):
    check(flat(actual) == flat(expected), "unexpected helper syntax: " + flat(actual)[:100])


def match(pattern, text):
    m = re.fullmatch(pattern, text)
    check(m, "unexpected helper syntax: " + text[:140])
    return m.groups()


def wrappers(parts):
    """Bind the non-SYMBOLIC overloads, scalar wrappers and in-place Z indexing."""
    for key, pattern in {
        "unknown": "function __UNKNOWN_boolean() : unit -> bool = undefined",
        "unpredictable": "function ConstrainUnpredictableBool which = { return(__UNKNOWN_boolean()) }",
        "lengths": """type is_VL('vl : Int) -> Bool = ('vl in {128, 256, 512, 1024, 2048})
                      type vector_length = {'vl, is_VL('vl). int('vl)}""",
        "current": """val CurrentVL_read : unit -> vector_length
                      function CurrentVL_read () = { let 'SVL = CurrentSVL_read();
                      return(if HaveSME() & PSTATE.SM == 0b1 then SVL else CurrentNSVL_read()) }""",
        "enabled": """val IsSVEEnabled : bits(2) -> bool
                      function IsSVEEnabled el = {
                      if HaveSME() & PSTATE.SM == 0b1 then { return(IsSMEEnabled(el)) }
                      else if HaveSVE() then { return(IsOriginalSVEEnabled(el)) }
                      else { return(false) } }""",
        "cMax": """int64_t zMAX_VL; static void create_letbind_72(void) {
                   int64_t zgsz3910; zgsz3910 = INT64_C(2048); zMAX_VL = zgsz3910;
                   let_end_1058: ; }""",
        "registers": "\n".join(f"register R{i} : bits(64)" for i in range(31)),
        "zregister": "register _Z : vector(32, bits(MAX_VL))",
        "max": "let MAX_VL : int(2048) = 2048 type MAX_VL : Int = 2048",
        "dispatch": """$else
            val get_R : forall 'n, 0 <= 'n <= 30. int('n) -> bits(64) effect {rreg}
            function get_R(n) = read_gpr(n)
            val set_R : forall 'n, 0 <= 'n <= 30. (int('n), bits(64)) -> unit effect {wreg}
            function set_R(n, v) = write_gpr(n, v)
            val set_R_bits : forall 'n 'lo 'hi, 0 <= 'n <= 30 & 0 <= 'lo <= 'hi <= 63.
              (int('n), int('hi), int('lo), bits(('hi - 'lo) + 1)) -> unit effect {wreg}
            function set_R_bits(n, hi, lo, v) = { write_gpr_bits(n, hi, lo, v) }
            $endif overload _R = {get_R, set_R, set_R_bits}""",
        "zero": "function Zeros(n) = sail_zeros(n)",
        "extend": """val ZeroExtend0 = pure { lean: "Sail.BitVec.zeroExtend", _: "zero_extend" } :
                 forall 'n 'm, 'n >= 0 & 'm >= 'n. (bits('n), int('m)) -> bits('m)
                 val ZeroExtend1 : forall 'n 'm, 'n >= 0 & 'm >= 'n.
                 (implicit('m), bits('n)) -> bits('m)
                 function ZeroExtend1(m, x) = ZeroExtend0(x, m)
                 overload ZeroExtend = {ZeroExtend0, ZeroExtend1}""",
        "cZ": VEC+" z_Z;",
        "layout": f"struct {VEC} {{ size_t len; lbits *data; }}; typedef struct {VEC} {VEC};",
        "access": f"""static void vector_access_{VEC}(lbits *rop, {VEC} op, sail_int n) {{
                int m = sail_int_get_ui(n); COPY(lbits)(rop, op.data[m]); }}""",
        "update": f"""static void vector_update_{VEC}({VEC} *rop, {VEC} op, sail_int n, lbits elem) {{
                int m = sail_int_get_ui(n); if (rop->data == op.data) {{
                  COPY(lbits)((rop->data) + m, elem);
                }} else {{ COPY({VEC})(rop, op); COPY(lbits)((rop->data) + m, elem); }} }}""",
        "zZeros": """void zZeros(lbits *rop, sail_int); void zZeros(lbits *zcbz356, sail_int zn)
                   { __label__ end_function_117, end_block_exception_118, end_function_152324;
                   zeros((*(&zcbz356)), zn); end_function_117: ; goto end_function_152324;
                   end_block_exception_118: ; goto end_function_152324; end_function_152324: ; }""",
    }.items():
        exact(parts[key], pattern)
    check_modes(parts)
    check(parts["cRegisters"].splitlines() ==
          [s for i in range(31) for s in (f"// register R{i}", f"uint64_t zR{i};", "")][:-1],
          "unexpected named C register declarations")
    for write in (False, True):
        key, callee = ("set_R", "write_gpr") if write else ("get_R", "read_gpr")
        tp, p, a, b = ("unit", ", uint64_t", ", uint64_t zv", ", zv") if write else (
            "uint64_t", "", "", "")
        fn, exc, out = (997, 998, "zcbz3190") if write else (994, 995, "zcbz3189")
        dead = "UNIT" if write else "UINT64_C(0xdeadc0de)"
        exact(parts["z"+key], f"""
            {tp} z{key}(int64_t{p}); {tp} z{key}(int64_t zn{a}) {{
             __label__ end_function_{fn}, end_block_exception_{exc};
             {tp} {out}; {out} = z{callee}(zn{b});
             end_function_{fn}: ; return {out}; end_block_exception_{exc}: ; return {dead}; }}""")


def check_modes(parts):
    """These two control wrappers are structural checks only. Their
    dependent queries are parameters to the V_set theorem."""
    def streaming(guard, have, sm, test):
        return f"""bool {guard}; {{ bool {have}; {have} = zHaveSME(UNIT);
                bool {test}; if ({have}) {{ uint64_t {sm}; {sm} = zPSTATE.zSM;
                {test} = ({sm} == UINT64_C(0b1)); }} else {{ {test} = false; }}
                {guard} = {test}; }}"""

    mode = streaming("zgaz31978", "zgaz31977", "zgaz31976", "zgsz32071")
    exact(parts["cCurrent"], f"""
        int64_t zCurrentVL_read(unit); int64_t zCurrentVL_read(unit zgsz32069) {{
        __label__ case_3774, finish_match_3773, end_function_3775, end_block_exception_3778;
        int64_t zcbz3857; int64_t zgaz31975; zgaz31975 = zCurrentSVL_read(UNIT);
        /* Case with num_cases: 1 */ int64_t zgsz32070; {{ __label__ cleanup_3776, end_cleanup_3777;
        int64_t zSVL; zSVL = zgaz31975; int64_t zgaz31979; {{ {mode}
        if (zgaz31978) {{ zgaz31979 = zSVL; }} else {{ zgaz31979 = zCurrentNSVL_read(UNIT); }} }}
        zcbz3857 = zgaz31979; goto cleanup_3776; /* unreachable after return */
        goto finish_match_3773; goto end_cleanup_3777; cleanup_3776: ; goto end_function_3775;
        end_cleanup_3777: ; }} case_3774: ; sail_match_failure("CurrentVL_read");
        finish_match_3773: ; zcbz3857 = zgsz32070; end_function_3775: ; return zcbz3857;
        end_block_exception_3778: ; return INT64_C(0xdeadc0de); }}""")

    def arm(k, value):
        return f"""{{ __label__ cleanup_{k}, end_cleanup_{k+1}; {value} goto cleanup_{k};
                /* unreachable after return */ goto end_cleanup_{k+1}; cleanup_{k}: ;
                goto end_function_4054; end_cleanup_{k+1}: ; }}"""

    mode = streaming("zgaz32146", "zgaz32145", "zgaz32144", "zgsz32201")
    sme = arm(4059, "bool zgaz32147; zgaz32147 = zIsSMEEnabled(zel); zcbz3919 = zgaz32147;")
    sve = arm(4057, "bool zgaz32149; zgaz32149 = zIsOriginalSVEEnabled(zel); zcbz3919 = zgaz32149;")
    off = arm(4055, "zcbz3919 = false;")
    exact(parts["cEnabled"], f"""
        bool zIsSVEEnabled(uint64_t); bool zIsSVEEnabled(uint64_t zel) {{
        __label__ end_function_4054, end_block_exception_4061;
        bool zcbz3919; {mode} if (zgaz32146) {sme} else {{
        bool zgaz32148; zgaz32148 = zHaveSVE(UNIT); if (zgaz32148) {sve} else {off} }}
        end_function_4054: ; return zcbz3919; end_block_exception_4061: ; return false; }}""")


def cases(source, write, c):
    """Check all guards, fallthroughs and jumps. Emit both sides of each case."""
    name = "write_gpr" if write else "read_gpr"
    if not c:
        head, middle = flat(source).split("match n { ")
        tp, args = ("(int('n), bits(64)) -> unit effect {wreg}", "n, v") if write else (
            "int('n) -> bits(64) effect {rreg}", "n")
        exact(head, f"val {name} : forall 'n, 0 <= 'n <= 30. {tp} function {name}({args}) = {{")
        check(middle.endswith(" } }"), "incomplete match")
        pattern = r"(\d+|_) => R(\d+)" + (" = v" if write else "")
        return [match(pattern, s) for s in middle[:-4].split(", ")]
    tp, p, a = ("unit", ", uint64_t", ", uint64_t zv") if write else ("uint64_t", "", "")
    result, first, flag, tmp = ("zcbz3188", 960, 3838, 58) if write else ("zcbz3186", 890, 3774, 0)
    done = f"finish_match_{first-1}"
    fn, exc = f"end_function_{first+31}", f"end_block_exception_{first+32}"
    labels = [f"case_{first+i}" for i in range(31)]
    variables = ", ".join(labels + [done, fn, exc])
    parts = flat(source).split("/* Case with num_cases: 31 */")
    head, tail = parts
    exact(head, f"{tp} z{name}(int64_t{p}); {tp} z{name}(int64_t zn{a}) " +
          f"{{ __label__ {variables}; {tp} {result};")
    rows = []
    for i, label in enumerate(labels):
        arm, tail = tail.strip().split(label+": ;", 1)
        local = "zp0z3" if not i else f"zuz3{tmp+i-1}"
        cond = f"zgsz{flag+i}"
        start = "" if i == 30 else (
            f"int64_t {local}; {local} = zn; bool {cond}; {cond} = ({local} == INT64_C(#)); "
            f"if (!({cond})) {{ goto {label}; }} ")
        end = f"zR# = zv; {result} = UNIT;" if write else f"{result} = zR#;"
        pattern = re.escape(f"{{ {start}{end} goto {done}; }}").replace(r"\#", r"(\d+)")
        line = match(pattern, arm.strip())
        rows.append(("_", line[0]) if i == 30 else line)
    dead = "UNIT" if write else "UINT64_C(0xdeadc0de)"
    exact(tail, f'sail_match_failure("{name}"); {done}: ; {fn}: ; return {result}; '
          f'{exc}: ; return {dead}; }}')
    return rows


def op(tag, *args):
    return "(." + tag + " " + " ".join(args) + ")"


def idx(s):
    if re.fullmatch("[0-9]+", s):
        check(str(int(s)) == s, "ambiguous integer token")
        return op("lit", s)
    check(s in ("n", "width", "part"), "unexpected index " + s)
    return "." + s


def predicate(s):
    for token, form in ((" | ", "either"), (" & ", "both")):
        if token in s:
            a, b = s.split(token, 1)
            return op(form, predicate(a), predicate(b))
    a, cmp, b = match(r"(\w+) (>=|<=|<|==|!=) (\d+)", s)
    if cmp == ">=":
        return op("le", idx(b), idx(a))
    return op({"==": "eq", "!=": "ne", "<": "lt", "<=": "le"}[cmp], idx(a), idx(b))


def checked(guards, body):
    for g in reversed(guards):
        body = op("check", g, body)
    return body


def sail_body(name, src):
    read = name.endswith("_read")
    part = name == "Vpart_read"
    args = "n, " + ("part, " if part else "") + "width" + ("" if read else ", value_name")
    widths = {"X_set": "32, 64", "X_read": "8, 16, 32, 64"}.get(name, "8, 16, 32, 64, 128")
    bound = "'n 'part 'width, 'width >= 0" if part else "'n 'width, 'width in {" + widths + "}"
    sign = "(int('n), " + ("int('part), " if part else "") + "int('width)"
    sign += ") -> bits('width)" if read else ", bits('width)) -> unit"
    head, body = flat(src).split(f"function {name} ({args}) = {{ ")
    exact(head, f"val {name} : forall {bound}. {sign}")
    if name == "V_set":
        init, body = body.split("; ", 1)
        exact(init, "let 'VL = CurrentVL_read()")
    guards = []
    for _ in range(2):
        guard, body = body.split("; ", 1)
        guards.append(predicate(match(r"assert\((.+)\)", guard)[0]))
    if name == "X_read":
        g, sub = match(r"if (.+?) then \{ return\(_R\(n\)\[width - (\d+) \.\. 0\]\) \} "
                       r"else \{ return\(Zeros\(width\)\) \} \}", body)
        yes = op("slice", "(.getR .n)", op("sub", ".width", idx(sub)), idx("0"))
        value = op("branch", predicate(g), op("result", yes), "(.result (.zeros .width))")
    elif name == "X_set":
        g, w = match(r"if (.+?) then \{ _R\(n\) = ZeroExtend\(value_name, (\d+)\) \}; return\(\) \}", body)
        value = op("branch", predicate(g), op("setR", ".n", op("extend", ".value", idx(w))), ".skip")
    elif name == "V_read":
        sub, = match(r"return\(_Z\[n\]\[width - (\d+) \.\. 0\]\) \}", body)
        value = op("result", op("slice", "(.getZ .n)", op("sub", ".width", idx(sub)), idx("0")))
    elif part:
        g, limit, allowed, high, bits, factor = match(
            r"if (.+?) then \{ assert\((.+?)\); assert\(constraint\('width in \{([0-9, ]+)\}\)\); "
            r"return\(V_read\(n, width\)\) \} else \{ assert\((.+?)\); "
            r"let vreg : bits\(128\) = V_read\(n, (\d+)\); "
            r"return\(vreg\[width \* (\d+) - 1 \.\. width\]\) \} \}", body)
        low = predicate(" | ".join("width == " + s for s in allowed.split(", ")))
        hi = op("sub", op("mul", ".width", idx(factor)), idx("1"))
        upper = op("result", op("slice", op("getV", ".n", idx(bits)), hi, ".width"))
        value = op("branch", predicate(g),
                   checked([predicate(limit), low], "(.result (.getV .n .width))"),
                   checked([predicate(high)], upper))
    else:
        fallback, = match(
            r"let 'vlen = if IsSVEEnabled\(PSTATE.EL\) then VL else (\d+); "
            r"if ConstrainUnpredictableBool\(Unpredictable_SVEZEROUPPER\) then \{ "
            r"_Z\[n\] = ZeroExtend\(value_name, MAX_VL\) \} else \{ "
            r"_Z\[n\]\[vlen - 1 \.\. 0\] = ZeroExtend\(value_name, vlen\) \} \}", body)
        w = op("sve", ".vl", idx(fallback))
        low = op("updateLow", "(.getZ .n)", op("sub", w, idx("1")), idx("0"),
                 op("extend", ".value", w))
        value = op("branch", ".clear", "(.setZ .n (.extend .value (.lit 2048)))", op("setZ", ".n", low))
    return checked(guards, value)
