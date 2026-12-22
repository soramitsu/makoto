"""Translate acyclic Sail C barrier bodies to Lean functions on decision trees.

Each basic block receives its live inputs and the return continuation.
Conditional edges and all effect continuations remain in the generated
definitions. No response tables or observed instruction states are inputs.
"""
from collections import Counter
import re

from top_reader import ControlReader, flatten, require

TYPES = {"enum zMBReqDomain": "Domain", "enum zMBReqTypes": "Access",
         "enum zDSBAlias": "Alias", "unit": "Unit", "uint64_t": "Nat",
         "bool": "Bool", "struct zHCR_Type": "Nat"}
ARM = "aarch32_instrs_"
A64 = "aarch64_instrs_system_barriers_"
DECODERS = {195: "zdecode_dmb_"+A64+"dmb", 197: "zdecode_dsb_"+A64+"dsb",
            198: "zdecode_dsb_"+A64+"dsb_nxs",
            2899: "zdecode_"+ARM+"DMB_A1enc_A_txt", 2900: "zdecode_"+ARM+"DMB_T1enc_A_txt",
            2901: "zdecode_"+ARM+"DSB_A1enc_A_txt", 2902: "zdecode_"+ARM+"DSB_T1enc_A_txt"}
BODIES = {"zexecute_"+A64+"dmb": ("Domain", "Access"),
          "zexecute_"+A64+"dsb": ("Alias", "Domain", "Bool", "Access"),
          "zexecute_"+ARM+"DMB_Op_A_txt": ("Nat",),
          "zexecute_"+ARM+"DSB_Op_A_txt": ("Nat",)}
ABI = BODIES | {name: ("Nat",)*(2 if tag in (195,197) else 1)
                for tag, name in DECODERS.items()}
PENDING = "have_exception"
U = ("var", "UNIT")
OBSERVE = {
    ("var", "zPSTATE.zEL"): "field .el",
    ("call", "zConditionPassed", (U,)): "test .condition",
    ("call", "zHaveFeatXS", (U,)): "test .featXS",
    ("call", "zHaveTME", (U,)): "test .tme",
    ("call", "zELUsingAArch32", (("var", "zEL2"),)): "test .using32AtEL2",
    ("call", "zIsHCRXEL2Enabled", (U,)): "test .hcrxEnabled",
    ("call", "zEL2Enabled", (U,)): "test .el2Enabled",
    ("call", "zHCR_read", (U,)): "field .bsu",
    ("positive",): "test .depthPositive",
}
CONSTS = {"zEL0": "(0 : Nat)", "zEL1": "(1 : Nat)", "UNIT": "()",
          "true": "true", "false": "false"}
for c, lean, cases in (("MBReqDomain","Domain",("Nonshareable","OuterShareable","InnerShareable","FullSystem")),
                       ("MBReqTypes","Access",("Reads","Writes","All")),
                       ("DSBAlias","Alias",("SSBB","PSSBB","DSB"))):
    CONSTS.update({"z"+c+"_"+v: lean+"."+v for v in cases})


def parse(name, raw):
    # ControlReader reserves a token for unary -1. Fold only this exact mask width.
    rd = ControlReader(raw.decode().replace("safe_rshift(UINT64_MAX, 64 - 1)",
                                            "safe_rshift(UINT64_MAX, 63)"), True)
    result, fn, args = rd.c_head()
    require(result == "unit" and fn == name, "wrong C procedure")
    params = {v: TYPES[t] for t,v in args}
    require(len(args) == len(params) and tuple(params.values()) == ABI[name], "wrong barrier ABI")
    code = flatten(rd.block())
    require(rd.peek() == "<end>", "unread C")
    for i, op in enumerate(code):
        if op[0] in ("test", "jump"):
            require(i < op[-1] < len(code), "non-forward barrier edge")
    # Project HCR values to BSU only when every such local is the
    # direct result of one HCR_read and consumed at the next accessor.
    captures = {op[1] for op in code if op[0] == "declare" and op[2] == "struct:zHCR_Type"}
    for i, op in enumerate(code):
        if op[0] != "assign":
            continue
        v, expr = op[1:3]
        if v in captures or expr == ("call", "zHCR_read", (U,)):
            require(v in captures and expr == ("call", "zHCR_read", (U,)), "HCR source")
            nxt = code[i+1]
            require(nxt[0] == "assign" and
                    nxt[2] == ("call","z_get_HCR_Type_BSU",(("var",v),)), "HCR read order")
        if expr[:2] == ("call","z_get_HCR_Type_BSU"):
            (arg,) = expr[2]
            require(arg[0] == "var" and arg[1] in captures, "wrong HCR operand")
    for v in captures:
        require(rd.tokens.count(v) == 3, "nonlocal HCR use")
    return params, code


def depth(ops):
    """Only the sign relative to zero is observed, through GMP copies."""
    a, b = ops[0][1][2][0], ops[2][1][2][0]
    out = ops[4][1]
    require(a != b and all(t[0] == "ref" and re.fullmatch(r"zghz3\d+",t[1]) for t in (a,b))
            and tuple(ops) == (
                ("eval", ("call","RECREATE:sail_int",(a,))),
                ("eval", ("call","COPY:sail_int",(a,("var","zTSTATE.zdepth")))),
                ("eval", ("call","RECREATE:sail_int",(b,))),
                ("eval", ("call","CONVERT_OF:sail_int:mach_int",
                          (b,("call","INT64_C",(("lit","0"),))))),
                ("assign", out, ("call","gt",(("var",a[1]),("var",b[1]))),False)),
            "wrong transaction depth")
    return out


def undefined(code, i):
    """Require the whole transfer, including payload, source site and exit."""
    name = code[i][1]
    dst = ("ref", name)
    end = code[i+7][1]
    require(tuple(code[i:i+8]) == (
        ("declare", name, "struct:zexception"),
        ("eval", ("call", "CREATE:zexception", (dst,))),
        ("eval", ("call", "zError_Undefined", (dst,U))),
        ("eval", ("call", "COPY:zexception", (("var","current_exception"),("var",name)))),
        ("assign", PENDING, ("var","true"),False),
        ("eval", ("call","COPY:sail_string", (("var","throw_location"),
                  ("string",'"src/instrs64.sail:10431.8-10431.32"')))),
        ("eval", ("call", "KILL:zexception", (dst,))),
        ("jump", end)) and code[end] == ("return", U), "wrong Undefined propagation")


def pure(e, types, live):
    def sub(t):
        return pure(t, types, live)

    if e[0] == "var":
        if e[1] in CONSTS:
            return CONSTS[e[1]]
        require(e[1] in types, "unrecognized read "+e[1])
        live.add(e[1])
        return e[1]
    if e[0] in ("==", "!=", "&", ">>"):
        if e[0] == ">>":
            require(e[2][0:2] == ("call", "INT64_C"), "nonconstant shift")
        op = {"&":"&&&", ">>":">>>"}.get(e[0], e[0])
        return f"({sub(e[1])} {op} {sub(e[2])})"
    if e[0] == "not":
        return "(!"+sub(e[1])+")"
    require(e[0] == "call", "unexpected expression "+str(e))
    _, fn, args = e
    if fn in ("INT64_C","UINT64_C"):
        (arg,) = args
        require(arg[0] == "lit" and 0 <= int(arg[1],0) < 64, "integer literal")
        return f"({int(arg[1],0)} : Nat)"
    if fn == "safe_rshift":
        require(args[0] == ("var","UINT64_MAX") and len(args) == 2, "wrong mask")
        n = {("lit","63"):63, ("-",("lit","64"),("lit","2")):62}[args[1]]
        return f"((18446744073709551615 : Nat) >>> {n})"
    if fn in ("eq_zMBReqDomain", "zneq_anyzIEMBReqDomainz5zK"):
        a, b = args
        return sub(("==" if fn == "eq_zMBReqDomain" else "!=", a, b))
    (arg,) = args
    if fn == "not":
        return sub(("not",arg))
    if fn == "z_get_HCR_Type_BSU":
        require(arg[0] == "var" and types[arg[1]] == "Nat", "BSU projection")
        return sub(arg)
    raise ValueError("unrecognized pure call "+fn)


def project(name, raw):
    params, code = parse(name, raw)
    types = {PENDING: "Bool", **params}
    targets = {0}
    for op in code:
        if op[0] == "declare":
            v = op[1]
            require(v not in types and v not in CONSTS, "shadowed C local")
            types[v] = TYPES.get(op[2].replace(":", " "))
        if op[0] in ("test","jump"):
            targets.add(op[-1])

    # Retain the C numbering. Unreachable instructions after unconditional
    # transfers have no incoming edge and are never appended to their block.
    blocks = {}
    seen = Counter()
    for start in sorted(targets):
        body = []
        i = start
        while True:
            if i > start and i in targets:
                body.append(("jump", i))
                break
            op = code[i]
            seen[op[0]] += 1
            if op[0] == "declare" and op[2] == "struct:zexception":
                undefined(code, i)
                body.append(("undefined",))
                break
            if op[0] == "eval":
                require(not (targets & set(range(i+1, i+5))), "jump into GMP block")
                body.append(("assign",depth(code[i:i+5]),("positive",),False))
                i += 5
                continue
            if op[0] == "test":
                # The next instruction can stay in this block. Move its
                # false edge into a conditional continuation.
                body.append(op)
            elif op[0] in ("return","jump"):
                body.append(op)
                break
            else:
                require(op[0] in ("declare","assign"), "unknown C instruction")
                body.append(op)
            i += 1
        blocks[start] = body
    inputs, lines = {}, []
    for start, body in reversed(blocks.items()):
        live = set()

        def transfer(dst):
            live.update(inputs[dst])
            return " ".join([f"{name}_{dst}", "finish", *inputs[dst]])

        cont = None
        for op in reversed(body):
            kind = op[0]
            if kind == "return":
                result = pure(op[1], types, live)
                live.add(PENDING)
                cont = f"let _ : Unit := {result}; finish {PENDING}"
            elif kind == "undefined":
                cont = ".undefinedInstruction"
            elif kind == "jump":
                cont = transfer(op[1])
            elif kind == "test":
                cond = pure(op[1], types, live)
                cont = f"if {cond} then ({cont}) else {transfer(op[2])}"
            elif kind == "declare":
                require(op[1] not in live, "uninitialized C slot "+op[1])
            else:
                _, v, expr, _ = op
                require(v in types and v != PENDING and types[v], "external C assignment")
                used = v in live
                live.discard(v)
                if expr in OBSERVE:
                    cont = f"{OBSERVE[expr]} (fun {v} => {cont})"
                    continue
                if expr[:2] == ("call","z_get_HCRX_EL2_Type_FnXS"):
                    require(expr[2] == (("var","zHCRX_EL2"),), "wrong HCRX value")
                    cont = f"test .fnXS (fun bit => let {v} : Nat := if bit then 1 else 0; {cont})"
                    continue
                if expr[0] != "call":
                    fn, args = None, None
                else:
                    _, fn, args = expr
                if fn in ("zundefined_MBReqDomain", "zundefined_MBReqTypes", "zundefined_DSBAlias"):
                    require(not used and args == (U,), "use of undefined enum")
                    continue
                if types[v] != "Unit":
                    value = pure(expr, types, live)
                    cont = f"let {v} : {types[v]} := {value}; {cont}"
                    continue
                if used:
                    cont = f"let {v} := (); {cont}"
                if fn in BODIES:
                    values = " ".join(pure(a, types, live) for a in args)
                    live.add(PENDING)
                    cont = f"{fn} (fun {PENDING} => {cont}) {PENDING} {values}"
                elif fn in ("zDataMemoryBarrier","zDataSynchronizzationBarrier"):
                    is_dmb = fn == "zDataMemoryBarrier"
                    require(len(args) == (2 if is_dmb else 3), "barrier arity")
                    xs = " ".join(pure(a, types, live) for a in args)
                    cont = f"Tree.send .dmb {xs} false ({cont})" if is_dmb else f"Tree.send .dsb {xs} ({cont})"
                elif fn == "sail_assert":
                    pred, site = args
                    require(site == ("string",'"src/instrs32.sail:3029.20-3029.21"'), "wrong assertion")
                    cont = f"if {pure(pred,types,live)} then ({cont}) else .assertion"
                elif fn == "zFailTransaction":
                    require(args == (("var","zTMFailure_ERR"),("var","false")), "transaction arguments")
                    live.discard(PENDING)
                    cont = f"test .failureRaises (fun {PENDING} => {cont})"
                elif fn == "zUnreachable":
                    require(args == (U,), "unexpected unreachable")
                    cont = ".impossible"
                    live.clear()
                else:
                    cont = f"let _ : Unit := {pure(expr,types,live)}; {cont}"
        inputs[start] = sorted(live)
        bind = "".join(f" ({v} : {types[v]})" for v in inputs[start])
        lines.append(f"def {name}_{start} (finish : Bool → Tree){bind} : Tree :=\n  {cont}\n")
    require(set(inputs[0]) <= set(params) | {PENDING}, "unbound inputs")
    bind = "".join(f" ({v} : {t})" for v,t in params.items())
    lines.append(f"def {name} (finish : Bool → Tree) ({PENDING} : Bool){bind} : Tree :=\n"
                 f"  {name}_0 finish {' '.join(inputs[0])}\n")
    return "\n".join(lines), dict(instructions=len(code), blocks=len(blocks), visited=dict(seen))
