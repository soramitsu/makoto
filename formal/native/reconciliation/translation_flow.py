"""Read the Arm address-translation wrapper, retaining its ordered effects.

AArch64_FullTranslate, debug, granule protection and the context helpers
are external. The reader distinguishes early debug exceptions from faults
returned as data. It does not select output by the observed retail address.
"""
from itertools import product
import re

if __package__:
    from . import decode_syntax as syntax
    from .sail_preflight import check
else:
    import decode_syntax as syntax
    from sail_preflight import check


SAIL = "function AArch64_TranslateAddress (va, accdesc, aligned, size) = "
GENERATED = (r"void zAArch64_TranslateAddress\(struct zAddressDescriptor \*(zcbz3\d+), uint64_t zva, "
             r"struct zAccessDescriptor zaccdesc, bool zaligned, sail_int zsizze\)\n")


def parse(text, c):
    # This reader names only these field paths. No general pointer
    # dereference or alias expression is admitted.
    if c:
        head = re.match(GENERATED, text)
        check(head, "bad C translation signature")
        out = head[1]
        raw = text[head.end():]
        cell, = re.findall(r"\bzAArch64_FullTranslate\(&(zghz3\d+),", raw)
        for expr, field in (("(&((&"+cell+")->zfault))->zgpcf", "slot_gpc"),
                            ("(&"+cell+")->zfault", "slot_debug")):
            raw = raw.replace("&("+expr+")", "&"+field)
        raw = raw.replace("(*(&"+out+"))", "&out")
        raw = raw.replace(cell+".zfault.z", cell+".zfault_")
    else:
        check(text.startswith(SAIL), "bad Sail translation signature")
        raw = re.sub(r"//[^\n]*", "", text[len(SAIL):])
        raw = raw.replace("result.fault.gpcf.gpf", "result_fault_gpcf_gpf")
        raw = raw.replace("result.fault.", "result_fault_")
        raw = raw.replace("result.fault", "result_fault")
        raw = raw.replace("result.vaddress", "result_vaddress")
        cell = "result"
    reader = syntax.Reader(raw, c)
    reader.execution = False
    stmts = reader.block()
    check(reader.peek() == "<end>", "trailing translation statements")
    return cell, syntax.flatten(stmts)


MODES = ("ifetch", "spe", "dc", "data")
DEBUG = ("ok", "fault", "exception")


def cases():
    return product(MODES, (False, True), (False, True), (False, True), (False, True),
                   DEBUG, (False, True))


def execute(parsed, c, inputs):
    mode, before, after, rme, initial_fault, debug, denied = inputs
    cell, steps = parsed
    prefix = "z" if c else ""
    events = []
    fault, raised, protected = None, False, False
    constants = {"va": "address", "accdesc": "access", "aligned": "aligned", "size": "size",
                 "accdesc.el": "level", "accdesc.ss": "security", "accdesc.acctype": mode,
                 "AccessType_IFETCH": "ifetch", "AccessType_SPE": "spe", "AccessType_DC": "dc",
                 "SPECounterPosTranslationLatency": "latency", "Fault_GPCFOnOutput": "gpcf",
                 "GPCF_None": "none"}
    if c:
        constants = {"z"+k.replace(".", ".z").replace("size", "sizze"):v for k,v in constants.items()}
    constants.update(UNIT="unit", true=True, false=False)
    env = {}
    types = {}
    paths = {cell+".zfault_statuscode" if c else "result_fault_statuscode": ("gpcf","status"),
             cell+".zfault_paddress" if c else "result_fault_paddress": ("physical","physical"),
             cell+".zvaddress" if c else "result_vaddress": ("address","virtual")}
    gpf = "blocked" if denied else "none"

    def lookup(key):
        if key == prefix+"SPESampleInFlight":
            return after if "walk" in events else before
        if key == "have_exception" and c:
            return raised
        if key == "result_fault_gpcf_gpf" and not c:
            check(protected, "premature gpcf")
            return gpf
        if key in constants:
            return constants[key]
        if "." in key:
            obj, field = key.split(".")
            base = lookup(obj)
            if base == "gpc":
                check(protected, "GPCF read before protection")
            value = {("descriptor", "paddress"): "physical", ("descriptor", "fault"): "fault",
                     ("fault", "gpcf"): "gpc", ("gpc", "gpf"): gpf,
                     ("access", "ss"): "security", ("access", "el"): "level"}.get(
                         (base, field.removeprefix(prefix)))
        else:
            value = env.get(key)
        check(value is not None, "unresolved read "+key)
        return value

    def store(key, val):
        nonlocal fault, protected
        if val in ("debug", "granule", "descriptor"):
            expected = {"debug": "slot_debug" if c else "result_fault",
                        "granule": "slot_gpc" if c else "result_fault_gpcf",
                        "descriptor": cell}
            check(expected[val] == key, "discarded or redirected "+val+" result")
            if val != "descriptor":
                check(env.get(cell) == "descriptor", "missing address descriptor")
                if val == "debug":
                    if not raised:
                        fault = debug == "fault"
                else:
                    protected = True
                return
            fault = initial_fault
        if key in paths:
            want, event = paths[key]
            check(want == val and env.get(cell) == "descriptor", "wrong "+event+" field")
            check(event == "virtual" or protected, "update before protection")
            events.append(event)
            if event == "status":
                fault = True
            return
        if not c and key in ("result_fault", "result_fault_gpcf"):
            raise ValueError("wrong record write")
        check(key not in constants and (not c or key in env), "unbound assignment "+key)
        if types.get(key) == "bool":
            check(type(val) is bool, "non-Boolean guard")
        env[key] = val

    def invoke(fn, args):
        nonlocal fault, raised
        if c and fn.startswith("z") and fn != "zero_extend":
            fn = fn[1:]
        if fn in ("eq_zAccessType", "neq_anyzIEAccessTypez5zK", "neq_anyzIEGPCFz5zK"):
            a,b = args
            return (a == b) == fn.startswith("eq_")
        if fn in ("not", "not_bool"):
            val, = args
            check(type(val) is bool, "invalid negation")
            return not val
        if fn in ("INT64_C", "UINT64_C"):
            val, = args
            return val
        if fn == "__IMPDEF_boolean" and args == ('"GPC Fault on DC operations"',):
            return True
        if fn == "HaveRME" and args == (("unit",) if c else ()):
            return rme
        if fn == "IsFault" and args == ("descriptor",):
            check(fault is not None, "fault tested before walk")
            return fault
        if fn in ("SPEStartCounter", "SPEStopCounter") and args == ("latency",):
            events.append("counterStart" if fn == "SPEStartCounter" else "counterStop")
            return "unit"
        if fn == "TranslationRegime" and args == ("level",):
            events.append("regime")
            return "regime"
        if fn in ("start_translation", "end_translation"):
            check(args == (("info",) if fn == "start_translation" else ("descriptor",)), "bad notification")
            events.append("start" if fn == "start_translation" else "finish")
            return "unit"
        if fn == "return" and args == ("descriptor",):
            events.append("publish")
            return "unit"
        if fn == "ZeroExtend" and args == ("address",64):
            return "address"
        if fn == "CONVERT_OF:fbits:lbits" and args == ("address",True):
            return "address"
        if fn == "CONVERT_OF:sail_int:mach_int" and args[1:] in ((64,), ("latency",)):
            store(args[0], args[1])
            return "unit"
        if fn in ("CONVERT_OF:lbits:fbits", "zero_extend"):
            check(args[1:] == (("address",64,True) if fn.startswith("CONVERT") else ("address",64)),
                  "wrong extension width or operand")
            store(args[0], "address")
            return "unit"
        if fn.startswith("RECREATE:"):
            key, = args
            check(re.fullmatch(r"zghz3\d+", key) and key not in env, "bad translation scratch")
            env[key] = None
            types[key] = fn.split(":")[1]
            return "unit"
        if fn.startswith("COPY:"):
            key, value = args
            ty = fn.split(":")[1]
            if key == "out":
                check(value == "descriptor" and ty == "zAddressDescriptor", "wrong result copy")
                events.append("publish")
            else:
                check(types[key] == ty and (ty,value) in (("zFaultRecord","fault"),
                      ("zGPCFRecord","gpc")), "wrong field copy")
                store(key, value)
            return "unit"
        dst, xs = (args[0], args[1:]) if c else (None, args)
        if fn == "AArch64_GetTranslationStartInfo" and xs == ("regime","security","access","address","size"):
            events.append("info")
            value = "info"
        elif fn == "AArch64_FullTranslate" and xs == ("address","access","aligned"):
            if c:
                check(dst == cell and types[cell] == "zAddressDescriptor", "wrong walk output")
            events.append("walk")
            value = "descriptor"
        elif fn == "AArch64_CheckDebug" and xs == ("address","access","size"):
            check(not c or dst == "slot_debug", "wrong debug output")
            events.append("debug")
            raised = debug == "exception"
            if raised:
                events.append("trap")
            if c:
                store(dst, "debug")
                return "unit"
            return "debug"
        elif fn == "GranuleProtectionCheck" and xs == ("descriptor","access"):
            check(not c or dst == "slot_gpc", "wrong gpc output")
            events.append("protect")
            if c:
                store(dst, "granule")
                return "unit"
            return "granule"
        else:
            raise ValueError(f"unhandled {fn}{args}")
        if c:
            store(dst, value)
            return "unit"
        return value

    def expr(node):
        op, *args = node
        if op == "lit":
            return int(args[0], 0)
        if op in ("string", "ref"):
            return args[0]
        if op == "var":
            return lookup(args[0])
        if op == "call":
            return invoke(args[0], tuple(expr(x) for x in args[1]))
        if op in ("==", "!="):
            return (expr(args[0]) == expr(args[1])) == (op == "==")
        if op in ("&", "|"):
            left = expr(args[0])
            check(type(left) is bool, "invalid Boolean connective")
            return left if left == (op == "|") else expr(args[1])
        raise ValueError("unexpected expression "+op)

    pc = 0
    while pc < len(steps):
        op, *args = steps[pc]
        pc += 1
        if op == "declare":
            name, ty = args
            check(name not in constants and name not in env, "shadowed temporary")
            env[name] = None
            types[name] = ty
        elif op == "assign":
            store(args[0], expr(args[1]))
        elif op == "eval":
            val = expr(args[0])
            check(val in ("unit", 0), "unused value")
        elif op in ("jump", "test"):
            check(pc <= args[-1] <= len(steps), "nonforward address control")
            if op == "test":
                decision = expr(args[0])
                check(type(decision) is bool, "non-Boolean test")
                if decision:
                    continue
            pc = args[-1]
        else:
            raise ValueError("unexpected statement "+op)
        if not c and (raised or events[-1:] == ["publish"]):
            break
    check(events and events[-1] == ("trap" if raised else "publish"), "incorrect exit")
    return tuple(events)


def observe(body, c):
    parsed = parse(body, c)
    return [execute(parsed, c, cfg) for cfg in cases()]


EVENTS = ("counterStart", "regime", "info", "start", "walk", "debug", "trap", "protect",
          "status", "physical", "counterStop", "virtual", "finish", "publish")
NAMES = ("earlier", "snapshot", "current", "output")


def witness(data):
    # Intern by exact row contents, while retaining the index of every
    # observation and the separate tables even when both readings agree.
    labels = {}
    lines = ["import AddressFlow", "namespace NiuePay.AddressInstances", "open AddressFlow",
             "set_option autoImplicit false", "set_option maxRecDepth 65536",
             "set_option maxHeartbeats 100000000"]
    for i,name in enumerate(NAMES):
        rows = data[name]
        check(len(rows) == 384, "incomplete address coverage")
        names = []
        for values in rows:
            key = tuple(values)
            check(0 < len(key) <= 18 and set(key) <= set(EVENTS), "invalid address operation")
            if key not in labels:
                label = "trace"+str(len(labels))
                labels[key] = label
                lines.append(f"def {label} : Trace := [."+ ",.".join(key)+"]")
            names.append(labels[key])
        lines.append("def "+name+" : Table := #[\n  "+",\n  ".join(
                     ",".join(names[j:j+16]) for j in range(0,len(names),16))+"]")
        flag = "true" if i >= 2 else "false"
        lines += [f"theorem {name}Ok : Covers {name} {flag} := by decide +kernel",
                  f"#print axioms {name}Ok"]
    lines.append(CONSEQUENCES)
    return "\n".join(lines)


CONSEQUENCES = """
variable {α : Type}

theorem matched (f : α → Event → Option α) (s : α) (q : Query) :
    play f s earlier q = play f s snapshot q ∧ play f s current q = play f s output q :=
  ⟨corresponding earlierOk snapshotOk f s q,corresponding currentOk outputOk f s q⟩

theorem cross (f : α → Event → Option α)
    (idle : ∀ e, added e = true → ∀ x, f x e = some x) (s : α) (q : Query) :
    play f s output q = play f s snapshot q :=
  stable snapshotOk outputOk f idle s q

theorem boundary (q : Query) :
    ∃ es, output[index q]? = some es ∧ Exits es := AddressFlow.exit outputOk q

/-- A context observer distinguishes the two C emissions, even if it
ignores the actual translation. -/
theorem distinguish :
    let f := fun n e => some (if added e then n+1 else n)
    let q : Query := ⟨0,false,false,false,false,0,false⟩
    play f 0 output q = some 4 ∧ play f 0 snapshot q = some 0 := by decide +kernel

#print axioms matched
#print axioms cross
#print axioms boundary
#print axioms distinguish
end NiuePay.AddressInstances
"""


def controls(src, target, reference):
    check(observe(src, False) == reference and observe(target, True) == reference,
          "nonmatching baseline for mutation controls")
    result = {}
    for name, text, c, old, new in [
        ("discard-debug", src, False, "result.fault = AArch64_CheckDebug(",
         "let ignored = AArch64_CheckDebug("),
        ("discard-granule", src, False, "result.fault.gpcf = GranuleProtectionCheck(",
         "let ignored = GranuleProtectionCheck("),
        ("early-fault", src, False, "result.fault.statuscode = Fault_GPCFOnOutput;",
         "result.fault.statuscode = Fault_None;"),
        ("granule-before-debug", src, False, "accdesc.acctype != AccessType_IFETCH then",
         "accdesc.acctype == AccessType_IFETCH then"),
        ("missing-start", src, False, "start_translation(tsi);", "() ;"),
        ("missing-finish", src, False, "end_translation(result);", "() ;"),
        ("wrong-address", target, True, ", zva, zaccdesc, zaligned);", ", zaligned, zaccdesc, zva);"),
        ("exception", target, True, "if (have_exception)", "if (false)"),
        ("zero-extend", target, True, "INT64_C(64)", "INT64_C(32)"),
        ("counter", target, True, "zSPEStopCounter(", "zSPEStartCounter("),
    ]:
        check(old in text, "missing translation control "+name)
        try:
            rows = observe(text.replace(old, new, 1), c)
        except ValueError:
            result[name] = "rejected"
        else:
            changed = sum(a != b for a,b in zip(rows,reference,strict=True))
            check(changed, "ineffective translation control "+name)
            result[name] = changed
    return result


def project(old_source, new_source, snapshot, current):
    def source(base):
        found, = re.findall(r"^function AArch64_TranslateAddress .*?^}", base, re.M | re.S)
        return found

    def generated(model):
        i = model.index(b"\nvoid zAArch64_TranslateAddress(struct zAddressDescriptor *zcbz3")+1
        return model[i:model.index(b"\n}",i)+2].decode("ascii")

    old, new = source(old_source), source(new_source)
    a,b = generated(snapshot), generated(current)
    readings = {k:observe(x,c) for k,(x,c) in zip(NAMES, ((old,False),(a,True),
                            (new,False),(b,True)), strict=True)}
    check(readings["earlier"] == readings["snapshot"], "different historical address effects")
    check(readings["current"] == readings["output"], "different new address effects")
    readings["controls"] = controls(new, b, readings["current"])
    return readings
