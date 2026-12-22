"""Read the T16 conditional-branch gate and both actual condition predicates."""
import re
from dataclasses import asdict

import dispatch_c
import dispatch_source
from decode_syntax import flatten, require
from top_control import PROCS, Trees, lower, source
from top_reader import ControlReader

BRANCH = "decode_aarch32_instrs_B_T1enc_A_txt"
EXECUTE = "execute_aarch32_instrs_B_Op_A_txt"
WRAPPERS = ("__DefaultCond", "__SetThisInstrDetails")
C_NAMES = (*WRAPPERS, "__InstructionExecute", "__DecodeT16", "ConditionHolds",
           "ConditionPassed", "InITBlock", BRANCH, EXECUTE)


def compact(text):
    return re.sub(r"\s+", "", text)


def source_gate(fetch, base, instr):
    require(compact(source(fetch, "AArch32_CurrentCond")) ==
            "functionAArch32_CurrentCond()={return(__currentCond)}", "Sail current condition")
    require(compact(source(base, "ConditionPassed")) ==
            "functionConditionPassed()={return(ConditionHolds(AArch32_CurrentCond()))}",
            "Sail condition source")
    require(compact(source(base, "InITBlock")) ==
            "functionInITBlock()={ifCurrentInstrSet()==InstrSet_T32then"
            "{return(PSTATE.IT[3..0]!=0b0000)}else{return(false)}}", "Sail IT test")
    require(compact(source(instr, BRANCH)) == "function"+BRANCH+"(cond,imm8)={"
            "ifConditionPassed()then{assert(cond!=0b1111);"
            'ifcond==0b1110then{throw(Error_See("UDF"))};'
            'ifcond==0b1111then{throw(Error_See("SVC"))};'
            "letimm32:bits(32)=SignExtend(imm8@0b0,32);"
            "ifInITBlock()then{throw(Error_Unpredictable())};"+EXECUTE+"(imm32)};()}",
            "Sail branch gate")
    require(compact(source(instr, EXECUTE)) == "function"+EXECUTE+"imm32={"
            "BranchWritePC(PC_read__1()+imm32,BranchType_DIR)}", "Sail branch target")
    conditions = compact(source(base, "ConditionHolds"))
    head = "functionConditionHoldscond={result:bool=undefined;matchcond[3..1]{"
    tail = ("};if[cond[0]]==0b1&cond!=0b1111then{result=not_bool(result)};"
            "return(result)}")
    require(conditions.startswith(head) and conditions.endswith(tail), "Sail flag gate")
    arms = {}
    for arm in conditions[len(head):-len(tail)].split(","):
        m = re.fullmatch(r"0b([01]{3})=>\{result=(.+)\}", arm)
        require(m and int(m[1], 2) not in arms, "Sail condition arm")
        arms[int(m[1], 2)] = m[2]
    require(len(arms) == 8, "Sail condition coverage")

    def predicate(flags, cond):
        def atom(code):
            if code == "true":
                return True
            k = re.fullmatch(r"PSTATE\.([NZCV])==(?:0b([01])|PSTATE\.([NZCV]))", code)
            require(k, "Sail flag test " + code)
            other = int(k[2]) if k[2] else flags[k[3]]
            return flags[k[1]] == other

        raw = all(atom(code) for code in arms[cond >> 1].split("&"))
        return bool(raw ^ (cond & 1 and cond != 15))
    return predicate


def dispatch(instr, emitted):
    rows = [dispatch_source.clause("src/instrs32.sail", instr, m)[1]
            for m in dispatch_source.HEAD.finditer(instr) if m[1] == "T16"]
    c, _ = dispatch_c.Reader("T16", emitted.encode()).read()
    require(len(rows) == len(c) == 85, "T16 dispatch size")

    def read(word, table, generated):
        def get(a, b, *rest):
            if a == b == 0:
                return word
            lo, width = (b, 64-a) if generated else (a, b)
            return (word >> lo) & ((1 << width)-1)

        for rule in table:
            if not all(get(*t) == t[2] for t in rule.need):
                continue
            if any(get(*t) == t[2] for t in rule.avoid) or (rule.nested and word & 24 == 24):
                continue
            require(rule.tag > -1 and not rule.invalid, "unexpected branch dispatch")
            return (rule.tag, rule.target, *(get(*x) for x in rule.fields))
        raise ValueError("missing branch dispatch")

    for word in range(0xd000, 0xde00):
        expected = (2852, "z"+BRANCH, (word >> 8) & 15, word & 255)
        require(read(word, rows, False) == read(word, c, True) == expected, "branch extraction")
    return {key: [asdict(r) for r in values if r.tag == 2852]
            for key, values in (("sail", rows), ("c", c))}


def parse(name, text, result, kinds):
    rd = ControlReader(text, True)
    actual, name_c, params = rd.c_head()
    require(actual == result and name_c == "z"+name and tuple(t for t, _ in params) == kinds,
            "predicate ABI")
    code = flatten(rd.block())
    require(rd.peek() == "<end>" and all(op[0] != "jump" or op[1] > i
                                        for i, op in enumerate(code)), "forward procedure")
    return code, tuple(x for _, x in params)


def execute(body, globals_, *args, functions=None):
    """Evaluate one acyclic C path. Unmodeled calls or stores reject."""
    code, params = body
    require(len(params) == len(args), "procedure arity")
    env = {"true": 1, "false": 0, "UNIT": 0, "UINT64_MAX": 2**64-1,
           **globals_, **dict(zip(params, args))}
    locals_ = set()
    events = []

    def read(t):
        kind = t[0]
        if kind == "var":
            require(env.get(t[1]) is not None, "unbound read " + t[1])
            return env[t[1]]
        if kind == "lit":
            return int(t[1], 0)
        if kind == "string":
            return t[1]
        if kind == "not":
            return int(not read(t[1]))
        if kind == "call":
            name = t[1]
            xs = tuple(map(read, t[2]))
            if name in ("UINT64_C", "INT64_C"):
                x, = xs
                return x
            if name == "not":
                x, = xs
                return int(not x)
            if name == "safe_rshift":
                x, n = xs
                return x >> n
            if name == "update_fbits":
                x, n, bit = xs
                require(bit in (0,1), "bit")
                return (x & ~(1 << n)) | (bit << n)
            if name == "CONVERT_OF:fbits:lbits":
                (bits, width), direction = xs
                require(direction == 1 and width == 32, "bit conversion")
                return bits
            if name == "sail_assert":
                check, msg = xs
                require(check == 1 and isinstance(msg, str), "branch assertion")
                return 0
            require(functions and name in functions, "unavailable call " + name)
            events.append((name, xs))
            return functions[name](*xs)
        a, b = map(read, t[1:])
        if kind == "==":
            return int(a == b)
        if kind == "!=":
            return int(a != b)
        if kind in ("<<", ">>"):
            require(0 <= b < 64, "shift")
            return (a << b) if kind == "<<" else (a >> b)
        if kind == "&":
            return a & b
        if kind == "|":
            return a | b
        if kind == "-":
            return a - b
        if kind == "+":
            return a + b
        raise ValueError("unsupported expression " + kind)

    i = 0
    while i < len(code):
        op = code[i]
        i += 1
        if op[0] == "jump":
            i = op[1]
        elif op[0] == "test":
            if not read(op[1]):
                i = op[2]
        elif op[0] == "declare":
            require(op[1] not in env, "variable shadow")
            locals_.add(op[1])
            env[op[1]] = None
        elif op[0] == "assign":
            require(op[1] in locals_, "external mutation")
            env[op[1]] = read(op[2])
        elif op[0] == "eval":
            _, name, fields = op[1]
            require(fields[0][0] == "ref", "runtime output")
            dst = fields[0][1]
            xs = tuple(map(read, fields[1:]))
            if name in ("RECREATE:lbits", "RECREATE:sail_int"):
                require(not xs and re.fullmatch(r"zghz3\d+", dst), "scratch")
                env[dst] = None
                continue
            require(dst in env and re.fullmatch(r"zghz3\d+", dst), "runtime scratch")
            if name == "CONVERT_OF:lbits:fbits":
                bits, width, direction = xs
                require(width == 9 and direction == 1 and 0 <= bits < 512, "branch immediate")
                env[dst] = bits, width
            elif name == "CONVERT_OF:sail_int:mach_int":
                env[dst], = xs
            elif name == "sign_extend":
                (bits, width), target = xs
                require(width == 9 and target == 32, "sign extension")
                value = bits - 512 if bits >= 256 else bits
                env[dst] = value % 2**target, target
            else:
                raise ValueError("unknown runtime call " + name)
        elif op[0] == "return":
            return read(op[1]), events
        else:
            raise ValueError("unsupported statement " + str(op))
    raise ValueError("unexpected fallthrough")


def values(fetch, base, instr, c):
    predicate = source_gate(fetch, base, instr)
    bit = "uint64_t"
    holds = parse("ConditionHolds", c["ConditionHolds"], "bool", (bit,))
    passed = parse("ConditionPassed", c["ConditionPassed"], "bool", ("unit",))
    it = parse("InITBlock", c["InITBlock"], "bool", ("unit",))
    gate = parse(BRANCH, c[BRANCH], "unit", (bit, bit))
    transfer = parse(EXECUTE, c[EXECUTE], "unit", (bit,))
    state = {"zInstrSet_T32": 1, "zPSTATE.zIT": 0}
    for t in (0,1):
        result, actions = execute(it, state, 0, functions={
            "zCurrentInstrSet": lambda _: t, "eq_zInstrSet": lambda a, b: int(a == b)})
        require(result == 0 and actions[0] == ("zCurrentInstrSet", (0,)), "IT=0")
    tables = {"sail": [], "c": []}
    for flags in range(16):
        ps = {k: (flags >> (3-i)) & 1 for i, k in enumerate("NZCV")}
        table = [int(predicate(ps, cnd)) for cnd in range(16)]
        regs = {"zPSTATE.z"+k: v for k, v in ps.items()}
        row = []
        for cnd in range(16):
            check = lambda n: execute(holds, regs, n)[0]
            result, calls = execute(passed, {"z__currentCond": cnd}, 0,
                                    functions={"zConditionHolds": check})
            require(calls == [("zConditionHolds", (cnd,))] and result == table[cnd],
                    "wrong condition lookup")
            row.append(result)
        tables["sail"].append(table)
        tables["c"].append(row)
    for imm in range(256):
        offset = (imm * 2 if imm < 128 else imm * 2 - 512) % 2**32
        result, calls = execute(transfer, {"zBranchType_DIR": 5}, offset, functions={
            "zPC_read__1": lambda _: 4100, "zBranchWritePC": lambda target, kind: 0})
        require(result == 0 and calls == [("zPC_read__1", (0,)),
                ("zBranchWritePC", ((4100+offset) % 2**32, 5))], "branch write arguments")
        for code in range(14):
            for taken in (0, 1):
                result, actions = execute(gate, {}, code, imm, functions={
                    "zConditionPassed": lambda _: taken, "zInITBlock": lambda _: 0,
                    "z"+EXECUTE: lambda _: 0})
                expected = [("zConditionPassed", (0,))]
                if taken:
                    expected += [("zInITBlock", (0,)), ("z"+EXECUTE, (offset,))]
                require(actions == expected and result == 0, "unexpected B T1 decision")
    return tables


def links(tree):
    """Check the fetch tuple and the actual call order in the instruction wrapper."""
    seen = set()

    def walk(t, n=0, fetched=None):
        tag = t[0]
        if tag == "call":
            _, name, args, yes, no = t
            if name == "__DefaultCond":
                enc = ("answer", fetched, 0)
                ins = ("answer", fetched, 1)
                require(fetched is not None and args == (enc,), "condition encoding")
                require(yes[:3] == ("call", "__SetThisInstrDetails", (enc, ins, ("answer", n, 0))),
                        "condition setter")
                pre = yes[3]
                require(pre[:3] == ("call", "SPEPreExecution", ())
                        and pre[3][:3] == ("call", "__DecodeExecute", (enc, ins)), "decode edge")
                seen.add((fetched, n))
            walk(yes, n+1, n if name == "__FetchInstr" else fetched)
            walk(no, n, fetched)
        elif tag == "test":
            walk(t[2], n, fetched)
            walk(t[3], n, fetched)
        elif tag in ("reset", "write", "advance", "unmatched", "discard"):
            walk(t[-1], n, fetched)

    walk(tree)
    require(seen == {(3,6), (6,9)}, "instruction detail paths")
    return sorted(seen)


def setup(fetch, c):
    lines = ["import TopControl", "namespace NiuePay.TopControl.ThumbGate",
             "set_option autoImplicit false", ""]
    records = {}
    for name, emitted in (("fromSail", False), ("fromC", True)):
        dag = Trees()
        roots = {}
        for symbol in (*WRAPPERS, "__InstructionExecute"):
            text = c[symbol] if emitted else source(fetch, symbol)
            tree, _ = lower(symbol, text, emitted)
            if symbol == "__InstructionExecute":
                records[name] = links(tree)
            else:
                roots[PROCS[symbol]] = dag.intern(tree)
        scope = name + "Trees"
        lines.append("namespace " + scope)
        lines.extend(f"def n{i} : Tree := {dag.render(x)}" for i,x in enumerate(dag.nodes))
        lines.extend(["end " + scope, "", "def " + name + " : Program"])
        lines.extend(f"  | .{k} => {scope}.n{index}" for k,index in roots.items())
        lines.extend(["  | _ => .outside .total", ""])
    return "\n".join([*lines,"end NiuePay.TopControl.ThumbGate",""]), records

