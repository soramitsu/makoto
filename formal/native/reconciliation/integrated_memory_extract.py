"""Symbolically evaluate the straight-line generated MOPS Prologue fragments.

The result is a Lean expression over the values read at handler entry. This
restricted reader assumes value semantics of the checked Sail primitives,
normal scratch allocation, and synchronous alignment abort. It fails closed
on an unhandled statement or expression.
"""
import re

from execution_dimensions import check
from operand_proofs import digest


def value(text,env):
    if text in ("true","false","UNIT"):
        return text
    if text in env:
        return env[text]
    if m:=re.fullmatch(r"UINT64_C\((0[xb][0-9A-F]+|[01])\)",text):
        return str(int(m[1],0))
    if m:=re.fullmatch(r"\((\w+) (==|!=|>|<) (.+)\)",text):
        a,b = env[m[1]],value(m[3],env)
        expr = f"({a} {m[2]} {b})"
        return "decide "+expr if m[2] in "<>" else expr
    if m:=re.fullmatch(r"not\((\w+)\)",text):
        b = env[m[1]]
        if b.endswith(" == 0)"):
            return b[:-6]+" != 0)"
        return "(!"+b+")"
    if m:=re.fullmatch(r"\(safe_rshift\(UINT64_MAX, 64 - (56|9)\) & "
                       r"\((\w+) >> INT64_C\((0|55)\)\)\)",text):
        x = env[m[2]]
        if (m[1],m[3])==("56","0"):
            return "(low "+x+")"
        check((m[1],m[3])==("9","55"),"size field")
        return "(("+x+" >>> 55) &&& 511)"
    if m:=re.fullmatch(r"\(UINT64_C\(1\) & \((\w+) >> INT64_C\(63\)\)\)",text):
        return "(("+env[m[1]]+" >>> 63) &&& 1)"
    if m:=re.fullmatch(r"update_fbits\((\w+), INT64_C\(0\), (\w+)\)",text):
        check(env[m[1]]=="0" and env[m[2]].endswith(" >>> 63) &&& 1)"),"bit update")
        return env[m[2]]
    if m:=re.fullmatch(r"\(\((\w+|UINT64_C\(0x0000000000000000\)) ([+-]) (\w+)\) "
                       r"& UINT64_C\(0x(F{14}|F{16})\)\)",text):
        expr = f"({value(m[1],env)} {m[2]} {env[m[3]]})"
        return "(low "+expr+")" if len(m[4])==14 else expr
    if m:=re.fullmatch(r"CONVERT_OF\(mach_int, sail_int\)\((\w+)\)",text):
        check(env[m[1]].startswith("(low "),"signed conversion overflow")
        return env[m[1]]
    if m:=re.fullmatch(r"zIsAligned__1\((\w+), (\w+)\)",text):
        check(env[m[2]]=="16","alignment granule")
        return "(("+env[m[1]]+" &&& 15) == 0)"
    if text=="zMemCpyDirectionChoice(zfromaddress, ztoaddress, zcpysizze)":
        return "false"
    raise ValueError("unsupported value "+text)


def transfer(text,env):
    if re.fullmatch(r"(uint64_t|int64_t|fbits|bool|unit) \w+",text):
        return
    if m:=re.fullmatch(r"RECREATE\((lbits|sail_int|zFaultRecord)\)\(&(\w+)\)",text):
        env.pop(m[2],None)
    elif m:=re.fullmatch(r"CONVERT_OF\(lbits, fbits\)\(&(\w+), (\w+), UINT64_C\((56|64)\) , true\)",text):
        v = env[m[2]]
        check(m[3]=="64" or v.startswith("(low "),"changed unsigned conversion")
        env[m[1]] = v
    elif m:=re.fullmatch(r"sail_unsigned\(&(\w+), (\w+)\)",text):
        env[m[1]] = env[m[2]]
    elif m:=re.fullmatch(r"CONVERT_OF\(sail_int, mach_int\)\(&(\w+), zTAG_GRANULE\)",text):
        env[m[1]] = "16"
    elif m:=re.fullmatch(r"zAlignmentFault\(&(\w+), \w+\)",text):
        env[m[1]] = "alignment"
    elif m:=re.fullmatch(r"\w+ = zAArch64_Abort\(ztoaddress, (\w+)\)",text):
        check(env[m[1]]=="alignment" and env["ztoaddress"]=="d","unexpected abort")
        env["abort"] = "true"
    elif m:=re.fullmatch(r"(\w+) = (.+)",text):
        env[m[1]] = value(m[2],env)
    else:
        raise ValueError("unsupported statement "+text)


def join(cond,yes,no):
    if yes==no:
        return yes
    if yes=="true" and no=="false":
        return cond
    if no=="false" and yes.startswith(("decide ","((")):
        return f"({cond} && {yes})"
    return f"(if {cond} then {yes} else {no})"


def evaluate(code,env,step,merge):
    items = [v.strip() for v in re.split("([{};])",code) if v.strip()]
    pos = 0

    def take():
        nonlocal pos
        tok = items[pos]
        pos += 1
        return tok

    def branch(env,path):
        while pos<len(items):
            head = take()
            if head=="}":
                return
            if head=="{":
                branch(env,path)
            elif m:=re.fullmatch(r"if \((\w+)\)",head):
                cond = env[m[1]]
                yes,no = dict(env),dict(env)
                check(take()=="{","expected true branch")
                branch(yes,path+[cond])
                check(take()=="else" and take()=="{","expected false branch")
                branch(no,path+["(!"+cond+")"])
                for name in sorted(yes.keys()&no.keys()):
                    a,b = yes[name],no[name]
                    env[name] = merge(name,cond,a,b)
            else:
                check(take()==";","expected assignment terminator")
                step(head,env,path)

    branch(env,[])
    check(pos==len(items),"incomplete evaluation")


def extract(kind,body):
    size = "zcpysizze" if kind.startswith("cpy") else "zsetsizze"
    bounds = list(re.finditer(r"(\w+) = eq_zMOPSStage\(zstage, zMOPSStage_Prologue\);\s+"
                              r"unit \w+;\s+if \(\1\) \{",body))
    check(len(bounds)==2,"prologue branch count")
    start = bounds[0].end()
    choice = ("zstagecpysizze = zCPYPreSizzeChoice(ztoaddress, zfromaddress, zcpysizze);"
              if kind.startswith("cpy") else "zstagesetsizze = zSETPreSizzeChoice(ztoaddress, zsetsizze, zis_setg);")
    stop = body.index(choice,start)
    block = body[start:stop].rstrip()
    check(block.endswith("{"),"pre-size boundary")
    code = block[:-1]
    code,count = re.subn(r"(zAArch64_Abort\(ztoaddress, \w+\);)\s+"
                         r"if \(have_exception\) \{  goto end_block_exception_\d+;  \}",r"\1",code)
    check(count==code.count("zAArch64_Abort")==2*(kind=="setg"),"abort cleanup")
    lets = []
    def merge(name,cond,a,b):
        out = join(cond,a,b)
        if a!=b and ((name==size and b=="size" and a.isdecimal()) or
                     (name=="zforward" and a=="true" and b=="false")):
            binder = "n" if name==size else "f"
            lets.append(f"  let {binder} := {out}")
            out = binder
        return out
    env = {size:"size","ztoaddress":"d","zfromaddress":"s","zsupports_option_a":"a","abort":"false"}
    evaluate(code,env,lambda head,e,_: transfer(head,e),merge)
    check(len(lets)==1+(kind=="cpy"),"incomplete fragment "+kind)
    result = [env[x] for x in ("ztoaddress","zfromaddress",size,"znzzcv")]
    abort = env["abort"]
    return dict(kind=kind,code=digest(block.encode()),bindings=lets,result=result,abort=abort)


def source(kind,body):
    """Recognise the complete corresponding Sail setup, including branch order."""
    copy = kind.startswith("cpy")
    n = "cpysize" if copy else "setsize"
    choice = ("stagecpysize = CPYPreSizeChoice(toaddress, fromaddress, cpysize);"
              if copy else "stagesetsize = SETPreSizeChoice(toaddress, setsize, is_setg);")
    start = body.index("if stage == MOPSStage_Prologue then {")
    stop = body.index(choice,start)
    fragment = body[start:stop]
    condition = (f"{n}[63 .. 55] != 0b000000000" if kind=="cpy" else f"[{n}[63]] == 0b1")
    m = re.search(rf"{n} = (0x[A-F0-9]{{16}})",fragment)
    check(m,"missing saturation")
    expected = "if stage == MOPSStage_Prologue then { if "+condition+" then { "+n+" = "+m[1]+" }; "
    if kind=="cpy":
        expected += """forward : bool = undefined;
          if UInt(fromaddress[55 .. 0]) > UInt(toaddress[55 .. 0]) &
            UInt(fromaddress[55 .. 0]) < UInt(toaddress[55 .. 0] + cpysize[55 .. 0]) then {
            forward = true
          } else if UInt(fromaddress[55 .. 0]) < UInt(toaddress[55 .. 0]) &
            UInt(fromaddress[55 .. 0] + cpysize[55 .. 0]) > UInt(toaddress[55 .. 0]) then {
            forward = false
          } else {
            forward = MemCpyDirectionChoice(fromaddress, toaddress, cpysize)
          }; """
    if kind=="setg":
        expected += """if setsize != Zeros(64) & not_bool(IsAligned__1(toaddress, TAG_GRANULE)) then {
            AArch64_Abort(toaddress, AlignmentFault(accdesc))
          };
          if not_bool(IsAligned__1(setsize, TAG_GRANULE)) then {
            AArch64_Abort(toaddress, AlignmentFault(accdesc))
          }; """
    add = f"toaddress = toaddress + {n}; "
    if copy:
        add += f"fromaddress = fromaddress + {n}; "
    step = add+f"{n} = Zeros(64) - {n}"
    reverse = "nzcv = 0b0010"
    if kind=="cpy":
        step = "if forward then { "+step+" }; ()"
        reverse = "if not_bool(forward) then { "+add+"nzcv = 0b1010 } else { "+reverse+" }"
    expected += "if supports_option_a then { nzcv = 0b0000; "+step+" } else { "+reverse+" };"
    check(fragment.split()==expected.split(),"unmatched Sail prologue "+kind)
    limit = int(m[1],16)
    check(limit==(1<<(55 if kind=="cpy" else 63))-(16 if kind=="setg" else 1),"saturation choice")
    return dict(code=digest(fragment.encode()),limit=limit)


def lean(items):
    out = ["import IntegratedMemorySetup","namespace NiuePay.IntegratedMemory",
           "set_option autoImplicit false","set_option maxHeartbeats 1000000"]
    claims = []
    for item in items:
        name = item["kind"]
        head = name.capitalize()
        args = "(a : Bool) (d s size : BitVec 64)"
        out += [f"def gen{head} {args} : Option Writeback :=",*item["bindings"]]
        if item["abort"]!="false":
            out.append("  if "+item["abort"]+" then none else")
        out.append("  some ⟨"+",\n    ".join(item["result"])+"⟩")
        out += [f"theorem extracted{head} {args} :",
                f"    gen{head} a d s size = prologue ⟨.{name},a,d,s,size⟩ := by",
                f"  cases a <;> simp [gen{head},prologue,saturate,walkForward,fault,copy]"]
        if name in ("cpy","setg"):
            out.append("  all_goals grind")
        claims.append(f"#print axioms extracted{head}")
    out += ["def generated (i : Input) : Option Writeback :=", "  match i.kind with"]
    for item in items:
        name = item["kind"]
        out.append(f"  | .{name} => gen{name.capitalize()} i.optionA i.dst i.src i.size")
    out += ["theorem extracted (i : Input) : generated i = prologue i := by",
            "  rcases i with ⟨k,a,d,s,n⟩",
            "  cases k <;> simp only [generated,extractedCpy,extractedCpyf,extractedSet,extractedSetg]",
            "theorem writeback (i : Input) (h : Valid i) :",
            "    generated i = some (registers (prepare i)) := by",
            "  exact (extracted i).trans (setup i h)",
            "theorem rejected (i : Input) : generated i = none ↔ ¬ Valid i := by",
            "  rw [extracted,alignmentFault]",*claims,"#print axioms extracted",
            "#print axioms writeback","#print axioms rejected","end NiuePay.IntegratedMemory",""]
    return "\n".join(out)
