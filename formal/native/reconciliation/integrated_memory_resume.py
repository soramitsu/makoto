"""Read the two non-prologue stage guards, in generated evaluation order."""
import re

import integrated_memory_extract as x
from execution_dimensions import check
from operand_proofs import digest


def body_slice(kind,body):
    copy = kind.startswith("cpy")
    start = body.index("bool zzzero_sizze_exceptions;" if copy else "uint64_t zpostsizze;")
    check(body[:start].rstrip().endswith("} else {"),"missing non-prologue entry")
    depth = 0
    for offset in range(start,len(body)):
        c = body[offset]
        depth += (c=="{")-(c=="}")
        if depth<0:
            return body[start:offset]
    raise ValueError("unclosed MOPS guard")


def evaluate(kind,body):
    copy = kind.startswith("cpy")
    family = "Cpy" if copy else "Set"
    args = "ztoaddress, "+("zfromaddress, zcpysizze" if copy else "zsetsizze, zis_setg")
    size = "zcpysizze" if copy else "zsetsizze"
    raw = body_slice(kind,body)
    code,count = re.subn(r"((?:zAArch64_Abort|zMismatchedMem\w+Exception)\([^;]+\);)\s+"
                         r"if \(have_exception\) \{  goto end_block_exception_\d+;  \}",r"\1",raw)
    check(count==4+2*(kind=="setg"),"abort edges")
    events = []

    def step(text,env,path):
        if m:=re.fullmatch(r"sail_signed\(&(\w+), (\w+)\)",text):
            env[m[1]] = "signed "+env[m[2]]
        elif m:=re.fullmatch(r"(\w+) = CONVERT_OF\(mach_int, sail_int\)\((\w+)\)",text):
            check(env[m[2]] in ("signed n","signed 0"),"unsupported signed conversion")
            env[m[1]] = env[m[2]]
        elif m:=re.fullmatch(r"CONVERT_OF\(sail_int, mach_int\)\(&(\w+), (INT64_C\(0\)|\w+)\)",text):
            if m[2]=="zTAG_GRANULE":
                x.transfer(text,env)
            else:
                env[m[1]] = "0" if m[2]=="INT64_C(0)" else env[m[2]]
        elif m:=re.fullmatch(r"(\w+) = zneq_int\((\w+), (\w+)\)",text):
            check(env[m[2]]=="signed n" and env[m[3]]=="0","signed size test")
            env[m[1]] = "(n.toInt != 0)"
        elif m:=re.fullmatch(r"(\w+) = \((\w+) == INT64_C\(0\)\)",text):
            check(env[m[2]]=="signed 0","post size test")
            env[m[1]] = "true"
        elif m:=re.fullmatch(r"(\w+) = \(UINT64_C\(1\) & \(znzzcv >> INT64_C\(1\)\)\)",text):
            env[m[1]] = "((flags >>> 1) &&& 1)"
        elif m:=re.fullmatch(r"(\w+) = update_fbits\((\w+), INT64_C\(0\), (\w+)\)",text):
            check(env[m[2]]=="0" and env[m[3]].endswith(" &&& 1)"),"wrong bit update")
            env[m[1]] = env[m[3]]
        elif m:=re.fullmatch(r"(\w+) = eq_zMOPSStage\(zstage, zMOPSStage_(Main|Epilogue)\)",text):
            env[m[1]] = "e" if m[2]=="Epilogue" else "(!e)"
        elif text==f"zpostsizze = z{family.upper()}PostSizzeChoice({args})":
            env["zpostsizze"] = "0"
        elif m:=re.fullmatch(r"(\w+) = \(safe_rshift\(UINT64_MAX, 64 - 4\) & \(zpostsizze >> INT64_C\(0\)\)\)",text):
            check(env["zpostsizze"]=="0","nonzero post size")
            env[m[1]] = "0"
        elif m:=re.fullmatch(r"(\w+) = zMem"+family+r"ParametersIllformed[EM]\("+args+r"\)",text):
            env[m[1]] = "false"
        elif m:=re.fullmatch(r"\w+ = sail_assert\((\w+), \"src/instrs64.sail:[\d.-]+\"\)",text):
            check(env[m[1]]=="true","post-size assertion")
        elif m:=re.fullmatch(r"\w+ = zMismatchedMem"+family+r"Exception\(zsupports_option_a, "
                              r"(\w+), (\w+), (\w+), (\w+), (\w+), zoptions_name"+
                              ("" if copy else ", zis_setg")+r"\)",text):
            d,s,n,wrong,end = [env[k] for k in m.groups()]
            check((d,s,n)==("D","S","N"),"mismatch register arguments")
            events.append((path,f".mismatch {wrong} {end}"))
        elif " = zAArch64_Abort(" in text:
            x.transfer(text,env)
            events.append((path,".alignment"))
        else:
            x.transfer(text,env)
            if m:=re.fullmatch(r"(\w+) = \((\w+) == UINT64_C\(0x0+\)\)",text):
                if env[m[2]]=="0":
                    env[m[1]] = "true"

    def merge(_,cond,a,b):
        if cond in ("true","false"):
            return a if cond=="true" else b
        return x.join(cond,a,b)

    env = {size:"n","ztoaddress":"d","zsupports_option_a":"a","zd":"D","zs":"S","zn":"N"}
    x.evaluate(code,env,step,merge)
    check(len(events)==count,"unhandled mismatch or abort")
    return dict(kind=kind,code=digest(raw.encode()),events=events,stage=env["zstage"+size[1:]])

def lean(items):
    plain = items[0]
    events = plain["events"]
    check([x["kind"] for x in items]==["cpy","cpyf","set","setg"] and
          all(i["stage"]==plain["stage"] and i["events"][:4]==events for i in items),
          "different continuation paths")
    out = ["import IntegratedMemoryResume","namespace NiuePay.IntegratedMemory",
           "set_option autoImplicit false","set_option maxHeartbeats 2000000",
           "def resume (k : Kind) (a e : Bool) (w : Writeback) : Gate :=",
           "  let n := w.size","  let d := w.dst","  let flags := w.nzcv"]
    for n,(path,result) in enumerate(items[-1]["events"]):
        cond = ["(k == .setg)"]+path if n>=4 else path
        out.append("  if "+" && ".join(cond)+" then "+result+" else")
    out += ["  .start "+plain["stage"],"""
theorem sameGate (k : Kind) (a e : Bool) (w : Writeback) :
    resume k a e w = gate k a e w := by
  simp only [resume,(cFlag w.nzcv).1,(cFlag w.nzcv).2,gate]
  simp [signedZero,lowNibble]
  by_cases zero : w.size = 0#64
  · simp [zero]
  grind

theorem resumeMain (i : Input) (ok : Valid i) (w : Writeback) (h : generated i = some w) :
    resume i.kind i.optionA false w = .start (prepare i).total := by
  rw [writeback i ok] at h
  rw [sameGate,←Option.some.inj h,mainEntry i ok]

theorem resumeEnd (k : Kind) (a : Bool) (w : Writeback) :
    resume k a true w = .start 0 ↔ w.size = 0 := by
  rw [sameGate,endEntry]

#print axioms sameGate
#print axioms resumeMain
#print axioms resumeEnd
end NiuePay.IntegratedMemory
"""]
    return "\n".join(out)

def source(kind,body):
    copy = kind.startswith("cpy")
    family = "Cpy" if copy else "Set"
    args = "toaddress, "+("fromaddress, cpysize" if copy else "setsize, is_setg")
    n = "cpysize" if copy else "setsize"
    prologue = body.index("    if stage == MOPSStage_Prologue then {")
    # Only the outer indentation is significant here. Inner conditionals
    # use the same spelling at different nesting levels.
    pattern = re.compile(r"^    } else \{$",re.M)
    marker = pattern.search(body,prologue)
    check(marker,"missing Sail continuation")
    start = marker.end()
    stop = body.index("\n    };",start)
    text = body[start:stop]
    def mismatch(wrong,end):
        suffix = "" if copy else ", is_setg"
        return f"""let wrong_option : bool = {wrong};
                   let from_epilogue : bool = {end};
                   MismatchedMem{family}Exception(supports_option_a, d, s, n,
                     wrong_option, from_epilogue, options_name{suffix})"""
    wrong = mismatch("true","stage == MOPSStage_Epilogue")
    test = f"""let zero_size_exceptions : bool = Mem{family}ZeroSizeCheck();
              if zero_size_exceptions | SInt({n}) != 0 then {{
                if supports_option_a then {{
                    if [nzcv[1]] == 0b1 then {{ {wrong} }};
                    ()
                }} else {{
                    if [nzcv[1]] == 0b0 then {{ {wrong} }};
                    ()
                }}
              }};"""
    zero = "SInt(postsize) == 0" if copy else "postsize == Zeros(64)"
    post = f"""let postsize : bits(64) = {family.upper()}PostSizeChoice({args});
              assert([postsize[63]] == [{n}[63]] | {zero});"""
    if kind=="setg":
        post += " assert(postsize[3 .. 0] == 0b0000);"
    part = f"""if stage == MOPSStage_Main then {{
                stage{n} = {n} - postsize;
                if Mem{family}ParametersIllformedM({args}) then {{
                    {mismatch("false","false")}
                }};
                ()
              }} else {{
                stage{n} = postsize;
                if {n} != postsize | Mem{family}ParametersIllformedE({args}) then {{
                    {mismatch("false","true")}
                }};
                ()
              }}"""
    if kind=="setg":
        part += """;
            if setsize != Zeros(64) & not_bool(IsAligned__1(toaddress, TAG_GRANULE)) then {
                AArch64_Abort(toaddress, AlignmentFault(accdesc))
            };
            if not_bool(IsAligned__1(setsize, TAG_GRANULE)) then {
                AArch64_Abort(toaddress, AlignmentFault(accdesc))
            };
            ()"""
    expected = (test+" "+post if copy else post+" "+test)+" "+part
    check(expected.split()==text.split(),"different Sail continuation "+kind)
    return digest(text.encode())
