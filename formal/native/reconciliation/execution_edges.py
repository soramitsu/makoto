"""Follow direct execute_ references and check the thirty erased terminal calls."""
from collections import Counter
import argparse
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import dispatch_audit as audit
import dispatch_formals as formals
import regenerate_sail as gen
import regenerated_census as census

read, check, digest = gen.pin.read, gen.pin.check, gen.digest
HERE = Path(__file__).resolve().parent
PIN = "9f02320d60472b40bbb48260e2cd6fe86cf73ba9356f4e5dd64dc365138b14eb"
INSERT = "zdecode_ins_advsimd_elt_aarch64_instrs_vector_transfer_vector_insert"
BARRIERS = {"InstructionSynchronizationBarrier":"ISB","SpeculationBarrier":"SB"}


def identity(expr, source):
    """Follow the actual nullary body to unit under the emulator interpretation."""
    if expr == "()":
        return "pure"
    if expr == "ClearExclusiveLocal(ProcessorID())":
        check("\nfunction ProcessorID() = 0\n" in source, "different processor")
        call = "ClearExclusiveLocal processorid"
    else:
        check(re.fullmatch(r"\w+\(\)",expr),"unknown leaf")
        name = expr[:-2]
        call = name+" ()"
        if name in BARRIERS:
            tag = BARRIERS[name]
            check(f"function {call} = {{\n    sail_barrier(Barrier_{tag}())\n}}" in source,
                  "different barrier")
            return "isb" if tag=="ISB" else "sb"
    check(f"function {call} = {{\n    return()\n}}" in source, "effectful leaf "+expr)
    return "clear" if call.startswith("ClearExclusiveLocal ") else "stub"


def shape(src, name):
    """Read a sequence of source tests around the last call, in order."""
    compact = re.sub(r"\s+", "",src.split(" = {\n",1)[1][:-1])
    wrapper = compact.startswith("ifConditionPassed()then{")
    if wrapper:
        check(compact.endswith("};()"),"different return")
        compact=compact[len("ifConditionPassed()then{"):-4]
    terms = [
        ("assert(cond!=0b1111);","assertCond"),
        ("ifnot_bool(HaveSelfHostedTrace())then{EndOfInstruction()};","trace"),
        ("ifnot_bool(HaveFeatCLRBHB())then{EndOfInstruction()};","clrbhb"),
        ("ifcond!=0b1110then{throw(Error_Unpredictable())};","cond"),
        ("ifInITBlock()then{throw(Error_Unpredictable())};","inside"),
        ("ifnot_bool(HaveSBExt())then{throw(Error_Undefined())};","sb"),
        ("throw(Error_Undefined());","udf")]
    guards=[]
    for t,g in terms:
        if compact.startswith(t):
            guards.append(g)
            compact=compact[len(t):]
    check(compact==name+"()","different final operation "+compact)
    return wrapper,guards


def skeleton(r, params, src, file, start):
    """Construct the required full C token sequence, including labels and cleanup."""
    wrapper,guards = shape(src,r)
    def loc(expr):
        lines = [(i,line) for i,line in enumerate(src.splitlines(),start) if expr in line]
        check(len(lines)==1,"different location")
        i,line=lines[0]
        line=line.removesuffix(";")
        col=len(line)-1 if expr=="assert" else line.index(expr)
        return f'"{file}:{i}.{col}-{i}.{len(line)}"'

    decl=", ".join("uint64_t "+c for _,c,_ in params) or "unit zgsz31"
    if "assertCond" in guards or "cond" in guards:
        check(["cond","zcond",4] in params,"wrong condition slot")
    # The temporary numbers are local to this template. correspond enforces a bijection.
    parts=[f"({decl}) {{ __label__ end_function_1,end_block_exception_2; unit zcbz31;"]
    if wrapper:
        parts.append("{ bool zgaz31; zgaz31=zConditionPassed(UNIT); unit zgsz32; if(zgaz31){")
    for i,g in enumerate(guards):
        var=f"zgaz3{10+i}"
        inner=f"zgaz3{20+i}"
        value=f"zgsz3{30+i}"
        exc=f"zgaz3{40+i}"
        parts.append("{")
        if g=="assertCond":
            parts.append(f"""bool {var}; {var}=(zcond!=UINT64_C(0xF)); unit {value};
                            {value}=sail_assert({var},{loc("assert")}); }}""")
            continue
        if g!="udf":
            parts.append(f"bool {var};")
            if g in ("trace","clrbhb","sb"):
                fn={"trace":"HaveSelfHostedTrace","clrbhb":"HaveFeatCLRBHB","sb":"HaveSBExt"}[g]
                parts.append(f"{{ bool {inner};{inner}=z{fn}(UNIT);{var}=not({inner}); }}")
            else:
                expr="zInITBlock(UNIT)" if g=="inside" else "(zcond!=UINT64_C(0xE))"
                parts.append(f"{var}={expr};")
            parts.append(f"unit {value}; if({var}){{")
        if g in ("trace","clrbhb"):
            parts.append(f"{{ {value}=zEndOfInstruction(UNIT); if(have_exception){{goto end_block_exception_2;}} }}")
        else:
            tag="Undefined" if g in ("udf","sb") else "Unpredictable"
            parts.append(f"""struct zexception {exc}; CREATE(zexception)(&{exc});
              zError_{tag}(&{exc},UNIT); COPY(zexception)(current_exception,{exc});
              have_exception=true; COPY(sail_string)(throw_location,{loc("throw(")});
              KILL(zexception)(&{exc});goto end_block_exception_2;""")
            if g=="udf":
                parts.append(f"unit {value};")
            parts.append(f"KILL(zexception)(&{exc});")
        if g!="udf":
            parts.append(f"}}else{{{value}=UNIT;}}")
        parts.append("}")
    if wrapper:
        parts.append("zgsz32=UNIT; }else{zgsz32=UNIT;} }")
    parts.append("zcbz31=UNIT; end_function_1:; return zcbz31; end_block_exception_2:; return UNIT;}")
    return wrapper,guards," ".join(parts)


def sources(packet):
    root=packet/"inputs/new/arm-v9.4-a"
    meta=gen.pin.arm(root,"new")[0]
    text={path:read(root/path,12<<20,sha).decode() for path,sha in meta["inputs"]}
    check("instantiation sail_barrier with\n  'barrier = Barrier\n" in text["src/interface.sail"],
          "wrong outcome")
    with TemporaryDirectory() as tmp:
        lib=Path(tmp)/"lib"
        gen.stage_library(packet/"inputs/releases/sail-0.19.tbz",lib)
        body=(lib/"concurrency_interface/barrier.sail").read_text()
        check("outcome sail_barrier : 'barrier -> unit\nwith\n  'barrier : Type\n= {\n"
              "    impl emulator(_) = ()\n}" in body,"barrier is observable")
    handlers={}
    erased={}
    for file in audit.dispatch_source.INSTRUCTIONS:
        data=text[file]
        starts=[0]+[m.end() for m in re.finditer("\n",data)]
        from bisect import bisect_right
        for m in re.finditer(r"^function (decode_\w+) [^=\n]+ = \{\n.*?^}",data,re.S|re.M):
            k=formals.encode(m[1])
            check(k not in handlers,"repeated handler")
            handlers[k]=(m[0],file,bisect_right(starts,m.start()))
        for m in re.finditer(r"^function (execute_\w+) \(\) = \{\n    ([^\n]+)\n\}",data,re.M):
            check(m[1] not in erased,"repeated helper")
            erased[m[1]]=m[2]
    return "\n".join(text.values()),handlers,erased


def observe(packet,model,signatures):
    full,handlers,leaves=sources(packet)
    check(handlers.keys()==signatures.keys() and len(handlers)==3939,"handler closure")
    index=census.index(model)
    refs={}
    short={}
    targets=set()
    for k,(src,file,start) in handlers.items():
        c=model[index[k]]
        src_calls=re.findall(r"\b(execute_\w+)\s*\(",src)
        actual=[s.decode() for s in re.findall(rb"\b(zexecute_\w+)\s*\(",c)]
        check(len(set(src_calls))==1,"unknown source body "+k)
        name=src_calls[0]
        fn=formals.encode(name)
        check(set(actual)<={fn},"different target "+k)
        refs[k]=[fn,len(src_calls),len(actual)]
        if actual:
            targets.add(fn)
            if k==INSERT:
                source_pairs=re.findall(rf"{name}\(d, dst_index, (\d+), (\d+), n, src_index\)",src)
                pairs=re.findall(fn+r"\(zd, zghz3\d+, INT64_C\((\d+)\), INT64_C\((\d+)\), zn, zghz3\d+\)",
                                 c.decode())
                check(len(pairs)==len(actual)==8 and len(source_pairs)==len(src_calls)==12 and
                      source_pairs==[(str(x),str(y)) for x in (8,16,32,64,128,256) for y in (64,128)]
                      and pairs==source_pairs[:8] and
                      "if size > 3 then {\n        throw(Error_Undefined())\n    };" in src and
                      "let 'esize = (8 << size);" in src,"different vector cases")
            else:
                check(len(src_calls)==len(actual),"different reference count "+k)
            continue
        check(len(src_calls)==1 and fn not in index,"unexpected omission "+k)
        op=identity(leaves[name],full)
        wrapper,guards,tail=skeleton(name,signatures[k],src,file,start)
        expected=("unit "+k+tail).encode()
        try:
            census.correspond(expected,c)
        except ValueError as exc:
            raise ValueError(k+" "+str(exc)) from exc
        short[k]=dict(conditional=wrapper,guards=guards,leaf=op,source=name)
    check(len(short)==30 and INSERT in refs and len(targets)==2573 and
          {n for n in index if n.startswith("zexecute_")}==targets and
          len({r["source"] for r in short.values()})==15,"wrong decoder inventory")
    return refs,short


def proof(short):
    lines=["import DecodeLeaves","","namespace NiuePay.Leaves",
           "variable {α : Type} (h : Calls α) (cond : Nat)",""]
    for k,case in sorted(short.items()):
        test=str(case["conditional"]).lower()
        gs="["+",".join("."+g for g in case["guards"])+"]"
        leaf=case["leaf"]
        lines.extend([f"theorem {k} :",
                      f"    wrap h {test} (emitted h cond {gs}) =",
                      f"    wrap h {test} (sail h cond .{leaf} {gs}) :=",
                      f"  decoder h cond {test} {gs} .{leaf}",f"#print axioms {k}",""])
    return "\n".join(lines+["end NiuePay.Leaves",""])


def controls(short,model):
    index=census.index(model)
    samples=[model[index[k]] for k in short]
    mutations=[
        (b"zConditionPassed(",b"zInITBlock("),
        (b"if (have_exception)",b"if (!have_exception)"),
        (b"UINT64_C(0xE)",b"UINT64_C(0xF)"),
        (b"UINT64_C(0xF)",b"UINT64_C(0xE)"),
        (b"zError_Unpredictable(",b"zError_Undefined("),
        (b"zHaveFeatCLRBHB(",b"zHaveSelfHostedTrace("),
        (b"zHaveSBExt(",b"zConditionPassed("),
        (b"zInITBlock(",b"zConditionPassed("),
        (b"have_exception = true",b"have_exception = false"),
        (b"return UNIT;",b"return zEndOfInstruction(UNIT);")]
    for before,after in mutations:
        original=next(s for s in samples if before in s)
        try:
            census.correspond(original,original.replace(before,after,1))
        except ValueError:
            continue
        raise ValueError("accepted changed body "+str(before))
    return len(mutations)


def validate(reports,files):
    check(reports.keys()==files.keys(),"different modules")
    for name,body in files.items():
        decls=re.findall(r"^#print axioms (\w+)$",body,re.M)
        lines=reports[name].strip().splitlines()
        check(len(lines)==len(decls)>0,"missing declaration")
        for raw,decl in zip(lines,decls,strict=True):
            header="'NiuePay.Leaves."+decl+"' depends on axioms: "
            check(raw.startswith(header) and raw[len(header):] in
                  ("[propext, Classical.choice, Quot.sound]","[propext, Quot.sound]"),"bad dependencies")


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for k in ("packet","model","formals"):
        p.add_argument("--"+k,type=Path,required=True)
    mode=p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--archive",type=Path)
    mode.add_argument("--out",type=Path)
    p.add_argument("--lean-bin",type=Path)
    args=p.parse_args()
    signatures=json.loads(read(args.formals,2<<20,formals.FORMALS))
    model=read(args.model,512<<20,formals.MODEL)
    refs,short=observe(args.packet,model,signatures)
    files=dict(DecodeLeaves=(HERE/"DecodeLeaves.lean").read_text(),DecodeCases=proof(short))
    stats=dict(source=formals.MODEL,signatures=formals.FORMALS,controls=controls(short,model),
               references=refs,erased=short,proof={k:digest(v.encode()) for k,v in files.items()})
    print("Direct sites",sum(r[1] for r in refs.values()),sum(r[2] for r in refs.values()),
          "erased",dict(Counter(t["leaf"] for t in short.values())),flush=True)
    if args.archive:
        report=json.loads(read(args.archive/"report.json",2<<20,PIN))
        validate(report["results"],files)
        check(report==dict(**stats,results=report["results"]) and
              read(args.archive/"DecodeCases.lean",1<<20)==files["DecodeCases"].encode(),
              "different execution edges")
        print("Matched 3,939 decoder bodies and 30 final unit reductions. No Lean execution.")
        return
    check(args.lean_bin,"supply --lean-bin")
    with TemporaryDirectory() as tmp:
        logs=audit.replay(files,Path(tmp)/"proof",args.lean_bin.resolve(),1)
    validate(logs,files)
    args.out.mkdir()
    (args.out/"DecodeCases.lean").write_text(files["DecodeCases"])
    gen.write(args.out/"report.json",dict(**stats,results=logs))
    print(gen.file_sha(args.out/"report.json"))


if __name__=="__main__":
    main()
