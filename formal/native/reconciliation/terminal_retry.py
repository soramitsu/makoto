"""Exercise the one-retry wrapper through the first non-retry decoder entry."""
import argparse
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import terminal_boot as boot
import dispatch_linked as link

edges,check,digest,read = boot.edges,boot.check,boot.digest,boot.read
HERE = Path(__file__).resolve().parent
PIN = "ee1893db3e521d92208df7cb4414dec441255fca076a623e729ca41f9906b59b"


def prefix(name,params,test,site,line):
    decl=", ".join("uint64_t z"+p for p in params)
    head=f"""unit z{name}({decl}) {{
        __label__ end_function_1,end_block_exception_2;
        unit zcbz31; {{ bool zgaz31;"""
    if line:
        head+=f"""zgaz31=zConditionPassed(UNIT);unit zgsz31;if (zgaz31) {{
            {{ bool zgaz32; zgaz32=(zcond!=UINT64_C(0xF)); unit zgsz32;
            zgsz32=sail_assert(zgaz32,"src/instrs32.sail:{line}.29-{line}.30"); }}
            {{ bool zgaz33; """
    cond="zgaz33" if line else "zgaz31"
    return (head+test+f"""
      unit zgsz33;if ({cond}) {{
        struct zexception zgaz35;CREATE(zexception)(&zgaz35);
        zError_See(&zgaz35,"Related encodings");
        COPY(zexception)(current_exception,zgaz35);have_exception=true;
        COPY(sail_string)(throw_location,"src/instrs32.sail:{site}");
        KILL(zexception)(&zgaz35);goto end_block_exception_2;
        end_block_exception_2:; return UNIT;}}""").encode()


def paths(packet,model):
    src=edges.sources(packet)[1]
    index=edges.census.index(model)
    pairs=[
        ("IT_T1enc_A_txt",["firstcond","mask"],"mask == 0b0000",
         "zgaz31=(zmask==UINT64_C(0x0));","3394.8-3394.45",0),
        ("B_T3enc_A_txt",["S","cond","imm6","J1","J2","imm11"],"cond[3 .. 1] == 0b111",
         """{uint64_t zgaz34;zgaz34=(safe_rshift(UINT64_MAX,64-3)&(zcond>>INT64_C(1)));
              zgaz33=(zgaz34==UINT64_C(0b111));}""","1467.12-1467.49",1465),
        ("MSR_i_A1enc_AS_txt",["cond","R","mask","imm12"],"mask == 0b0000 & R == 0b0",
         """{bool zgaz34;zgaz34=(zmask==UINT64_C(0x0));bool zgsz34;
              if(zgaz34){zgsz34=(zR==UINT64_C(0b0));}else{zgsz34=false;} zgaz33=zgsz34;}""",
         "41465.12-41465.49",41463)]
    for suffix,params,guard,test,site,line in pairs:
        name="decode_aarch32_instrs_"+suffix
        body,file,start=src["z"+name]
        clauses=[f'function {name} ({", ".join(params)}) = {{']
        if line:
            clauses.extend(["if ConditionPassed() then {","assert(cond != 0b1111);"])
        clauses.extend([f"if {guard} then {{",'throw(Error_See("Related encodings"))',"};"])
        check([s.strip() for s in body.splitlines()[:len(clauses)]]==clauses and
              file=="src/instrs32.sail" and start+len(clauses)-2==int(site.split(".")[0]),
              "different Sail retry branch")
        code=model[index["z"+name]]
        early=re.search(rb"goto (end_block_exception_\d+);",code)
        check(early is not None and code.count(early[1]+b":")==1,"missing retry jump")
        label=code.index(early[1]+b":")
        check(early.end()<label,"wrong exit")
        edges.census.correspond(prefix(name,params,test,site,line),code[:early.end()]+b"\n"+code[label:])


def cases(packet,rows):
    src=edges.audit.dispatch_source.read(packet/"inputs/new/arm-v9.4-a")
    text=["import DecodeRetry","namespace NiuePay.TopControl.Retry",
          "set_option maxHeartbeats 12000000","set_option maxRecDepth 65536",""]
    for name,v in sorted(rows.items()):
        path=boot.steps(src,v)
        r,args,bad=path[-1]
        calls="["+",".join(f'({s.tag},"{s.target}",{a})' for s,a,b in path if not b)+"]"
        out=f".error {r.tag} {calls} ⟨5,0⟩" if bad else f".entry {r.tag} {calls}"
        key="trace"+str(v["tag"])
        text.extend([f'theorem {key} (c : Bool) : follow c {v["mode"]} {v["word"]} = {out} := by',
                     "  cases c <;> rfl",f"#print axioms {key}",""])
    return "\n".join(text+["end NiuePay.TopControl.Retry",""])


def inputs(packet,arm):
    c=arm/"compiler"
    original=json.loads(read(c/"linked/report.json",2<<20,link.PIN))
    files,identity=link.modules(arm/"dispatch",c/"variant",c/"fixed/dispatch.json",c/"pending")
    check(original["inputs"]==identity,"changed linked proof")
    samples=json.loads(read(c/"terminal-boot/report.json",1<<20,boot.PIN))
    model=read(c/"fixed/arm-v9.4-a/c/armv9.c",512<<20,edges.formals.MODEL)
    paths(packet,model)
    source=edges.sources(packet)[0]
    check(all(all(row[14] for row in pair[0])
              for pair in boot.terminal.queries(source,model).values()),"condition 14 can fail")
    script=(HERE/"DecodeRetry.lean").read_text()
    generated=cases(packet,samples["examples"])
    return (files|dict(DecodeRetry=script,RetryCases=generated),original["outputs"],
            dict(boot=boot.PIN,parent=link.PIN,script=digest(script.encode()),cases=digest(generated.encode())))


def validate(text,raw):
    names=re.findall(r"^#print axioms (\w+)$",text,re.M)
    check(len(names)==30 and raw.splitlines()==[
        f"'NiuePay.TopControl.Retry.{k}' depends on axioms: [propext]" for k in names],
          "different retry cases")


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--packet",type=Path,required=True)
    p.add_argument("--arm",type=Path,required=True)
    mode=p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--archive",type=Path)
    mode.add_argument("--out",type=Path)
    p.add_argument("--lean-bin",type=Path)
    p.add_argument("--jobs",type=int,choices=range(1,6),default=2)
    args=p.parse_args()
    files,prior,meta=inputs(args.packet,args.arm)
    body=files["RetryCases"]
    if args.archive:
        report=json.loads(read(args.archive/"report.json",1<<20,PIN))
        validate(body,report["log"])
        check(report==dict(**meta,log=report["log"]) and
              read(args.archive/"RetryCases.lean",1<<20)==body.encode(),"changed retry proof")
        print("Matched 30 decoder paths including 18 retries. No Lean execution.")
        return
    check(args.lean_bin,"supply --lean-bin")
    with TemporaryDirectory() as tmp:
        logs=edges.audit.replay(files,Path(tmp).resolve()/"proof",args.lean_bin.resolve(),args.jobs)
    raw=logs.pop("RetryCases")
    check(not logs.pop("DecodeRetry").strip() and logs==prior,"wrong parent results")
    validate(body,raw)
    args.out.mkdir()
    (args.out/"RetryCases.lean").write_text(body)
    edges.gen.write(args.out/"report.json",dict(**meta,log=raw))
    print(edges.gen.file_sha(args.out/"report.json"))


if __name__=="__main__":
    main()
