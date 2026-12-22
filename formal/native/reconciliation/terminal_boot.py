"""Try every terminal decoder's masked example in the complete repaired emulator."""
import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import terminal_calls as terminal
import thumb_reset as reset

edges,check,read,digest=terminal.edges,terminal.check,terminal.read,terminal.digest
gen=edges.gen
PIN="fd4b275af79fedbf20a0557792aab6d489cb1899c110d17dfa7d51deb008b445"


def driver():
    common=(reset.HERE/"thumb_machine.c").read_text().split("int main(",1)[0]
    common=common.replace("p.zN, p.zPAN","p.zN, p.zC, p.zPAN")
    return common+r"""
int main(int argc, char **argv) {
    if (argc != 4) return 1;
    const unsigned mode = (unsigned)strtoul(argv[1], NULL, 10);
    const uint32_t word = (uint32_t)strtoul(argv[2], NULL, 10);
    const unsigned nzcv = (unsigned)strtoul(argv[3], NULL, 10);
    if (mode > 3 || nzcv > 15) return 2;
    const uint32_t boot[] = {
        0xd280a021, 0xd51e1101, 0xd5033fdf,
        0xd2b00001, 0xd51c1101, 0xd5033fdf,
        mode == 1 ? 0xd2803a01 : 0xd2803e01,
        0xf2a00001 | (nzcv << 17), 0xd51e4001,
        0xd2820001, 0xd51e4021, 0xd69f03e0
    };
    model_init();
    z__InitSystem(UNIT);
    if (mode) {
        for (unsigned i = 0; i < sizeof boot / sizeof *boot; ++i)
            store(4*i, boot[i], 4);
        if (mode == 3) {
            store(4096, word >> 16, 2);
            store(4098, word, 2);
        } else {
            store(4096, word, mode == 2 ? 2 : 4);
        }
        for (unsigned i = 0; i < sizeof boot / sizeof *boot; ++i) {
            if (have_exception) return 3;
            zstep_model(UNIT);
        }
    } else {
        store(0, word, 4);
    }
    if (have_exception) return 4;
    observe();
    zstep_model(UNIT);
    observe();
    if (have_exception) return 0;
    model_fini();
    return 0;
}
"""


def examples(packet,short):
    src=edges.audit.dispatch_source.read(packet/"inputs/new/arm-v9.4-a")
    forced=set(edges.audit.dispatch_proof.classify(src[0]))
    result={}
    for g,rows in src[0].items():
        mode=["A64","A32","T16","T32"].index(g.split("_")[0])
        for r in rows:
            if r.target in short:
                _,word=edges.audit.dispatch_probe.masked(r.need,16 if mode==2 else 32)
                result[r.target]=dict(mode=mode,tag=r.tag,forced=r.tag in forced,word=word)
    check(result.keys()==short.keys(),"lost handler")
    return result


def build(packet,model,obj,work,gmp,clang):
    work.mkdir()
    abi=reset.abi(model)
    (work/"thumb_abi.h").write_text(abi)
    (work/"terminal.c").write_text(driver())
    gen.stage_library(packet/"inputs/releases/sail-0.19.tbz",work/"lib")
    for filename,pin in reset.NEW_RUNTIME.items():
        (work/filename).write_bytes(reset.checked(work/"lib"/filename,pin))
    names=["terminal.c","elf.c","rts.c","sail.c","sail_failure.c","sail_config.c","cJSON.c"]
    flags=[str(clang),"-O0","-DHAVE_SETCONFIG","-I",str(gmp/"include")]
    subprocess.run(flags+[*names,obj,"-L",str(gmp/"lib"),"-lgmp","-lz","-o","machine"],
                   cwd=work,check=True)
    return dict(model=digest(model),object=gen.file_sha(obj),program=gen.file_sha(work/"machine"),
                header=digest(abi.encode()),driver=digest(driver().encode()))


def run(work,examples):
    out={}
    for name,v in sorted(examples.items()):
        out[name]=[]
        for flags in range(16 if v["mode"] else 1):
            cp=subprocess.run([work/"machine",str(v["mode"]),str(v["word"]),str(flags)],
                              cwd=work,timeout=60,capture_output=True)
            pair=[list(map(int,line.split())) for line in cp.stdout.splitlines()]
            check(all(len(r)==56 for r in pair),"wrong observation")
            out[name].append([cp.returncode,cp.stderr.decode(),pair])
    return out


DSB={3896:2901,3897:2902,3898:2901,3899:2902}
CPS={3893,3895,3939}
PENDING={3892,3894}
ASSERT="Assertion failed: src/instrs32.sail:3029.20-3029.21\n"


def steps(tables,example):
    groups,_,routes=tables
    word=example["word"]
    isa=["A64","A32","T16","T32"][example["mode"]]
    def test(t):
        lo,n,v=t
        return (word if n==0 else (word>>lo)%(1<<n))==v
    group=next(n for tests,n in routes[isa] if all(map(test,tests))) if isa in routes else isa
    tag=example["tag"]
    last=DSB.get(tag,3771 if tag in CPS else tag)
    path=[]
    for row in groups[group]:
        if (all(map(test,row.need)) and not any(map(test,row.avoid))
                and not (row.nested and word & 24 == 24)):
            args=[(word>>lo)%(1<<n) for lo,n in row.fields]
            bad=any((word>>i)&1 != want for i,want in row.invalid)
            if row.tag==last:
                check(bad==(tag in PENDING),"different exception")
            else:
                check(not bad,"premature exception")
            path.append((row,args,bad))
            if row.tag==last:
                return path
    raise ValueError("no terminal dispatch")


def program(packet,examples):
    tables=edges.audit.dispatch_source.read(packet/"inputs/new/arm-v9.4-a")
    lines=["import DispatchProgram","namespace NiuePay.Dispatch.Boot",
           "set_option maxHeartbeats 10000000","set_option maxRecDepth 65536",""]
    count=0
    for name,v in sorted(examples.items()):
        tag=v["tag"]
        isa=["A64","A32","T16","T32"][v["mode"]]
        word=v["word"]
        before=-1
        path=steps(tables,v)
        check(len(path) in (1,2),"wrong retry depth")
        if len(path)==2:
            row,args,_=path[0]
            check((row.tag==2854 and args[1]==14) or
                  (row.tag==2911 and args[1]==0) or
                  (row.tag==3784 and args[:3]==[0,0,0]),"different retry")
        for r,args,bad in path:
            if r.tag in (2901,2902):
                check(args==[4 if tag in (3898,3899) else 0],"different DSB option")
            expected=f'.call "{r.target}" {args}'
            if bad:
                expected=f'.constrained "{r.location}"'
            theorem=f"issue{tag}_{r.tag}"
            lines.extend([f'theorem {theorem} (c : Bool) :',
                          f'    decode c "{isa}" {word} ({before}) = ({r.tag},{expected}) := by',
                          '  cases c with','  | false => rfl','  | true => rw [decode_eq]; rfl',
                          f'#print axioms {theorem}',""])
            before=r.tag
            count+=1
    check(count==48,"wrong number of dispatch cases")
    return "\n".join(lines+["end NiuePay.Dispatch.Boot",""])


def inspect(rows,data):
    check(data.keys()==rows.keys(),"wrong reset coverage")
    totals=Counter()
    for name,v in rows.items():
        mode,tag=v["mode"],v["tag"]
        check(len(data[name])==(16 if mode else 1),"wrong flag inventory")
        for flags,(code,err,pair) in enumerate(data[name]):
            states=[dict(zip(reset.FIELDS[:reset.FIELDS.index("PAN")]+["C"]+reset.FIELDS[reset.FIELDS.index("PAN"):],row,strict=True)) for row in pair]
            prior=states[0]
            check(prior["pc"]==(4096 if mode else 0) and prior["exception"]==0,"bad entry")
            if mode:
                check(prior["nRW"]==1 and prior["T"]==int(mode!=1) and prior["IT"]==0
                      and prior["EL"]==0 and (prior["N"]*8+prior["Z"]*4+prior["C"]*2+prior["V"]==flags),
                      "wrong execution state")
            if tag in DSB:
                check((code,err,len(pair))==(1,ASSERT,1),"missing DSB assertion")
                totals["assertion"]+=1
                continue
            check((code,err,len(pair))==(0,"",2),"wrong return")
            after=states[1]
            check(after["cond"]==14 and after["enc"]==mode and after["opcode"]==v["word"] and
                  after["see"]==(3771 if tag in CPS else tag),"wrong instruction or tag")
            pending=tag in PENDING
            pc=4096 if pending else 512 if tag==1017 else prior["pc"]+(2 if mode==2 else 4)
            check(after["exception"]==int(pending) and after["pc"]==pc,"wrong terminal state")
            totals["pending" if pending else "earlier" if tag in CPS else "own"]+=1
    check(totals==dict(own=291,earlier=48,assertion=64,pending=32),"changed totals")
    return dict(totals)


def inputs(packet,arm):
    audit=edges.audit
    raw=json.loads(read(arm/"dispatch/report.json",2<<20,audit.REPORT))
    files={k:read(arm/"dispatch"/(k+".lean"),8<<20,h).decode() for k,h in raw["modules"].items()}
    check(audit.verified(files,raw["reports"])==82,"wrong parent proof")
    c=arm/"compiler"
    step=json.loads(read(c/"terminal/report.json",1<<20,terminal.PIN))
    leaves=json.loads(read(c/"edges/report.json",2<<20,step["edges"]))
    model=read(c/"fixed/arm-v9.4-a/c/armv9.c",512<<20,edges.formals.MODEL)
    meta=json.loads((c/"fixed/build.json").read_bytes())
    rows=examples(packet,leaves["erased"])
    source=program(packet,rows)
    return model,meta["object_sha256"],rows,files,raw["reports"],source


def verify(source,log):
    decls=[line.split()[-1] for line in source.splitlines() if line.startswith("#print axioms ")]
    check(len(decls)==48,"lost theorem")
    for k,line in zip(decls,log.strip().splitlines(),strict=True):
        check(line==f"'NiuePay.Dispatch.Boot.{k}' depends on axioms: [propext, Classical.choice, Quot.sound]",
              "wrong dependency list")


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--packet",type=Path,required=True)
    p.add_argument("--arm",type=Path,required=True)
    mode=p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--archive",type=Path)
    mode.add_argument("--out",type=Path)
    p.add_argument("--object",type=Path)
    p.add_argument("--lean-bin",type=Path)
    p.add_argument("--clang",type=Path,default=Path("/usr/bin/clang"))
    p.add_argument("--gmp",type=Path)
    p.add_argument("--jobs",type=int,choices=range(1,6),default=2)
    args=p.parse_args()
    model,obj,rows,files,base,source=inputs(args.packet,args.arm)
    if args.archive:
        report=json.loads(read(args.archive/"report.json",1<<20,PIN))
        log=report["log"]
        meta=report["build"]
        payload=read(args.archive/"observed.json",2<<20)
        check(read(args.archive/"TerminalBoot.lean",1<<20)==source.encode(),"wrong boot cases")
    else:
        check(args.object and args.gmp and args.lean_bin and gen.file_sha(args.object)==obj,
              "supply --gmp, --lean-bin and the matching --object")
        with TemporaryDirectory() as tmp:
            work=Path(tmp).resolve()
            meta=build(args.packet,model,args.object.resolve(),work/"build",args.gmp.resolve(),args.clang)
            data=run(work/"build",rows)
            print(inspect(rows,data),flush=True)
            gen.write(work/"observed.json",data)
            payload=(work/"observed.json").read_bytes()
            outputs=edges.audit.replay(files|{"TerminalBoot":source},work/"proof",args.lean_bin.resolve(),args.jobs)
            log=outputs.pop("TerminalBoot")
            check(outputs==base,"different parent results")
    check(meta==dict(model=digest(model),object=obj,driver=digest(driver().encode()),
          header=digest(reset.abi(model).encode()),program=meta["program"]),"wrong build")
    verify(source,log)
    result=dict(dispatch=edges.audit.REPORT,terminal=terminal.PIN,build=meta,
                log=log,examples=rows,observations=digest(payload),module=digest(source.encode()),
                totals=inspect(rows,json.loads(payload)))
    if args.archive:
        check(result==report,"changed terminal boot audit")
        print("Matched 435 reset trials and 48 selections. No program execution.")
        return
    args.out.mkdir()
    (args.out/"observed.json").write_bytes(payload)
    (args.out/"TerminalBoot.lean").write_text(source)
    gen.write(args.out/"report.json",result)
    print(gen.file_sha(args.out/"report.json"))


if __name__=="__main__":
    main()
