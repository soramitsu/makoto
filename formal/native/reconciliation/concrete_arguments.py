"""Typecheck every concrete call using the original execution declarations."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

import concrete_replay as replay
from open_operands import check, read
from operand_proofs import serialized, digest

REPORT = "07ad867a4c559e89a376856be39f463bd343cbaf4be0eee54278aa5daa1d58df"


def calls(packet,arm,plain,targets=2090):
    sigs = json.loads(read(arm/"compiler/execution-formals/signatures.json",32<<20,replay.FORMALS))
    sigs = {s["name"]:s for s in sigs.values()}
    src = packet/"inputs/new/arm-v9.4-a"
    info = replay.regen.pin.arm(src,"new")[0]
    files = {k:read(src/k,12<<20,h).decode() for k,h in info["inputs"]}
    source = "\n".join(files.values())
    decls,body,enums = [],[],set()
    lines = plain.decode().splitlines()[::2]
    check(len(lines)==2*targets,"execution count")
    used = set()
    counts = {}
    for i,row in enumerate(lines[:targets]):
        arglist = row.split(" reg ")[0].split(" . ")[0]
        check(lines[i+targets].startswith(arglist+" "),"argument drift")
        idx,rep,name,arity,*tokens = arglist.split()
        check(int(idx)==i and rep=="0" and int(arity)==len(tokens) and
              name not in used,"repeated entry")
        used.add(name)
        sig = sigs[name]
        decl = "val "+name+" : "+sig["val"]
        check(decl+"\n" in files[sig["file"]],"source signature "+name)
        decls.append(decl)
        args = []
        if sig["unit_formal"]:
            check(tokens==["u"] and not sig["parameters"],"unit case")
            tokens = []
            counts["unit"] = counts.get("unit",0)+1
        for (_,_,typ,abi),t in zip(sig["parameters"],tokens,strict=True):
            if abi.startswith("enum "):
                check(t.startswith("e") and re.fullmatch(r"\w+",t[1:]),"enum")
                enums.add(typ)
                value = t[1:]
            elif abi in ("int64_t","sail_int"):
                check(t.startswith("i"),"integer")
                value = str(int(t[1:]))
            elif abi=="bool":
                value = {"t":"true","f":"false"}[t]
            else:
                width,bits = t[1:].split(":")
                check(t.startswith("b") and 1<=int(width)<=2048 and
                      0<=int(bits,16)<1<<int(width),"bits")
                value = "0b"+format(int(bits,16),"0"+width+"b")
            args.append(value)
            counts[abi.split()[0]] = counts.get(abi.split()[0],0)+1
        body += [f"val trial_{i} : unit -> unit",f"function trial_{i} () = {name}("+", ".join(args)+")"]
    types = []
    for typ in sorted(enums):
        match, = re.findall(r"^enum "+typ+r" = \{[^}]+\}",source,re.M)
        if match not in files["src/prelude.sail"]:
            types.append(match)
    text = "\n\n".join(types+decls+body)+"\n"
    return text.encode(),dict(signatures=len(decls),enums=len(enums),positions=counts)



def trials(source):
    # Use separately rejected files. A prior failing check must not mask
    # an accepted out-of-domain use further down the file.
    variants = {"calls.sail":source}
    for key,old,new in (
        ("vector-length","ADCLB_Z_ZZZ__(128,","ADCLB_Z_ZZZ__(192,"),
        ("register","ADCLB_Z_ZZZ__(128, 0,","ADCLB_Z_ZZZ__(128, 32,"),
        ("lane","ADCLB_Z_ZZZ__(128, 0, 32,","ADCLB_Z_ZZZ__(128, 0, 16,"),
        ("matrix","ADDHA_ZA_PP_Z_32(128, 512,","ADDHA_ZA_PP_Z_32(128, 511,"),
        ("width","AND_Z_ZI__(128, 0, 0b000","AND_Z_ZI__(128, 0, 0b00"),
    ):
        check(source.count(old.encode())==1,key)
        variants[key+".sail"] = source.replace(old.encode(),new.encode())
    return variants


def run(packet,switch,z3,variants):
    with TemporaryDirectory() as tmp:
        path = Path(tmp)
        root = path/"arm-v9.4-a"
        root.mkdir()
        replay.regen.stage_arm(packet/"inputs/new/arm-v9.4-a",root)
        replay.regen.stage_library(packet/"inputs/releases/sail-0.19.tbz",path/"lib")
        (path/"z3").symlink_to(z3.resolve(strict=True))
        switch = switch.resolve(strict=True)
        env = dict(os.environ,SAIL_DIR=str(path),SAIL_PLUGIN_DIR=str(switch/"share/libsail/plugins"),
                   PATH=os.pathsep.join([str(path),str(switch/"bin"),os.environ["PATH"]]),LC_ALL="C")
        version = subprocess.check_output(["sail","-version"],cwd=root,env=env)
        check(version.startswith(b"Sail 0.19.0"),"Sail version")
        failures = {}
        for filename,data in variants.items():
            (root/filename).write_bytes(data)
            cmd = ["sail","--just-check","--no-warn","src/prelude.sail",filename]
            output = subprocess.run(cmd,cwd=root,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            msg = re.sub(r"\x1b\[[0-9;]+m","",output.stdout.decode())
            if filename=="calls.sail":
                check(output.returncode==0,"positive trial\n"+msg[-700:])
            else:
                lineno, = (n for n,(a,b) in enumerate(zip(data.splitlines(),
                           variants["calls.sail"].splitlines(),strict=True),1) if a!=b)
                check(output.returncode!=0 and "Type error" in msg and filename+":"+str(lineno)+"." in msg,
                      "unexpected control result\n"+msg[:650])
                failures[filename] = lineno
        return failures


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for k in ("packet","arm","replay","switch","z3"):
        p.add_argument("--"+k,type=Path,required=k not in ("switch","z3"))
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out",type=Path)
    mode.add_argument("--archive",type=Path)
    a = p.parse_args()
    m = json.loads(read(a.replay/"report.json",1<<20,replay.REPORT))
    plain = read(a.replay/"direct.log",64<<20,m["files"]["direct.log"])
    source,summary = calls(a.packet,a.arm,plain)
    variants = trials(source)
    if a.out:
        check(a.switch and a.z3,"supply --switch and --z3")
        failures = run(a.packet,a.switch,a.z3,variants)
    else:
        failures = json.loads(read(a.archive/"report.json",1<<20,REPORT))["rejected"]
    summary.update(rejected=failures,inputs={k:digest(v) for k,v in variants.items()})
    report = serialized(summary)
    print(digest(report),summary["signatures"],"Sail declarations,",len(failures),"rejections",flush=True)
    check(digest(report)==REPORT,"different execution signatures")
    if a.out:
        a.out.mkdir(parents=True,exist_ok=False)
        (a.out/"report.json").write_bytes(report)
        (a.out/"calls.sail").write_bytes(source)
    else:
        check(set(p.name for p in a.archive.iterdir())=={"calls.sail","report.json"}
              and read(a.archive/"calls.sail",2<<20)==source,"changed calls")


if __name__=="__main__":
    main()

