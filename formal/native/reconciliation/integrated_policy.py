"""Qualify a second joint build with legal replies to asserted constraint choices."""
from collections import Counter, defaultdict
import difflib
import argparse
from pathlib import Path
import subprocess
import re

import integrated_build as build
from execution_dimensions import abi, check, read
from operand_proofs import digest, serialized

MODEL = "74b5d1e22aca1a8baaeadbc633f640eac2c1a6bba1ddf7afcf3a1a37fca46014"
OBJECT = "b57f60bd865fd8bcedba88e2282fe183bb0b1cb9c56525123e33538e569a1ec1"
EXECUTABLE = "6fffa741399b2e97a4923c4b6b41d4e0a7dc5ee54d7ec94c5a4d7ca81cbdcb65"
REPORT = "49d9fbd14e2ae3a0388ff21f6231bf8d8dfc3a256f1bf32290878a4a7e5a1597"
CALL = "zConstrainUnpredictable"
BEFORE = "  zcbz35791 = z__UNKNOWN_Constraint(UNIT);"
CHOICE = re.compile(r"\bConstrainUnpredictable\((Unpredictable_\w+)\)")
ASSERT = re.compile(r"assert\(c == (Constraint_\w+(?: \| c == Constraint_\w+)*)\);")
FALLBACK = "Constraint_NONE"


def source(packet):
    base = packet/"inputs/new/arm-v9.4-a"
    files = {k:read(base/k,12<<20,h).decode() for k,h in abi.source.pin.arm(base,"new")[0]["inputs"]}
    code = "\n".join(files.values())
    check(code.count("function ConstrainUnpredictable which = {\n    return(__UNKNOWN_Constraint())\n}")==1
          and "function __UNKNOWN_Constraint () = undefined\n" in code,"different unknown source")
    sites = {}
    for filename,text in files.items():
        lines = text.splitlines()
        for index,line in enumerate(lines):
            m = CHOICE.search(line)
            if not m:
                continue
            key = m[1]
            if "let c : Constraint =" in line or line.strip().startswith("c = "):
                assertion = ASSERT.fullmatch(lines[index+1].strip())
                check(assertion,"unsupported assertion")
                choices = assertion[1].split(" | c == ")
            else:
                check("match " in line or " == Constraint_" in line or
                      "let constraint_name : Constraint =" in line,"unexpected choice context")
                choices = []
            sites[filename,index+2] = key,choices
    check(len(sites)==288 and sum(bool(v) for _,v in sites.values())==277,"source uses")
    return sites,code


def select(sites):
    grouped = defaultdict(list)
    for key,options in sites.values():
        if options:
            grouped[key].append(set(options))
    result = {}
    for key,group in sorted(grouped.items()):
        common = set.intersection(*group)
        if FALLBACK in common:
            continue
        if "Constraint_UNDEF" in common:
            result[key] = "Constraint_UNDEF"
        else:
            check(key=="Unpredictable_LS64UNSUPPORTED" and "Constraint_FAULT" in common,
                  "no qualified constraint for "+key)
            result[key] = "Constraint_FAULT"
    check(len(result)==9,"changed constraint inventory")
    return result


def apply(code,rules):
    spans = abi.census.index(code)
    region = spans[CALL]
    body = code[region].decode()
    check(code.count(BEFORE.encode())==body.count(BEFORE)==1,"constraint body drift")
    lines = ["  switch (zwhich) {"]
    for key,choice in rules.items():
        lines.append(f"    case z{key}: zcbz35791 = z{choice}; break;")
    lines.extend(["    default: zcbz35791 = z__UNKNOWN_Constraint(UNIT); break;","  }"])
    candidate = body.replace(BEFORE,"\n".join(lines))
    out = code[:region.start]+candidate.encode()+code[region.stop:]
    patch = list(difflib.unified_diff(body.splitlines(True),candidate.splitlines(True),
                                     fromfile="a/armv9.c",tofile="b/armv9.c"))
    offset = code.count(b"\n",0,region.start)
    patch[2] = re.sub(r"([-+])(\d+),",lambda m:m[1]+str(int(m[2])+offset)+",",patch[2])
    return out,"".join(patch).encode()


def inputs(packet,arm):
    sites,_ = source(packet)
    rules = select(sites)
    before,files,_ = build.inputs(packet,arm)
    model,patch = apply(before,rules)
    check(digest(model)==MODEL,"changed policy source")
    return model,files,patch,rules


def verify_folder(folder,model,files):
    check(read(folder/"armv9.c",512<<20,MODEL)==model,"changed policy input")
    for name,data in files.items():
        check(read(folder/"lib"/name,1<<20)==data,"changed runtime")
        if name.endswith(".h"):
            check(read(folder/name,1<<20)==data,"changed build header")
    read(folder/"armv9",128<<20,EXECUTABLE)
    return read(folder/"armv9.o",128<<20,OBJECT)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("packet","arm","build","gmp"):
        parser.add_argument("--"+key,type=Path,required=key in ("packet","arm"))
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out",type=Path)
    mode.add_argument("--archive",type=Path)
    a = parser.parse_args()
    model,files,patch,rules = inputs(a.packet,a.arm)
    items = {"constraints.patch":patch,"rules.json":serialized(rules)}
    report = dict(parent=build.REPORT,model=MODEL,object=OBJECT,executable=EXECUTABLE,
                  runtime=build.RUNTIME,files={k:digest(v) for k,v in items.items()})
    items["report.json"] = serialized(report)
    pin = digest(items["report.json"])
    print("Policy",pin,len(rules),"changed keys",flush=True)
    check(pin==REPORT,"different policy report")
    if a.out:
        check(a.build and a.gmp and not a.build.exists() and not a.out.exists(),
              "use a new --build, --out and specify --gmp")
        exe = build.compile_model(a.build,a.gmp,model,files,policy=True)
        check(exe==EXECUTABLE,"unexpected complete link "+exe)
        verify_folder(a.build,model,files)
        r = subprocess.run([(a.build/"armv9").resolve(),"--help"],check=True,
                           stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=30)
        check(digest(r.stdout)=="88431e70b862a9aaffd1c31726f77d98427abca07b5a87a5df403d7dee7413c0",
              "wrong emulator interface")
        a.out.mkdir()
        for k,v in items.items():
            (a.out/k).write_bytes(v)
    else:
        if a.build:
            verify_folder(a.build,model,files)
        check({p.name for p in a.archive.iterdir()}==items.keys(),"wrong policy inventory")
        for k,v in items.items():
            check(read(a.archive/k,1<<20)==v,"changed "+k)


if __name__=="__main__":
    main()
