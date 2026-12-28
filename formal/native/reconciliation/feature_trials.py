#!/usr/bin/env python3
"""Probe the generated feature vector in the complete repaired Arm object."""
import argparse
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

import flag_effects as flags
import translation_registers as registers

check, read, digest = flags.check, flags.read, flags.digest
gen, reset = flags.gen, flags.boot.reset
MODEL, OBJECT = flags.barrier.MODELS[0], flags.barrier.OBJECTS[0]
PIN = "025d3810021516d64c1ae6114ac4f67562bd1362f861c1b7ad3ddae306f26598"
SHIFT_BASE = "d5770a018f6fe7b4dae2eea68c1bbd807b1f3176009d91df33adc9f442bacb52"
SHIFT_FIXED = "6039a7dea71d6d06f95578187aa64555a515c1330c98d05a770eefe6370a331f"
COUNT = 258
WIDTH = COUNT+1
RECORD = COUNT+WIDTH+COUNT+2


def interface(packet, arm):
    root = packet/"inputs/new/arm-v9.4-a"
    pins = dict(gen.pin.arm(root,"new")[0]["inputs"])
    def source(name):
        return read(root/name,12 << 20,pins[name]).decode()
    sail = source("src/v8_base.sail")
    boot = source("src/reset.sail")
    names = registers.names(re.search(r"enum Feature = \{[^{}]+\}",sail)[0],False)
    initial = re.findall(r"^register (FEAT_\w+)_IMPLEMENTED : bool = (true|false)$",sail,re.M)
    defaults = dict(initial)
    check(len(initial) == len(defaults) == COUNT and defaults.keys() == set(names)
          and "register FeatureImpl : vector(259, bool)" in sail,"feature inputs")
    check("    FEAT_DoubleLock_IMPLEMENTED = false;\n    FEAT_EPAC_IMPLEMENTED = false;\n"
          "    InitVariantImplemented();\n    InitFeatureImpl();" in boot,"reset overrides")
    writes = re.findall(r"^    FeatureImpl\[num_of_Feature\((FEAT_\w+)\)\] = "
                        r"(FEAT_\w+)_IMPLEMENTED;$",sail,re.M)
    check(writes == list(zip(names,names)),"source vector order")
    model = read(arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512 << 20,MODEL)
    enum = re.search(rb"enum zFeature \{[^{}]+\};",model)[0].decode()
    layout = ("struct zz5vecz8z5boolz9 {\n  size_t len;\n  bool *data;\n};\n"
              "typedef struct zz5vecz8z5boolz9 zz5vecz8z5boolz9;")
    check(names == registers.names(enum,True) and layout.encode() in model
          and b"\nzz5vecz8z5boolz9 zFeatureImpl;\n" in model,"feature ABI")
    symbols = ["z"+name+"_IMPLEMENTED" for name in names]
    check([s.decode() for s in re.findall(rb"^bool (zFEAT_\w+_IMPLEMENTED);$",model,re.M)] == symbols,
          "wrong register list")
    api = ["unit z__InitSystem(unit);","unit zInitFeatureImpl(unit);",
           "bool zIsFeatureImplemented(enum zFeature);","int64_t znum_of_Feature(enum zFeature);",
           "bool zHaveFlagFormatExt(unit);","bool zHaveFlagManipulateExt(unit);"]
    for signature in api:
        check(("\n"+signature+"\n").encode() in model,"missing prototype "+signature)
    lines = ['#include "sail.h"','#include <stdio.h>',enum,layout,
             "extern zz5vecz8z5boolz9 zFeatureImpl;","extern bool have_exception;",
             "extern void model_init(void);","extern void model_fini(void);",*api,
             *["extern bool "+s+";" for s in symbols],
             "static bool *const reg[] = {"+",".join("&"+s for s in symbols)+"};",
             "static const enum zFeature feat[] = {"+",".join("z"+s for s in names)+"};"]
    bits = bytes(defaults[name] == "true" for name in names)
    return names, bits, ("\n".join(lines)+"\n"+DRIVER).encode()


DRIVER = r"""
enum { N = 258, WIDTH = 259 };
_Static_assert(sizeof reg / sizeof reg[0] == N && sizeof feat / sizeof feat[0] == N, "features");

static bool valid(const bool *base) {
    return !have_exception && base && zFeatureImpl.len == WIDTH && zFeatureImpl.data == base;
}

/* The record contains the register and vector images at initialization,
   all 258 lookups and the FlagM and FlagM2 helper replies, in that order. */
static int observe(bool invert) {
    const bool *base = zFeatureImpl.data;
    if (!valid(base)) return 1;
    unsigned char row[N+WIDTH+N+2];
    for (int i=0; i<N; ++i) row[i] = *reg[i];
    for (int i=0; i<WIDTH; ++i) row[N+i] = base[i];
    if (invert) {
        for (int i=0; i<N; ++i) *reg[i] = !*reg[i];
    }
    for (int i=0; i<N; ++i) {
        row[N+WIDTH+i] = zIsFeatureImplemented(feat[i]);
        if (!valid(base)) return 2;
    }
    row[2*N+WIDTH] = zHaveFlagManipulateExt(UNIT);
    row[2*N+WIDTH+1] = zHaveFlagFormatExt(UNIT);
    if (!valid(base)) return 3;
    for (int i=0; i<WIDTH; ++i) if (base[i] != row[N+i]) return 4;
    for (int i=0; i<N; ++i) if (*reg[i] != (row[i] != invert)) return 5;
    return fwrite(row,1,sizeof row,stdout) != sizeof row;
}

int main(void) {
    model_init();
    for (int i=0; i<N; ++i) if (znum_of_Feature(feat[i]) != i) return 10;
    if (observe(false)) return 11;
    if (z__InitSystem(UNIT) != UNIT || observe(false)) return 12;
    unsigned char input[WIDTH];
    for (;;) {
        size_t n = fread(input,1,sizeof input,stdin);
        if (!n && feof(stdin)) break;
        if (n != WIDTH) return 13;
        bool *base = zFeatureImpl.data;
        if (!valid(base)) return 14;
        for (int i=0; i<N; ++i) {
            *reg[i] = input[i];
            base[i] = !input[i];
        }
        base[N] = input[N];
        if (zInitFeatureImpl(UNIT) != UNIT || !valid(base)) return 15;
        if (observe(true)) return 16;
    }
    model_fini();
    return fflush(stdout) != 0;
}
"""


def samples(names,initial):
    after = bytearray(initial)
    for key in ("FEAT_DoubleLock","FEAT_EPAC"):
        after[names.index(key)] = 0
    flags_at = [names.index(k) for k in ("FEAT_FlagM","FEAT_FlagM2")]
    inputs = bytearray()
    expected = bytearray()
    def add(bits,vec):
        expected.extend(bits+vec+vec[:COUNT]+bytes(vec[i] for i in flags_at))
    add(initial,bytes(WIDTH))
    add(after,after+b"\0")
    patterns = [bytes(i == k for i in range(COUNT)) for k in range(COUNT)]
    patterns.extend([bytes(i % 2 for i in range(COUNT)),bytes(COUNT)])
    for tail in (0,1):
        for inverse in (0,1):
            for pattern in patterns:
                bits = bytes(inverse ^ b for b in pattern)
                vec = bits+bytes([tail])
                inputs.extend(vec)
                add(bits,vec)
    check(len(inputs) == 1040*WIDTH and len(expected) == 1042*RECORD and
          len({bytes(inputs[i:i+WIDTH]) for i in range(0,len(inputs),WIDTH)}) == 1040,
          "sample size or duplicate assignment")
    return bytes(inputs),bytes(expected),flags_at


def shift_runtime(mode,source):
    from operand_proofs import run_checker
    check(reset.NEW_RUNTIME["sail.c"]==SHIFT_BASE,"different Sail release")
    return run_checker("reconciliation/a32_runtime",[mode],[source])


def library(packet):
    with TemporaryDirectory() as tmp:
        root = Path(tmp)/"lib"
        gen.stage_library(packet/"inputs/releases/sail-0.19.tbz",root)
        return {name:reset.checked(root/name,pin) for name,pin in reset.NEW_RUNTIME.items()}


def link(files,obj,gmp,clang,driver,inputs,*,features=False,repaired=False):
    check(gen.file_sha(obj)==OBJECT,"wrong Arm object")
    with TemporaryDirectory() as tmp:
        root = Path(tmp).resolve()
        for name,pin in reset.NEW_RUNTIME.items():
            raw = files[name]
            check(digest(raw)==pin,"different runtime file "+name)
            if name=="sail.c" and repaired:
                raw = shift_runtime("repair",raw)
            (root/name).write_bytes(raw)
        # Keep the original basenames and object order for both builds.
        name = "features" if features else "trial"
        (root/(name+".c")).write_bytes(driver)
        exe = root/name
        subprocess.run([clang,"-Wl,-reproducible","-O0","-DHAVE_SETCONFIG","-I",gmp/"include",
                        name+".c","elf.c","rts.c","sail.c","sail_failure.c","sail_config.c","cJSON.c",
                        obj.resolve(),"-L",gmp/"lib","-lgmp","-lz","-o",exe],cwd=root,check=True)
        result = subprocess.run([exe],input=inputs,cwd=root,timeout=120,capture_output=True,check=True)
        check(not result.stderr,"unexpected native diagnostics")
        return result.stdout,gen.file_sha(exe)


def run(packet,obj,gmp,clang,driver,inputs):
    return link(library(packet),obj,gmp,clang,driver,inputs,features=True)


def compare(actual,expected):
    check(len(actual) == len(expected),"changed record count")
    if actual != expected:
        i = next(i for i,(x,y) in enumerate(zip(actual,expected)) if x != y)
        raise ValueError(f"feature record {i//RECORD} changed at byte {i%RECORD}")


def controls(data):
    rejected = {}
    for key,pos in (("register",0),("vector",COUNT),("spare",COUNT*2),
                    ("lookup",COUNT+WIDTH),("FlagM",RECORD-2),("FlagM2",RECORD-1)):
        altered = bytearray(data)
        altered[2*RECORD+pos] ^= 1
        try:
            compare(altered,data)
        except ValueError as error:
            rejected[key] = str(error)
        else:
            raise ValueError("missed changed "+key)
    return rejected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packet",type=Path,required=True)
    parser.add_argument("--arm",type=Path,required=True)
    parser.add_argument("--object",type=Path)
    parser.add_argument("--gmp",type=Path)
    parser.add_argument("--clang",type=Path,default=Path("/usr/bin/clang"))
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--archive",type=Path)
    mode.add_argument("--out",type=Path)
    args = parser.parse_args()
    names,initial,driver = interface(args.packet,args.arm)
    inputs,expected,positions = samples(names,initial)
    if args.archive:
        previous = json.loads(read(args.archive/"report.json",1 << 20,PIN))
        actual = read(args.archive/"observed.bin",1 << 20)
        exe = previous["program"]
        check(re.fullmatch("[a-f0-9]{64}",exe),"invalid program hash")
    else:
        check(args.object and args.gmp,"supply --object --gmp")
        actual,exe = run(args.packet,args.object,args.gmp.resolve(),args.clang.resolve(),driver,inputs)
    compare(actual,expected)
    data = {"features.c":driver,"observed.bin":actual,"inputs.bin":inputs}
    report = dict(model=MODEL,object=OBJECT,program=exe,features=names,flags_at=positions,
                  active_before=sum(actual[:COUNT]),active_after=sum(actual[RECORD:RECORD+COUNT]),
                  vector_before=sum(actual[COUNT:COUNT+WIDTH]),
                  vector_after=sum(actual[RECORD+COUNT:RECORD+COUNT+WIDTH]),
                  vector_width=WIDTH,record_bytes=RECORD,direct_cases=len(inputs)//WIDTH,
                  observations=len(actual)//RECORD,lookups=COUNT*(len(actual)//RECORD),
                  flag_queries=2*(len(actual)//RECORD),
                  controls=controls(actual),files={k:digest(v) for k,v in data.items()})
    data["report.json"] = (json.dumps(report,sort_keys=True,indent=2)+"\n").encode()
    sha = digest(data["report.json"])
    if args.archive:
        for name,body in data.items():
            check(read(args.archive/name,1 << 20) == body,"changed "+name)
    else:
        args.out.mkdir(parents=True,exist_ok=False)
        for name,body in data.items():
            (args.out/name).write_bytes(body)
    print("Matched 1,040 feature assignments and two default states.",report["lookups"],sha)


if __name__ == "__main__":
    main()
