"""Isolate runtime register reads and propagation out of partial catch blocks.

The stock and private compilers build the same fixture with and without
constant folding. Test every encoding through the generated C and Sail RTS.
Neither compiler nor any generated artifact is installed.
"""
import argparse
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import tarfile
from tempfile import TemporaryDirectory

import regenerate_sail as gen

check, digest = gen.pin.check, gen.digest
HERE = Path(__file__).resolve().parent
PATCH = "6c9e91fb51b4d8d34e0276b745b00265fc7a5d2e7b26c239369287e7526d1e86"
FILES = ["src/lib/constant_fold.ml","src/lib/jib_compile.ml"]
CASES = ("stock", "stock-no-fold", "fixed", "fixed-no-fold")
PLUGINS = "c coq doc latex lean lem ocaml output smt sv".split()


def patch_sources(packet, work, source):
    patch = gen.pin.read(HERE/"sail-runtime-reads.patch", 8192, PATCH)
    root = work/"source"
    release = gen.pin.read(packet/"inputs/releases/sail-0.19.tbz",32<<20,gen.pin.SAIL["0.19"][1])
    before = {}
    with tarfile.open(fileobj=io.BytesIO(release),mode="r|bz2") as archive:
        for entry in archive:
            name = entry.name.removeprefix("sail-0.19/")
            if name not in FILES:
                continue
            check(entry.isfile() and name not in before and entry.size < 1<<20,"bad source")
            data = archive.extractfile(entry).read()
            before[name] = digest(data)
            path = root/name
            path.parent.mkdir(exist_ok=True,parents=True)
            path.write_bytes(data)
    check(set(before)==set(FILES),"missing release inputs")
    subprocess.run(["git","apply","--whitespace=error","-"],cwd=root,input=patch,check=True)
    after = {k:gen.file_sha(root/k) for k in FILES}
    if source:
        check(after == {k:gen.file_sha(source/k) for k in FILES},"different patched sources")
    return dict(before=before,after=after,patch=PATCH)


def execute(folder, tool, plugins, z3, lib, gmp, mode):
    folder.mkdir()
    fixture = "RuntimeReads.sail"
    shutil.copyfile(HERE/fixture,folder/fixture)
    for name in ("tools","plugins","home","tmp"):
        (folder/name).mkdir()
    (folder/"tools/z3").symlink_to(z3.resolve(strict=True))
    tools = dict(sail=gen.file_sha(tool),z3=gen.file_sha(z3))
    for k in PLUGINS:
        name = "sail_plugin_"+k+".cmxs"
        (folder/"plugins"/name).symlink_to((plugins/name).resolve(strict=True))
        tools[name]=gen.file_sha(plugins/name)
    env = dict(PATH=str(folder/"tools")+os.pathsep+os.defpath,HOME=str(folder/"home"),
               TMPDIR=str(folder/"tmp"),SAIL_DIR=str(lib.parent),
               SAIL_PLUGIN_DIR=str(folder/"plugins"),LC_ALL="C")
    flags = ["-c","-O"] + ([] if mode.endswith("no-fold") else ["-Oconstant_fold"])
    subprocess.run([tool.resolve(),*flags,fixture,"-o","output"],cwd=folder,env=env,check=True)
    runtime = [lib/k for k in ("sail.c","sail_failure.c","sail_config.c","cJSON.c","rts.c","elf.c")]
    outputs = []
    for level in ("-O0","-O2"):
        cmd = ["clang",level,"-w","-I.","-I",lib,"-I",gmp/"include",'-DMODEL="output.c"',
               HERE/"runtime_reads.c",*runtime,"-L",gmp/"lib","-lgmp","-lz","-o","test"]
        subprocess.run(cmd,cwd=folder,check=True)
        raw = subprocess.check_output([folder/"test"],cwd=folder)
        outputs.append([list(map(int,line.split())) for line in raw.splitlines()])
    check(outputs[0]==outputs[1],"different native optimization results")
    c = (folder/"output.c").read_bytes()
    return c,dict(tools=tools,flags=flags,source=digest(c),runs=outputs)


def validate(mode, c, details):
    dynamic = mode != "stock"
    jumps = mode.startswith("fixed")
    expected = [[0,32,0,1],[1,32,0,1],[2,16 if dynamic else 32,1,int(not jumps)],[3,32,0,1]]
    check(details["source"]==digest(c) and details["runs"]==[expected,expected],"unexpected trial")
    check((b"eq_z__InstrEnc(z__ThisInstrEnc, z__T16)" in c)==dynamic,"width comparison")
    outer = c[c.index(b"\nunit zouter(enum z__InstrEnc zenc)\n"):c.index(b"\nunit zmain(unit);")]
    check(outer.count(b"have_exception = true;")==1 and
          (b"have_exception = true;\n    goto end_block_exception_" in outer)==jumps,
          "wrong unmatched catch path")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--packet",type=Path,required=True)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out",type=Path)
    mode.add_argument("--archive",type=Path)
    for key in ("stock","plugins","fixed","fixed-plugins","z3","gmp"):
        p.add_argument("--"+key,type=Path)
    args=p.parse_args()
    target=(args.out or args.archive).resolve()
    if args.out:
        check(all([args.stock,args.plugins,args.fixed,args.fixed_plugins,args.z3,args.gmp]),
              "supply the stock compiler and plugins, patched tree and plugins, Z3 and GMP")
        target.mkdir()
    else:
        prior=gen.pin.read(target/"report.json",1<<20,PIN)
        recorded=json.loads(prior)
    with TemporaryDirectory(prefix="register-read-") as tmp:
        work=Path(tmp).resolve()
        info=patch_sources(args.packet,work,args.fixed if args.out else None)
        info.update({k:gen.file_sha(HERE/k) for k in ("RuntimeReads.sail","runtime_reads.c")})
        library=gen.stage_library(args.packet/"inputs/releases/sail-0.19.tbz",work/"lib")
        info["release"]=library["archive"]
        reports={}
        for case in CASES:
            path=target/(case+".c")
            if args.out:
                fixed=case.startswith("fixed")
                tool=args.fixed/"_build/default/src/bin/sail.exe" if fixed else args.stock
                plugins=args.fixed_plugins if fixed else args.plugins
                data,details=execute(work/case,tool,plugins,args.z3,work/"lib",args.gmp.resolve(),case)
                path.write_bytes(data)
            else:
                data,details=path.read_bytes(),recorded["reports"][case]
            validate(case,data,details)
            reports[case]=details
            print(case,details["runs"][0][2],flush=True)
    result=(json.dumps(dict(inputs=info,reports=reports),sort_keys=True,indent=2)+"\n").encode()
    if args.out:
        (target/"report.json").write_bytes(result)
    else:
        check(result==prior,"incorrect read fixture or compiler patch")
    print(digest(result))


PIN="98e77c9cd278d1a351fbde92be11c3f637d77e7c4d3f560b0828b5e4f7c4b436"


if __name__=="__main__":
    main()
