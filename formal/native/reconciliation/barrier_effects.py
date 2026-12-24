"""Follow every DMB and DSB encoding from dispatch to the emulator outcome."""
import argparse
import json
import os
import re
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

import barrier_project as project
import barrier_source as source
import terminal_retry as retry

boot = retry.boot
edges, check, read, digest = boot.edges, boot.check, boot.read, boot.digest
gen = edges.gen
HERE = Path(__file__).resolve().parent
BUILDS = ("fixed", "no-fold")
OBJECTS = ("4d9c8abf10047b6a29c4700923148894e3dee86cac7553cfd4782e8a5d600e23",
           "b20c7bcfd236821e0c78f1775b07f945020c8ede6dd0050e6b513d9cbc5f14dc")
WORDS = ((195, 0, 0xd50330bf), (197, 0, 0xd503309f), (198, 0, 0xd503323f),
         (2899, 1, 0xf57ff050), (2900, 3, 0xf3bf8f50),
         (2901, 1, 0xf57ff040), (2902, 3, 0xf3bf8f40))


def examples():
    return {f"{tag}_{i}": dict(mode=mode, tag=tag, option=i,
                                word=word+i*(1024 if tag == 198 else 256 if not mode else 1))
            for tag, mode, word in WORDS for i in range(4 if tag == 198 else 16)}


def trials(packet, arm, objects, dest, gmp, clang):
    dest.mkdir()
    for kind, obj, pin in zip(BUILDS, objects, OBJECTS, strict=True):
        model = (arm/"compiler"/kind/"arm-v9.4-a/c/armv9.c").read_bytes()
        check(gen.file_sha(obj) == pin, "wrong Arm object")
        with TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()/"build"
            meta = boot.build(packet, model, obj.resolve(), root, gmp.resolve(), clang)
            data = boot.run(root, examples())
        gen.write(dest/(kind+".json"), data)
        gen.write(dest/(kind+"-build.json"), meta)
        print(kind, sum(map(len, data.values())), digest((dest/(kind+".json")).read_bytes()), flush=True)


def c_source(parts):
    lines = ["import Barrier", "namespace NiuePay.Barrier.C",
             "set_option linter.unusedVariables false", "set_option maxRecDepth 16000"]
    stats = {}
    for name in project.ABI:
        code, stats[name] = project.project(name, parts[name])
        lines.append(code)
    return "\n".join(lines+["end NiuePay.Barrier.C",""]), stats


def cases(packet):
    tables = edges.audit.dispatch_source.read(packet/"inputs/new/arm-v9.4-a")
    lines = ["import BarrierC", "import DecodeRetry", "namespace NiuePay.Barrier",
             "open NiuePay.TopControl.Retry", "set_option maxRecDepth 65536",
             "set_option maxHeartbeats 16000000",
             "def finish (raised : Bool) : Tree := if raised then .propagate else .done",
             "def last (c : Bool) (e : End) : Option Tree := do",
             "  let .entry tag calls := e | none",
             "  let some (site, name, args) := calls.getLast? | none",
             "  guard (tag == site)", "  match tag, name, args with"]
    semantics = {}
    for tag, name in project.DECODERS.items():
        args = "op,i" if tag in (195,197) else "i"
        sail = ("Sail.nxs i" if tag == 198 else
                ("Sail.a64" if tag < 200 else "Sail.arm") +
                (" .dmb i" if tag in (195,2899,2900) else " .dsb i"))
        semantics[tag] = sail[:-1]
        lines.append(f'  | {tag}, "{name}", [{args}] =>')
        lines.append(f"    some (if c then C.{name} finish false {args.replace(',',' ')} else {sail})")
    lines.extend(["  | _, _, _ => none", ""])
    for k, row in examples().items():
        path = boot.steps(tables, row)
        final, args, bad = path[-1]
        tag, i = row["tag"], row["option"]
        expected = [int(tag == 195),i] if tag in (195,197) else [i]
        check(not bad and final.target == project.DECODERS[tag] and args == expected,
              "unexpected barrier call")
        check((row["mode"] == 3 and len(path) == 2 and path[0][0].tag == 2854 and path[0][1][1] == 14)
              or (row["mode"] != 3 and len(path) == 1), "different retry")
        calls = ",".join(f'({r.tag},"{r.target}",{a})' for r,a,_ in path)
        mode, word = row["mode"], row["word"]
        lines.extend([f"theorem trace{k} (c : Bool) : follow c {mode} {word} =",
                      f"    .entry {tag} [{calls}] := by cases c <;> rfl",
                      f"#print axioms trace{k}",
                      f"theorem same{k} (c : Bool) : last c (follow c {mode} {word}) =",
                      f"    some ({semantics[tag]}{i}) := by",
                      f"  rw [trace{k}]", "  cases c <;> rfl",
                      f"#print axioms same{k}", ""])
    return "\n".join(lines+["end NiuePay.Barrier",""])


MODELS = (edges.formals.MODEL, "8663cfdfca7511dd98a635fe9d22a352c9ecd1a119ab4d77892419a225f39f5f")
PIN = "9916c5211dc424e34fc574751a110b378c0f45e645a838c933425e5d59169366"


def inputs(packet, arm):
    files, previous, meta = retry.inputs(packet, arm)
    proof = json.loads(read(arm/"compiler/retry/report.json", 1 << 20, retry.PIN))
    retry.validate(files["RetryCases"], proof["log"])
    check(dict(**meta,log=proof["log"]) == proof, "changed parent theorem")
    base = previous | {"DecodeRetry": "", "RetryCases": proof["log"]}
    check(files.keys() == base.keys() and len(base) == 89, "different theorem imports")
    full = edges.sources(packet)[0]
    sail = source.source(full)
    runtime = source.runtime(packet)
    models = {}
    headers = {}
    for kind, pin in zip(BUILDS, MODELS, strict=True):
        model = read(arm/"compiler"/kind/"arm-v9.4-a/c/armv9.c", 512 << 20, pin)
        headers[kind] = digest(boot.reset.abi(model).encode())
        models[kind] = source.extract(model, kind == "no-fold")
        del model
    fixed = models["fixed"]
    source.compare(fixed, models["no-fold"])
    emitted, stats = c_source(fixed)
    new = dict(Barrier=(HERE/"Barrier.lean").read_text(),
               BarrierOutcome=(HERE/"BarrierOutcome.lean").read_text(),
               BarrierC=emitted, BarrierCases=cases(packet))
    ids = {k: {n:digest(v) for n,v in raw.items()} for k,raw in models.items()}
    return (files, base, new, fixed, headers,
            dict(parent=retry.PIN, sail=sail, runtime=runtime, definitions=ids, projected=stats))


def wrong(parts):
    # Use real assignments, preserving ABI and control-flow syntax. The reader
    # must still accept the edited body. The corresponding equality must fail.
    dsb = "zexecute_"+project.ARM+"DSB_Op_A_txt"
    dmb = dsb.replace("DSB","DMB")
    a64 = "zexecute_"+project.A64+"dsb"
    changes = [(dsb, b"zb__11 >> INT64_C(3)", b"zb__11 >> INT64_C(2)", 2901, 4),
               (dsb, b"zIsHCRXEL2Enabled(UNIT)", b"zEL2Enabled(UNIT)", 2902, 3),
               (dmb, b"zdomain = zMBReqDomain_OuterShareable;",
                b"zdomain = zMBReqDomain_InnerShareable;", 2899, 1),
               (dmb, b"== UINT64_C(0b10)", b"== UINT64_C(0b11)", 2900, 5),
               (a64, b"if (have_exception)", b"if (false)", 197, 1),
               (project.DECODERS[197], b"== UINT64_C(0x4)", b"== UINT64_C(0x5)", 197, 4),
               (project.DECODERS[198], b"znXS = true;", b"znXS = false;", 198, 1)]
    lines = ["import Barrier", "namespace NiuePay.Barrier",
             "set_option linter.unusedVariables false", "set_option maxRecDepth 16000",
             "set_option maxHeartbeats 16000000"]
    expected = []
    for j,(name, old, edit, tag, i) in enumerate(changes):
        check(old in parts[name], "missing mutation site")
        decoder = project.DECODERS[tag]
        body = ("zexecute_"+project.ARM+("DMB" if tag < 2901 else "DSB")+"_Op_A_txt"
                if tag > 200 else a64)
        lines.append(f"namespace Wrong{j}")
        for k in (body,decoder):
            raw = parts[k].replace(old, edit, 1) if k == name else parts[k]
            lines.extend(project.project(k, raw)[0].splitlines())
        args = f"0 {i}" if tag == 197 else str(i)
        goal = (f"Sail.nxs {i}" if tag == 198 else f"Sail.a64 .dsb {i}" if tag == 197
                else "Sail.arm " + (".dsb " if tag >= 2901 else ".dmb ") + str(i))
        expected.append(len(lines)+1)
        lines.extend([f"theorem edit{j} : {decoder} (fun p => if p then .propagate else .done) "
                      f"false {args} = {goal} := by rfl", f"end Wrong{j}"])
    return "\n".join(lines+["end NiuePay.Barrier",""]), expected


def reject(lean, work, edits, expected):
    (work/"BarrierEdits.lean").write_text(edits)
    cp = subprocess.run([lean/"lean","-j1","-s131072","BarrierEdits.lean"], cwd=work,
                        env=dict(os.environ,LEAN_PATH=str(work),LEAN_NUM_THREADS="1"),
                        capture_output=True, text=True, timeout=240)
    errors = re.findall(r"^BarrierEdits.lean:(\d+):\d+: error: (.*)$",cp.stdout,re.M)
    check(cp.returncode == 1 and not cp.stderr and cp.stdout.count("error:") == len(expected)
          and [int(n) for n,_ in errors] == expected
          and all("rfl" in x and "failed" in x for _,x in errors),
          "unexpected negative results "+repr(errors)+cp.stdout[-260:])
    return cp.stdout


def logs_check(logs, new):
    check(set(logs) == set(new), "lost barrier module")
    count = 0
    for name, text in new.items():
        decls = re.findall(r"^#print axioms (\w+)$",text,re.M)
        for k, s in zip(decls, logs[name].splitlines(),strict=True):
            prefix = f"'NiuePay.Barrier.{k}' depends on axioms: "
            axioms = ("[propext]" if name == "BarrierCases" else "[propext, Quot.sound]"
                      if k in ("arm_exit","run_related") else "[propext, Classical.choice, Quot.sound]")
            check(s == prefix+axioms, "unexpected proof assumptions "+s)
            count += 1
    check(count == 204, "wrong conclusion count")
    return count


def inspect(arm, data):
    former = arm/"compiler/terminal-boot"
    parent = json.loads(read(former/"report.json", 1<<20, boot.PIN))
    captured = json.loads(read(former/"observed.json", 2<<20, parent["observations"]))
    overlap = {(v["mode"],v["word"]): captured[k] for k,v in parent["examples"].items()
               if v["tag"] in boot.DSB}
    check(len(overlap) == 4 and data.keys() == examples().keys(), "wrong barrier coverage")
    fields = boot.reset.FIELDS.copy()
    fields.insert(fields.index("PAN"), "C")
    before = {}
    count = failed = 0
    for k, row in examples().items():
        mode, word, tag, i = (row[s] for s in ("mode","word","tag","option"))
        abort = tag in (2901,2902) and i in (0,4)
        check(len(data[k]) == (16 if mode else 1), "wrong flag coverage")
        if abort:
            check(data[k] == overlap.pop((mode, word)), "changed assertion record")
        for flags, (status, err, pair) in enumerate(data[k]):
            count += 1
            prior = dict(zip(fields, pair[0], strict=True))
            check(prior == before.setdefault((mode,flags),prior), "inconsistent boot")
            check(prior["pc"] == (4096 if mode else 0) and prior["EL"] == (0 if mode else 3)
                  and prior["nRW"] == int(bool(mode)) and prior["T"] == int(mode == 3)
                  and prior["IT"] == prior["exception"] == 0 and
                  sum(prior[b] << j for j,b in enumerate("VCZN")) == flags, "bad entry")
            if abort:
                check((status,err,len(pair)) == (1,boot.ASSERT,1), "bad assertion")
                failed += 1
                continue
            check((status,err,len(pair)) == (0,"",2), "unexpected exit")
            target = dict(prior, pc=prior["pc"]+4, enc=mode, opcode=word, see=tag,
                          cond=14, taken=0, branch=prior["branch"] if mode else 10)
            check(dict(zip(fields, pair[1], strict=True)) == target, "changed post-state")
    check(not overlap and (count,failed) == (1060,64), "wrong totals")
    return dict(total=count, assertions=failed, returns=count-failed, fields=len(fields))


def native(arm, root, headers):
    builds, observations = {}, []
    for kind, model, obj in zip(BUILDS, MODELS, OBJECTS, strict=True):
        meta = json.loads(read(root/(kind+"-build.json"), 1<<16))
        check(meta == dict(model=model,object=obj,driver=digest(boot.driver().encode()),
              header=headers[kind],program=meta["program"]) and
              re.fullmatch("[0-9a-f]{64}",meta["program"]), "changed native build")
        builds[kind] = meta
        observations.append(read(root/(kind+".json"), 2<<20))
    check(observations[0] == observations[1], "native runs diverged")
    return dict(builds=builds, observations=digest(observations[0]),
                per_build=inspect(arm,json.loads(observations[0])))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--packet",type=Path,required=True)
    p.add_argument("--arm",type=Path,required=True)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--archive",type=Path)
    mode.add_argument("--out",type=Path)
    p.add_argument("--objects",type=Path,nargs=2,metavar=("FIXED","NO_FOLD"))
    p.add_argument("--lean-bin",type=Path)
    p.add_argument("--clang",type=Path,default=Path("/usr/bin/clang"))
    p.add_argument("--gmp",type=Path)
    p.add_argument("--jobs",type=int,choices=range(1,6),default=2)
    a = p.parse_args()
    files, base, new, parts, headers, meta = inputs(a.packet, a.arm)
    edits, expected = wrong(parts)
    modules = new | {"BarrierEdits": edits}
    if a.archive:
        report = json.loads(read(a.archive/"report.json",1<<20,PIN))
        for k,s in modules.items():
            check(read(a.archive/(k+".lean"),1<<20) == s.encode(), "changed module "+k)
        logs = report["logs"]
        diagnostics = read(a.archive/"edits.log",1<<20)
        runs = a.archive/"runs"
    else:
        check(a.gmp and a.objects and a.lean_bin, "supply --lean-bin --objects and --gmp")
        a.out.mkdir()
        runs = a.out/"runs"
        trials(a.packet,a.arm,a.objects,runs,a.gmp,a.clang)
        with TemporaryDirectory() as tmp:
            work = Path(tmp).resolve()/"proof"
            logs = edges.audit.replay(files|new,work,a.lean_bin.resolve(),a.jobs)
            for k,v in base.items():
                check(logs.pop(k) == v, "changed parent "+k)
            diagnostics = reject(a.lean_bin.resolve(),work,edits,expected).encode()
    result = summarize(meta, modules, logs, diagnostics, headers, a.arm, runs, expected)
    if a.archive:
        check(result == report, "changed barrier evidence")
        print("Matched 100 barrier words, 204 proof checks, seven edits and 2,120 reset trials offline.")
    else:
        save(a.out,modules,diagnostics,result)


def summarize(meta, modules, logs, diagnostics, headers, arm, runs, expected):
    messages = re.findall(rb"^BarrierEdits.lean:(\d+):\d+: error: (.*)$",diagnostics,re.M)
    check(len(expected) == 7 and [int(i) for i,_ in messages] == expected and
          all(b"rfl" in s and b"failed" in s for _,s in messages), "wrong controls")
    new = {k:s for k,s in modules.items() if k != "BarrierEdits"}
    return dict(**meta, instructions=examples(), logs=logs, negative=digest(diagnostics),
                modules={k:digest(s.encode()) for k,s in modules.items()},
                declarations=logs_check(logs,new), native=native(arm,runs,headers))


def save(root,modules,diagnostics,result):
    for k,s in modules.items():
        (root/(k+".lean")).write_text(s)
    (root/"edits.log").write_bytes(diagnostics)
    gen.write(root/"report.json",result)
    print(result["native"]["per_build"],gen.file_sha(root/"report.json"))


if __name__ == "__main__":
    main()
