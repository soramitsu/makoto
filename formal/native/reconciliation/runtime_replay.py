"""Repeat the sets of runtime_replay.sh whose programs come from drivers still in Python.

Every program, input and expected output comes from the recorded packet, through the
driver that produced it. Only sail.c in the link changes. For each link the original
runtime must first reproduce the recorded executable digest. That run is a link only.
runtime_replay.sh supplies the runtimes and publishes the result.
"""
import argparse
import ast
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import struct
import subprocess
from types import SimpleNamespace

import integrated_build as build
import integrated_float_trials as floats
from integrated_build import Policy as policy
import integrated_proof
import operand_proofs as proof
from operand_proofs import check, read, digest, serialized

CANDIDATE = "e06cd6c1dff1045ad8f76f38a5c2e97c2c78c97eb0480ac94b5c59ae61ed2b93"
WORKERS = 2
SLOTS = ("calls","clears a set bit","bodies differ","nonzero operand","nonzero position",
         "bit above one","position above 63","processes")
def folders(root):
    """The recorded packets and the two pinned builds under the evidence root."""
    return SimpleNamespace(evidence=root,packet=root/"qualification-sail-20261221",
        arm=root/"qualification-dispatch-20261221/arm64",effects=root/"qualification-effects-20261221",
        inner=root/"qualification-inner-20261221",joint=root/"qualification-integrated-20261222",
        closure=root/"qualification-closure-20261222",concrete=root/"qualification-concrete-20261222",
        replay=root/"qualification-concrete-20261222/replay",
        execution=root/"qualification-closure-20261222/execution",
        combined=root/"armv9-integrated-20261222",restricted=root/"armv9-policy-20261222",
        archive=None,out=True)


class Lab:
    def __init__(self,a,work):
        self.a,self.work = a,work
        self.model,self.files,_ = build.inputs(a.packet,a.arm)
        self.changed,same,_,self.rules = policy.inputs(a.packet,a.arm)
        check(same==self.files,"two recorded runtimes")
        fresh,files,self.first = build.load(a.combined)
        check(fresh==self.model and files==self.files,"combined build")
        self.second = policy.verify_folder(a.restricted,self.changed,self.files)
        self.sources = {k:read(a.sources/(k+".c"),1<<20)
                        for k in ("original","candidate","counted","broken","inverted")}
        check(self.sources["original"]==self.files["sail.c"],"recorded runtime")
        check(digest(self.sources["candidate"])==CANDIDATE,"different candidate")
        self.recorded_link = build.link
        self.serial = 0
        self.variant = None

    def folder(self,label):
        self.serial += 1
        path = self.work/f"{self.serial}-{label}"
        path.mkdir()
        return path

    def link(self,folder,driver,obj,files,flags=(),second=False):
        """The recorded link command. Its runtime check is moved to the caller."""
        saved = build.RUNTIME
        build.RUNTIME = {k:digest(v) for k,v in files.items()}
        try:
            return self.recorded_link(folder,self.a.gmp,driver,obj,files,flags,policy=second)
        finally:
            build.RUNTIME = saved

    @contextmanager
    def runtime(self,variant):
        """Replace sail.c in every link made by a recorded driver, and nothing else."""
        source = self.sources[variant]
        def link(folder,gmp,driver,obj,files,flags=(),*,policy=False):
            check({k:digest(v) for k,v in files.items()}==build.RUNTIME,"recorded runtime")
            check(gmp.resolve()==self.a.gmp,"one GMP")
            return self.link(folder,driver,obj,files|{"sail.c":source},flags,policy)
        check(self.variant is None,"nested runtime")
        page = self.folder("counts")/"page"
        page.write_bytes(bytes(4096))
        self.variant = variant
        build.link = link
        os.environ["RUNTIME_REPLAY_COUNTS"] = str(page)
        values = {}
        try:
            yield values
        finally:
            self.variant = None
            build.link = self.recorded_link
            del os.environ["RUNTIME_REPLAY_COUNTS"]
            values.update(zip(SLOTS,struct.unpack("<8Q",page.read_bytes()[:64])))

    def object(self,second):
        return self.second if second else self.first

    def reproduce(self,driver,second,pin,name):
        """Relink with the original runtime. Its digest identifies the recorded program."""
        exe = self.link(self.folder("original"),driver,self.object(second),self.files,second=second)
        check(digest(exe.read_bytes())==pin,"recorded executable "+name)

    def pair(self,driver):
        return [build.link(self.folder(str(i)),self.a.gmp,driver,self.object(i),self.files,policy=bool(i))
                for i in (0,1)]

    def variants(self,run,control=None):
        """Run the candidate, the counting copy and the wrong body.

        run() compares complete outputs with the record and raises on a difference."""
        with self.runtime("candidate") as page:
            result = run()
        check(not any(page.values()),"uncounted build wrote counts")
        with self.runtime("counted") as counts:
            check(run()==result,"counting changed the result")
        check(counts["processes"]>0,"counting build did not start")
        def wrong(name):
            with self.runtime(name):
                try:
                    (control or run)()
                except (ValueError,subprocess.CalledProcessError) as error:
                    return dict(detected=True,reason=reason(error)[:240])
            return dict(detected=False,reason="")
        row = dict(result=result,update_fbits=counts,broken=wrong("broken"))
        if counts["calls"] and not row["broken"]["detected"]:
            # On zero words the first wrong body is right when the bit is zero.
            row["inverted"] = wrong("inverted")
        return row


def reason(error):
    """A stable description, without the temporary paths in a subprocess error."""
    return str(error) if isinstance(error,ValueError) else f"exit status {error.returncode}"


def recorded(folder,pin,name="report.json"):
    return json.loads(read(folder/name,1<<20,pin))


def kept(folder,report,name,size=64<<20):
    return read(folder/name,size,report["files"][name])


def same(expected,observed,label):
    if expected==observed:
        return
    at = next((i for i,(x,y) in enumerate(zip(expected,observed)) if x!=y),min(len(expected),len(observed)))
    raise ValueError(f"{label} differs from the record at byte {at} of {len(expected)} ({len(observed)} observed)")


def whole(lab,name,driver,raw,expected,second):
    """One process, one input stream and one complete output stream."""
    def run():
        folder = lab.folder(name)
        exe = build.link(folder,lab.a.gmp,driver,lab.object(second),lab.files,policy=second)
        cp = subprocess.run([exe],input=raw,capture_output=True,cwd=folder,timeout=900)
        check(not cp.returncode and not cp.stderr,
              f"{name} exit status {cp.returncode} after {len(cp.stdout)} bytes {cp.stderr[:120]!r}")
        same(expected,cp.stdout,name)
        return dict(bytes=len(cp.stdout),output=digest(cp.stdout))
    return lab.variants(run)


def suites(lab,items,report,second):
    result = {}
    for name,driver,raw,expected,coverage in items:
        pins = report["trials"][name]
        check(pins==dict(driver=digest(driver),input=digest(raw),output=digest(expected),
              binary=pins["binary"],coverage=coverage,bytes=len(expected)),"recorded suite "+name)
        lab.reproduce(driver,second,pins["binary"],name)
        result[name] = whole(lab,name,driver,raw,expected,second)
        result[name].update(inputs=pins["input"],cases=sum(v for k,v in coverage.items() if k!="changed"),
                            coverage=coverage)
        print(name,result[name]["update_fbits"]["calls"],result[name]["broken"],flush=True)
    check(result.keys()==report["trials"].keys(),"suite inventory")
    return result


def trials(lab):
    report = recorded(lab.a.joint/"trials",build.TRIAL_REPORT)
    return suites(lab,build.trial_suites(lab.a,lab.model),report,False)


def policy_trials(lab):
    report = recorded(lab.a.joint/"policy-trials",build.POLICY_TRIAL_REPORT)
    return suites(lab,build.trial_suites(lab.a,lab.changed,lab.rules),report,True)


def linked(lab,driver,folder,report):
    """The observer shared by the scalar and vector floating-point sets."""
    check(driver==floats.driver(lab.changed)==kept(folder,report,"driver.c"),"observer")
    for i,pin in enumerate(floats.LINKS):
        lab.reproduce(driver,bool(i),pin,"observer")


def traces(folder,report,index,blobs):
    for name,data in {**blobs,"traces.json":serialized(index)}.items():
        same(kept(folder,report,name),data,name)
    return {name:digest(data) for name,data in {**blobs,"traces.json":serialized(index)}.items()}


def float_trials(lab):
    folder = lab.a.joint/"float-trials"
    report = recorded(folder,floats.REPORT)
    driver = floats.driver(lab.model)
    linked(lab,driver,folder,report)
    table = floats.forms(lab.a.packet,lab.a.arm)
    def run():
        with ThreadPoolExecutor(max_workers=WORKERS) as pool:
            counts,index,blobs = floats.collect(table,lab.pair(driver),pool.map)
        check(json.loads(serialized(counts))==report["counts"],"case counts")
        return traces(folder,report,index,blobs)
    return {"both objects":lab.variants(run)|dict(inputs=report["files"]["programs.bin"],
            cases=sum(v["programs"] for v in report["counts"].values()),
            steps=sum(v["steps"] for v in report["counts"].values()))}


def memory(lab):
    folder = lab.a.joint/"memory"
    profile = integrated_proof.MEMORY
    report = recorded(folder,profile["report"])
    selectors,tables = integrated_proof.memory_tables(lab.a,lab.model)
    driver = integrated_proof.memory_source(lab.model)
    observer = integrated_proof.memory_observer(lab.files["rts.c"])
    check(driver==kept(folder,report,"driver.c") and observer==kept(folder,report,"observer.c"),"memory observer")
    for i,name in enumerate(profile["links"]):
        lab.reproduce(driver,bool(i),profile["links"][name]["clean"],name)
    def run():
        places = {}
        for i,name in enumerate(profile["links"]):
            places[name] = lab.folder(name)
            integrated_proof.memory_link(places[name],lab.a.gmp,driver,lab.object(i),lab.files,observer,policy=bool(i))
        blobs,cases,summary,_ = integrated_proof.memory_collect(selectors,tables["words"],places,WORKERS)
        check(summary["counts"]==report["counts"],"case counts")
        blobs["trials.json"] = serialized(cases)
        for name,data in blobs.items():
            same(kept(folder,report,name),data,name)
        return {name:digest(data) for name,data in blobs.items()}
    return {"both objects":lab.variants(run)|dict(inputs=report["files"]["inputs.bin"],
            cases=sum(v["programs"] for v in report["counts"].values()),
            steps=sum(v["instructions"] for v in report["counts"].values()))}


def functions(name,names,**env):
    """Load named functions of a driver without its module imports.

    The retail modules import capstone for their schedule reconstruction, which is not
    needed to rebuild the program. Its recorded input digests check what these return."""
    tree = ast.parse(read(proof.HERE/name,1<<20).decode())
    picked = [n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name in names]
    check({n.name for n in picked}==set(names),"driver functions")
    scope = dict(env)
    exec(compile(ast.Module(picked,[]),name,"exec"),scope)
    return SimpleNamespace(**{n:scope[n] for n in names})


def continuous(exe,folder,image,limited):
    """vector_segmented.execute_continuous, with bounded output and time for the wrong runtime."""
    folder.mkdir()
    for i in range(33):
        (folder/str(i)).mkdir()
    def limit():
        resource.setrlimit(resource.RLIMIT_FSIZE,(1<<28,1<<28))
    with (folder/"control.bin").open("xb") as out,(folder/"steps.log").open("xb") as progress:
        try:
            cp = subprocess.run([exe],input=image,stdout=out,stderr=progress,cwd=folder,
                                timeout=600 if limited else None,preexec_fn=limit if limited else None)
        except subprocess.TimeoutExpired:
            return "time limit"
    return f"exit status {cp.returncode}" if cp.returncode else None


def retail(lab):
    """The complete retail image, once per object."""
    header = functions("vector_sail.py",["header"])
    run = functions("regenerated_run.py",["change","instrument","adapter","observer_inputs","flags","link"],
                    check=check,re=re,HERE=proof.HERE,sail=header,subprocess=subprocess)
    bundle = proof.run_checker("reconciliation/retail_views",
                               ["issued", lab.a.packet, proof.HERE/"retail_views/profiles.json"], [])
    items = {name: value.encode() for name, value in json.loads(bundle).items()}
    for name,data in items.items():
        check(read(lab.a.joint/"retail"/name,1<<20)==data,"retail record "+name)
    streams = json.loads(items["streams.json"])
    boot = json.loads(items["integrated-report.json"])["boot_sha256"]
    image = read(lab.a.joint/"runner/request",51<<20,boot)
    result = {}
    for name,second in (("integrated",False),("constraint-policy",True)):
        info = json.loads(items[name+"-build.json"])
        model = lab.changed if second else lab.model
        def program(variant):
            files = dict(lab.files)
            files["rts.c"] = run.instrument(files["rts.c"])
            files.update(run.adapter(model,True))
            files["armv9.o"] = lab.object(second)
            check({k:digest(v) for k,v in files.items()}==info["inputs"],"recorded retail inputs")
            files["sail.c"] = lab.sources[variant]
            folder = lab.folder("retail")
            for k,v in files.items():
                (folder/k).write_bytes(v)
            return run.link(folder,lab.a.gmp,True)
        check(digest(program("original").read_bytes())==info["exe"],"recorded retail program")
        record = {}
        for variant in ("broken","candidate","counted"):
            exe = program(variant)
            folder = exe.parent/"run"
            with lab.runtime("candidate") as counts:
                problem = continuous(exe,folder,image,variant=="broken")
            pins = {}
            for path in streams:
                with (folder/path).open("rb") if (folder/path).is_file() else open(os.devnull,"rb") as f:
                    pins[path] = hashlib.file_digest(f,"sha256").hexdigest()
            different = [k for k in streams if pins[k]!=streams[k]]
            print(name,variant,problem,len(different),"different streams",counts["calls"],flush=True)
            if variant=="broken":
                record["broken"] = dict(detected=bool(problem or different),
                                        reason=f"{problem or 'exit status 0'}, {len(different)} of {len(streams)} streams differ")
            else:
                check(not problem and not different,f"retail {variant} {problem} {different[:4]}")
                present = {str(p.relative_to(folder)) for p in folder.rglob("*") if p.is_file()}
                check(present==streams.keys(),"retail stream inventory")
                record["update_fbits" if variant=="counted" else "result"] = (
                    dict(counts) if variant=="counted" else dict(streams=digest(serialized(pins)),files=len(pins)))
            for p in folder.rglob("*"):
                if p.is_file():
                    p.unlink()
        ref = json.loads(items[name+"-report.json"])
        result[name] = record|dict(inputs=ref["boot_sha256"],cases=1,steps=ref["steps"])
    return result


def converted(lab):
    folder = lab.a.closure/"vector"
    report = recorded(folder,floats.FIXED["report"])
    driver = floats.driver(lab.model)
    linked(lab,driver,folder,report)
    sources = {k:(proof.HERE/(k+".lean")).read_text() for k in floats.FIXED["modules"]}
    forms,_ = floats.fixed_references(lab.a.concrete,lab.model,floats.abi.census.index(lab.model),sources)
    def run():
        with ThreadPoolExecutor(max_workers=WORKERS) as pool:
            counts,index,raw,_ = floats.collect_fixed(forms,lab.pair(driver),pool.map)
        check(json.loads(serialized(counts))==report["counts"],"case counts")
        return traces(folder,report,index,{"programs.bin":raw})
    return {"both objects":lab.variants(run)|dict(inputs=report["files"]["programs.bin"],
            cases=report["totals"]["programs"],steps=report["totals"]["steps"])}


def vector(lab):
    folder = lab.a.concrete/"vector"
    report = recorded(folder,floats.VECTOR["report"])
    driver = floats.driver(lab.model)
    linked(lab,driver,folder,report)
    selection = floats.vector_selection(lab.a.packet,lab.a.arm,lab.model)
    paths = floats.compare_host(selection,kept(folder,report,"hardware.bin"))
    def run():
        with ThreadPoolExecutor(max_workers=WORKERS) as pool:
            observed,index,raw = floats.collect_vectors(paths,lab.pair(driver),pool.map)
        check(observed["counts"]==report["counts"],"case counts")
        return traces(folder,report,index,{"programs.bin":raw})
    return {"both objects":lab.variants(run)|dict(inputs=report["files"]["programs.bin"],
            cases=report["total"]["programs"],steps=report["total"]["instructions"])}


SETS = {"integrated/trials":trials,"integrated/policy-trials":policy_trials,"integrated/float-trials":float_trials,
        "integrated/memory":memory,"integrated/retail":retail,"closure/vector":converted,"concrete/vector":vector}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("evidence","gmp","sources","temp","out"):
        p.add_argument("--"+name,type=Path,required=True)
    p.add_argument("--set",choices=SETS,required=True)
    args = p.parse_args()
    a = folders(args.evidence.resolve())
    a.gmp,a.sources = args.gmp.resolve(),args.sources
    args.out.write_bytes(serialized(SETS[args.set](Lab(a,args.temp.resolve()))))


if __name__=="__main__":
    main()
