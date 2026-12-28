"""Repeat the recorded native executions with the repaired update_fbits and count its calls.

Every program, input and expected output comes from the recorded packet, through the
driver that produced it. Only sail.c in the link changes. For each link the original
runtime must first reproduce the recorded executable digest. That run is a link only.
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
from tempfile import TemporaryDirectory
from types import SimpleNamespace

import closure_execution
import closure_state
import closure_vector
import concrete_replay
import concrete_scalar
import concrete_supplement
import concrete_vector
import integrated_build as build
import integrated_float_trials as floats
import integrated_memory
import integrated_memory_driver
import integrated_observations
import integrated_policy as policy
import integrated_policy_trials
import integrated_trials
import operand_proofs as proof
import runtime_repair as repair
import semantics_bits
from open_operands import check, read
from operand_proofs import digest, serialized

CANDIDATE = "e06cd6c1dff1045ad8f76f38a5c2e97c2c78c97eb0480ac94b5c59ae61ed2b93"
WORKERS = 2
SLOTS = ("calls","clears a set bit","bodies differ","nonzero operand","nonzero position",
         "bit above one","position above 63","processes")
BODY = """fbits update_fbits(const fbits op, const uint64_t n, const fbits bit)
{
     const fbits mask = UINT64_C(1) << n;
     return (bit & 1) == 1 ? op | mask : op & ~mask;
}
"""
COUNTED = r"""
#include <fcntl.h>
#include <sys/mman.h>
#include <unistd.h>
static uint64_t *replay_count;
static void replay_add(unsigned slot, bool hit)
{
     if (hit) __atomic_fetch_add(replay_count + slot, 1, __ATOMIC_RELAXED);
}
/* One shared page, so that children which leave through _exit are counted too. */
__attribute__((constructor)) static void replay_open(void)
{
     const char *name = getenv("RUNTIME_REPLAY_COUNTS");
     const int f = name ? open(name, O_RDWR) : -1;
     if (f < 0) _exit(97);
     replay_count = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_SHARED, f, 0);
     if (replay_count == MAP_FAILED) _exit(98);
     close(f);
     replay_add(7, true);
}
fbits update_fbits(const fbits op, const uint64_t n, const fbits bit)
{
     const fbits mask = UINT64_C(1) << n;
     const fbits result = (bit & 1) == 1 ? op | mask : op & ~mask;
     /* The body before the repair. */
     const fbits before = (bit & 1) == 1 ? op | (bit << n) : op & ~(bit << n);
     replay_add(0, true);
     replay_add(1, (bit & 1) == 0 && (op & mask) != 0);
     replay_add(2, before != result);
     replay_add(3, op != 0);
     replay_add(4, n != 0);
     replay_add(5, bit > 1);
     replay_add(6, n > 63);
     return result;
}
"""
BROKEN = """fbits update_fbits(const fbits op, const uint64_t n, const fbits bit)
{
     return op;
}
"""
INVERTED = """fbits update_fbits(const fbits op, const uint64_t n, const fbits bit)
{
     const fbits mask = UINT64_C(1) << n;
     return (bit & 1) == 1 ? op & ~mask : op | mask;
}
"""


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
        candidate,_ = semantics_bits.repair(self.files["sail.c"])
        check(digest(candidate)==CANDIDATE,"different candidate")
        text = candidate.decode()
        self.sources = {"original":self.files["sail.c"],"candidate":candidate,
                        "counted":repair.swap(text,BODY,COUNTED).encode(),
                        "broken":repair.swap(text,BODY,BROKEN).encode(),
                        "inverted":repair.swap(text,BODY,INVERTED).encode()}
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
    report = recorded(lab.a.joint/"trials",integrated_trials.REPORT)
    return suites(lab,integrated_trials.suites(lab.a,lab.model),report,False)


def policy_trials(lab):
    report = recorded(lab.a.joint/"policy-trials",integrated_policy_trials.REPORT)
    return suites(lab,integrated_policy_trials.suites(lab.a,lab.changed,lab.rules),report,True)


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
    report = recorded(folder,integrated_memory.REPORT)
    selectors,tables = integrated_memory.binding.checked(lab.a,lab.model)
    driver = integrated_memory_driver.source(lab.model)
    observer = integrated_memory_driver.instrument(lab.files["rts.c"])
    check(driver==kept(folder,report,"driver.c") and observer==kept(folder,report,"observer.c"),"memory observer")
    for i,name in enumerate(integrated_memory.EXECUTABLES):
        lab.reproduce(driver,bool(i),integrated_memory.EXECUTABLES[name]["clean"],name)
    def run():
        places = {}
        for i,name in enumerate(integrated_memory.EXECUTABLES):
            places[name] = lab.folder(name)
            integrated_memory_driver.link(places[name],lab.a.gmp,driver,lab.object(i),lab.files,observer,policy=bool(i))
        with ThreadPoolExecutor(max_workers=WORKERS) as pool:
            blobs,cases,counts,_ = integrated_memory.collect(selectors,tables["words"],places,pool.map)
        check(json.loads(serialized(counts))==report["counts"],"case counts")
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
    """vector_continuous.execute, with bounded output and time for the wrong runtime."""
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
    items = integrated_observations.expected(lab.a.packet)
    check(digest(items["report.json"])==integrated_observations.REPORT,"retail record")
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


def sequences(lab,driver,keys,full,image,schedule,folder,report,seeds):
    """Direct Sail-target calls with the complete register bank and byte traffic."""
    a = SimpleNamespace(build=lab.a.restricted,gmp=lab.a.gmp)
    inputs = closure_state.encode(full,image,schedule)
    check(digest(driver)==report["driver"] and digest(inputs)==report["inputs"],"recorded sequence inputs")
    def run():
        plain,log = closure_state.native(lab.folder("bank"),a,lab.changed,lab.files,driver,inputs)
        check(digest(plain)==report["native"],"register bank differs from the pinned digest")
        same(kept(folder,report,"native.txt"),log,"byte traffic")
        first,bank = closure_state.reduce_bank(plain,keys,full,schedule)
        same(seeds,first,"initial bank")
        same(kept(folder,report,"bank.txt"),bank,"register changes")
        return dict(bank=digest(plain),bytes=len(plain),traffic=digest(log))
    return {"policy object":lab.variants(run)|dict(inputs=digest(inputs),cases=len(full))}


def execution(lab):
    folder = lab.a.closure/"execution"
    report = recorded(folder,closure_execution.REPORT)
    _,_,driver,keys,programs,sigs = closure_state.generate(lab.a)
    full,_,image,schedule = closure_state.prepare(lab.a,programs,sigs)
    return sequences(lab,driver,keys,full,image,schedule,folder,report,kept(folder,report,"seeds.txt"))


def atomic(lab):
    folder = lab.a.closure/"atomic"
    report = recorded(folder,closure_execution.ATOMIC_REPORT)
    _,_,direct,keys,_,_ = closure_state.generate(lab.a)
    _,full,schedule,image = closure_execution.atomic_corpus()
    parent = recorded(lab.a.execution,closure_execution.REPORT)
    return sequences(lab,closure_execution.atomic_driver(direct),keys,full,image,schedule,folder,report,
                     kept(lab.a.execution,parent,"seeds.txt"))


def storage(lab):
    folder = lab.a.closure/"storage"
    report = recorded(folder,json.loads((closure_execution.STORAGE/"proof.json").read_bytes())["report"])
    driver = (proof.HERE/"closure_storage.c").read_bytes()
    raw,_ = closure_execution.storage_samples()
    check(digest(driver)==report["driver"] and digest(raw)==report["inputs"],"storage probe")
    result = whole(lab,"storage",driver,raw,kept(folder,report,"probe.bin"),True)
    return {"RAM and tag probe":result|dict(inputs=digest(raw),cases=len(raw)//24)}


def converted(lab):
    folder = lab.a.closure/"vector"
    report = recorded(folder,closure_vector.REPORT)
    driver = floats.driver(lab.model)
    linked(lab,driver,folder,report)
    sources = {k:(proof.HERE/(k+".lean")).read_text() for k in closure_vector.NAMES}
    forms,_ = closure_vector.references(lab.a.concrete,lab.model,closure_vector.abi.census.index(lab.model),sources)
    closure_vector.trials.ThreadPoolExecutor = lambda max_workers: ThreadPoolExecutor(max_workers=WORKERS)
    def run():
        counts,index,raw = closure_vector.trials.execute(forms,lab.pair(driver))
        check(json.loads(serialized(counts))==report["counts"],"case counts")
        return traces(folder,report,index,{"programs.bin":raw})
    return {"both objects":lab.variants(run)|dict(inputs=report["files"]["programs.bin"],
            cases=report["totals"]["programs"],steps=report["totals"]["steps"])}


def traffic(lab,driver,requests,plain,targets):
    """RAM capture with the runtime selected by the current variant."""
    folder = lab.folder("traffic")
    source = lab.sources[lab.variant]
    exe = lab.link(folder,driver,lab.second,lab.files|{"rts.c":concrete_replay.ram_instrument(lab.files["rts.c"]),
                                                       "sail.c":source},second=True)
    cp = subprocess.run([exe,"memory.log"],cwd=folder,input=requests,capture_output=True,timeout=900,check=True)
    check(not cp.stderr,"traffic diagnostics")
    same(plain,read(folder/"memory.log",64<<20),"observed bank")
    return concrete_replay.ram_gather(requests,plain,cp.stdout,targets)


def direct(lab,driver,requests,plain):
    folder = lab.folder("direct")
    exe = build.link(folder,lab.a.gmp,driver,lab.second,lab.files,policy=True)
    cp = subprocess.run([exe,"plain"],cwd=folder,input=requests,capture_output=True,timeout=900)
    check(not cp.returncode and not cp.stderr and not cp.stdout,f"direct exit status {cp.returncode}")
    same(plain,read(folder/"plain",64<<20),"direct bank")
    return folder


def replayed(lab):
    folder = lab.a.replay
    report = recorded(folder,concrete_replay.REPORT)
    model,runtime,driver,probes,helpers,requests,_ = concrete_replay.generate(lab.a)
    check(digest(driver)==report["direct"] and digest(probes)==report["instrumentation"] and
          requests==kept(folder,report,"cases.bin") and helpers==kept(folder,report,"helpers.txt"),"replay inputs")
    seeds,_ = concrete_replay.initial.initial(driver,model[:model.index(b"unit zexecute_")].decode(),
                                              policy.source(lab.a.packet)[1])
    check(digest(seeds)==report["seed_driver"],"seed driver")
    files = {k:kept(folder,report,k) for k in ("direct.log","paired.log","seeds.txt","c-memory.txt")}
    # The recorder includes the complete model. Its object does not depend on sail.c.
    place = lab.folder("recorder")
    for k,v in lab.files.items():
        if k.endswith(".h"):
            (place/k).write_bytes(v)
    (place/"merged.c").write_bytes(model+probes)
    gmp = lab.a.gmp
    subprocess.run(["/usr/bin/clang","-I",gmp/"include","-DHAVE_SETCONFIG","-O0","-w","-Dmain=armv9main",
                    "-c","merged.c"],cwd=place,check=True)
    merged = (place/"merged.o").read_bytes()
    def run():
        base = direct(lab,driver,requests,files["direct.log"])
        (base/"merged.o").write_bytes(merged)
        subprocess.run(["/usr/bin/clang","-I",gmp/"include","-DHAVE_SETCONFIG","-O0","-Wl,-reproducible",
                        *build.SOURCES,"merged.o","-L",gmp/"lib","-lgmp","-lz","-o","recorder"],cwd=base,check=True)
        cp = subprocess.run([base/"recorder","pairs"],cwd=base,input=requests,capture_output=True,timeout=900)
        check(not cp.returncode and not cp.stderr and not cp.stdout,"recorder diagnostics")
        same(files["paired.log"],read(base/"pairs",64<<20),"helper observations")
        exe = build.link(lab.folder("seeds"),gmp,seeds,lab.second,lab.files,policy=True)
        same(files["seeds.txt"],repair.output(exe),"initial banks")
        same(files["c-memory.txt"],traffic(lab,driver,requests,files["direct.log"],2090),"byte traffic")
        return {k:digest(v) for k,v in files.items()}
    return {"policy object":lab.variants(run)|dict(inputs=digest(requests),cases=report["original_executions"],
            distinct=report["cases"])}


def supplement(lab):
    folder = lab.a.concrete/"supplement"
    report = recorded(folder,concrete_supplement.PIN)
    _,_,_,driver,requests,_ = concrete_supplement.generate(lab.a)
    check(digest(driver)==report["driver"] and requests==kept(folder,report,"cases.bin"),"supplement inputs")
    plain,log = (kept(folder,report,k) for k in ("direct.log","c-memory.txt"))
    def run():
        direct(lab,driver,requests,plain)
        same(log,traffic(lab,driver,requests,plain,483),"byte traffic")
        return {"direct.log":digest(plain),"c-memory.txt":digest(log)}
    return {"policy object":lab.variants(run)|dict(inputs=digest(requests),cases=len(plain.splitlines()),
            distinct=len(plain.splitlines())//2)}


def scalar(lab):
    folder = lab.a.concrete/"scalar"
    report = recorded(folder,concrete_scalar.REPORT)
    raw = kept(folder,report,"inputs.bin")
    result = whole(lab,"scalar",kept(folder,report,"driver.c"),raw,kept(folder,report,"outputs.bin"),True)
    return {"policy object":result|dict(inputs=digest(raw),cases=report["states"])}


def vector(lab):
    folder = lab.a.concrete/"vector"
    report = recorded(folder,concrete_vector.REPORT)
    driver = floats.driver(lab.model)
    linked(lab,driver,folder,report)
    words,bindings = concrete_vector.select.selected(lab.a.packet,lab.a.arm,lab.model)
    forms,rejected = concrete_vector.conversion.forms(words)
    valid,invalid,paths = concrete_vector.compare_host(words,kept(folder,report,"hardware.bin"),forms,rejected)
    concrete_vector.cover(words,bindings,valid)
    def run():
        with ThreadPoolExecutor(max_workers=WORKERS) as pool:
            counts,index,raw = concrete_vector.collect(valid,invalid,paths,forms,lab.pair(driver),pool.map)
        check(json.loads(serialized(counts))==report["counts"],"case counts")
        return traces(folder,report,index,{"programs.bin":raw})
    return {"both objects":lab.variants(run)|dict(inputs=report["files"]["programs.bin"],
            cases=report["total"]["programs"],steps=report["total"]["instructions"])}


SETS = {"integrated/trials":trials,"integrated/policy-trials":policy_trials,"integrated/float-trials":float_trials,
        "integrated/memory":memory,"integrated/retail":retail,"closure/execution":execution,
        "closure/storage":storage,"closure/vector":converted,"closure/atomic":atomic,
        "concrete/replay":replayed,"concrete/supplement":supplement,"concrete/scalar":scalar,
        "concrete/vector":vector}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("evidence","gmp","out"):
        p.add_argument("--"+name,type=Path,required=True)
    p.add_argument("--set",action="append",choices=SETS,required=True)
    p.add_argument("--temp",type=Path)
    args = p.parse_args()
    a = folders(args.evidence.resolve())
    a.gmp = args.gmp.resolve()
    args.out.mkdir(parents=True,exist_ok=True)
    for name in args.set:
        target = args.out/(name.replace("/","-")+".json")
        check(not target.exists(),"existing result "+target.name)
        with TemporaryDirectory(dir=args.temp) as tmp:
            result = SETS[name](Lab(a,Path(tmp).resolve()))
        target.write_bytes(serialized(result))
        print(name,digest(target.read_bytes()),json.dumps({k:v["update_fbits"] for k,v in result.items()}),flush=True)


if __name__=="__main__":
    main()
