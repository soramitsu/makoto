"""Replay the seeded cooperative scheduler audit on a frozen interpreter."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

import corevc_verified

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
PIN = "1c66bcda0a811e410d256bea434e25aacbd2fceabbd557f63fbd2ad77bfd24a5"
FROZEN = "784e819fe5036ad47b975a1aed677b380a0d5be52f16344537117e9f40f6bc69"
BASE = "Tasks CoreJson CoreBytes SchemaSyntax Schema RawControl RawStep RawSimulation RawProgress RawRun RawPackage".split()
NEW = "Cooperative CooperativeSchedule CooperativeLife CooperativeCells CooperativeNetwork CooperativeCore CooperativeShared CooperativeBytes".split()
NS = "Makoto.S1.Cooperative."
TARGETS = [NS+k for k in (
    "sticky", "wakeRace", "exactlyOnce", "selected", "blockedIff", "dispatch", "permutes",
    "Lifecycle.simulation", "Lifecycle.conservation", "Lifecycle.payload", "Cells.atomicStep",
    "Cells.criticalSection", "Cells.consuming", "Network.started", "Network.scheduleReady",
    "Network.deadlock", "Network.simulation", "Network.fromEntry", "Network.stopped","Network.interleavings", "Network.fromBytes")]
AUDIT = corevc_verified.theorem_audit(NEW, TARGETS, ["CooperativeBytes","CooperativeLife"])
FALSE = """import CooperativeCore
import CooperativeLife
open Makoto.S1.Cooperative
def c : Codes Nat := ⟨0,3,2⟩
def t : Meta Nat := {id := 1,permit := true,cancelled := true}
example : (park c 3 1 t).2 = some 0 := by decide
example : (park c 3 1 {t with cancelled := false}).2 = some 2 := by decide
example : (cancel c {t with wait := .join 2}).wake = some 3 := by decide
example : (sleep c 3 4 true {t with cancelled := false}).2 = some 0 := by decide
example : (Lifecycle.process (Lifecycle.fields (.done 2 1)) (.join 4)).isSome = true := by decide
example : (Cells.unlock (fun _ => some (some 1)) 2 3).isSome = true := by decide
example : (pick 1 ([⟨{id := 1,wait := .sleep never},()⟩] : Queue Unit Nat)).isSome = true := by decide
example : (draw 0).1 = 0 := by decide
"""
HOOKS = {
    "sched.rs": """
#[cfg(test)]
mod cooperative_probe;
""",
    "builtins.rs": """
#[cfg(test)]
impl Machine<'_> {
    pub(crate) fn cooperative_sync(&mut self, op: SyncOp, params: &mut [Slot]) -> X<Outcome> {
        self.sync(op, params)
    }
    pub(crate) fn cooperative_sleep(&mut self, op: HostOp, params: &mut [Slot]) -> X<Outcome> {
        self.host(op, params, IntTy::I64)
    }
}
""",
    "tests_02.rs": """
pub(crate) fn cooperative_program() -> Program { tasks_program() }
pub(crate) fn cooperative_entry(p: &Program, seed:u64) -> String {
    let r=entry_run(p,RunOptions{sched_seed:seed,..RunOptions::default()});
    assert_eq!(r.outcome,Outcome::Returned(Value::Unit));
    assert!(r.conformance.is_empty());
    assert_eq!((r.tasks_spawned,r.allocations),(2,2));
    output(&r)
}
""",
}


def hook(root, probe):
    src = root / "crates/makoto-interp/src"
    for filename, extra in HOOKS.items():
        with (src / filename).open("ab") as out:
            out.write(extra.encode())
    tests = src / "sched"
    tests.mkdir(exist_ok=True)
    (tests / "cooperative_probe.rs").write_bytes(probe)


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def canonical(v):
    return json.dumps(v, sort_keys=True, separators=(",", ":")).encode()


def digest(v):
    return sha256(v).hexdigest()


def inputs(snapshot=None):
    sources = {k: HERE / (k + ".lean") for k in BASE + NEW}
    sources["CoreJson"] = HERE.parent / "NativeProof/CoreJson.lean"
    sources["CoreBytes"] = ROOT / "formal/native/windows/CoreBytes.lean"
    files = {name+".lean": path.read_bytes() for name, path in sources.items()}
    for k in ("cooperative_probe.rs", "CooperativeVM.lean"):
        files[k] = (HERE / k).read_bytes()
    files["Audit.lean"] = AUDIT.encode()
    files["False.lean"] = FALSE.encode()
    files["driver"] = re.sub(rb'(?m)^PIN = "[0-9a-f]*"$', b'PIN = ""', Path(__file__).read_bytes())
    rust = [ROOT / k for k in ("Cargo.toml", "Cargo.lock", "examples/learn-fold/src/tree.mkt",
                                "examples/learn-fold/src/tree.spec.mkt")]
    rust += list(ROOT.glob("crates/*/Cargo.toml"))
    rust += list(ROOT.glob("std/*.mkt"))
    for name in ("interp", "core", "syntax", "base", "front", "validate"):
        rust += list((ROOT / "crates" / ("makoto-"+name) / "src").rglob("*.rs"))
    raw = {str(path.relative_to(ROOT)): path.read_bytes() for path in rust
           if not snapshot or "makoto-interp" not in path.parts}
    prefix = "crates/makoto-interp/"
    if snapshot:
        frozen = (snapshot / "interpreter.json").read_bytes()
        require(digest(frozen) == FROZEN, "different interpreter snapshot")
        raw.update({k:v.encode() for k,v in json.loads(frozen).items()})
    frozen = canonical({k:v.decode() for k,v in raw.items() if k.startswith(prefix)})
    require(digest(frozen) == FROZEN, "changed interpreter, supply --snapshot PATH to reproduce the recorded revision")
    return files, raw, frozen


def hashes(files):
    return {k: digest(v) for k,v in files.items()}


def execute(cmd, cwd, env):
    p = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    require(p.returncode == 0, p.stdout.decode(errors="replace")[-2500:])
    return p.stdout


def observe(path, files, raw):
    path.mkdir()
    for k,v in raw.items():
        f = path / k
        f.parent.mkdir(parents=True, exist_ok=True)
        f.write_bytes(v)
    # Cargo locates targets of unrelated workspace members during discovery.
    for member in (path / "crates").iterdir():
        if not (member/"src").exists():
            shutil.copytree(ROOT / "crates" / member.name / "src", member/"src")
    hook(path,files["cooperative_probe.rs"])
    env = dict(os.environ, RUSTUP_TOOLCHAIN="1.94.1", CARGO_INCREMENTAL="0", CARGO_PROFILE_TEST_DEBUG="0",
               CARGO_TARGET_DIR=str(path/"target"), MAKOTO_TASK_TRANSCRIPT=str(path/"observed"),
               MAKOTO_TASK_PROGRAM=str(path/"tasks.json"))
    log = execute(["cargo","test","--locked","--offline","--quiet","--jobs","2","-p","makoto-interp",
                   "--lib","--","--exact","sched::cooperative_probe::cooperative_observations"],path,env)
    require(b"1 passed; 0 failed" in log, "missing test")
    print("Rust observer passed", flush=True)
    return (path/"observed").read_bytes(), (path/"tasks.json").read_bytes()


def replay(root, bin_dir, files):
    root.mkdir()
    for k,v in files.items():
        if k.endswith(".lean"):
            (root / k).write_bytes(v)
    env = dict(os.environ, LEAN_PATH=str(root), LEAN_NUM_THREADS="1")
    lean = [bin_dir/"lean","-j1","-s131072","-DwarningAsError=true"]
    def build(k):
        stdout = execute([*lean, "-o", k+".olean", k+".lean"], root, env)
        require(b"sorryAx" not in stdout and b"ofReduceBool" not in stdout, "untrusted dependency")
        execute([bin_dir/"leanchecker",k],root,env)
        return stdout.decode().splitlines()
    names = BASE + NEW
    logs = {}
    with ThreadPoolExecutor(max_workers=3) as pool:
        while len(logs) < len(names):
            nxt = [k for k in names if k not in logs and
                   set(re.findall(r"^import (\w+)",files[k+".lean"].decode(),re.M)).intersection(names)
                   <= logs.keys()]
            require(nxt, "dependency cycle")
            for name, output in zip(nxt,pool.map(build,nxt),strict=True):
                logs[name] = output
            print("Checked", *nxt, flush=True)
    audit = execute([*lean,"Audit.lean"],root,env).decode().strip()
    require(re.fullmatch(r"Audited \d+ theorem declarations[.]",audit),audit)
    p = subprocess.run([*lean,"False.lean"],cwd=root,env=env,text=True,
                       stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    errors = [i for i,s in enumerate(FALSE.splitlines(),1) if s.startswith("example ")]
    require(p.returncode and list(map(int,re.findall(r"^False\.lean:(\d+):\d+: error",p.stdout,re.M))) ==
            errors and p.stdout.count("\nis false\n")==len(errors), p.stdout[:1200])
    print(audit, "Rejected",len(errors),"false claims.",flush=True)
    return dict(logs=logs,audit=audit,rejected=errors)


def verify(rs, lean):
    for i, (a,b) in enumerate(zip(rs.splitlines(),lean.splitlines(),strict=True)):
        require(a == b, f"observation {i}: {a!r} != {b!r}")
    require(rs == lean, "transcript bytes")
    return Counter(row.split()[0] for row in rs.decode().splitlines())


def main():
    p = argparse.ArgumentParser(description=__doc__)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--archive", type=Path)
    mode.add_argument("--out", type=Path)
    p.add_argument("--lean-bin", type=Path)
    p.add_argument("--snapshot", type=Path)
    args = p.parse_args()
    require(not (args.archive and args.snapshot), "--archive includes its interpreter")
    files, rust, frozen = inputs(args.archive or args.snapshot)
    if args.out:
        require(args.lean_bin and not args.out.exists(), "fresh --out needs --lean-bin and new output")
        lean = args.lean_bin.resolve()
        with TemporaryDirectory(prefix="cooperative-") as d:
            path = Path(d).resolve()
            with ThreadPoolExecutor(max_workers=2) as pool:
                obs = pool.submit(observe,path/"rust",files,rust)
                checked = replay(path/"proof",lean,files)
                rs, core = obs.result()
            (path/"proof"/"tasks.json").write_bytes(core)
            vm = execute([lean/"lean","-j1","-s131072","-DwarningAsError=true","--run","CooperativeVM.lean",
                          "tasks.json"],path/"proof",dict(os.environ,LEAN_PATH=str(path/"proof"),LEAN_NUM_THREADS="1"))
        require((files,rust,frozen) == inputs(args.snapshot), "inputs changed")
    else:
        log = (args.archive/"report.json").read_bytes()
        require(digest(log)==PIN, "changed report")
        checked = json.loads(log)["checked"]
        rs,core,vm = [(args.archive/k).read_bytes() for k in ["rust.txt","tasks.json","lean.txt"]]
    counts = verify(rs,vm)
    require(counts == dict(s=5000,p=420,h=2550,a=625,k=256,l=256,r=256), "coverage changed")
    rows = vm.splitlines(keepends=True)
    for key in counts:
        j = next(i for i,row in enumerate(rows) if row.startswith(key.encode()+b" "))
        old = rows[j]
        rows[j] = old.rsplit(b" ",1)[0]+b" 987654321\n"
        try:
            verify(rs,b"".join(rows))
        except ValueError:
            pass
        else:
            raise ValueError("undetected observation change")
        rows[j] = old
    data = {"interpreter.json":frozen,"rust.txt":rs,"lean.txt":vm,"tasks.json":core}
    report = canonical(dict(sources=hashes(files),production=hashes(rust),counts=counts,
                            checked=checked,mutations=sorted(counts),files=hashes(data)))
    print(sum(counts.values()),"observations",counts, digest(report),flush=True)
    require(not PIN or digest(report)==PIN,"changed packet")
    data["report.json"] = report
    if args.out:
        args.out.mkdir(parents=True)
        for k,v in data.items():
            (args.out / k).write_bytes(v)
    else:
        require(set(f.name for f in args.archive.iterdir()) == data.keys() and
                all((args.archive/k).read_bytes() == v for k,v in data.items()), "file inventory")


if __name__ == "__main__":
    main()
