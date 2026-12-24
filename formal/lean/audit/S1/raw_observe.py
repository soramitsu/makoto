"""Read-only observations of the reference driver's control and dynamic choices."""
from pathlib import Path
from hashlib import sha256
import json
import os
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
EXEC = "crates/makoto-interp/src/exec.rs"


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def digest(raw):
    return sha256(raw).hexdigest()


def instrument(src):
    def before(anchor, extra):
        nonlocal src
        check(src.count(anchor) == 1, f"non-unique reference point {anchor}")
        src = src.replace(anchor, extra + "\n            " + anchor)

    before("let step = match fr.conts.last_mut() {", """
            let (audit_mode,audit_pc,audit_site) = match fr.conts.last().unwrap() {
                Cont::Block {stmts,pc} => (0,*pc,stmts.get(*pc).map_or(0, |s| s.site.0)),
                Cont::Loop {s,phase,..} => (match phase {
                    LoopPhase::Top=>1,LoopPhase::Head=>2,LoopPhase::Body=>3
                },0,s.site.0)
            };
            eprintln!("P {} {} {} {} {} {}", self.cur.id, fr.fid.0, depth,
                audit_mode,audit_pc,audit_site);""")
    before("fr.conts.pop();\n                        continue;", 'eprintln!("A 8");')
    before("fr.lock_switched = true;", 'eprintln!("A 9");')
    before("match step {\n                Step::Next => {}", """
            eprintln!("A {}",match &step {
                Step::Next=>0, Step::Loop(_)=>1, Step::Enter(_)=>2, Step::Call(_)=>3,
                Step::Return(_)=>4, Step::Break(_)=>5, Step::Continue(_)=>6,
                Step::Switch=>7, Step::Descend{..}=>10
            });""")
    for b, i in (("true",0),("false",1)):
        anchor = f"Value::Bool({b}) => Ok(Step::Enter({'then' if i == 0 else 'else'}_block)),"
        check(src.count(anchor) == 1, "branch point")
        src = src.replace(anchor,anchor.replace("=> ",f'=> {{ eprintln!("V {i}"); ').replace(")),",")) },"))
    before("return Ok(Step::Enter(&arm.body));",
           'eprintln!("V {}",arms.iter().position(|a| std::ptr::eq(a,arm)).unwrap());')
    return src


def prepare(tree):
    tree.mkdir()
    for name in ("Cargo.toml","Cargo.lock"):
        shutil.copyfile(ROOT / name,tree / name)
    shutil.copytree(ROOT / "crates",tree / "crates",ignore=shutil.ignore_patterns("target",".git"))
    shutil.copytree(ROOT / "std",tree / "std")
    target = tree / EXEC
    target.write_text(instrument(target.read_text()))
    dest = target.parent.parent / "examples" / "control_observer.rs"
    dest.parent.mkdir(exist_ok=True)
    shutil.copyfile(HERE / "raw_observe.rs",dest)


def observe(tree, directory):
    directory.mkdir()
    log = tree / "run.log"
    cmd = ["cargo","run","-q","--locked","--offline","-p","makoto-interp",
           "--example","control_observer","--",str(directory.resolve())]
    with log.open("w") as file:
        p = subprocess.run(cmd, cwd=tree, env=dict(os.environ,CARGO_TARGET_DIR=str(tree / "target")),
                           stdout=file,stderr=subprocess.STDOUT)
    check(p.returncode == 0, log.read_text()[-1800:])
    return log.read_text()



def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",",":"), ensure_ascii=False).encode()


def traces(log):
    result = {}
    case = None
    action = False
    for line in log.splitlines():
        key,*rest = line.split()
        if key == "R":
            check(case is None, "nested run")
            name,steps,depth = rest
            case = [int(steps),int(depth),0,0,[]]
            action = False
        elif key == "P":
            check(case and not action and len(rest) == 6, "missing action")
            action = True
            case[-1].append([*map(int,rest),11,0])
        elif key == "V":
            check(action, "misplaced branch decision")
            case[-1][-1][-1] = int(rest[0])
        elif key == "A":
            check(action and len(rest) == 1, "misplaced action")
            case[-1][-1][-2] = int(rest[0])
            action = False
        elif key == "F":
            case[2:4] = map(int,rest)
            result.setdefault(name,[]).append(case)
            case = None
        else:
            raise ValueError("unexpected observer output " + line)
    check(len(result) == 12 and all(len(v) == 4 for v in result.values()) and case is None,
          "incomplete execution matrix")
    return {name: canonical(runs) for name,runs in result.items()}


def artifacts(log, cores):
    outputs = {"rust.txt": log.encode()}
    for name, runs in traces(log).items():
        raw = (cores / (name + ".json")).read_bytes()
        check(canonical(json.loads(raw)) == raw, f"noncanonical {name}")
        outputs[name + ".json"] = raw
        outputs[name + ".runs"] = runs
    return outputs

