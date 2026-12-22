"""Compare Ukehi mask operations and the Lean transfer tables on two independent locals."""
import argparse
from hashlib import sha256
import itertools
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import loop_cut

HERE = Path(__file__).resolve().parent
MASK = loop_cut.CRATES/"ukehi/src/symex/initialization.rs"
REPORT = "54c97814dcd9473eac18b901e0770e50e1704c2da6d547ee5bb6c1dbf59b6876"
RUST = """
fn mask(i: u32) -> Mask {
    let mut value = Mask::default();
    for l in 0..2 {
        match (i / (1+2*l)) % 3 {
            0 => (),
            1 => value.kill(l),
            _ => value.generate(l)
        }
    }
    value
}
fn item(x: &Mask, l: u32) -> u32 {
    match x.0.get(&l) { None => 0, Some(false) => 1, Some(true) => 2 }
}
pub(super) fn main() {
    for i in 0..9 {
        for j in 0..9 {
            let a = mask(i);
            let b = mask(j);
            let seq = a.clone().then(b.clone());
            let mut jumps = Jumps::new();
            record(&mut jumps, Jump::Continue(0), a);
            record(&mut jumps, Jump::Continue(1), mask(8));
            record(&mut jumps, Jump::Continue(0), b);
            let meet = jumps.remove(&Jump::Continue(0)).unwrap();
            let pre = Mask::default().meet(meet.clone());
            for l in 0..2 {
                println!("{} {} {} {} {} {} {} {}", i,j,l,item(&seq,l),item(&meet,l),
                    item(&pre,l),u8::from(pre.keeps(l)),item(&jumps[&Jump::Continue(1)],l));
            }
        }
    }
}
}
fn main() { observed::main(); }
"""
VM = """import audit.NativeProof.LoopInitialization
open NativeProof.LoopInitialization

def key (i l : Nat) : Bit :=
  match (i / (1+2*l)) % 3 with
  | 0 => none
  | 1 => some false
  | _ => some true

def code : Bit → Nat
  | none => 0
  | some false => 1
  | some true => 2

def main : IO Unit := do
  for i in [:9] do
    for j in [:9] do
      for l in [:2] do
        let a := key i l
        let b := key j l
        let s := code (sequence a b)
        let m := code (intersect a b)
        let p := pre [key i,key j] l
        IO.println s!"{i} {j} {l} {s} {m} {code p} {(keeps p).toNat} {code (key 8 l)}"
"""


def inputs():
    original = loop_cut.sources()
    if loop_cut.extract(original) != loop_cut.OUTPUT.read_text():
        raise ValueError("loop flags")
    mask = MASK.read_text()
    segment = mask[mask.index("use std::collections::BTreeMap;"):mask.index("struct Round {")]
    source = "mod observed {\ntype LocalId = u32;\n"+segment+RUST
    return source,VM


def oracle():
    values = [None,False,True]
    def bit(i,l):
        return values[i//3**l%3]
    def apply(action,v):
        return v if action is None else action
    def encode(f):
        lo,hi = f(False),f(True)
        if lo and not hi:
            raise ValueError("nonmonotone")
        return values.index(None if lo!=hi else lo)
    result = []
    for i,j,l in itertools.product(range(9),range(9),range(2)):
        a,b = bit(i,l),bit(j,l)
        seq = encode(lambda x:apply(b,apply(a,x)))
        meet = encode(lambda x:apply(a,x) and apply(b,x))
        pre = encode(lambda x:x and apply(a,x) and apply(b,x))
        result.append(f"{i} {j} {l} {seq} {meet} {pre} {int(pre!=1)} 2\n")
    return "".join(result)


def check(folder,source,vm):
    def execute(*argv):
        return subprocess.run(argv,cwd=folder,check=True,stdout=subprocess.PIPE,text=True,
            env=dict(os.environ,LEAN_PATH=str(folder))).stdout
    (folder/"probe.rs").write_text(source)
    execute("rustc","--edition=2021","-Adead_code","probe.rs","-o","probe")
    log = ""
    for mod in ("LoopCutSource","LoopCut","LoopInitialization"):
        rel = Path("audit/NativeProof")/(mod+".lean")
        (folder/rel.parent).mkdir(parents=True,exist_ok=True)
        (folder/rel).write_bytes((HERE/rel.name).read_bytes())
        log += execute("lean","-j1","-DwarningAsError=true","-o",rel.with_suffix(".olean"),rel)
        execute("leanchecker","audit.NativeProof."+mod)
    (folder/"Probe.lean").write_text(vm)
    if execute("./probe")!=oracle() or execute("lean","--run","Probe.lean")!=oracle():
        raise ValueError("different transfer")
    return log


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out",type=Path)
    mode.add_argument("--archive",type=Path)
    a = parser.parse_args()
    source,vm = inputs()
    if a.out:
        with TemporaryDirectory() as tmp:
            log = check(Path(tmp),source,vm)
    else:
        log = (a.archive/"axioms.txt").read_text()
    data = {"axioms.txt":log,"probe.rs":source,"Probe.lean":vm,"rows.txt":oracle()}
    seal = sha256()
    for k,v in sorted(data.items()):
        seal.update(k.encode()+b"\0"+v.encode()+b"\0")
    for name in ("LoopInitialization.lean","LoopCut.lean","LoopCutSource.lean","loop_cut.py"):
        seal.update((HERE/name).read_bytes()+b"\0")
    print("Compared 162 initialization rows",seal.hexdigest())
    if REPORT!=seal.hexdigest():
        raise ValueError("different mask proof")
    if a.out:
        a.out.mkdir(parents=True,exist_ok=False)
        for k,v in data.items():
            (a.out/k).write_text(v)
    elif ({p.name for p in a.archive.iterdir()}!=data.keys() or
          any((a.archive/k).read_bytes()!=v.encode() for k,v in data.items())):
        raise ValueError("different mask recording")


if __name__=="__main__":
    main()
