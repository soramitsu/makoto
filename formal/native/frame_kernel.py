"""Replay a native frame translation's bitvector theorem and its LRAT evidence."""
import os
from pathlib import Path
import subprocess

from core_lrat import replay

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parent / "lean"


def verify(folder, module, theorem, source, *, namespace_audit=False):
    folder = Path(folder).resolve()
    folder.mkdir(parents=True,exist_ok=True)
    path = folder/(module+".lean")
    extra=""
    if "Norito.SliceDistance.word_distance" in source:
        audit_module(folder,"SliceDistance")
        extra="import audit.Norito.SliceDistance\n"
    audit = (HERE / "core_axioms.lean.inc").read_text() + f"\nrun_cmd checkCoreAxioms `{theorem} true\n"
    if namespace_audit:
        audit = f"\nnamespace {module}.Audit\n{audit}\nend {module}.Audit\n"
    path.write_text(extra+"import Lean\nimport Std.Tactic.BVDecide\nset_option maxRecDepth 65536\n"
                    "set_option linter.unusedVariables false\nset_option maxHeartbeats 4000000\n"+
                    source+audit)
    cadical = subprocess.check_output(["lake","env","which","cadical"],cwd=FORMAL,text=True).strip()
    env = dict(os.environ,LEAN_PATH=str(folder),MAKOTO_CORE_LRAT_DIR=str(folder),MAKOTO_CORE_CADICAL=cadical)
    subprocess.run(["lean",f"-Dsat.solver={HERE/'core_lrat.py'}","-DwarningAsError=true","-R",folder,
                    "-o",path.with_suffix(".olean"),path],cwd=FORMAL,env=env,check=True)
    subprocess.run(["leanchecker",module],cwd=FORMAL,env=env,check=True)
    replay(folder/"problem.cnf",folder/"refutation.lrat")


def audit_module(folder,name):
    folder = Path(folder).resolve()
    (folder/"audit/Norito").mkdir(parents=True,exist_ok=True)
    env = dict(os.environ,LEAN_PATH=str(folder))
    subprocess.run(["lean","-DwarningAsError=true","-o",folder/f"audit/Norito/{name}.olean",
                    f"audit/Norito/{name}.lean"],cwd=FORMAL,env=env,check=True)
    subprocess.run(["leanchecker",f"audit.Norito.{name}"],cwd=FORMAL,env=env,check=True)


def padding(folder):
    audit_module(folder,"FramePadding")
