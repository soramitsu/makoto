"""Check the scalar execution projections, Lean simulations and native post-states."""
import argparse
from collections import Counter
import csv
import json
import os
from pathlib import Path
import re
from tempfile import TemporaryDirectory
import subprocess

import concrete_scalar_trials as trials
import concrete_scalar_helpers as helpers
import concrete_scalar_bank as bank
import effect_graph as graph
import effect_mops as mops
import integrated_policy as policy
import operand_proofs as proof
import execution_dimensions as dims
from execution_dimensions import abi, check, read
from operand_proofs import digest,serialized


REPORT = "a19dd9db742e93d4fa4166ccb535b63b338e252331cc8fef88dc5fbdbca49d48"
INVENTORY = "6884375d44a0f2890bae04affa45d31a18135c34870170f85c7127ba31560c36"
MODULES = ["ConcreteScalar"+x for x in ("Words","Bank","Machine","Eval","Frame","Helpers")]
IMPORTS = "import ConcreteScalarRows\nimport ConcreteScalarHelpers\nopen NiuePay.ConcreteScalar"
FALSE = [
    "integers.signed 32 2147483648 = 2147483648",
    "integers.asr 32 2147483648 31 = 1",
    "integers.slice 16 16 (-1) = 0",
    "(updateInt (fun _ => 0) (.x 31 64) 10) (.gpr 31) = 10",
    "(updateInt (fun _ => 4294967296) (.r 13) 2) (.gpr 13) = 2",
    "(updateInt (fun _ => 4294967296) (.x 13 32) 2) (.gpr 13) = 4294967298",
    "(saturation integers true true (num 128) 8 8).v = 128",
    "(addCarry integers (bits integers 8 255) (bits integers 8 0) (num 1)).aux = 4",
    "condition (fun _ => 0) 15 = false",
    "(binary integers .quot (num (-7)) (num 3)).v = -3",
]


def select(rows,programs):
    allowed = set(("zSignedSat zSignedSatQ zUnsignedSat zZeroUnsignedSatQ zR_set zR_read "
                   "zRoundTowardsZero zCountLeadingZeroBits zShift zROR assert").split())
    def include(k):
        if k.startswith("zexecute_aarch32_instrs_"):
            calls = {x[2] for x in mops.nodes(programs[k],"call")}
            return "zR_set" in calls and calls<=allowed
        return k.startswith("zexecute_aarch64_instrs_integer_") and not k.startswith(
            tuple("zexecute_aarch64_instrs_integer_"+s for s in ("pac","tags","crc")))
    selected = {k:rows[k] for k in sorted(rows) if include(k)}
    check(len(selected)==127 and sum("aarch32" in k for k in selected)==88,"bank inventory")
    return selected


def readback(sig,text,c,names,writes):
    terms = graph.project(sig,names,writes,graph.body(text,c),c).normalized
    graph.scope(len(sig["parameters"]),terms)
    return json.loads(serialized(terms))


def lean_rows(targets, programs):
    rows = [[name, params, programs[name]] for name, params in targets.items()]
    return proof.run_checker("reconciliation/scalar_rows", [], [serialized(rows)]).decode()


def candidates(a):
    model,lib,_,_ = policy.inputs(a.packet,a.arm)
    spans = abi.census.index(model)
    _,signatures = dims.pinned(a.arm/"compiler/execution-formals",abi.REPORT)
    _,events = dims.pinned(a.effects/"graph",graph.REPORT)
    _,values_data = dims.pinned(a.effects/"values",graph.VALUE_REPORT)
    sigs = json.loads(signatures["signatures.json"])
    names = {k for k in json.loads(events["keys.json"]) if not k.startswith("store ")}
    writes = set(json.loads(events["writes.json"]))
    programs = json.loads(values_data["targets.json"])
    inventory = read(a.integrated/"targets.csv",2<<20,INVENTORY)
    rows = {r["generated_c_function"]:r for r in csv.DictReader(inventory.decode().splitlines())
            if r["family_packet"]=="projection only"}
    check(len(rows)==2090,"prior inventory")
    selected = select(rows,programs)
    src = a.packet/"inputs/new/arm-v9.4-a"
    files = {k:read(src/k,12<<20,pin).decode() for k,pin in abi.source.pin.arm(src,"new")[0]["inputs"]}
    # The trial carrier is the generated ordinal, while the Sail evaluator
    # names each constructor. Check their shared order on the raw definitions.
    enum_text = b"\n".join(re.findall(rb"^enum z\w+ \{ [^{}\n]+ \};$",model,re.M)).decode()
    for typ,names_in_order in trials.ENUMS.items():
        actual = abi.compare_enum(typ,files["src/v8_base.sail"],enum_text)
        check(actual==[typ+"_"+k for k in names_in_order.split()],"trial ordinal "+typ)
    decls,_ = abi.source_syntax(files)
    params,shared,index = {},{},{}
    for i,(k,item) in enumerate(selected.items()):
        sig = sigs[k]
        source = decls[k].body
        generated = model[spans[k]].decode()
        sail = readback(sig,source,False,names,writes)
        c = readback(sig,generated,True,names,writes)
        check(sail==c==programs[k],"different readback "+k)
        params[k],shared[k] = sig["parameters"],sail
        index[k] = dict(ordinal=i,row=item,sail=digest(source.encode()),c=digest(generated.encode()),
                        params=params[k],projection=digest(serialized(sail)))
    helper_rows = helpers.checked(files,model,spans)
    banks = bank.checked(files["src/v8_base.sail"],model,spans)
    driver = trials.driver(model,params)
    raw,expected,counts = trials.inputs(params,shared)
    for k,v in counts.items():
        index[k]["events"] = v
    modules = {k:(proof.HERE/(k+".lean")).read_text() for k in MODULES}
    modules["ConcreteScalarRows"] = lean_rows(params,shared)
    runner = (proof.HERE/"ConcreteScalarRunner.lean").read_bytes()
    if a.archive:
        result = read(a.archive/"outputs.bin",16<<20)
        replay = read(a.archive/"execution.txt",1024)
    else:
        obj = policy.verify_folder(a.build,model,lib)
        result = trials.native(driver,lib,obj,a.gmp,raw)
        trials.compare(params,expected,result)
        replay = execute(a.lean_bin,modules,runner,raw,result)
    trials.compare(params,expected,result)
    n = len(params)*trials.SAMPLES
    check(replay==f"{n} states matched\n".encode(),"wrong Lean replay")
    controls = negatives(params,expected,files,model,spans)
    info = dict(inventory=INVENTORY,model=policy.MODEL,object=policy.OBJECT,policy=policy.REPORT,
                signatures=abi.REPORT,graph=graph.REPORT,values=graph.VALUE_REPORT,
                targets=len(selected),a32=88,a64=39,states=n,events=sum(map(Counter,counts.values()),Counter()),
                sites=sum(int(r["call_sites"]) for r in selected.values()),
                positions=sum(int(r["c_positions"]) for r in selected.values()),
                saturation=len(helper_rows["saturate"]),bankRoutes=len(banks["routes"]),
                helpers=sum(1 for p in shared.values() for _ in mops.nodes(p,"call")),
                mutations=controls)
    tables = dict(targets=index,programs=shared,helperRows=helper_rows,banks=banks)
    blobs = {"driver.c":driver,"inputs.bin":raw,"outputs.bin":result,
             "ConcreteScalarRunner.lean":runner,"execution.txt":replay}
    return modules,tables,info,blobs


def negatives(params,expected,files,model,spans):
    # A wrong value in a flag, either end of the GPR bank, SP or PC must fail.
    for j in (0,1,2,3,33):
        changed = bytearray(expected)
        changed[(j*trials.SAMPLES)*trials.OUT.size+8*j] ^= 1
        try:
            trials.compare(params,expected,changed)
        except ValueError as exc:
            check(exc.args[0]==(list(params)[j],0,[(j,
                  hex(trials.OUT.unpack_from(expected,(j*trials.SAMPLES)*trials.OUT.size)[j]),
                  hex(trials.OUT.unpack_from(changed,(j*trials.SAMPLES)*trials.OUT.size)[j]))]),
                  "wrong mismatch location")
            continue
        raise ValueError("accepted changed result")
    base = files["src/v8_base.sail"]
    for key,old,new in [("SignedSatQ","i > pow2","i < pow2"),
                        ("X_set","n != 31","n != 30")]:
        group = {k:re.findall("^function "+k+r" [^=\n]+ = \{.*?^}",base,re.M|re.S)[0]
                 for k in helpers.TAGS}
        check(group[key].count(old)==1,"source control")
        group[key] = group[key].replace(old,new)
        try:
            helpers.extract(group,False)
        except ValueError as exc:
            expected_error = {"SignedSatQ":"saturation comparison SignedSatQ","X_set":"X routing"}
            check(str(exc)==expected_error[key],"wrong source rejection")
            continue
        raise ValueError("accepted changed "+key)
    for key,old,new in [("zRmode_set","zgsz35147 = false","zgsz35147 = true "),
                        ("zread_gpr","= zR13;","= zR12;")]:
        span = spans[key]
        value = model[span]
        check(old.encode() in value and len(old)==len(new),"compiled control")
        changed = model[:span.start]+value.replace(old.encode(),new.encode(),1)+model[span.stop:]
        try:
            bank.checked(base,changed,spans)
        except ValueError as exc:
            expected_error = {"zRmode_set":"write ('R_set', 0, 32, False, True)",
                              "zread_gpr":"read ('R_read', 13, 32, False, False)"}
            check(str(exc)==expected_error[key],"wrong C rejection")
            continue
        raise ValueError("accepted changed "+key)
    return 9


def execute(lean,files,runner,raw,result):
    with TemporaryDirectory() as folder:
        work = Path(folder)
        lean = lean.resolve()/"lean"
        env = dict(os.environ,LEAN_NUM_THREADS="1",LEAN_PATH=folder)
        def command(*args):
            r = subprocess.run([lean,"-j1","-s131072","-DwarningAsError=true",*args],cwd=work,
                               env=env,capture_output=True,timeout=300)
            check(not r.returncode and not r.stderr,"runner\n"+(r.stdout+r.stderr)[-1500:].decode())
            return r.stdout
        for k,v in files.items():
            (work/(k+".lean")).write_text(v)
            command("-o",k+".olean",k+".lean")
        (work/"ConcreteScalarRunner.lean").write_bytes(runner)
        (work/"inputs.bin").write_bytes(raw)
        (work/"outputs.bin").write_bytes(result)
        return command("--run","ConcreteScalarRunner.lean")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    for k in ("packet","arm","effects","integrated"):
        cli.add_argument("--"+k,type=Path,required=True)
    mode = cli.add_mutually_exclusive_group(required=True)
    for k in ("archive","out"):
        mode.add_argument("--"+k,type=Path)
    for k in ("lean-bin","gmp","build"):
        cli.add_argument("--"+k,type=Path)
    a = cli.parse_args()
    check(all(bool(arg)==bool(a.out) for arg in (a.lean_bin,a.gmp,a.build)),
          "use --lean-bin --build and --gmp only with --out")
    modules,tables,info,blobs = candidates(a)
    print(info["targets"],"integer bodies,",info["states"],"post-states",flush=True)
    proof.seal(a,REPORT,modules,tables,info,IMPORTS,FALSE,blobs)


if __name__=="__main__":
    main()
