"""Compare the rules v2 host records, signatures and Windows call sites."""
import argparse
import json
import os
from pathlib import Path
import subprocess

import data_cert as cert
import data_goal as goal
import data_package as package
import gate
import host_table
import real_goals as real


def production(work):
    """Observe HostOp::ALL using the same Rust extraction as the S1 production audit."""
    tree = work / "source"
    goal.prepare(tree)
    records = real.fragment("production.rs", "    let records: Vec<_> = HostOp::ALL", "    let src = fs::read(dir.join(")
    observer = """use makoto_core::HostOp;
use serde_json::json;
use std::{env,fs,path::PathBuf};
fn main() {
    let out = PathBuf::from(env::args_os().nth(1).unwrap());
""" + records + "}\n"
    (tree / "crates/ukehi/examples/host_records.rs").write_text(observer, encoding="utf-8")
    subprocess.run(["cargo", "run", "-q", "--locked", "--offline", "-j2", "-p", "ukehi",
                    "--example", "host_records", "--", str(work)], check=True, cwd=tree,
                   env=dict(os.environ, CARGO_TARGET_DIR=str(tree / "target")))
    return real.read(work / "hosts.json")


def check_table(work, raw, cache):
    tree = work / "proof"
    tree.mkdir()
    host_table.generate(work, raw, controls=True)
    sources = gate.sources(["HostDispatch", "HostSignatureCases", "GateLoop"])
    live = """HostActual HostSite HostOperands HostOperandsCases HostArgList HostWrite HostWriteTyped
              HostWriteCases HostRequest HostRequestProof HostRequestCases HostStep HostRepeat
              GateLive HostLiveInputs GateRawData GateRawCalls GateRawStore GateRawPath
              GateRawBranch GateRawControl GateRaw GateRawTypedShape GateRawTypedPath
              GateRawTypedBranch GateRawTyped HostEngine HostWP HostWPCases
              GateDrivePlain GateDrivePath GateDrive GateDriveBudget GateDriveNoWP GateBytes GateBytesResult
              HostPrefix HostPrefixBounds HostPrefixCheck HostPrefixReturn HostPrefixRun
              HostPrefixBytes HostPrefixWindow HostPrefixSpec HostPrefixProof""".split()
    sources.update({n: (gate.HERE / (n + ".lean")).read_text(encoding="utf-8") for n in live})
    parents = cert.machine.closure(package.sources(), ["DataConst", "DataCallRun", "DataBytes"])
    for n in sources.keys() & parents.keys():
        real.require(sources[n] == parents[n], "inconsistent host dependency " + n)
    cert.machine.load_dependencies(tree, [cache.resolve()],
                                   {n: v for n, v in parents.items() if n not in sources})
    sources["HostTable"] = (work / "HostTable.lean").read_text(encoding="utf-8")
    sources["HostObserved"] = (work / "HostObserved.lean").read_text(encoding="utf-8")
    modules = ["HostSignatures", "HostSignatureCases", "HostDispatch", "HostObserved", "HostTable"]
    targets = ["HostSignatures.exactSignature", "HostSignatures.bodyless", "HostDispatch.declared",
               "HostDispatch.exactInvocation", "HostDispatch.exactOutcome", "HostDispatch.effectCheck",
               "HostDispatch.acceptsMetadata", "HostDispatch.shapeRecord", "HostDispatch.distinct",
               "HostDispatch.schemaRecord", "HostDispatch.recordSchema", "HostDispatch.sameIndex",
               "HostObserved.agrees", "HostObserved.route", "Host.agreement"]
    modules.extend(n for n in live if n not in ("HostActual", "HostLiveInputs", "HostPrefix"))
    targets.extend("HostLive." + name for name in (
        "inspectReady", "readShared", "readBuffer", "Ready.scalarValid", "Ready.inputSeparate",
        "write_ok", "write_replace", "typedAfter", "inputsEq", "noOutput", "sameWrites",
        "progress", "exactStep", "safe", "wp", "reprepare"))
    targets.extend(["GateLive.draw", "GateLive.simulate", "GateLive.accepted"])
    targets.extend("GateRaw." + name for name in (
        "bounds", "indexed", "activate", "comparison", "resume", "returnValue", "Path.replay",
        "start", "host", "again", "breakLoop", "finishPath", "simulate", "draw", "zeros"))
    targets.extend(["GateRaw.Typed.Walk.path", "GateRaw.Typed.Walk.final", "GateRaw.Typed.draw"])
    targets.extend("HostLive.Machine." + name for name in (
        "lawful", "correct", "wpCorrect", "wpHost", "wpNext", "wpReturn", "wpInvalid",
        "Cases.nestedReturn", "Cases.mayFail", "Cases.ticks", "Cases.fuel", "Cases.sharedView",
        "Cases.activePermission", "Cases.noFallback"))
    targets.extend("GateRaw.Drive." + name for name in (
        "realize", "returning", "waiting", "zeroCounterexample", "noWP", "noWindowWP"))
    targets.extend("HostPrefix." + name for name in (
        "contract", "prepared", "entry", "checked", "returnStep", "wp", "correct",
        "acceptsIff", "canonical", "verified", "window", "fromBytes"))
    targets.extend("HostPrefix.Specification." + name for name in (
        "needs", "keeps", "recognize", "actual", "sound"))
    targets.extend(["GateRaw.Release.shape", "GateRaw.Release.identify", "GateRaw.Release.sound"])
    audit = cert.machine.scalar.verified.theorem_audit(
        modules, ["Makoto.S1." + t for t in targets],
        ["HostObserved", "HostSignatureCases", "HostRequestCases", "HostWriteCases",
         "HostOperandsCases", "HostRepeat", "GateBytesResult", "HostWPCases",
         "HostPrefixProof"])
    cert.machine.replay(tree, sources, 2)
    print(*cert.machine.execute(tree, ["--stdin"], audit), sep="\n")
    return tree


def trial(name, program, caller, stmt, callee, shapes):
    """Reconstruct the trial's seeded operands and observation from Core and the Rust table."""
    local = program["fns"][caller]["locals"]
    call = stmt["kind"]["Call"]
    op = program["fns"][callee]["intrinsic"]["Host"]
    _, status, window = shapes[op]
    args, values, width = [], [], 0

    def show(bs):
        return "b" + ",".join(map(str, bs))

    for arg in call["args"]:
        if "Value" in arg:
            operand = arg["Value"]
            if "Copy" in operand:
                z = 17 if local[operand["Copy"]]["ty"] == {"Int": "I64"} else 1
            else:
                z = int(operand["Const"]["Int"]["value"])
            args.append(f"v{z}")
            values.append(z)
        elif "Const" in arg:
            elements = program["consts"][arg["Const"]]["value"]["kind"]["Array"]
            bs = [int(e["kind"]["Int"]) for e in elements]
            args.append(show(bs))
            values.append(bs)
        else:
            place = arg["Mut"] if "Mut" in arg else arg["Shared"]
            j = place["local"]
            ty = local[j]["ty"]
            n = ty["Array"][1] if "Array" in ty else 128
            if "Mut" in arg:
                width = n
                args.append(f"w{j}.{n}")
                values.append(None)
            else:
                bs = [(i + j) % 251 for i in range(n)]
                if place["proj"]:
                    bs = bs[1:min(n, 4)]
                args.append(show(bs))
                values.append(bs)

    start = values[2] if window == ".offset" else 0
    count = (values[3] if status == ".count" else values[1] if op == "Random" else
             values[5] if window in (".seal", ".decrypt") else 0)
    end = {".offset": start + count, ".count": count, ".all": width, ".absent": 0,
           ".stat": 64, ".seal": count + 16, ".decrypt": count - 16}.get(window)
    if window.startswith(".fixed "):
        end = int(window.split()[1])
    real.require(end is not None and 0 <= start <= end <= width, f"bad trial window for {op}")
    z = int(status.split()[1]) if status.startswith(".fixed ") else {
        ".positive": 1, ".port": 1, ".der": 1, ".signal": 2}.get(status, 0)
    # The standard deterministic argument tuples exclude the output.
    # A used prefix also retains its explicit length argument.
    observation = []
    if window.startswith(".fixed ") or window in (".seal", ".decrypt"):
        for i, value in enumerate(values):
            if value is not None:
                if isinstance(value, list) and i + 1 < len(values) and isinstance(values[i+1], int):
                    value = value[:values[i+1]]
                observation.append(show(value) if isinstance(value, list) else f"v{value}")
    return (f'{name} live {caller} {stmt["site"]} {callee} {start} {count} {start} {end} {z} '
            f'[{";".join(args)}] [{";".join(observation)}]')


def inventory(name, program, records, shapes):
    """Walk each static site once in Core order, independent of the Lean reader."""
    functions = program["fns"]
    hosts = {}
    for i, f in enumerate(functions):
        intrinsic = f["intrinsic"]
        if isinstance(intrinsic, dict) and "Host" in intrinsic:
            hosts[i] = records[intrinsic["Host"]]
    real.require(hosts, f"{name}: no host declarations")

    def calls(stmts, caller):
        for stmt in stmts:
            kind = stmt["kind"]
            if "Call" in kind:
                callee = kind["Call"]["callee"]["Fn"]
                if callee in hosts:
                    yield f'{name} call {caller} {stmt["site"]} {callee} {hosts[callee]}'
                    yield trial(name, program, caller, stmt, callee, shapes)
            elif "If" in kind:
                for branch in ("then_block", "else_block"):
                    yield from calls(kind["If"][branch], caller)
            elif "While" in kind:
                for part in ("head", "body"):
                    yield from calls(kind["While"][part], caller)
            elif "Switch" in kind:
                for arm in kind["Switch"]["arms"]:
                    yield from calls(arm["body"], caller)

    for i, f in enumerate(functions):
        if i in hosts:
            yield f"{name} host {i} {hosts[i]}"
        yield from calls(f["body"] or [], i)


def sites(args, tree, raw):
    records = {r["variant"]: r["name"] for r in raw}
    contracts = (real.ROOT / "std/intrinsics.spec.mkt").read_text(encoding="utf-8")
    shapes = {r["variant"]: v for r, (_, v) in zip(raw, host_table.records(raw, contracts))}
    wanted, paths = [], []
    identity = None
    for name in real.SERVICES:
        path = args.inputs / (name + ".json")
        obs = real.read(path.with_suffix(".ukehi"))
        doc = json.loads(real.released_bytes(name, args), object_pairs_hook=real.unique)
        real.release(name, obs, doc)
        producer = doc["codegen"]["target"], doc["toolchain"]["build"]
        real.require(identity in (None, producer), "mixed release targets or compiler builds")
        identity = producer
        real.require(obs["core"] == cert.identity.tagged("core", path.read_bytes()), "different Core")
        wanted.extend(inventory(name, real.read(path), records, shapes))
        paths.append(path.resolve())

    # The observer uses the package checker's canonical decoder.
    # Reuse the checked objects only alongside matching source files.
    cache = args.checked.resolve()
    root = gate.HERE
    parents = cert.machine.closure({**goal.parents(), **goal.sources(),
        "DataBytes": (root / "DataBytes.lean").read_text(encoding="utf-8")}, ["DataBytes", "DataConst"])
    for module, source in parents.items():
        obj = cache / (module.replace(".", "/") + ".olean")
        real.require(obj.is_file() and obj.with_suffix(".lean").read_text(encoding="utf-8") == source,
                     "missing or stale package module " + module)
    runner = ["lean", "-j1", "-s131072", "-M6800", "-DwarningAsError=true", "--run"]
    command = [*runner, root / "HostInputs.lean", *paths]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [tree, cache])), LEAN_NUM_THREADS="1")
    observed = subprocess.check_output(command, env=env, text=True).splitlines()
    real.require(observed == wanted, "host inventory mismatch")
    for reader in ("GateInputs", "GateLiveProbe", "GateRawProbe", "GateRawTypedProbe", "GateDriveProbe"):
        subprocess.run([*runner, root / (reader + ".lean"), (args.inputs / "gate.json").resolve()],
                       env=env, check=True)
    subprocess.run([*runner, root / "HostPrefixProbe.lean", (args.inputs / "crypto.json").resolve()],
                   env=env, check=True)
    declarations = [x for x in wanted if " host " in x]
    used = {x.split()[-1] for x in declarations}
    calls = sum(" call " in x for x in wanted)
    real.require(calls == sum(" live " in x for x in observed), "unexercised host site")
    print(f"{len(declarations)} declarations, {len(used)} distinct operations, "
          f"{calls} calls and {calls*2} synthetic replies on {identity[0]}.")
    (tree.parent / "sites.txt").write_text("\n".join(wanted)+"\n", encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="new directory")
    parser.add_argument("--inputs", type=Path, required=True, help="windows-release comparison inputs")
    parser.add_argument("--reviewed", type=Path, required=True)
    parser.add_argument("--provider", type=Path, required=True)
    parser.add_argument("--checked", type=Path, required=True, help="trusted data_package.py proof directory")
    args = parser.parse_args()
    work = args.work.resolve()
    work.mkdir()
    raw = production(work)
    sites(args, check_table(work, raw, args.checked), raw)


if __name__ == "__main__":
    main()
