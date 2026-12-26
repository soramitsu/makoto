"""Compare the rules v2 host records, signatures and Windows call sites."""
import argparse
import json
import os
from pathlib import Path
import subprocess

import data_cert as cert
import data_goal as goal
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


def check_table(work, raw):
    tree = work / "proof"
    tree.mkdir()
    host_table.generate(work, raw, controls=True)
    sources = gate.sources(["HostDispatch", "HostSignatureCases"])
    sources["HostTable"] = (work / "HostTable.lean").read_text(encoding="utf-8")
    sources["HostObserved"] = (work / "HostObserved.lean").read_text(encoding="utf-8")
    modules = ["HostSignatures", "HostSignatureCases", "HostDispatch", "HostObserved", "HostTable"]
    targets = ["HostSignatures.exactSignature", "HostSignatures.bodyless", "HostDispatch.declared",
               "HostDispatch.exactInvocation", "HostDispatch.exactOutcome", "HostDispatch.effectCheck",
               "HostDispatch.acceptsMetadata", "HostDispatch.shapeRecord", "HostDispatch.distinct",
               "HostDispatch.schemaRecord", "HostDispatch.recordSchema", "HostDispatch.sameIndex",
               "HostObserved.agrees", "HostObserved.route", "Host.agreement"]
    audit = cert.machine.scalar.verified.theorem_audit(
        modules, ["Makoto.S1." + t for t in targets], ["HostObserved", "HostSignatureCases"])
    cert.machine.replay(tree, sources, 2)
    print(*cert.machine.execute(tree, ["--stdin"], audit), sep="\n")
    return tree


def inventory(name, program, records):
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
        wanted.extend(inventory(name, real.read(path), records))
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
    command = ["lean", "-j1", "-s131072", "-M6800", "-DwarningAsError=true", "--run",
               root / "HostInputs.lean", *paths]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [tree, cache])), LEAN_NUM_THREADS="1")
    observed = subprocess.check_output(command, env=env, text=True).splitlines()
    real.require(observed == wanted, "host inventory mismatch")
    declarations = [x for x in wanted if " host " in x]
    used = {x.split()[-1] for x in declarations}
    print(f"{len(declarations)} declarations, {len(used)} distinct operations, "
          f"{len(wanted)-len(declarations)} calls on {identity[0]}.")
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
    sites(args, check_table(work, raw), raw)


if __name__ == "__main__":
    main()
