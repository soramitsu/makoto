"""Check the rules-2 control proofs and reobserve the checked Core release."""

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import inventory
import production


HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[1]
SUPPORT = {
    "Makoto.Prelude": LEAN / "Makoto/Prelude.lean",
    "CoreJson": HERE.parent / "NativeProof/CoreJson.lean",
    "CoreBytes": LEAN.parent / "native/windows/CoreBytes.lean",
    "AxiomCheck": HERE.parent / "NativeProof/AxiomCheck.lean",
}
MODULES = """Control Rules Soundness Generator Join Cuts Examples Refinement Defined Expressions Ghost Words Values
Instructions Switch Heap Allocations Environment Loans Tasks Stacks Locks Sync
Effects Host Package Production Addition
Interpreted Table Scheduled Spawn SchemaSyntax Schema Binders Masks Scalar ScalarTable""".split()
CHECKED = """run_safe terminates Terminates.completes sound Forward.exact_wp Forward.exact
Forward.sound Join.join Join.distinct Join.continuation
Cuts.intersection Cuts.history Cuts.allocated Cuts.increasing Cuts.distinct Cuts.entry
Cuts.backedge Cuts.cut Cuts.wp_cut Cuts.forward Cuts.Controls.countdown Cuts.Controls.stationary
Examples.recursion Examples.decreasing Examples.prefix_rejected
Refinement.valid_iff Refinement.call Refinement.transfer Refinement.lift Refinement.inherited
Refinement.stronger_rejected Refinement.weaker_rejected Refinement.body_alone_insufficient
Defined.emit_iff Defined.prefix_wd Defined.valid_iff Defined.on_return
Defined.false_self Defined.false_premise Defined.measure_rejected Defined.arbitrary_final
Defined.arbitrary_result Defined.ordered_valid
Expressions.exact Expressions.prefix_eval Expressions.existential_control Ghost.sound Ghost.forward Ghost.ledger
Ty.wrap_fits binary_domain Value.same_iff readView_allowed drop_frame drop_root drop_field
move_consumes assign_frame splice_frame wp_instruction
Switch.consumes Switch.unbound Switch.bound Switch.first_iff Switch.binding
Switch.wp_switch Switch.forward_switch Switch.move_route Switch.malformed_rejected
Heap.run_spec Heap.wp_sound Heap.framed Heap.tryAppend_spec Allocations.append_correct
Environment.scan_encode Environment.roundtrip Environment.short Environment.refused
Environment.independent Environment.same_result Environment.fill_spec Environment.capture_spec
Environment.lookup_spec Environment.run_spec Environment.wp_sound Environment.run_ok
Effects.run Effects.confined Effects.correct Effects.completes Effects.Trace.audit
Effects.exhausted Effects.Console.checked Effects.Console.functional Effects.Console.suspended
Effects.Console.hidden_read Effects.Console.missing_call Effects.Console.missing_grant
Effects.Console.widened_loan Effects.Console.forged_resume
Host.permitted Host.frame Host.generates Host.exact_window Host.wp_host Host.same_inputs
Host.effect_check Host.agreement
Loans.snapshot_reads Loans.restore_frame Loans.call_sound Loans.disjoint Loans.two_ranges
Tasks.sound Tasks.no_fault Tasks.progress Tasks.stalled Tasks.Atomic.fetchAddWrap_step
Sync.detached_reaped Sync.wake_spec Sync.returns_spec Sync.frame Sync.consumes Sync.allowed
Sync.simulate Sync.forward Sync.workers_rejected Sync.linear_rejected Sync.fresh
Sync.park_can_fail Sync.cancellation Sync.cases_of_run Sync.scheduled
LockCall.sound Stacks.scheduler_goals Stacks.sound Stacks.exit Stacks.local_compatible
Stacks.checked_step Production.scheduled_execution Production.scheduled_iff
Spawn.goals Spawn.compatible Spawn.unrefined_rejected Spawn.refused Spawn.joined Spawn.outcomes
Spawn.refusal_matters Production.decoded_shape Production.valid_iff Production.forward_iff
Production.generator_correct Production.interprets Production.evaluated_iff
Production.interpreted_correct Package.inventory Package.sound Production.package_iff
Production.certify Production.observed_correct
Production.observed_run Production.observed_scheduled Production.typed
Schema.decoded Schema.roundtrip Schema.pinned Schema.projected Schema.observe Schema.tables
Schema.parameter Schema.function_table Schema.local_table Schema.statement Schema.signature Schema.clause
Schema.type_pinned Schema.spec_pinned Schema.stmt_pinned Schema.func_pinned
Binders.ordered Binders.normalized Binders.resolve Binders.missing Binders.located
Binders.distinct Binders.accepted Binders.exact_layout Binders.collected Binders.prefix_position
Binders.clash Binders.unbound Binders.occurrence Binders.version Binders.shared_version
Binders.plan_exact Binders.dense_read Binders.translate_iff Binders.arrival Binders.join
Binders.sparse Binders.rejected Binders.sparse_join
Masks.Bit.chain Masks.Bit.intersection Masks.Bit.distribute Masks.compact Masks.pre_iff
Masks.idempotent Masks.fixed Masks.covers Masks.live_iff Masks.fresh_iff Masks.backedge
Masks.Controls.killed Masks.Controls.accepted Masks.Controls.normal_only_rejected
Masks.Controls.break_exit Masks.Controls.earlier_iteration
eval_binary_copies Straight.Expr.stable Straight.Fact.stable Straight.previous
Straight.step Straight.advance Straight.block Straight.establishes Straight.covered
Straight.Expr.closed Straight.Fact.closed Straight.generated Straight.sound Straight.released
Straight.from_bytes Straight.observed_valid Straight.observed_table""".split()
CONTROLS = """Production.commuted_correct Production.repeated_wrong Production.weakened_wrong
Straight.changed_refused Straight.changed_false""".split()


def replay(directory, name):
    print(f"Checking {name}", flush=True)
    env = dict(os.environ, LEAN_PATH=str(directory))
    file = name.replace(".", "/")
    flags = ["-DwarningAsError=true", "-s", "131072", "-j", "2"]
    if name not in SUPPORT:
        flags.append("-DautoImplicit=false")
    subprocess.run(["lean", *flags, "-o", file + ".olean", file + ".lean"],
                   cwd=directory, env=env, check=True)
    subprocess.run(["leanchecker", name], cwd=directory, env=env, check=True)


def corpus(directory):
    """Run the schema on the eight digest-pinned compiler goldens in the Lean VM."""
    root = production.ROOT / "crates/makoto-core/tests/golden"
    pins = [line.split() for line in (root / "digests.txt").read_text(encoding="utf-8").splitlines()]
    if [name for name, _ in pins] != "codec divrem fill ledger mask norito search transfer".split():
        raise ValueError("unexpected Core golden inventory")
    paths = []
    for name, digest in pins:
        path = name + ".core.json"
        raw = (root / path).read_bytes().rstrip(b"\r\n")
        if production.tagged("core", raw) != digest or production.canonical(json.loads(raw)) != raw:
            raise ValueError(f"unexpected Core golden bytes for {name}")
        (directory / path).write_bytes(raw)
        paths.append(path)
    shutil.copyfile(HERE / "SchemaCorpus.lean", directory / "SchemaCorpus.lean")
    subprocess.run(["lean", "-DautoImplicit=false", "-DwarningAsError=true", "-s", "131072",
                    "--run", "SchemaCorpus.lean", *paths],
                   cwd=directory, env=dict(os.environ, LEAN_PATH=str(directory)), check=True)


def check(directory, args):
    for name, path in SUPPORT.items():
        destination = directory / (name.replace(".", "/") + ".lean")
        destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(path, destination)
        replay(directory, name)
    for name in MODULES:
        shutil.copyfile(HERE / f"{name}.lean", directory / f"{name}.lean")
        replay(directory, name)
    corpus(directory)
    production.generate(directory, args.release, args.controls, kamotsu=args.kamotsu)
    replay(directory, "HostTable")
    replay(directory, "Observed")
    replay(directory, "ScalarObserved")
    for name in (["Release", "Mutations"] if args.controls else ["Release"]):
        shutil.copyfile(HERE / f"{name}.lean", directory / f"{name}.lean")
        replay(directory, name)

    # Start in a fresh elaboration context. Follow the transitive closure of
    # every conclusion into the observation and the imported definitions.
    imports = ["AxiomCheck", "Examples", "Cuts", "Expressions", "Ghost", "Switch", "Spawn",
               "Allocations", "Loans", "Locks", "Environment", "HostTable", "Sync",
               "Binders", "Masks", "ScalarObserved",
               "Mutations" if args.controls else "Release"]
    names = CHECKED + (CONTROLS if args.controls else [])
    audit = "".join(f"import {module}\n" for module in imports)
    audit += "".join(f"run_cmd checkNativeProofAxioms ``Makoto.S1.{name}\n" for name in names)
    (directory / "Audit.lean").write_text(audit, encoding="utf-8")
    replay(directory, "Audit")
    print(f"Replayed all modules and audited the assumptions of {len(names)} conclusions.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--release", action="store_true", help="build the Rust observer in release mode")
    parser.add_argument("--controls", action="store_true", help="check changed programs and inventories")
    parser.add_argument("--kamotsu", type=Path, help="also verify and reproduce a native release")
    args = parser.parse_args()
    if args.kamotsu:
        args.kamotsu = args.kamotsu.resolve(strict=True)
    version = (LEAN / "lean-toolchain").read_text().strip().split(":v")[-1]
    actual = subprocess.check_output(["lean", "--version"], text=True)
    if not actual.startswith(f"Lean (version {version},"):
        raise SystemExit(f"expected Lean {version}, found {actual.strip()}")
    inventory.check(args.controls)
    with tempfile.TemporaryDirectory(prefix="s1-replay-") as directory:
        check(Path(directory), args)


if __name__ == "__main__":
    main()
