"""Audit call contexts and the cycle check on reviewed Windows Core packages."""

import argparse
from pathlib import Path

import data_subset as subset

machine = subset.machine
real = subset.real
MODULES = (
    "HeapRecords",
    "HeapEval",
    "HeapProof",
    "DataCallAsk",
    "DataCallBytes",
    "DataCallSeparation",
    "DataCallClauses",
    "DataCallContexts",
    "DataCallContextExchange",
    "DataCallContextTracks",
    "DataCallContextBytes",
    "ValidatorBridgeDFS",
    "ValidatorBridge",
    "ValidatorBridgeLevel",
    "ValidatorBridgePackage",
    "ValidatorBridgeCases",
    "ValidatorBridgeStack",
    "ValidatorBridgeStackPackage",
    "ValidatorBridgeOrder",
    "ValidatorBridgeVisitor",
    "ValidatorBridgeLemmas",
    "ValidatorBridgeVisitorCases",
    "ValidatorBridgeSpecWalk",
    "ValidatorBridgeSpecClosure",
    "ValidatorBridgeSpecStrict",
    "ValidatorBridgeSpec",
    "ValidatorBridgeRefine",
    "ValidatorBridgeSpecChecks",
    "ValidatorBridgeSpecCases",
    "DataCallGeneric",
    "DataCallGenericBounds",
    "DataCallGenericTracks",
    "DataCallGenericBytes",
    "DataCallGenericRestore",
    "DataCallGenericSwap",
    "DataCallGenericRun",
    "DataCallGenericPublished",
    "DataCallGenericSlice",
    "DataCallGenericPush",
    "DataCallGenericVector",
    "ValidatorBridgePlace",
    "ValidatorBridgePlaceRead",
    "ValidatorBridgePlaceWrite",
    "ValidatorBridgePlaceStore",
    "ValidatorBridgeLinearity",
    "ValidatorBridgeLinearityStatic",
    "ValidatorBridgeLinearityValues",
    "ValidatorBridgeDiscard",
    "ValidatorBridgeCopy",
    "ValidatorBridgeCopyFormation",
    "ValidatorBridgeCopyStatic",
    "ValidatorBridgeCopyRun",
    "ValidatorBridgeCopyCases",
    "ValidatorBridgeDropPath",
    "ValidatorBridgeDrop",
    "ValidatorBridgeDropCases",
    "DataBoxOracle",
    "DataBoxOracleStep",
    "ValidatorBridgeBox",
    "ValidatorBridgeDiscardCases",
    "ValidatorBridgePlaceCases",
    "DataCallCapacity",
    "DataCallCapacityEffects",
    "DataCallCapacityPath",
    "DataCallCapacityWire",
    "DataCallCapacityRun",
    "DataCallCapacityLimits",
    "DataCallLocalLoans",
    "DataCallLocalReached",
    "DataCallLocalRows",
    "DataCallLocalContexts",
    "DataCallLocalHole",
    "DataCallLocalBytes",
    "DataCallLocalMeasures",
    "DataCallLocalPreconditions",
    "DataCallLocalPreBytes",
    "DataCallLocalPrePush",
    "DataCallStoreView",
    "DataCallStoreBinders",
    "DataCallStoreFacts",
    "DataCallStorePush",
    "DataCallStoreSlice",
    "DataCallStoreDisjoint",
    "DataCallOriginStatements",
    "DataCallOriginControl",
    "DataCallOriginFrames",
    "DataCallOrigin",
    "DataCallArrayFacts",
    "DataCallScanEmit",
    "DataCallScanTable",
    "DataCallScanGoals",
    "DataCallScanBytes",
    "DataCallScanWindows",
    "DataCallScanRecords",
    "DataCallScanVerify",
    "DataCallStoreFixed",
    "DataCallStoreFixedRunEffects",
    "DataCallStoreFixedRun",
    "DataCallScanFixed",
    "DataCallScanExample",
    "DataCallScanControls",
    "DataCallMixedRule",
    "DataCallMixedLiterals",
    "DataCallGuardCompare",
    "DataCallGuardCode",
    "DataCallGuardOrdinary",
    "DataCallGuardStep",
    "DataCallGuardBytes",
    "DataCallGuardPlan",
    "DataCallGuardEmit",
    "DataCallGuardScan",
    "DataCallGuardGoals",
    "DataCallGuardVerify",
    "DataCallGuardInput",
    "DataCallGuardSwap",
    "DataCallGuardRunBounds",
    "DataCallGuardRunLend",
    "DataCallGuardRunEffects",
    "DataCallGuardRunTurn",
    "DataCallGuardRunTail",
    "DataCallGuardRunExact",
    "DataCallGuardRunContract",
)
ROOTS = [
    "ValidatorBridgeCopyCases",
    "ValidatorBridgeDropCases",
    "ValidatorBridgeBox",
    "ValidatorBridgeDiscardCases",
    "DataCallContextBytes",
    "DataCallGenericRun",
    "DataCallGenericSlice",
    "DataCallGenericVector",
    "ValidatorBridgeCases",
    "ValidatorBridgeVisitorCases",
    "ValidatorBridgeSpecCases",
    "ValidatorBridgePlaceCases",
    "DataCallCapacityLimits",
    "DataCallLocalBytes",
    "DataCallLocalPrePush",
    "DataCallStorePush",
    "DataCallStoreSlice",
    "DataCallStoreDisjoint",
    "DataCallScanControls",
    "DataCallGuardRunContract",
    "DataCallMixedLiterals",
    "DataCallGuardInput",
    "DataCallScanWindows",
]
CONCLUSIONS = {
    "ValidatorBridge.Linearity.Copy": (
        "searched inTable least survives check_iff flags allowedOf nested head child disjoint "
        "taller change wrap derived admitted complete agrees duplicable localCopy projected "
        "repeatMany extend"
    ),
    "ValidatorBridge.Linearity.Copy.Cases": (
        "basics flagsNeeded fieldsNeeded enums operands loads values multiplicity"
    ),
    "ValidatorBridge.Linearity.Drops": (
        "deeper stripped field element alternative projection ghost base atSpot admitted "
        "extracted correct"
    ),
    "ValidatorBridge.Linearity.Drops.Cases": "root range index variant dereference exactOwners",
    "ValidatorBridge.Linearity": (
        "unfoldLinear found shortest available check_iff wrapper carry record variant refinement "
        "staticFound staticComplete agrees clear admits_iff discarded box shared detach vecBound "
        "truncate suffix boxInput refusal"
    ),
    "ValidatorBridge.Linearity.Cases": (
        "direct nested task scalar owner inactive cycle handles missing boundary native carriedOwners "
        "noLinear"
    ),
    "Raw.Full.Calls.Separation.Origin": "append stepForm stepAligned trace enclosing reached fromBytes",
    "Raw.Full.Calls.Separation.Local.Pre.StoreView.Mixed": (
        "ordinaryLend lends prior withLiteral plain checked owes "
        "Literals.actual Literals.atMode Literals.prepared"
    ),
    "Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Swap.Exec": (
        "decoded begins first second firstFail secondFail checkedOne staged exactReport result "
        "distinct equal firstBounds secondBounds"
    ),
    "Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard": (
        "readOnly computes preserved compared branch trueAt opened jump acting planned paid advance trace facts required withSites word "
        "yielded walked scanned checked fromBytes sound valid verifiedBytes "
        "prepareAll streamed limited "
        "Swap.accepted Swap.rows Swap.short Swap.admissible Swap.run Swap.controls Swap.passed Swap.negated"
    ),
    "Raw.Full.Calls.Separation.Local.Pre.StoreView.Scan": (
        "covers certified included correct known all_iff checked byRule withSites fromBytes emptyScan "
        "specEq declared sound valid verifiedBytes"
    ),
    "Raw.Full.Calls.Separation.Local.Pre.StoreView.FixedSwap": (
        "generated accepted admissible checked invalid emptyFacts decoded emit declarations "
        "asked fail scanned verified falseBound certified result swap onePastEffect canFinish "
        "execution success cutoff onePast permutation passes missing modes swapped noFact"
    ),
    "Raw.Full.Calls.Separation.Local.Pre": (
        "vectorLoan pair exactClauses clauses owes obliged fromBytes "
        "Guarded.valid Guarded.missing Guarded.unguarded Guarded.full Guarded.describes "
        "Guarded.locate Guarded.certified"
    ),
    "Raw.Full.Calls.Separation.Local.Pre.StoreView": (
        "blankFits faithful sim binders measured describes owes along obligedAt obliged fromBytes lengthFact knownFacts "
        "Push.checked Push.path Push.reachedFacts Push.certified "
        "Slice.checked Slice.holds Slice.reachedFacts Slice.certified "
        "Disjoint.checked Disjoint.holds Disjoint.aliases Disjoint.reachedFacts Disjoint.certified"
    ),
    "Raw.Full.Calls.Separation.Local": (
        "spotted ready reached exactRows atCall owes obliged fromBytes"
    ),
    "Raw.Full.Calls.Separation.Local.Hole": (
        "accepted admissible valid uninitialized describes prepared first second locate "
        "preserve decoded exchanged certified"
    ),
    "Raw.Full.Calls.Separation.Generic.Capacity": (
        "capacityRecord pushRecord accepted Input.admissible begins decoded measure queried "
        "compare test checkedRoom lendVector applied restored pushed unchanged returned preserve "
        "satisfies reached atPush fullCannotPush invariant obligations certified beforeArm "
        "completed total cutoff"
    ),
    "ValidatorBridge.Paths": (
        "common contains separated indexStable available ancestors knownPath destination "
        "intact loaded outside patchKeeps patchDisjoint rowKeeps tagAfter lengthAfter preserved "
        "assigned performed"
    ),
    "ValidatorBridge.Paths.Cases": (
        "spelling changedTag changedLength range payload firstMismatch together endpoints "
        "hole removed writable performed unchecked wrongType"
    ),
    "Raw.Full.Calls.Separation.Generic.Vector": (
        "removeTest extendTest loadSame viewSame removeClauses extendClauses removeChecked "
        "extendChecked atLength exactFill overfill"
    ),
    "Raw.Full.Calls.Separation.Generic.Published": (
        "record accepted closedLoan preconditions valid admissible describes locates preserve decoded certified"
    ),
    "Raw.Full.Calls.Separation.Generic.Push": "capacity reserved taken clauses noIndex checked full append",
    "Raw.Full.Calls.Separation.Generic": (
        "duty accepted valid admissible begins describes first second locate preserve decoded "
        "certified find takeAt giveAt borrow restored collected returned serveAt third positions "
        "last canFinish stepHere turn finishAt completed total cutoff"
    ),
    "ValidatorBridge.Syntax": "anyNode found",
    "ValidatorBridge.Pending": "reached_iff depends_iff ordered",
    "ValidatorBridge.Strict": "stack_iff check_iff exact",
    "ValidatorBridge.Specification": "row_iff ordered accepted_iff",
    "ValidatorBridge.Refinement": "chain_iff missing_iff row_iff ordered accepted_iff",
    "ValidatorBridge.Graphs": "iterative check_iff rejected_iff package",
    "ValidatorBridge.GraphCases": (
        "direct notDeclared noMeasure inMeasure required mutualSpecs inResult parameter "
        "intermediate unused bindings bounded recursiveType opaqueHandle badTypeId predicateSelf "
        "mutualPredicates coercionOnly difference contained aliasCycle inLowerBound"
    ),
    "Raw.Full.Calls.Separation.Exchange": (
        "duty accepted valid admissible describes prepared first second locate preserve "
        "decoded exchanged certified missing invalid"
    ),
    "ValidatorBridge.Visitor": "keys pop block exactRow exactTable accepted_iff package",
    "ValidatorBridge.Visitor.Ghost": "block exactRow edge_iff accepted_iff both",
    "ValidatorBridge.Visitor.Controls": (
        "headFirst duplicateOrder ghostExcluded ghostOrder direct backEdge notCombined"
    ),
    "Raw.Full.Calls.Separation": "reads iffHolds exactRows sameLayout allowed sound owes obliged fromBytes",
    "ValidatorBridge": (
        "stamped lower cycle_iff order_iff edge_iff includesIn check_iff result totalBytes "
        "complete layered_iff accepted verify_iff correct self mutualCalls independent finished "
        "underBranches underHead underBody spawned locked outside"
    ),
    "ValidatorBridge.Stack": (
        "terminates diagnostic_iff success_iff run_iff finished backEdge package_iff package"
    ),
}
PROBES = {
    "DataCallByteProbe": [
        "Checked crypto::sign including ranged byte output at site 18. Package still refused.",
        "Rejected 12 static edits and 6 malformed runtime views.",
    ],
    "DataCallMixedLiteralsProbe": [
        "Mixed literals: two calls checked, three views, one exclusive loan, caller restored.",
        "Rejected 12 call edits and checked byte output at site 18.",
    ],
    "DataCallGuardInputProbe": [
        "Windows scratch: 36 byte pairs, 1 recursive workspace, 111 limits.",
    ],
    "DataCallGuardProbe": [
        "Guarded swap: 14 swaps, 7 skipped, 14 bounds refusals, 7 step limits, 10 edits rejected.",
        "Windows ordinary calls: 59/74 bodies, exact slots checked.",
        "Windows guarded calls: 15 full scans, 10 verified, 0 additional facts.",
        "Windows scratch calls: 3 workspaces at 2 sites, 6 invalid sizes refused.",
    ],
    "ValidatorBridgeCopyProbe": [
        "Windows E0901: 15 tables, 1257 local and return types, 1144 Copy",
        "Flipped struct flags: 1154 Copy, 12 changed positions",
    ],
    "DataCallScanProbe": [
        "Array swap: 4 returns and 4 refusals, two obligations at caller 1 site 0.",
        "Empty scan: mask (3 bodies)",
        "Empty scan: divrem (6 bodies)",
        "Empty scan: search (6 bodies)",
        "Empty scan: transfer (5 bodies)",
        "Empty scan: codec (6 bodies)",
        "Empty scan: fill (5 bodies)",
        "Empty scan: ledger (4 bodies)",
        "Empty scan: octet (2 bodies)",
        "Windows calls: 8 automatic, 15 full scans, 253 direct calls, 0 sites, 0 unsupported.",
        "Generated 0 separation and 0 heap preconditions.",
    ],
    "ValidatorBridgeLinearityProbe": [
        "Windows E0925: 1257 local and return types, 5 linear, 3 discard records",
        "Marked structs: 1257 repeated type checks, 31 linear",
    ],
    "ValidatorBridgeSpecProbe": [
        "Windows E0910: 15 packages, 16 specification functions, 3 specification edges",
        "Refinement dependencies: 5 type slots, 1 refinement definition, 0 predicate edges",
    ],
    "ValidatorBridgeVisitorProbe": [
        "Windows visitors: 15 packages, 202 functions, 162 distinct targets, 1701 iterator steps",
        "Lemma visitors: 5 lemmas, 1 distinct target, 21 iterator steps",
    ],
    "ValidatorBridgeProbe": [
        "Windows function graphs: 15 packages, 202 functions, 162 edges, 161 reverse edges rejected"
    ],
    "DataCallCapacityProbe": [
        "Capacity caller passed 36 byte entries, 192 pushes, 216 full returns, 6504 limits.",
        (
            "Capacity controls caught 3 decode failures, 4 record mismatches, 5 bad calls, "
            "2 invalid branches."
        ),
    ],
    "DataCallSeparationProbe": [
        "Separation: 730 loan orders, 2 shared overlaps, 5 malformed calls rejected.",
        "Heap clauses: 4 permitted, 5 refused, 2 operations without published records.",
    ],
}


def check(args):
    tree = args.work.resolve()
    tree.mkdir()
    new = subset.sources(MODULES)
    probes = subset.sources(PROBES)
    known = {**subset.data_package.sources(), **subset.sources(subset.MODULES)}
    all_sources = {**known, **new, **probes}
    closure = machine.closure(all_sources, [*ROOTS, *probes])
    parents = {n: s for n, s in closure.items() if n in known and n not in new}
    machine.load_dependencies(tree, [args.checked.resolve()], parents)
    machine.replay(tree, new, args.jobs)
    targets = [
        f"Makoto.S1.{prefix}.{name}"
        for prefix, names in CONCLUSIONS.items()
        for name in names.split()
    ]
    audit = machine.scalar.verified.theorem_audit(list(new), targets, ROOTS)
    print(*machine.execute(tree, ["--stdin"], audit), sep="\n")

    inputs = {name: subset.inventory(name, args) for name in real.SUITES["windows-release"]}
    paths = []
    for name, (core, *_) in inputs.items():
        path = tree / (name + ".json")
        path.write_bytes(core)
        paths.append(path)
    for name, source in probes.items():
        probe = tree / (name + ".lean")
        probe.write_text(source, encoding="utf-8")
        if name == "DataCallGuardInputProbe":
            files = [tree / "pair.json", tree / "workspace.json"]
        else:
            files = [] if name in {"DataCallSeparationProbe", "DataCallCapacityProbe"} else paths
        observed = machine.execute(tree, ["--run", probe, *files])
        real.require(observed == PROBES[name], f"{name}: unexpected controls {observed!r}")
        print(*observed, sep="\n")
    for (name, record), path in zip(inputs.items(), paths, strict=True):
        real.require(
            path.read_bytes() == record[0] and record == subset.inventory(name, args),
            f"{name}: changed input",
        )
    for name, source in closure.items():
        real.require(
            (tree / machine.loans.proof.file(name)).read_text(encoding="utf-8") == source,
            "changed replay source " + name,
        )
    real.require(subset.sources([*new, *probes]) == {**new, **probes}, "changed audit sources")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--checked", type=Path, required=True, help="output of data_subset.py")
    parser.add_argument("--inputs", type=Path, required=True)
    parser.add_argument("--reviewed", type=Path, required=True)
    parser.add_argument("--provider", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=2)
    check(parser.parse_args())
