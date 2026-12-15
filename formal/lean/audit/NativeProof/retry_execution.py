"""Compare the actual interpreter's sequence of returned stores to the history proofs."""
from copy import deepcopy
import json
from pathlib import Path
import subprocess

from get_allocation import require
import append_core
import byte_loop
import clone_core
import edit_controls
import edit_core
import edit_helpers
import fresh_core
import history_core
import mutation_core
import restore_core
import retry_c
import selected_core
import table_projection_controls
import undo_core
from linked_goals import observer, prove_module

HERE = Path(__file__).resolve().parent


def number(n, limit=2**64):
    require(type(n) is int and 0 <= n < limit, "invalid unsigned literal")
    return str(n)


def sequence(xs, encode):
    require(type(xs) is list, "expected a list")
    return "[" + ", ".join(map(encode, xs)) + "]"


def octets(xs):
    return sequence(xs, lambda x: number(x, 256))


def four(xs, encode):
    require(type(xs) is list and len(xs) == 4, "expected four buckets")
    return "⟨" + ", ".join(map(encode, xs)) + "⟩"


def snapshot(row):
    def entry(pair):
        key, value = pair
        return f"({octets(key)}, {octets(value)})"

    def node(fields):
        key, previous, depth = fields
        data = "none" if previous is None else "some " + octets(previous)
        return f"⟨{octets(key)}, {data}, {number(depth)}⟩"

    buckets = four(row["buckets"], lambda xs: sequence(xs, entry))
    capacities = four(row["capacity"], number)
    history = sequence(row["history"], node)
    return f"⟨{buckets}, {capacities}, {history}⟩"


def command(row):
    key, value = octets(row["key"]), octets(row["value"])
    if row["op"] == "put":
        return f"(.edit {key} (some {value}))"
    require(not row["value"], "unexpected value")
    if row["op"] == "delete":
        return f"(.edit {key} none)"
    require(row["op"] == "undo" and not row["key"], "unexpected command")
    return ".undo"


def validate(rows):
    # Require every denial in order before the corresponding normal call.
    require(type(rows) is list and len(rows) == 83, "changed number of attempts")
    failures, previous, completed = 0, None, 0
    for row in rows:
        require(set(row) == {"op", "key", "value", "fail_at", "attempts", "reply", "buckets",
                             "capacity", "history"}, "unexpected snapshot fields")
        op = command(row)
        require(not failures or previous == op, "different operation on retry")
        n, at = row["attempts"], row["fail_at"]
        number(n)
        number(at)
        if at:
            failures += 1
            require(at == n == failures and row["reply"] == "error", "wrong failed request")
        else:
            require(n == failures, "missing refusal")
            require(row["reply"] in (("put",) if row["op"] == "put" else ("yes", "no")), "wrong reply")
            failures, completed = 0, completed + 1
        previous = op
    require(completed == 23 and failures == 0, "incomplete retry sequence")


def render(rows):
    validate(rows)
    template = (HERE / "ObservedHistory.lean.inc").read_text(encoding="utf-8")
    require(template.count("@observations@") == 1, "missing observation site")
    lines = ["def s0 := extract start"]

    def check(label, i, row, expected, relation):
        lines.extend([f"theorem {label} : observe s{i} {command(row)} {number(row['fail_at'])} {relation}",
                      f"    some (.{row['reply']}, {number(row['attempts'])}, {expected}) := by decide +kernel",
                      f"run_cmd checkNativeProofAxioms ``{label}"])

    for i, row in enumerate(rows):
        after = f"s{i + 1}"
        lines.append(f"def {after} : Snapshot := {snapshot(row)}")
        check(f"call{i + 1}", i, row, after, "=")

    # Preserve the other fields of actual failed calls. Each edit must
    # disagree with execution in Lean, even if the public map is unchanged.
    i = next(i for i, r in enumerate(rows) if r["op"] == "undo" and r["fail_at"] and len(r["history"]) > 2)
    for label in ("lostHead", "wrongDepth", "wrongCapacity", "wrongPrevious"):
        changed = deepcopy(rows[i])
        top = changed["history"][0]
        if label == "lostHead":
            changed["history"].pop(0)
        elif label == "wrongDepth":
            top[2] += 1
        elif label == "wrongCapacity":
            changed["capacity"][0] += 1
        else:
            top[1] = [] if top[1] is None else None
        check(label, i, changed, snapshot(changed), "≠")
    return template.replace("@observations@", "\n".join(lines))


def ownership(rows, events):
    template = (HERE / "ObservedOwnership.lean.inc").read_text(encoding="utf-8")
    require(template.count("@events@") == 1, "missing event site")
    lines = ["def l0 := zero"]
    serial, released = 0, []
    for i, (row, event) in enumerate(zip(rows, events, strict=True)):
        born, freed = event["new_nodes"], event["freed_nodes"]
        serial += len(born)
        released = freed + released
        live = event["live_nodes"]
        require(len(live) == len(row["history"]), "missing allocation identity")
        calls = sequence(event["requests"], number)
        current = f"record s{i+1} {serial} {sequence(live, number)} {sequence(released, number)}"
        lines.append(f"def l{i+1} : Ledger := {current}")
        lines.extend([
            f"theorem event{i+1} : inspect s{i} l{i} {command(row)} {number(row['fail_at'])} =",
            f"    some ({calls}, {sequence(born, number)}, {sequence(freed, number)}, l{i+1}) := by decide +kernel",
            f"run_cmd checkNativeProofAxioms ``event{i+1}",
        ])
    require(serial == 17 and sorted(released) == list(range(1, serial + 1)), "unbalanced history ledger")
    return template.replace("@events@", "\n".join(lines))


def replay(rows, events):
    validate(rows)
    template = (HERE / "HistoryReplay.lean.inc").read_text(encoding="utf-8")
    require(template.count("@transitions@") == 1, "missing transition site")
    steps = ",\n   ".join(f"({command(row)}, {number(row['fail_at'])})" for row in rows)
    replies = ", ".join("." + row["reply"] for row in rows)
    calls = ",\n   ".join(sequence(event["requests"], number) for event in events)
    lines = [f"def inputs : Attempts :=\n  [{steps}]", f"def results : List Reply :=\n  [{replies}]",
             f"def requests : List (List Nat) :=\n  [{calls}]",
             "", "theorem confirmed : Checked s0 l0 inputs results requests s83 l83 := by"]
    for i, row in enumerate(rows, 1):
        key = "trivial" if row["op"] == "undo" else "(by simp [allowed, keyOK])"
        lines.append(f"  refine follow call{i} event{i} {key} ?_")
    lines.append("  exact stop _ _")
    return template.replace("@transitions@", "\n".join(lines))


def clean_replay(rows, events, clean, clean_events):
    """Connect a fresh run to the successful transitions of the failure-injection run."""
    validate(rows)
    successes, expected = retry_c.successful_trace(rows, events)
    require(retry_c.exact(clean, successes), "different successful snapshots")
    require(retry_c.exact(clean_events, expected), "different successful allocation events")
    template = (HERE / "CleanReplay.lean.inc").read_text(encoding="utf-8")
    require(template.count("@transitions@") == 1, "missing clean transition site")
    retained = [i for i, row in enumerate(rows, 1) if not row["fail_at"]]
    tokens = [n for i in retained for n in events[i-1]["new_nodes"]]
    lines = ["def t0 := s0", "def c0 := zero", f"def renumber : List Nat := {sequence(tokens, number)}"]
    serial, released = 0, []
    for j, (i, row, event) in enumerate(zip(retained, clean, clean_events, strict=True), 1):
        born, freed = event["new_nodes"], event["freed_nodes"]
        serial += len(born)
        released = freed + released
        live = sequence(event["live_nodes"], number)
        calls = sequence(event["requests"], number)
        lines.extend([
            f"def t{j} : Snapshot := {snapshot(row)}",
            f"theorem same{j} : t{j} = s{i} := by decide +kernel",
            f"run_cmd checkNativeProofAxioms ``same{j}",
            f"theorem cleanCall{j} : observe t{j-1} {command(row)} 0 =",
            f"    some (.{row['reply']}, {number(row['attempts'])}, t{j}) := by decide +kernel",
            f"run_cmd checkNativeProofAxioms ``cleanCall{j}",
            f"def c{j} : Ledger := record t{j} {serial} {live} {sequence(released, number)}",
            f"theorem cleanEvent{j} : inspect t{j-1} c{j-1} {command(row)} 0 =",
            f"    some ({calls}, {sequence(born, number)}, {sequence(freed, number)}, c{j}) := by decide +kernel",
            f"run_cmd checkNativeProofAxioms ``cleanEvent{j}",
        ])
    steps = ",\n   ".join(f"({command(row)}, 0)" for row in clean)
    replies = ", ".join("." + row["reply"] for row in clean)
    calls = ",\n   ".join(sequence(event["requests"], number) for event in clean_events)
    lines.extend([f"def cleanInputs : Attempts :=\n  [{steps}]",
                  f"def cleanReplies : List Reply :=\n  [{replies}]",
                  f"def cleanRequests : List (List Nat) :=\n  [{calls}]",
                  "", "theorem cleanConfirmed : Checked s0 zero cleanInputs cleanReplies cleanRequests s83 c23 := by",
                  "  rw [← same23]"])
    for j, row in enumerate(clean, 1):
        key = "trivial" if row["op"] == "undo" else "(by simp [allowed, keyOK])"
        lines.append(f"  refine follow cleanCall{j} cleanEvent{j} {key} ?_")
    lines.append("  exact stop _ _")
    return template.replace("@transitions@", "\n".join(lines))


def prove_comparisons(work, env):
    for module in ("EditLibrary", "HistoryGranted", "HistoryRenaming", "HistoryAgreement"):
        prove_module(work, module, "", (HERE / (module + ".lean.inc")).read_text(encoding="utf-8"), env)
    print("Matched both projected library calls, reset the retained failure indices and checked "
          "the node correspondence, including the six discarded identities.", flush=True)


def prove_tables(work, env):
    stats = table_projection_controls.check(json.loads((work / "core.json").read_bytes()))
    require(stats == dict(cases=511, rejected=443, changed=68), "changed table projection coverage")
    print("Rejected 443 invalid table cases and detected all 68 instruction omissions.", flush=True)
    fresh_core.check(work, env)
    append_core.check(work, env)
    selected_core.check(work, env)
    mutation_core.check(work, env)
    prove_module(work, "MutationExecution", "", (HERE / "MutationExecution.lean.inc").read_text(encoding="utf-8"), env)


def prove_callees(work, env):
    clone_core.check(work, env)
    byte_loop.check(work, env)
    prove_tables(work, env)
    for module in ("StoreCalls", "StoreReplay"):
        prove_module(work, module, "", (HERE / (module + ".lean.inc")).read_text(encoding="utf-8"), env)
    print("Replayed both histories from the projected constructor with string conversion, "
          "cloning, indexed byte copies and public table mutations.", flush=True)


def prove_operations(work, env, rows, events, clean, clean_events):
    restore_core.check(work, env)
    for module in ("RestoreCost", "RestoreClone", "RestoreCopy", "RestoreExecution"):
        prove_module(work, module, "", (HERE / (module + ".lean.inc")).read_text(encoding="utf-8"), env)
    undo_core.check(work, env)
    edit_helpers.check(work, env)
    edit_core.check(work, env)
    for module in ("EditCost", "EditExecution", "ProjectedHistory"):
        prove_module(work, module, "", (HERE / (module + ".lean.inc")).read_text(encoding="utf-8"), env)
    prove_module(work, "HistoryReplay", "", replay(rows, events), env)
    prove_module(work, "CleanReplay", "", clean_replay(rows, events, clean, clean_events), env)
    prove_comparisons(work, env)
    prove_callees(work, env)


def check(work, release, env, sanitize):
    program = json.loads((work / "core.json").read_bytes())
    rejected = history_core.check_inputs(program)
    stats = edit_controls.check(program)
    require(stats == dict(cases=714, rejected=599, changed=115), "changed edit control coverage")
    print("Rejected 599 invalid edit projections and detected 115 instruction omissions.", flush=True)
    directory = work / "retry"
    directory.mkdir()
    exe = observer(directory, HERE / "retry_execution.rs", release, execution=True)
    raw = subprocess.check_output([exe, work / "core.json"])
    (work / "retries.json").write_bytes(raw)
    raw_clean = subprocess.check_output([exe, work / "core.json", "--clean"])
    (work / "clean.json").write_bytes(raw_clean)
    clean = json.loads(raw_clean)
    print(f"Rejected {rejected} changed history paths. Checked 23 public operations, 60 refusals "
          "and the maximum-depth controls in Core.", flush=True)
    rows = json.loads(raw)
    validate(rows)
    events = retry_c.check(work / "process.c", rows, sanitize)
    (work / "allocations.json").write_text(json.dumps(events, separators=(",", ":")) + "\n", encoding="utf-8")
    clean_events = retry_c.check_clean(work / "process.c", clean, rows, events, sanitize)
    (work / "clean_allocations.json").write_text(json.dumps(clean_events, separators=(",", ":")) + "\n",
                                                 encoding="utf-8")
    print("Compared 83 retry and 23 clean calls in generated C and Core, including allocation identities.",
          flush=True)
    for module in ("HistoryTable", "HistoryRun", "HistorySequences", "HistoryFailure",
                   "HistoryOwnership", "HistoryCapacity", "HistoryReads"):
        prove_module(work, module, "", (HERE / (module + ".lean.inc")).read_text(encoding="utf-8"), env)
    prove_module(work, "ObservedHistory", "", render(rows), env)
    prove_module(work, "ObservedOwnership", "", ownership(rows, events), env)
    prove_operations(work, env, rows, events, clean, clean_events)
    print("Lean and leanchecker checked reads, projected put, delete, undo and restore, rollback, "
          "both histories, ordered requests, 17 and 11 node lifetimes and four altered snapshots.", flush=True)
