# Package tool

`kamotsu` starts here. [main.mkt](main.mkt) reads the command line, the
`cmd_*.mkt` modules do the commands that only read or move sources, and
[toolchain/driver](../driver) does those that compile, prove or run a package.
Build and check it after [bootstrapping](../README.md#start-without-rust).

```sh
sh toolchain/commands/check.sh target/toolchain/makoto-seed
```

[tests/corrections.awk](tests/corrections.awk) lists what differs on purpose
from the transcripts of the Rust program. The rules of the commands are in
[chapter 05](../../kotowari/05-toolchain.md).

## Messages

Status lines and diagnostics go to standard error, one line for each step, and
results to standard output. A source excerpt shows at most 240 characters
around the start of its span. The position always belongs to the whole line.

After a release, and after a verification that accepted everything, `Kotowari`
lines say what this establishes for a package of version 0.2: the stage of the
check, what the trusted base includes, the runtime components, and every entry
point whose termination is not proved
([rel_assure.mkt](../release/rel_assure.mkt)). A refusal and a replay from
source alone do not print them.

With `--message-format json` each message is one canonical JSON object on a
line of standard output. `run` writes them to standard error, because its
standard output belongs to the program. Every object has the `schema`
`makoto.kamotsu.message.v0` and a `kind`. The schema is provisional. A `?`
marks a field that is absent when it does not apply.

### Every command

| `kind` | Fields |
| --- | --- |
| `status` | `component`, `message` |
| `text` | `text` |
| `diagnostic` | `severity`, `code`, `message`, `location` (`file`, `line`, `column`, `end_line`, `end_column`, or null), `labels`, `notes` |
| `workspace-member` | `member`, `root`, `phase` (`start` or `finish`), and `exit_code` at the finish |

### Plans and history

| `kind` | Fields |
| --- | --- |
| `plan` | `root`, `operation`, `plan_digest`, `approvals`, `source_lock`, `locked`, `packages`, `edges`, `replacements`, `toolchain`, `proof_profile`, `recipe`, `native_tools`, `host_libraries`, `steps`, `settings` |
| `plan-approval` | `root`, `command`, `expected`, `source_plan_digest`, `plan_file`, `compared_with`, `changes`, `matched`, `complete`, `unmeasured`. A command that needs the approval adds `actual`, `native_required` and `kernel_required`, and `plan` adds `approves` |
| `build-history` | `root`, `operation`, `plan_digest`, `exit_code`, `recorded`, `replaced` |
| `rebuild` | `root`, `operation`, `exit_code`, `plan_digest`, `has_baseline`, `lean_attempted`, `step`, `step_status`, `replaced`, `changes` (`input`, `old`, `new`, `first_affected_step`), `first_affected_step`, `required_replay`, `native_proof_work`, `reasons` |
| `why` | `root`, `package`, `version`, `directory`, `source_digest`, `pin`, `replaced`, `replacements`, `path_count`, `paths`, `truncated`, `streamed`, `edges` |
| `why-path` | `root`, `package`, `path` |

`path_count` is a text when it is larger than a signed 64-bit number. When
`streamed` is true, each path follows as a `why-path`.

### Sources and registries

| `kind` | Fields |
| --- | --- |
| `fetch` | `root`, `packages`, `source_lock`, `registry_coverage`?, `registry`?, `bypassed`? |
| `update` | the proposal `makoto.source-update.v3` with its digest `proposal_digest`, and `applied`. See [cmd_update.mkt](cmd_update.mkt) and [cmd_review.mkt](cmd_review.mkt) |
| `registry-index` | `registry`, `index_digest` |
| `registry-diff` | `registry`, `old`, `new`, `extends`, `changes` |
| `registry-coverage` | `locked_records`, `full_history` |
| `source-bundle` | `root`, `directory`, `source_lock`, `packages` |
| `source-bundle-check` | `root`, `source_lock`, `packages`, `linked_tree`, `files`, `core` |
| `generator-inputs` | `inputs_sha256` |
| `generator` | `tool`, `tool_sha256`, `inputs_sha256`, `outputs`, `updated` |

### Checks, proofs and tests

| `kind` | Fields |
| --- | --- |
| `check` | `package`, `core`, `sources`, `review_digest`, `functions`, `spec_functions`, `lemmas`, `examples` |
| `obligation` | from `prove`: `id`, `class`, `span`, `status` (`proved`, `assumed` or `open`), `reason`, `proof`. From `makotoc obligations`: `number`, `id`, `class`, `span`, `goal`, `claim`, `depends_on` |
| `witness-cache` | `package`, `profile`, `searches`, `replays`, `cache_hits`, `rejected`, `bytes_read`, `bytes_written` |
| `proof-coverage` | `package`, `profile`, `base`, `source_tree`, `total`, `replayed`, `open`, `open_reasons`, `obligations`, `translation_counts`, `unadmitted_definitions`, `definition_admission_error`, `generic_items` (`item`, `instance_count`, `searches`, `replays`, `replayed`, `open`, `elapsed_us`) |
| `test` | `name`, `mode`, `passed`. In the interpreter also `allocations` and `tasks_spawned`, otherwise `skipped` |
| `example` | as `test`. In the interpreter also `contract` (`admits` or `forbids`), `stated_outcome_matches` and `difference` (`path`, `stated`, `observed`) |
| `interpreter-options` | `sched_seed`, `alloc_fail`, `world` |
| `coverage` | `report`, `covered`, `total` |
| `run` | `exit_status`, `unknown_checks`, `allocations`, `tasks_spawned` |
| `bounds_case` | `case`, `package`, `floors`, `lock`, `lock_path`, `stage`, `passed`, `reason` |
| `bounds` | `root`, `run`, `index`, `cases`, `passed`, `closure` |
| `kernel-recheck` | `approved`, `run`, `measured`, `matched` |

- `proof-coverage` searches every goal afresh. In `generic_items`, `replays`
  counts runs of the checker and `replayed` the goals that closed. `elapsed_us`
  adds the times of all workers, so it can be more than the time that passed.
- A skipped native test has `passed` false. It never counts as agreement.
- `stated_outcome_matches` is null for a forbidden outcome and for an example
  that did not run. `difference` is the first component that differs. A
  contract may allow several outcomes, so a difference alone does not change
  `passed`.

### Contracts, releases and performance

| `kind` | Fields |
| --- | --- |
| `compat` | `package`, `from`, `to`, `baseline`, `verdict`, `added_modules`, `narrowed`, `break`, `open`, `certificate`, `replayed`, `counterexample`, `interface_changes` |
| `undeclared-reference`, `private-exposure` | `package`, `module`, `target`, `item`, `route`, `location` (`file`, `line`, `column`), `occurrences`, `manifest`. An exposure adds `declaration` |
| `strict-dependencies` | `packages_enumerated`, `packages_measured`, `packages_blocked`, `findings`, `unexamined_proof_scripts` |
| `release` | `package`, `ofuda`, `artifact`, `obligations`, `dir`, `generation`, `link`, `reviewed`, `source_lock`? |
| `release-divergent` | `package`, `ofuda`, `generation`, `path`, `difference`, and `path_hex` for a path that is not UTF-8 |
| `verify` | `outcome`. `accepted` adds `reviewed`, `ofuda`, `artifact` and `policy`, `source-proof replay passed` adds `ofuda`, and `refused` adds the number of `reasons` |
| `review` | `subject`, `digest` |
| `review-unreviewed` | `required` |
| `review-verified` | `reviewers`, `required`, `digest`, `policy` |
| `explain` | `id`, `goal`, `status`, `provenance`, or `id` and `explanation` for a code |
| `audit` | `granted`, `used`, `reachable`, `functions` (`function`, `declared`, `charged`), `ledger` (`id`, `kind`, `span`, `statement`), `registry`?. `registry` stands alone when the package is refused |
| `performance` | `package`, `mode`, `functions`, `compiler_status`, `compiler`. See [Build performance](../../docs/performance.md) |

The records of `learn` belong to [toolchain/learn](../learn).
