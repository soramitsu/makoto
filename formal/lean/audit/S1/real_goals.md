# S1 goal comparison on release programs

[real_goals.sh](real_goals.sh) observes the same canonical Core with
[DataGoalGen](DataGoalGen.lean) and production Ukehi. The
[Makoto checker](../../../native/s1_goals/README.md) extends the
[generated comparison](data_goal.md) to existing packages. The report
counts a body only when Lean returns a complete list equal to Ukehi's,
including the empty list. A refusal is recorded separately. A difference
on any generated list stops the run.

## Reproduce

Use a frozen checkout on macOS, Linux or WSL with Lean 4.30.0, `leanchecker`
and a C11 compiler. Run from the repository root. Each `--work` directory
must be new.

```sh
sh toolchain/bootstrap.sh --snapshot
export MAKOTO_SEED="$PWD/target/toolchain/makoto-seed"
tools=$(mktemp -d)/tools
sh toolchain/driver/build.sh "$MAKOTO_SEED" "$tools"
export KAMOTSU="$tools/bin/kamotsu"
audit=formal/lean/audit/S1
pkg=$(mktemp -d)
cp -R formal/native/s1_goals/src formal/native/s1_goals/Kamotsu.toml "$pkg/"
"$KAMOTSU" --package "$pkg" build
"$pkg/target/debug/s1_goals" --controls formal/native/s1_goals/controls.json
sh "$audit/real_goals.sh" --work /tmp/s1-acceptance \
  --suite acceptance --makotoc "$tools/bin/makotoc" --print-controls --declarations --require-all
```

The standalone controls check six accepted reports or release verdicts
and 38 refusals. They need neither observer. The full command builds
the [native comparison driver](../../../native/s1_comparison/README.md)
and its checkers in a temporary directory. The shell builds the observer
with the compiler in `MAKOTO_SEED`, or `target/toolchain/makoto-seed`, and
runs Lean.
Makoto binds their source bytes, compares transcripts and constructs the
combined report. The separate library export command below and the
remaining host-call audit use Python 3.12. Set
`KAMOTSU` to the compiler from this checkout for all commands below.

To compare the nine programs from the earlier archive, export the pinned
Norito release closure from local Git objects, including the SHA-2 release
patch. The driver checks the three exported tree digests before and after
Core emission. This uses the library package, never `examples/norito`.

```sh
python3 -B libraries/checkout.py --export-release norito /tmp/s1-pins
sh "$audit/real_goals.sh" --work /tmp/s1-archive \
  --suite archive --makotoc target/makoto/bin/makotoc --libraries /tmp/s1-pins \
  --print-controls --declarations --require-all
```

`--suite libraries` selects just SHA-2 and Norito. The default
`--suite windows` selects the seven acceptance programs plus `octet`, `pair`
and `workspace`. Add `escape` with `--suite windows-reader`. To also compare
the Windows Ofuda files, point the following variables at directories
containing `<package>.ofuda` for the ten console packages and for `escape`.
Omit both input options to run without a release packet.

```sh
sh "$audit/real_goals.sh" --work /tmp/s1-windows \
  --suite windows-reader --makotoc target/makoto/bin/makotoc --print-controls --declarations --require-all \
  --windows-inputs "$CONSOLE_INPUTS" --reader-inputs "$READER_INPUTS"
```

For the fifteen release packages, use the `reviewed/<arch>` and
`provider/<arch>` directories from one Windows qualification. This
includes the ten console programs, three services and two providers.
`escape` is a separate reader regression. Use `--suite windows-services`
for just the five rules v2 programs. The release comparison is a
measurement and currently reports refusals. Add `--require-all` to
make those refusals fail the command.

```sh
sh "$audit/real_goals.sh" --work /tmp/s1-releases \
  --suite windows-release --makotoc target/makoto/bin/makotoc --print-controls --declarations \
  --reviewed "$REVIEWED" --provider "$PROVIDER"
```

The driver runs the service preparation code in a fresh directory and
reproduces the CRLF offsets of the Windows-generated `files/src/main.mkt`.
The provider inputs are the source packages used by the release driver.
The comparison reads the Ofuda member of each zip without running a PE.

For a second run, replace `--makotoc ...` and `--libraries ...` with
`--cores /tmp/s1-archive/inputs` or another directory covering the selected
suite. These are canonical `<package>.json` Core bytes without a trailing
newline. Reusing Core skips source qualification and compiler replay.
The default builds the imported Lean modules in the new work directory
and runs `leanchecker`. For local development, repeat `--lean-cache DIR`
with a trusted overlay first and a base tree second. Every selected
`.olean` must have an adjacent `.lean` matching the checkout. This mode
trusts the cached objects and skips independent kernel replay.

## Reading the result

* `inputs/` contains the Core, production `.ukehi` and `.lean-observation` files.
  Both observers require canonical bytes. The Lean observer uses a
  [proved equivalent packing operation](RealGoals.lean) for larger inputs.
* The [observer](observers/goals.mkt) runs production validation and requires
  empty assumption ledgers. It uses V2 for services and providers. For
  V1 packages it also checks identical ordered statement IDs and text
  under V1 and V2. It uses the same V2 term printer as the generated
  comparison. The [native comparison](../../../native/s1_goals/src/audit.mkt)
  checks the original Core digest and the body inventory in Core order
  and compares obligation IDs, binder spellings and carriers, hypotheses
  and claims in each function's enumeration order.
  The `rust` member of the report has the digests of the Makoto sources of
  the observer. The published reports have those of the former Rust sources.
* The optional Windows comparison checks a common target and compiler
  build across the packet, package name and kind, rule version, Core,
  definitions and prelude, and every ordered obligation ID, class and
  goal digest. It does not authenticate the packet, replay evidence from
  the Ofuda or inspect machine code.
* `report.json` records the matched IDs and counts by class, refused
  functions and their obligation counts, and the separate totals for
  specification functions, lemmas and examples. These other items are
  included in the denominator. `--require-all` exits unsuccessfully if
  any body was refused, even if that body generated no Ukehi goals.
* `--declarations` additionally checks the complete ordered inventory
  of [specification functions](DataSpecQuestions.lean),
  [lemma bodies](DataLemmaQuestions.lean) and
  [contract examples](DataExampleTranscript.lean). Each declaration must
  generate a list, including an empty one when appropriate. The report
  keeps `matched_ids` for executable functions, `declaration_ids` for
  these declarations and `compared` for their combined count.
  Example definedness, refinement and outcome questions use separate
  ordinals. An excluded outcome still requires every definedness and
  refinement question.
* `lemma_laws` records additional conclusions required at executable
  call sites. These have their own IDs and never replace production
  questions. `law_checks` lists those recognized by the proved rules
  under the specification equations. `modeled` reports the separate
  existence check for a whole-package interpretation. The observer
  tries declaration order as the level assignment for acyclic definitions.
  See [package verification](data_package.md) for the distinction.
* `accepted` records `Calls.accepts handed`, `layered` records the call
  order check and `entry_run` records one empty-argument `Calls.enter`
  observation with budget `⟨100000,256⟩` and fuel 200000. Library entries
  are synthetic. An entry can return despite an unsupported body elsewhere.
  `--print-controls` requires the original `transfer` to pass and the Lean
  checker and generator to reject three edits to `main::report`. The edits
  remove the I/O effect, pass a variable to `print_str` and pass a u64 to
  `print_bool`.

## Observed coverage

| Suite | Equal bodies | Function questions | All questions compared / total |
| --- | ---: | ---: | ---: |
| Seven acceptance programs | 35/35 | 192 | 317/317 |
| Ten Windows programs | 42/42 | 264 | 428/428 |
| Ten console programs plus reader | 44/44 | 265 | 433/433 |
| Rules v2 gate | 3/4 | 2 | 6/8 |
| Rules v2 files | 1/3 | 1 | 5/16 |
| Rules v2 echo | 6/16 | 115 | 159/233 |
| Rules v2 crypto | 1/4 | 0 | 17/43 |
| Rules v2 TLS | 1/5 | 13 | 33/119 |
| Fifteen Windows releases | 54/74 | 395 | 648/847 |
| Linked SHA-2 | 25/25 | 395 | 661/661 |
| Pinned Norito | 153/153 | 2,023 | 2,810/2,810 |
| Seven programs plus both libraries | 213/213 | 2,610 | 3,788/3,788 |

The console and reader comparison used the x86-64 MSVC packet. It found matching
ordered V1 identities for all 433 obligations. The 168 declaration
questions comprise 108 examples, 40 lemma questions and 20 specification
questions. The static and call order checks accepted every package.
The interpretation check succeeded on all eleven Windows programs.
It also succeeds on all five rules v2 releases. The [countdown
proof](DataCountdown.lean) supplies the model for Echo's decimal
recurrence and the port predicate that calls it. This result is
independent of the whole-program static check.
The separate [ranked equation inventory](../../../../docs/native-proof-tasks.md#ranked-recursive-specification-equations)
checks the full SHA-2 and Norito tables. It supplies models for
30/30 and 86/86 declarations respectively, independently of the
observer's `modeled` field. All five
Windows and three Norito call laws matched the derivations. Matching a
transcript alone proves neither goal validity nor execution safety.

The fifteen release archives matched every ordered identity, including
those for which Lean refused generation. The five rules v2 packages
contribute 419 questions. All 89 declaration questions matched, including
six refinement questions on the private structure behind `echo::Stats`.
Twelve executable bodies matched, with 131 questions. The 20 refused bodies
account for the remaining 199 questions. One is a closure with zero
questions, so the body count matters even when the question count agrees.
All five packages fail the current whole-program static check. Their
entry observations describe the limits of the Lean fragment. They do
not predict a failure of the native Windows programs.

The first refused bodies include `main::draw` in `gate` (random bytes),
`main::files` (file handles and buffer updates), `main::send_all` in
`echo` (network writes), `main::sign_prefix` in `crypto` (host signing)
and `main::credential` in `tls` (environment reads). The report lists
each refused function with its obligation count. It keeps failures of
the static check in a separate list. The guarded assertion at site 28
of `echo::parse_port` accounts for the change from 602 to 642 questions.
Borrowed byte-array constants add six assertions in `main::parses_ports`
and `echo::port_boundaries`. The ordinary total is 648. The [host extension](#generating-questions-for-host-calls) brings this to 847. The runtime observer
checks the 21 arguments in order and the expected parse results for 20
constants. Ghost assertions are erased during execution. Their comparison
is a separate check.

Run the input controls using the proof directory produced by
[data_package.sh](data_package.md). These include all byte values,
end of file and checks of the next unread response. The
[scratch controls](scratch.md) also exercise invalid call shapes.

```sh
export LEAN_PATH=/tmp/s1-package
for check in ReadInputs ScratchInputs; do
  lean -j1 -s131072 -DwarningAsError=true --run "$audit/$check.lean" /tmp/s1-windows/inputs
done
lean -j1 -s131072 -DwarningAsError=true --run "$audit/ConstantInputs.lean" \
  /tmp/s1-releases/inputs/echo.json
```

## The two gate bounds

Use the same `REVIEWED` directory as in the fifteen-release run. This audit
checks two original rules v2 obligations that the general generator still
refuses. They remain outside the 648 matches in the table.

```sh
audit=formal/lean/audit/S1
sh "$audit/gate.sh" --inputs /tmp/s1-releases/inputs \
  --gate "$REVIEWED/gate.zip" --work /tmp/s1-gate
LEAN_PATH=/tmp/s1-package lean -j1 -s131072 -DwarningAsError=true \
  --run "$audit/GateInputs.lean" /tmp/s1-releases/inputs/gate.json
```

[The driver](gate.sh) checks the Core and prelude digests, empty assumptions,
rules number and ordered inventory against the archive. It recomputes both
goal digests from the exact theorem statements in [GateReleased](GateReleased.lean)
using the release definitions digest. It refuses seven changes to this
binding. The [archive reader](../../../native/s1_contracts) extracts the
single `gate.ofuda` member. The [Makoto checker](../../../native/s1_goals/src/draw.mkt)
hashes the exact types before replay and again from the compiled source
tree. Use a Kamotsu built from this checkout.
Lean checks all 18 hypotheses at site 6 and all 34 at site 13 as part of
the propositions. The proofs use only the length, assignment and exit
facts isolated in [GateBounds](GateBounds.lean). [Nine counterexamples](GateControls.lean)
cover single omissions from those smaller premise sets.

[HostBuffers](HostBuffers.lean) relates the abstract host operation to
integer sequences for every record. A successful write and a failing write
can both replace a valid window. The length of the witness is the size of
the entire window, even after a short read. Signed endpoints are checked
before conversion to natural indices. Invalid windows preserve the buffer
and require a negative result. The proof also treats deterministic outputs
and the wipe operation. The model assumes the host contract and the supplied
observation function. It says nothing about the distribution of random bytes.

[GateRandom](GateRandom.lean) specializes this proof to random replies.
[GateLoop](GateLoop.lean) starts with a one-byte buffer and consumes a
finite prefix. Every returned value is the first nonzero byte written
with status zero. The proof identifies the unused suffix. The model
waits through any number of valid all-zero replies. It needs an admitted
reply only at a reached iteration and gives no termination guarantee.

[GateInputs](GateInputs.lean) separately checks the decoded loop, predicate,
call arguments, effects, types and bounds sites. It rejects four altered
programs. Correspondence between this finite model and execution of arbitrary
decoded calls, validation of the Windows provider, and the full package
theorem for rules v2 remain open.

## Windows host call sites

Run this comparison after `data_package.sh` and `real_goals.sh --suite
windows-release`. Use the same reviewed releases, provider archives and
compiler build throughout.

```sh
audit=formal/lean/audit/S1
export KAMOTSU="$PWD/target/makoto/bin/kamotsu"
sh "$audit/windows_host.sh" --work /tmp/s1-host \
  --inputs /tmp/s1-releases/inputs --checked /tmp/s1-package \
  --reviewed "$REVIEWED" --provider "$PROVIDER"
```

The [driver](windows_host.sh) observes the 52 host records in a private
copy of the sources. Use Kamotsu built from this checkout for the
[Makoto generator](inventory/hosts/src/main.mkt). It compares the records
with the standard declarations and the built-in wipe rule and supplies
the bounds for the call-site trials. The generated Lean theorems check
every route, name, parameter mode and type, result, effect list, status shape and write
window against [HostSignatures](HostSignatures.lean) and
[HostDispatch](HostDispatch.lean). Lean checks the new proof modules
from source. The Core observer reuses the trusted decoder objects from
`--checked` and requires their adjacent sources to match.

The regular S1 run also builds the generated host table, signature checks
and gate proofs. From the repository root, run
`bash formal/lean/audit/S1/check.sh --release --controls --jobs 2`.
The released goal digests and exact Windows call inventory require the
separate archive commands above.

The schema and abstract host operations correspond one to one.
For a declaration accepted by the signature check, the abstract call
returns a signed status and changes the effect history by exactly the
declared effects. An error result can also incur this charge. The caller
supplies the initial buffer, start, count and observation arguments.

[HostInputs](HostInputs.lean) checks the five decoded programs. The [Makoto visitor](../../../native/s1_sites/src/main.mkt)
and Lean visitor compare the same ordered declaration and call inventory
in `sites.txt`. Each statement occurs once, including the insides of
branches, loop heads and bodies. This counts sites independently of how
often they execute.

| Package | Host declarations | Call sites |
| --- | ---: | ---: |
| gate | 1 | 1 |
| files | 9 | 10 |
| echo | 6 | 9 |
| crypto | 3 | 3 |
| tls | 17 | 34 |
| Total | 36 | 57 |

These packages use 28 distinct operations. The observer checked 101
value arguments, 21 exclusive loans, 22 shared places including nine
range projections, and 21 constant slices. It refused a missing result
and an extra argument at each site, and a changed result and a missing
tag at each declaration. Type agreement does not prove that range
indices are in bounds or a loan is valid when reached. The next check supplies
explicit stores for each call.

### Host calls on typed stores

[HostStep](HostStep.lean) reads the actual arguments from a Core store
and checks the caller, destination and signature. Shared ranges use the
store's checked bounds. The reader requires the whole root to be live,
including bytes outside a selected range. The output must be separate
from all inputs, including range endpoints. [HostRequestProof](HostRequestProof.lean)
relates offsets, lengths and deterministic observations to argument
positions. Deterministic outcomes depend on an observation function
supplied to the model.

For a prepared call, an admitted reply exists for exactly the outcomes
described by the integer-list buffer facts, effect history and ordered
local replacements. The proof covers both success and error. Given a
typed initial store, the result preserves typing, inventory and tickets.
[HostRepeat](HostRepeat.lean) proves the same call can be prepared
immediately afterwards with the updated buffer. Arbitrary intervening
instructions need their own proof.

The same command checks the 57 sites on synthetic typed stores.
[HostLiveInputs](HostLiveInputs.lean) supplies an error followed by a
success, checks the resulting locals and effects and prints the
operands, windows, status and deterministic inputs. Python reconstructs
the 57 extra rows of `sites.txt` independently. The observer refused an
oversized status, an oversized write and an occupied result at every
site, missing bounds tickets at nine sites and altered deterministic
output at three. These 183 controls supplement the 186 structural checks.

[GateLive](GateLive.lean) repeats the checked call and tests its status
and byte until the first successful nonzero result or the end of the
supplied replies. The decoded gate probe uses the initial frame and
first assignment. Nine traces passed and four malformed replies were
rejected. That projection checks the test and return value.

### Host calls in the call machine

The same driver builds [HostEngine](HostEngine.lean) on the ordinary
call stack. Host instructions use the live borrowed views, store and
permissions of the active frame. A tape supplies replies independently of
the continuation. [HostWP](HostWP.lean) proves a bounded weakest
precondition rule for a ready call. The budget must allow the step and
the continuation must hold for every admissible outcome. The
[nested clock example](HostWPCases.lean) needs every signed timestamp
and one time effect. It rejects six weaker premises, including lost
permissions and a tagged function with an executable body.

[GateBytesResult](GateBytesResult.lean) connects a successful byte check
to a unique decoded program and to execution of function 5. For every
admitted prefix through a successful nonzero byte there is a tape and a
sufficient budget. The machine returns the first such byte in 1 through
255 with the exact number of random effects and leaves the chosen tape
suffix. This includes the initial assignment, loop, checked loads,
predicate call and return. [The budget proof](GateDriveNoWP.lean) also
shows why there is no uniform bound at depth two. A run of zero replies
can outlast any fixed step or fuel limit.

[HostPrefixProof](HostPrefixProof.lean) checks the actual declaration,
body and contract of Crypto function 7, `sign_prefix`. For legal inputs
satisfying the decoded requirement, execution satisfies all four
postconditions for every admissible reply. The proof checks pre-state
reads, guarded indexing, the returned status and the length of the
output. The probe includes buffers of length 0, 1, 95, 96, 97 and 128.

On the x64 inputs the expanded run audited 2,964 theorem declarations.
It added nine typed draw runs, four reply and eight premise refusals,
twelve local checks, 24 declaration refusals and two dispatch refusals.
Crypto added 18 runs and ten changes each to declarations and contracts.
Both recognizers depend on the released layouts. General contract
generation, arbitrary caller reachability and provider behavior remain open.

## Released file and counter statements

Use the reviewed archives and the complete Windows release run above.
Pass fresh work directories to these commands. Put `kamotsu` and
`makotoc` on the path to build the [Makoto claim planner](claims/README.md).

```sh
audit=formal/lean/audit/S1
sh "$audit/files.sh" --work /tmp/s1-files \
  --inputs /tmp/s1-releases/inputs --reviewed "$REVIEWED"
sh "$audit/windows_claims.sh" --part stats --work /tmp/s1-stats \
  --inputs /tmp/s1-releases/inputs --checked /tmp/s1-package --reviewed "$REVIEWED"
```

[FilesReleased](FilesReleased.lean) proves all 16 original statements
in the reviewed `files` package. [FilesKernel](FilesKernel.lean)
characterizes the one-byte read at offset one. For input `[7,7,7]`
the model permits exactly `[7,b,7]` for a byte `b` and a signed status
from −4095 to 1. In particular an error can change the middle byte.
The [planner](claims/src/main.mkt) extracts each exact statement and
checks the ordered identities. The [Files driver](files.sh) passes the
literal statements and the original evidence bytes to the independent
[receipt checker](../NativeProof/receipt_identity/README.md). It then
replays each proof at the exact statement used for hashing.
It audited 41 theorem declarations and refused 25 changes.

For `echo`, the same observer can also save the actual emitted
definitions and original statements alongside its comparison rows.
[The statement checker](../../../native/s1_goals/src/service.mkt)
regenerates the ordered base. The
[receipt checker](../NativeProof/receipt_identity/README.md)
checks all 233 goal and evidence identities. The [driver](windows_claims.sh) compiles the emitted
definitions. It checks the source of each reused Lean dependency
against the trusted package audit. [The Stats planner](claims/src/main.mkt)
uses the original types to prove all 21 obligations in `empty_stats`,
`record` and `records_keep_sent_below_received`. The audit covered 140
theorem declarations and refused 21 altered claims and six context
changes. [StatsJoins](StatsJoins.lean) proves that the two branch joins
saturate the sums and the final join caps sent bytes at received bytes.

[StatsRefinement](StatsRefinement.lean) recognizes two unsigned counters
of the same width (32 or 64) and checks the decoded predicate on their
actual field values. Erased typing alone admits invalid pairs. Given an
accepted pair and in-range increments, the proof covers both field
assignments, the invariant after each and the final capped result.
[The term correspondence](StatsRefinementTerms.lean) relates the checks
and updates to images of goal terms. [The observer](StatsRefinementObserve.lean)
ran the released constructor, nine boundary inputs and the four actual
returns to the caller in the package test.

These are direct proofs of released questions and local semantic rules.
The identity checks do not replay the native witnesses. General generation,
execution of arbitrary programs, provider behavior and the S1 implication
still require proofs.

## Direct proofs of every Windows rules v2 question

Run the [combined audit](windows_claims.sh) with the output of
`real_goals.sh --suite windows-release --declarations`. It requires the
five `.json` and `.json.lean-observation` pairs, the corresponding reviewed
releases, and a trusted package audit directory. It builds the
observer once, checks the ordered release identities and evidence,
and elaborates the original propositions in Lean. Each proof module is
replayed by `leanchecker` and checked for unexpected dependencies.

```sh
audit=formal/lean/audit/S1
sh "$audit/windows_claims.sh" --work /tmp/s1-claims \
  --inputs /tmp/s1-releases/inputs --checked /tmp/s1-package \
  --reviewed "$REVIEWED" --provider "$PROVIDER"
sh "$audit/claims/check.sh" --observed /tmp/s1-claims
```

The last command compares the Makoto planner's declarations and audit
targets with the original output hashes. Run it without `--observed` to exercise
the coverage and refusal controls without the Windows archives. To
replay the TLS proof alone, supply `--part tls` and a fresh work path
to `windows_claims.sh` with the same inputs.

| Program | Questions | General matches | Direct proofs | Direct only |
| --- | ---: | ---: | ---: | ---: |
| gate | 8 | 6 | 8 | 2 |
| files | 16 | 5 | 16 | 11 |
| echo | 233 | 159 | 233 | 74 |
| crypto | 43 | 17 | 43 | 26 |
| tls | 119 | 33 | 119 | 86 |
| Total | 419 | 220 | 419 | 199 |

The general column shows the ordinary comparison. Using the
[host extension](#generating-questions-for-host-calls) instead gives
419 matches and zero direct-only questions on the same inputs. The
direct column proves the original propositions in the published
context. Each question must have a direct proof in either run.

The audit records both flags for each ID and goal digest in
`coverage.json`, along with every refused body, including those with no
questions. The `general` flag describes the supplied comparison. The
top-level `host_questions` flag identifies its mode after checking the
Core, matched IDs, refused bodies and static verdict against the report.
If a report is supplied, it must include a Boolean `host_questions` and
enable `declarations`. Without a report, the mode is `null`. Duplicate,
missing and additional IDs fail the check.

The runs passed 19 Gate, 25 Files, 251 Echo, 49 Crypto and 125 TLS
rejection checks. Separate proof modules repeat some context checks.

[The value proofs](claims/src/main.mkt) cover six Gate statements and
159 Echo statements, including 40 Echo package examples. For each
of the 20 distinct literal inputs, the proof checks the option result
against the declared digit, length and decimal conditions. The buffer
shift uses a [single-cell update rule](EchoValues.lean) and the
preserved suffix. The line scanner uses the branch conditions and
the prefix without a newline.

Alongside the gate, file and counter proofs, [Echo guards](EchoGuards.lean)
justify the digit window and slice used in the send and receive paths.
[Prefix](Prefix.lean) proves the short-buffer failure and unchanged suffix
rules for fixed-width outputs. [TLS paths](TlsPaths.lean) cover status
checks, credential lengths, port casts, and the five decimal weights.
These proofs use the declared host contracts. They do not establish actual
provider behavior, replay the native proof witnesses or discharge the
implication from valid goals to correct execution of arbitrary Core.

## Echo specification equations

[EchoModel.sound](EchoModel.lean) connects a successful canonical
decode to a unique represented program. Its two specification
functions have a following meaning. Every such meaning agrees with
the [decimal recurrence](EchoDecimal.lean) at every integer index and
the [port predicate](EchoPort.lean) on every list of bytes. For
decimal this includes indices outside the sequence. Agreement on
the declared functions for *all* arguments follows from the general
countdown proof. Equality to the emitted definitions uses the byte
domain.

Use the checked package directory and regenerated statement directory
from the direct Windows proofs.

```sh
sh "$audit/host_call_audit.sh" echo-model --work /tmp/s1-echo-model \
  --claims /tmp/s1-complete-claims --reviewed "$REVIEWED" --checked /tmp/s1-countdown
```

The [driver](host_call_audit.sh) binds the canonical Core, definitions,
prelude and all 233 statements to the reviewed Echo archive. It
replays the emitted definitions and the proof modules, then runs
the decision procedure on the actual bytes. The kernel checks the
implication for arbitrary accepted inputs. The concrete decision
uses the evaluator. Ten changes to the arithmetic, constants, bounds
and digit quantifier retained a model. The exact check rejected all
ten. The result concerns the specification table. Connecting each
executable body to its contract is a separate step.

## Parser correctness from its obligations

The same command checks [the result clause](EchoParse.lean) and
[the parser theorem](EchoParseBytes.lean). It takes the body, fields
and generated obligations from the represented program. At the
reviewed slot 17, the parser has a shared byte slice parameter and
an optional unsigned 16-bit result.

To check the parser locally, [the projection](EchoParseRun.lean)
keeps all function slots and clears both bodies and intrinsic labels
on unrelated functions. Keeping an intrinsic could accidentally enable
a builtin. The comparison requires the exact same generated obligations
in both programs, in order, including all binder roles and hypotheses.
The [type table proof](DataGoalExtend.lean) preserves their meaning
under a fixed interpretation. [Successful executions](DataCallExtend.lean)
transfer to the original program with the same oracle, budget and
complete answer. This argument only transfers successes.

Given validity of the original parser obligations, [the composed
theorem](EchoParseOriginal.lean) proves a successful return on every
byte list shorter than 2^64 with sufficient depth, steps and fuel. It
establishes the original postcondition, the released port predicate
and the result range. The probe checked 40 matching obligations and
268 inputs in each program, including all single bytes and both sides
of 65535. A change to the assumed slice limit kept all 40 rows and
failed the comparison. This stage does not infer semantic validity
from the count or from agreement of the printed statements.

## Discharging the parser obligations

```sh
sh "$audit/host_call_audit.sh" echo-rows --work /tmp/s1-echo-rows \
  --claims /tmp/s1-complete-claims --reviewed "$REVIEWED" --checked /tmp/s1-countdown
sh formal/native/s1_echo_rows/test.sh
```

The [driver](../../../native/s1_echo_rows/) takes the 40 original parser propositions
from the checked 233-statement packet and builds their direct proofs.
[Candidate syntax](EchoRowSyntax.lean) comes from the parser in slot
17. Lean checks each implication on the actual carriers, including
the byte domain required by the two specification functions. Binder
IDs come from the generated obligations and can skip numbers. The
[carrier lemmas](EchoRowFacts.lean) handle quantified integers, Option
payloads and byte lookups. One proof can serve repeated hypotheses.

The generated `EchoRowsChecked.certified` theorem has just one premise,
`verify allRows bs i = true`. The [check](EchoRowBridge.lean)
compares every binder ID and type, hypothesis and conclusion in order
with the obligations computed for the original function. These are
all the fields read by `Obligation.Valid`. The separate projection
check compares full rows, including sites and binder roles.

For accepted bytes there is a unique represented program and at
least one interpretation following the definitions. Every such
interpretation makes all parser obligations valid. For every input
byte slice shorter than 2^64 and every input stream the parser
terminates given sufficient depth, steps and fuel. Its typed result
satisfies the original postcondition and the released port predicate.
Lean checks this implication and the proof table in the kernel.
The [probe](EchoRowProbe.lean) uses the evaluator for the concrete
Windows decision. It rejects seven table edits. A changed length
guard keeps 40 obligations but rejects the valid port `1`. The
original table fails on the altered Core. This result covers the
parser and leaves the other Echo bodies and scheduling open.

## Ordered counter constructors

[The constructor rule](StatsConstructor.lean) inspects a three-statement
body with no parameters and checks its declaration and postcondition.
It permits two unsigned fields of the same width, 32 or 64, literal
initializers, a coercion to the ordered refinement and an exact return.
It emits separate questions for introduction, the returned refinement
and field equalities. [The execution theorem](StatsConstructorRun.lean)
relates validity of the three questions to the actual three-step
`Calls.enter` result, interpreted predicate and postcondition.
[The verdict](StatsConstructorVerdict.lean) distinguishes an unsupported
shape from false questions.

```sh
sh formal/lean/audit/S1/service.sh stats_constructor --work /tmp/s1-constructors \
  --inputs /tmp/s1-releases/inputs --archive /tmp/s1-archive/inputs \
  --checked /tmp/s1-package --reviewed "$REVIEWED" --provider "$PROVIDER"
```

Use the saved archive comparison from the seven fixtures and pinned
libraries for `--archive`. The driver checked 519 theorem declarations,
74 Windows bodies and 213 archived bodies. Only `echo::empty_stats`
matched. Its three generated rows matched Ukehi in order. Two changed
programs had false questions and three had unsupported shapes. The
kernel controls include a positive case, two false cases and seven
unsupported shapes. The ordinary generator and package verdicts are
unchanged. Applications through arbitrary calls still require a proof.

### Constructor and ordinary proof rows in one package

Run `sh formal/lean/audit/S1/service.sh stats_composed --work /tmp/s1-composed --checked /tmp/s1-package`
after the trusted data package audit. The [mixed checker](StatsConstructorPackage.lean)
accepts either the ordinary proof list or the exact ordered constructor
labels for each function. Ordinary rows use the existing replay and
derivation assumptions. A constructor requires the checked three-goal
verdict. [The bridge](StatsConstructorBridge.lean) proves that the returned
value has the required fields and satisfies the actual refinement. The
[stack proof](StatsConstructorStack.lean) supplies the ordinary call and
termination results to the combined package theorem. The theorem identifies
the program represented by the bytes, establishes a following interpretation
and proves package correctness for every following interpretation.

The audit checked 707 theorem declarations including 22 named conclusions.
The [fixture](StatsConstructorPackageCases.lean) has a constructor and two
ordinary functions with an ordinary call. It checks the table in Lean.
It assumes successful decoding for its byte-level example. Fourteen altered
labels, claims and rows were refused. The existing ordinary rule still
refuses the separate example of a caller directly using a refined return.

## Shared service replay driver

The [Makoto replay planner](service/src/main.mkt) follows the Lean imports
from each [audit root](service/plans.json), checks the reviewed Windows
release against Core and the ordered Ukehi goals, and generates the
theorem audit. The [shell host](service.sh) extracts each unique Ofuda,
checks parent source bytes, links trusted parent objects and runs Lean
and `leanchecker` in dependency order. It uses `unzip`, `shasum`, `jq`
and the Lean version in `formal/lean/lean-toolchain`. The worker audit
also builds [the observer](observers/production.mkt) of the Makoto toolchain.

For the Gate and constructor audits, the [corpus runner](service/corpus.sh)
checks the library export table and release patch digests. The Makoto
planner compares the archive pins, Core, body inventory, ordered questions
and verdicts. It records an empty question list separately from a refusal.
The consumer audit reads the saved constructor inventory in its original
order and checks the five changed Echo programs against the same observer.

With current `kamotsu` and `makotoc` on the tool path, the host builds
the planner in a temporary directory. To share one build across the
following commands, run

```sh
audit=formal/lean/audit/S1
planner="$(mktemp -d)"
sh "$audit/service/build.sh" "$planner"
export S1_SERVICE_DRIVER="$planner/target/debug/s1_service"
sh "$audit/service/check.sh"
```

The last command compares all 19 source closures and generated theorem
audits against earlier independent hashes. It checks generated worker
edits and sample manifests, then exercises synthetic identity, prefix
and question comparisons as well as missing-parent refusals. Replaying the
published services still requires the reviewed archives and the matching
trusted proof directories described below.

## Echo mutex callback

```sh
sh formal/lean/audit/S1/service.sh echo_lock --work /tmp/s1-echo-lock \
  --inputs /tmp/s1-releases/inputs --checked /tmp/s1-package --reviewed "$REVIEWED"
```

The [driver](service.sh) compares Echo Core with the reviewed Ofuda
and checks the ordered release inventory. [EchoLock](EchoLock.lean)
locates site 47 and captures the two counters from slots 16 and 17.
An external mapping associates the shared handle in slot 1 with a mutex.
The payload is read when the task acquires the mutex. The callback
enters function 13, which calls function 16 with an exclusive loan.

[EchoLockTasks](EchoLockTasks.lean) relates callback failure and
publication to scheduler transitions. [EchoLockReplay](EchoLockReplay.lean)
replays the successful callback under the suspended stack. Its last
step releases the lock and switches tasks with the caller at the next
instruction. The budget accounts for the existing stack and ticks.
[EchoLockTrace](EchoLockTrace.lean) proves that any finite sequence of
these successful firings on one cell has the same final payload as
ordinary callback executions in dispatch order. Other cells are unchanged.
Validity of the final payload can be checked by evaluating the declared
counter refinement on the sequential result. The preservation theorem
takes preservation on all valid cell inputs as a premise. The
[callback execution proof](#echo-callback-execution-and-unlock) below
supplies that premise for the released routine.

The run audited 212 theorem declarations, exercised 288 callback runs,
both task orders and four unlocks, and rejected 13 malformed cases and
eight insufficient budgets. The probe supplies a test frame. General
shared handle resolution, service entry reachability and fairness remain
open.

### Reading a constructor result

The [consumer rule](stats_consumer.md) checks a call and move before a
field projection or an outward coercion. It establishes the exact
value in the destination and invokes ordinary generation on the remaining
statements. The [package theorem](StatsConsumerPackage.lean) retains
the constructor guarantee and checks every consumer row. The Windows
comparison found one prefix, in Echo. Its next instruction takes a
mutable loan. This read rule accepts no complete released consumer.

## Echo exclusive counter updates

```sh
sh formal/lean/audit/S1/service.sh echo_record --work /tmp/s1-echo-record \
  --inputs /tmp/s1-releases/inputs --reviewed "$REVIEWED" \
  --lock /tmp/s1-echo-lock/proof --consumer /tmp/s1-consumer/proof
```

Use the successful [lock](#echo-mutex-callback) and
[consumer](stats_consumer.md) proof directories. This run checks
a set of three bodies on the original program. It preserves every
function index. The [table](EchoRecordTable.lean) requires distinct
indices, a static check and a proof rule for each selected body,
and a selected row for every direct callee. It also requires a
successful execution of the selected entry returning unit. The theorem
identifies the decoded program and gives the ordinary call-machine
guarantees for that run.

* Function 15 uses the three constructor questions.
* Function 16 takes an exclusive counter pair and two increments.
  [The contract](StatsCounterSpec.lean) checks the requirement and
  four guarantees. [The execution proof](EchoRecordRun.lean) follows
  the two saturation branches, the clamp and both writes. For all four
  input words it obtains the received count capped at the 64-bit
  maximum and the sent count capped at the new received count. This
  establishes the actual refinement independently of the erased
  coercion in the ordinary contract interpreter.
  [The rule](EchoRecordRule.lean) transports these steps into the
  safety and termination logics using [the trace lemma](EchoRecordLogic.lean).
* Function 18 is `records_keep_sent_below_received`. Its first two
  statements construct and move the pair. The [loan rule](StatsCounterLoan.lean)
  restores the caller slot and preserves the others. Each of the four
  updates has a checked following assertion. The [caller rule](StatsCounterRule.lean)
  consumes all nine remaining statements, including the return.

The x64 run audited 318 theorem declarations. The counters reached
(5, 5), (12, 7), then the maximum in both fields twice. The probe
rejected ten changed bodies or contracts, nine altered tables and four
execution or byte controls. This result covers the selected call graph.
It does not prove correctness of the other service entries, scheduler
reachability, or the full rules v2 generator.

## Echo callback execution and unlock

The same `service.sh echo_record` command also checks the closure at index 13,
the helper at index 16 and the lock at site 47. The expanded run
audited 451 theorem declarations. It used 256 additional executions
at depth two with 26 steps and 26 units of driver fuel, including
unordered inputs. It also rejected a changed wrapper, empty bytes
and a changed site number.

[EchoRecordDrive](EchoRecordDrive.lean) transports local effects into
the source interpreter with a suspended caller. [The call proof](EchoRecordCall.lean)
executes the exclusive loan, the helper's nested branches, both writes,
restoration of the borrowed value and both returns. Every combination
of four unsigned 64-bit input words is covered. The bounds are sufficient,
with a separate charge for the enclosing lock and caller.

[EchoRecordSafe](EchoRecordSafe.lean) transfers the result to the window
interpreter. The final cell satisfies the decoded refinement after every
finite trace of successful firings on one mutex. The induction derives
preservation for each captured request.
[EchoRecordSchedule](EchoRecordSchedule.lean) also proves that the only
firing outcome for a valid cell under those bounds is publication of
the checked value. It derives the unlock transition and the caller's
resumption from the same execution evidence. The local scheduler rule
still requires the driver's cell interpretation and resume behavior.
The caller must be at the checked site with a valid handle mapping and
captures. Reachability from service startup and fairness remain open.

## Returning from a host call tree

```sh
sh formal/lean/audit/S1/service.sh host_parent --checked /tmp/s1-package \
  --host /tmp/s1-host-machine/proof --work /tmp/s1-parent
```

[CallNesting](CallNesting.lean) shifts the step and depth budgets by
the suspended control context. It also supplies the control lemma for
Echo's unlock. [CallParent](CallParent.lean) and [CallParentStep](CallParentStep.lean)
preserve the activation stack through ordinary calls, loans, console
operations and heap operations. Only the bottom activation receives
the new destination.

[HostParentRun](HostParentRun.lean) joins a successful subcall to a
successful continuation on either cursor. It checks delivery to the
suspended caller and carries the host state and remaining replies
through that return. The resulting choices are the original sequences
in order. The caller must supply a valid frame, successful delivery
and a proof of the continuation. The theorem does not guarantee a
response or a uniform time bound. The replay audited 134 theorem
declarations in six modules.

## Gate from the released entry

```sh
sh formal/lean/audit/S1/service.sh gate_entry --work /tmp/s1-gate-entry \
  --inputs /tmp/s1-releases/inputs --reviewed "$REVIEWED" \
  --checked /tmp/s1-package --host /tmp/s1-host-machine/proof \
  --parent /tmp/s1-parent/proof
```

The [driver](service.sh) checks the reviewed Ofuda and ordered
obligation inventory against the Core it gives to Lean.
[GateEntryShape](GateEntryShape.lean) recognizes the declared entry
at index 6, both console builtins, the call to draw and the conditional
exit. [GateEntryTop](GateEntryTop.lean) joins the running draw to its
caller and transfers the result to the window cursor.

For every admitted finite prefix that returns a nonzero byte,
[GateEntryResult](GateEntryResult.lean) proves there is a depth-three
execution with sufficient steps and fuel. It returns U8 zero, accounts
for every random effect through the accepted byte, and leaves the chosen
tape suffix. The data machine checks the literal calls for `nonzero`
and newline but projects away output history. This is a statement about
the Core machine with an abstract host. It does not prove native console
output or eventual success of the random source.

[GateEntryEvery](GateEntryEvery.lean) also covers every admissible
reply stream, including choices that depend on previous writes. At
depth three, for all step and fuel limits, execution either reaches
the resource limit or returns zero at the first successful nonzero
reply. The returned state satisfies the window driver's correctness
conditions. The history records one random effect for every consumed
reply and the suffix is untouched. [GateEntryLimit](GateEntryLimit.lean)
uses a stream of errors to disprove a uniform completion bound.

The same proof now runs draw alone at depth two. Every successful
standalone run returns the exact nonzero byte at the first successful
nonzero write. Both executions permit exhaustion of the step or fuel
budget. They use one induction over replies and distinguish the two
return paths at the last activation.

[The fixed stream criterion](GateFixedResult.lean) quantifies over a
single adaptive reply source before choosing any budgets. At each
request it samples that source using the actual live buffer. At the
two depths above, either function can return exactly when a finite
prefix reaches a successful nonzero write. For every such prefix there
is a common bound on steps and fuel. Both functions return at all
larger budgets, consuming exactly that prefix and charging the same
random effects. If no such prefix exists, every finite run of either
function stops at the limit.

[The controls](GateFixedCases.lean) give a stream of errors, a stream
of successful zeros and, for every natural number, that many zero writes
followed by 255 and an arbitrary unused suffix. The result imposes no
fairness or timing condition on Windows.

The expanded replay audited 254 theorem declarations. The window machine ran
all 255 successful bytes twice, once immediately and once after two
errors interleaved with two zero writes. It checked both the caller
and draw on each input. Five runs with insufficient
resources were rejected. Twelve controls changed the entry, declarations,
branches, call destination or bytes. Six more waiting prefixes hit
the resource limit. At six different retry counts, execution succeeded
with exactly the observed tick and fuel budgets, then hit the limit
when either budget was reduced by one.

## Combining Gate execution and contract examples

```sh
sh formal/lean/audit/S1/service.sh gate_bundle --work /tmp/s1-gate-bundle \
  --entry /tmp/s1-gate-entry/proof --checked /tmp/s1-package \
  --inputs /tmp/s1-releases/inputs --archive /tmp/s1-archive/inputs \
  --reviewed "$REVIEWED" --provider "$PROVIDER"
sh formal/lean/audit/S1/service/check.sh
```

[GateBundle](GateBundle.lean) binds the entry and draw results to
the same canonical bytes as every other executable body and all
examples. The checked package carries the fixed stream criterion
alongside the safety results for all streams and the return witnesses.
For the two remaining bodies [DataScalarReplay](DataScalarReplay.lean)
regenerates the ordinary questions. It proves closed scalar claims
and Boolean equivalences when the exact comparison is present in
the hypotheses. The existing single-frame theorems then give safety
and termination for admissible inputs satisfying the preconditions.
The example checker reads both signs from Core. It requires the
positive outcome to satisfy the contract and the negative one to
violate it.

This replay audited 36 theorem declarations. The probe checked
two false goals separately and rejected ten altered inputs. The
corpus visitor compared every accepted row with the original ordered
Ukehi identifiers and text. The scalar rule checked three of 74
Windows bodies with three questions, including Files' byte predicate.
It checked two of 213 archived bodies, both with empty question
lists. The report distinguishes empty successes from refusals.
These figures measure a separate restricted rule. Gate still needs
a general host rule in the ordinary package generator.


## Mixed host verification conditions

```sh
sh formal/lean/audit/S1/service.sh host_conditions --work /tmp/s1-conditions \
  --entry /tmp/s1-gate-entry/proof --host /tmp/s1-host-machine/proof \
  --inputs /tmp/s1-releases/inputs --reviewed "$REVIEWED" --provider "$PROVIDER"
```

[HostConditions](HostConditions.lean) reads the current instruction,
live frames and store. Each reached host call must pass its signature,
effect and operand checks. Every allowed response and successor world
must meet the continuation. The rule for an ordinary step uses the
call engine. Both rules check the new store shape, the control step
and the return value on exit.

[The equivalence proof](HostConditionProof.lean) relates the recursive
conditions to execution on every admitted host stream. Safety permits
a resource limit. The other policy requires a successful return by the
given bound. Neither policy permits faults. [One invariant](HostInvariant.lean)
suffices for safety at all fuel values for a fixed control budget.
[Function entry](HostConditionFunction.lean) checks the index, arguments,
initial control and positive depth. Every success includes the driver's
ownership and control guarantees. [The package theorem](HostConditionPackage.lean)
quantifies over all decoded bodies. It asks for safety at every positive
depth and, for each function without permission to diverge, a return
bound uniform over host streams for the given input, observation and
initial world.

[Two applications](HostConditionCases.lean) use the earlier execution
proofs in the reverse direction. At depth three Gate meets the safety
condition at every step and fuel budget. Success returns zero after
at least one draw. No budget guarantees return on all streams.
Crypto's prefix wrapper meets all four decoded postconditions in two
steps for legal inputs satisfying its precondition. The archive probes
check the premises of these theorems. The package theorem still takes
legal inputs and contract meanings as parameters. Generating the
ordinary finite Ukehi questions for general host code remains open.


## Echo shared handles and worker launch

```sh
sh formal/lean/audit/S1/service.sh echo_shared --work /tmp/s1-echo-shared \
  --inputs /tmp/s1-releases/inputs --reviewed "$REVIEWED" \
  --lock /tmp/s1-echo-lock/proof --checked /tmp/s1-package
```

[The extractor](EchoSharedCore.lean) checks the canonical declaration
bytes for both shared allocations and both clone operations. It
reads the setup and spawn sequences in main, including the failed
allocation arms, the success bindings, the copied and moved operands,
the closure and the forwarding call to serve_connection. It also
checks the lock site against the existing service rule.

[The interpreter](EchoSharedRun.lean) tracks just the shared slots.
The cell identities at the mutex and atomic constructors are inputs.
Allocation uses the heap oracle. Failure of the first allocation
consumes one decision. Failure of the second consumes two and drops
the first reference. Both paths return status 2 with no live shared
slot. On success the parent holds the mutex in slot 12 and the atomic
in slot 17. The launch sequence consumes no allocation decision. It
leaves both parent handles available and passes copies in slots 1
and 2 of the worker.

[The scheduler rule](SharedCells.lean) allows a child to receive
exactly a subset of the parent's shared cell rights. Neither party
can consume the cell. A successful spawn adds the new worker right
to the parent. A failed spawn creates no worker. [The lock proof](EchoSharedTask.lean)
uses the worker slot and the current contents of the matching cell,
given a positive mutex identity and two legal counter inputs.

[Pool preservation](EchoSharedPool.lean) uses the scheduler registry.
If a valid pool with consistent rights fires the checked spawn, both
outcomes preserve rights and cell contents. Failure leaves the task
table unchanged. Success installs the child at the fresh identifier
and returns its worker right to the parent. A registered worker in a
valid pool holds two distinct positive cell identities. Both lookups
exist and satisfy the pool's specification.

[The loop audit](EchoSharedLoop.lean) visits the 43 statements between
the extracted sequences and before the final drops. It checks all
branches, switch bindings and the waiting loop. None of these
instructions may move or overwrite either parent slot. For ordinary
steps the proof applies the call engine's slot preservation theorem.
The trace permits any order and repetition of the intervening sites.
At each launch it reads the two retained slots and runs the extracted
instructions. The worker always has the same two cell identities. The
parent's final two drops clear its projected slots.

The expanded replay audited 230 theorem declarations. It checked 12
allocation paths, three repeated launches and 39 controls. This is a
handle projection. The effects of calls outside the ordinary steps
must stay within the checked write sets. Scheduling of the full
service, final reference destruction and implementation correspondence
remain open.


## Echo value moves and frame preservation

```sh
sh formal/lean/audit/S1/service.sh echo_frames --work /tmp/s1-echo-frames \
  --inputs /tmp/s1-releases/inputs --reviewed "$REVIEWED" \
  --shared /tmp/s1-echo-loop/proof --host /tmp/s1-host-machine/proof
```

[The value rules](SharedValues.lean) use the address-free interpreter.
An ordinary copy of a shared mutex or atomic fails. An explicit clone
requires a distinct empty destination and preserves the source.
Moving a handle clears its source. Dropping it clears the slot.
A scheduler operation with a valid domain and postcondition cannot
consume or replace a shared value. Separately, [the host rule](HostWriteSet.lean)
proves that every successful operation preserves each ordinary local
outside the call's write set, as well as its loan tickets and retired
owners. A writable buffer must come from an exclusive argument.

[The entry result](EchoSharedEntry.lean) starts with the same two cell
identities as the handle projection. The first denial leaves the frame
unchanged. On second denial, the ordinary drop operation releases the
first wrapper and restores the initial frame. After two successes
[the clone and move sequence](EchoSharedValues.lean) gathers the four
spawn arguments and restores the parent frame exactly. The closure
forwards the same values, clearing both shared inputs. This requires the
socket and unsigned word inputs and empty transfer slots. The proof
also checks both final drops. The tests cover signed and unsigned
endpoints, ordinary copies, missing and occupied slots, an aliased
destination and reuse of a consumed frame.

This replay checked 277 theorem declarations including the instruction
and synchronization libraries. The observer ran 24 allocation paths
and six complete transfers, rejecting 48 invalid transfers. The handle
projection and the ordinary store still have separate representations.
General representation agreement, atomic execution in the service loop
and reclamation of the final reference remain open.


## Finite tables in the mixed interpreter

Use the [service planner](#shared-service-replay-driver). The planner
checks the same toolchain build across 15 releases, compares Escape and
Octet with the Lean literals, and lays out the Transfer receipt rows
in declaration order for [the mixed probe](HostFiniteProbe.lean).

```sh
sh formal/lean/audit/S1/service.sh host_finite --work /tmp/s1-host-finite \
  --conditions /tmp/s1-conditions/proof --heap /tmp/s1-heap-conditions/proof \
  --checked /tmp/s1-package --inputs /tmp/s1-releases/inputs \
  --reviewed "$REVIEWED" --provider "$PROVIDER" \
  --escape /tmp/s1-windows/inputs/escape.json
```

[The ordinary step proof](HostOrdinary.lean) lifts permitted budget
exhaustion and successful returns into the host verification conditions.
It requires bodyless host declarations. [The package rule](HostFinite.lean)
keeps the original argument, requires and ensures checks. For every
legal entry, positive depth and any fuel, it proves safety on every
admitted host tape with the external world unchanged. When divergence
is forbidden it also proves return above the package's depth and step
bounds with fuel exceeding the initial rank.

[The file theorem](HostFiniteFiles.lean) covers the finite verifier
with contract examples. A separate result for definition tables proves
existence of a model and covers every meaning satisfying the equations.
[The allocator proof](HostHeapBridge.lean) transports the full trace,
including failures and their locations, when the declaration table
contains neither BoxTryNew nor VecTryReserve. The cursor and stock stay
fixed. [Both condition systems agree](HostHeapFinite.lean) under that
premise. [Octet and Escape](HostFiniteInstances.lean) instantiate both
interpreters in the kernel. Escape is a separate reader fixture.

The [declaration rule](HostHeapDeclarations.lean) also allows both
allocation intrinsics when they have no bodies. Attempting either one
in the host-only evaluator gives an invalid operation. Any accepted
host run, including a permitted budget refusal, therefore transports
exactly to the allocator evaluator. [The forward theorem](HostHeapLifting.lean)
applies to finite tables, to Gate's entry with arbitrary fuel and to
Crypto's two-step prefix caller. The reverse implication still needs
the stronger absence check. The replay also ran 20 Gate and Crypto
executions across both allocator choices and both the released tables
and tables with the two extra declarations.

The replay audited 115 theorem declarations. The executable Transfer
check read ten rows, 20 receipts and eight example questions, with ten
rejections. All 15 Windows inputs (74 bodies) passed both declaration
checks. The observer identified 30 inserted allocator declarations,
accepted them under the bodyless rule and rejected all 30 when given
bodies. It also rejected 36 altered host declarations. Those checks alone establish neither package
correctness nor coverage of additional host or allocator calls.


## Echo atomic operations and shutdown

```sh
sh formal/lean/audit/S1/service.sh echo_atomic --work /tmp/s1-echo-atomic \
  --inputs /tmp/s1-releases/inputs --reviewed "$REVIEWED" \
  --shared /tmp/s1-echo-loop/proof
```

[The integer rule](AtomicWords.lean) instantiates scheduler addition
with the Core evaluator. All five atomic operations preserve the
scheduler invariant for integer cells given typed inputs, the matching
cell specification and a valid continuation for every possible old
word. [The decoder](EchoAtomicCore.lean) checks the declarations,
service site 52, failed spawn site 63 and load site 68. It checks
the spawn result arms and the comparison and break in the wait loop.
The [firing theorem](EchoAtomicRun.lean) delivers the old value to
local 35, 42 or 46. It reads the cell when the action fires, so a
dispatch cannot save a stale value across a task switch.

[The trace proof](EchoAtomicHistory.lean) starts with a zero cell.
It counts both increments modulo 2^64. Other steps can run between
calls when their scheduler actions cannot touch that cell.
[The local comparison](EchoAtomicGuard.lean) assigns the returned
word, executes the comparison with local 22 and reads the branch.
[The accounting proof](EchoAtomicBalance.lean) registers a fresh worker
on spawn success and a parent completion on failure. A completion
consumes the matching outstanding item. On any such prefix where local
22 holds the representable number of attempts and the destination
slots are writable, the exit test succeeds exactly when the list is
empty. This result requires the checked association between spawns
and completions, the counter identity, valid dispatch and an initial
zero cell. Deriving those hypotheses along every whole-service trace,
wakeups and task reclamation remain open.

The isolated replay audited 111 theorem declarations. The probe
checked 66 scheduler outcomes across 11 integer types, 12 counter
calls, 16 shutdown decisions and four spawn attempts. It rejected
12 invalid handles, 19 edits to declarations or instructions, six
invalid polls or completions and a trailing Core byte.


## Decoded contracts with an allocation oracle

[The package theorem](HostHeapContracts.lean) checks every function
body against the original admissibility predicate, requires clauses
and promises, including final values of exclusive arguments. For each
step and depth budget it asks for the generated conditions at the
[control bound](host_box.md#one-fuel-check-per-control-budget).
This is equivalent to safety at every fuel and, when divergence is
forbidden, return above the declared budget thresholds and control
bound. The result quantifies over host replies and allocation outcomes.
It applies to each initial allocation cursor. The file theorem supplies
the premise from a checked finite table with the declaration checks.
Octet and the separate Escape reader instantiate it in the kernel.

These are the mixed interpreter's own conditions. The theorem leaves
the interpretation of specification functions explicit. It does not
establish correspondence to arbitrary Rust Ukehi questions, discharge
the input and budget quantifiers for every allocating body, or provide
task semantics for this interpreter.


## Gate at arbitrary depth

After the [bundle](#combining-gate-execution-and-contract-examples)
and [finite replay](#finite-tables-in-the-mixed-interpreter), run

```sh
sh "$audit/service.sh" gate_depth --work /tmp/s1-gate-depth \
  --bundle /tmp/s1-gate-bundle/proof --finite /tmp/s1-host-finite/proof \
  --inputs /tmp/s1-releases/inputs --reviewed "$REVIEWED"
```

[The package proof](HostDepthGate.lean) derives the mixed interpreter's
`AllGoals` and `Correct` for every starting allocation cursor from a
single check of the canonical Gate bytes. It retains both signed
example checks and the original argument and result predicates. Both
scalar bodies have return thresholds. The declarations of draw and
main permit divergence, as required by the possible stream of repeated
random-source errors. Their ensures lists are empty. The stronger
claims about the exact accepted byte and unused tape are still supplied
by the reference executions at depths two and three.

[The scan](HostDepthScan.lean) follows callees, loops and all alternatives
and checks a bound on additional activations. Exhaustion of the scan
budget fails the check. [The step proof](HostDepthStep.lean) preserves
the bound through calls, returns and loop jumps. The [transfer](HostDepthProof.lean)
keeps the active and saved data frames equal while varying the room
left and the unused console input. It quantifies over every admissible
host reply. Smaller budgets can refuse at a call, so the return mode
also requires a bound at the target depth. [Scalar replay](HostDepthScalar.lean)
establishes that bound even at depth one. The allocator bridge preserves
the result under every allocation policy.

The Windows replay checked 145 declarations, all four bodies and both
examples. It refused two underestimates, six nested calls at zero room,
six altered programs and trailing input. This route requires bodyless
host declarations and excludes heap operations and console byte readers.
It does not supply the general v2 generator, task execution or a
correspondence theorem for production Ukehi.


## Scheduled calls of decoded Core

After the [depth replay](#gate-at-arbitrary-depth) and
[atomic replay](#echo-atomic-operations-and-shutdown), run

```sh
sh "$audit/service.sh" host_tasks --work /tmp/s1-host-tasks \
  --inputs /tmp/s1-releases/inputs --reviewed "$REVIEWED" \
  --depth /tmp/s1-gate-depth/proof --atomic /tmp/s1-echo-atomic/proof
```

[The scheduler adapter](HostTaskMachine.lean) suspends a caller across
a decoded function invocation. Each selection of the active frame
advances one interpreter step. The scheduler's reply supplies a possible
allocation decision and an admissible host response. The driver must
represent every such pair. The step uses the same control, store and
host operations as the mixed verification conditions. A budget limit
is a separate outcome that the caller must handle. An invalid operation
cannot resume the caller.

[The two call rules](HostTaskCall.lean) use the decoded package theorem.
A caller can supply a continuation for limits or use the return
thresholds of a terminating body. The continuation may rely on that
function's promises and must respect suspended worker and cell rights.
[The scheduler theorem](HostTaskSound.lean) proves the frame invariant,
valid handles, absence of faults, an available step in every reachable
running pool and the root result predicate on exit. It requires the
driver's ordinary scheduler actions to meet the original safety, rights
and reply conditions. It assumes no fairness.

[The Windows instance](HostTaskBytes.lean) checks the canonical Gate
bytes. An external driver spawns a draw worker and calls main in the
parent. A successful spawn requires a join. Refusal continues in the
parent alone. The two calls use independent inputs, budgets and worlds.
Even with empty ensures lists, successful answers retain the first
accepted random byte, the zero main return, the count of random events
and the unchanged allocation cursor. Repeated failures can exhaust
the budget. This composition does not translate arbitrary Core spawn,
join or shared-cell instructions, prove a global host or heap layout
across tasks, or identify the Rust scheduler with the model.

The replay audited 271 declarations. [Every executed step](HostTaskRun.lean)
is a scheduler transition. A disabled choice leaves the pool unchanged.
The probe exercised 36 combinations of schedule, spawn decision and
budgets. It refused six actions involving absent or completed workers,
early, repeated or mistagged joins and a reaped worker.


## Bounds for the scheduled Gate calls

[The driver rule](HostTaskCost.lean) charges each call for its fuel,
delivery and resumption. Its [fork instance](HostTaskCeiling.lean)
reserves enough for both calls and the join. The [byte theorem](HostTaskTermination.lean)
guarantees exit within the sum of the two fuel values plus ten scheduler
transitions. This includes runs whose individual calls report a
resource limit. Repeated errors or zero bytes still preclude an
unconditional bound on a successful random draw.

[The counter](HostTaskCount.lean) counts enabled transitions and proves
that exhausting the allowance forces a valid exit. In 25 pairs of fuel
values with a successful spawn and a stream of zeros, the measured count
reached the upper bound exactly. In all 25 refused-spawn cases it was
the parent's fuel plus five. The 36 schedules and six disabled cases
also passed. These bounds cover scheduler actions, with no timing claim
about Windows or the host.


## Echo completion under scheduling

```sh
sh formal/lean/audit/S1/service.sh echo_pending --work /tmp/s1-echo-pending \
  --inputs /tmp/s1-releases/inputs --reviewed "$REVIEWED" \
  --atomic /tmp/s1-echo-atomic/proof
```

[The task invariant](EchoPending.lean) assigns each outstanding
increment to exactly one live parent or worker. [Local dispatch
rules](EchoPendingStep.lean) permit allocations, other cells, joins,
locks and host calls between counter operations. [Induction on
scheduler steps](EchoPendingHistory.lean) constructs the accounting
history, including the pending list, for each running prefix.

[The Echo projection](EchoPendingMachine.lean) starts after the
two successful shared allocations. A negative accept retries, a
nonnegative descriptor increments the accepted count and a refused
spawn makes the parent responsible for the increment. The model
admits every interleaving of those actions with completed service
and notification. [The parent invariant](EchoPendingParent.lean)
and [synchronization proof](EchoPendingCount.lean) establish saturation
in unlimited mode and the exact accepted count at shutdown in bounded
mode. The sample saved by a load can be stale by the time the parent
branches. The proof keeps its lower bound through any intervening steps.

[The decoder](EchoPendingDecode.lean) checks the released loop, targets
and worker signal together with the shared and atomic windows.
[The exit theorem](EchoPendingExit.lean) rules out a fault in the
projection and proves that every exit has status zero, a nonzero
limit, exactly that many completed increments and no outstanding
increments. A worker can still be signaling or retiring. The poll
comparison runs in the Core evaluator on a scratch frame containing
the accepted count. Host wakeups are unconstrained in this projection.
It omits the actual socket work, the local store outside the comparison
and the lifetime of the allocation. Whole-program refinement and
eventual return remain separate obligations.

The isolated replay audited 163 declarations. Nineteen schedules
covered both spawn outcomes and worker orders, with six stale negative
samples. Five boundary checks passed. The probe rejected 21 altered
instructions or declarations and a trailing byte.


## Echo wait loop and cooperative wakeups

```sh
sh formal/lean/audit/S1/host_call_audit.sh echo-wake --work /tmp/s1-echo-wake \
  --inputs /tmp/s1-releases/inputs --reviewed "$REVIEWED" \
  --pending /tmp/s1-echo-pending/proof
```

[The wait loop](EchoWake.lean) refines the earlier unconstrained
wakeups from the point where the parent reaches a poll. The entry
permit may be set or clear. Posting, parking with the infinite deadline
and resuming agree with the cooperative metadata operations. The
[parent and worker actions](EchoWakeSteps.lean) project to task steps
except for the suspension itself, which leaves the pool unchanged.
A negative sample leaves at least one uncounted worker. If a worker
counts before the branch, it still owes a notification. If it also
signals, the parent holds a permit or a wakeup. An additional signal
may coalesce with a permit or set a permit after wakeup.

[The progress proof](EchoWakeProgress.lean) maintains this alternative
until the parent returns. From a blocked state, one or two selected
actions suffice to wake the parent. [The bound](EchoWakeBound.lean)
covers every enabled schedule, including choices to run other workers.
Give workers three remaining actions at service, two at notification,
one at retirement and zero thereafter. If the sum is W, the wait loop
including the final return takes at most 8W + 4 transitions from a
poll with a clear permit, or 8W + 7 with a stored permit. Every move
decreases the budget, including another notification after delivery.

[The released theorem](EchoWakeExit.lean) uses the decoded Windows
entry and any reachable poll in the completion projection. It requires
no fairness condition. It counts projected actions, with service
represented by its completion step. This leaves the socket work,
reaching the first poll, full scheduler correspondence, memory
reclamation and native thread liveness outside the result.

The replay audited 233 declarations. With a limit of two, the probe
enumerated 78,724 schedules from zero, one or two workers and both
permit values. It checked 2,306 blocked and 5,420 awakened prefixes.
The longest path took 20 actions including return. A trailing byte
was refused.


## Generating questions for host calls

Use the frozen Windows and pinned archive inputs prepared above.
With a trusted package build from the same sources, add
`--lean-cache /tmp/s1-package` to both Python commands. Rebuild
old caches after changes to the term or binder types.

```sh
audit=formal/lean/audit/S1
sh "$audit/real_goals.sh" --work /tmp/s1-window-questions \
  --cores /tmp/s1-releases/inputs --suite windows-release \
  --host-questions --print-controls --declarations --require-all \
  --reviewed "$REVIEWED" --provider "$PROVIDER"
LEAN_PATH=/tmp/s1-window-questions/lean lean -s131072 -M6800 \
  -DwarningAsError=true --run "$audit/HostQuestionProbe.lean" \
  /tmp/s1-releases/inputs/gate.json /tmp/s1-releases/inputs/files.json /tmp/s1-releases/inputs/echo.json /tmp/s1-releases/inputs/crypto.json
sh "$audit/real_goals.sh" --work /tmp/s1-window-archive \
  --cores /tmp/s1-archive/inputs --suite archive \
  --host-questions --print-controls --declarations --require-all
```

[The extra generator](HostQuestions.lean) first tries the ordinary
rules. The `retains` theorem preserves every complete list from that
pass. For refused bodies the second walk checks direct host signatures,
caller effects and symbolic arguments. Whole mutable byte buffers
introduce a final referent followed by a fresh window binder, before
allocating the new versions of the caller's locals. Console byte
output from a shared local or checked range preserves the symbolic state. This
does not account for observable output or flushing.

[The window translator](HostQuestionWindow.lean) checks the rendered
frame before introducing the witness. It checks both endpoints,
both outside slices, preservation of the buffer length and the failure
case. The [splice term](DataGoalTerm.lean) takes a prefix of the
original bytes, appends the written bytes and restores the suffix.
[The semantic proof](HostQuestionFacts.lean) checks the quantified byte
ranges, length, splice and invalid-window implications.
[The status rule](HostQuestionStatus.lean) checks the rendered first
clause against the operation's response shape. For supported shapes
it proves the exact signed error or success condition, including the
bounds from a count operand or final buffer length. [The generator
proof](HostQuestionSound.lean) now derives all five window facts
from the host contract and matching arguments, buffers and result.
It also checks the single clause of a call without a write window.
This leaves the full caller simulation open.

| Windows rules v2 package | Bodies matched | Questions matched | Additional questions |
| --- | ---: | ---: | ---: |
| Gate | 4/4 | 8/8 | 2 |
| Files | 3/3 | 16/16 | 11 |
| Echo | 16/16 | 233/233 | 74 |
| Crypto | 4/4 | 43/43 | 26 |
| TLS | 5/5 | 119/119 | 86 |
| All fifteen releases including the console packages | 74/74 | 847/847 | 199 |

The full comparison preserved every previously matched ID. The new
bodies are Gate's `draw`, Files' `files` and `main`, Echo's `send_all`
plus the two settings readers, three Crypto bodies, four TLS bodies, four counter bodies and the
three task bodies.
Every supported body matches Ukehi's complete
ordered list. Both modes matched all 213 bodies and 3,788 questions
from the seven acceptance fixtures, SHA-2 and pinned library Norito.
The static verdict is independent. All five rules v2 packages still
fail the ordinary package check.

[The range extension](HostQuestionRange.lean) emits two bounds questions
in order, then allocates the checked versions. It admits a shared byte
range only with the lower bound's unsigned range fact, the ordered pair
and the end bound on that version of the buffer. The slice term uses the
signed difference in `Makoto.V2.list_slice`. The proof connects valid
incoming questions to both comparisons and the stored facts to the bytes
and exact length.

[The transition](HostQuestionRangeStep.lean) starts from a related,
typed state and valid obligations. For a whole local and nonmoving
operands it excludes named faults and installs both endpoint versions
on success. [The loan proof](HostQuestionRangeUse.lean) requires a
live byte array and a declared slice parameter. It derives the exact
slice, length, checked view and argument read from the resulting
state. It does not prove reachability of the input state or handle
moving endpoints.

[Fixed-size writes](HostQuestionFixed.lean) check the status range,
write window and success implication. The private Core projection
carries the input tuple. The generator reserves distinct slots after
the program's specification table and prints the six recognized host
symbols only in the optional mode. The two counted inputs in the
Windows package retain both the prefix and its count. A projection in
a renamed intrinsic module or a variable-length output is outside
this fragment.

[The proof](HostQuestionFixedFacts.lean) derives all six hypotheses
for an admitted reply with matching arguments, buffers and status,
assuming the reserved symbol denotes the corresponding host observation.
A negative status imposes no equality with that symbol. The comparison
does not establish the provider implementation or a property of the
cryptographic algorithms.

[Ordered counters](PairQuestions.lean) use the recognized refined
record and counter contracts after both previous walks refuse. The
constructor, exclusive counter update, forwarding closure and test
each use their decoded sites. The two field assignments ask for the
invariant under the new value equation, before assuming it. The
printer numbers refinements separately from ordinary postconditions.
[The proof](PairQuestionFacts.lean) relates the emitted clauses to
the callee's two mathematical minima and the test assertions to the
independent specification reader, given the represented values.

```sh
LEAN_PATH=/tmp/s1-window-questions/lean lean -s131072 -M6800 -DwarningAsError=true \
  --run "$audit/PairQuestionProbe.lean" /tmp/s1-releases/inputs/echo.json
```

[Task and lock calls](ThreadQuestions.lean) project runtime handles to
unit and check the signatures, effects, operands and slot transfers.
The lock site introduces separate incoming and outgoing counter values.
The incoming invariant is a question. The outgoing invariant comes
from the callback contract. [The proof](ThreadQuestionFacts.lean)
links the question to the acquired value, checks the lock frame and
accounts for the consumed captures and fresh task result. This leaves
the implementation of the contract, runtime ownership and arbitrary
interleavings open.

```sh
LEAN_PATH=/tmp/s1-window-questions/lean lean -s131072 -M6800 -DwarningAsError=true \
  --run "$audit/ThreadQuestionProbe.lean" /tmp/s1-releases/inputs/echo.json
```

[Constructor calls](ThreadConstructorFacts.lean) execute the decoded
counter constructor and install its actual result under both fresh
names. Given a typed valuation and valid prior facts below the fresh
index, the new facts hold exactly when the returned value satisfies
the refinement and every interpreted result clause. The shape check
alone does not establish this. [The controls](ThreadConstructorCases.lean)
include a reversed pair, a wrong postcondition and six malformed calls.

```sh
export LEAN_PATH=/tmp/s1-window-questions/lean
inputs=/tmp/s1-releases/inputs
lean -j1 -s131072 -M6800 -DwarningAsError=true --run "$audit/HostQuestionProbe.lean" \
  --status "$inputs/gate.json" "$inputs/files.json" "$inputs/echo.json" \
  "$inputs/crypto.json" "$inputs/tls.json"
lean -j1 -s131072 -M6800 -DwarningAsError=true --run "$audit/HostQuestionRangeProbe.lean" \
  "$inputs/tls.json" "$inputs/echo.json" "$inputs/crypto.json"
lean -j1 -s131072 -M6800 -DwarningAsError=true --run "$audit/ThreadConstructorProbe.lean" \
  "$inputs/echo.json"
```

The status probe checks 36 declarations, 22 without a write window,
and rejects 66 changes. The range probe uses synthetic typed stores
at all 18 actual sites. It checks 52 loans and 364 refusals. Both
isolated Echo calls produced four facts each. The four altered
constructor verdicts failed.

The theorem audit checked 1,232 declarations. [The controls](HostQuestionChecks.lean)
cover four endpoint forms and 18 refusals. The released input probe
rejected 17 changed declarations and two missing caller effects.
Both settings readers refused eleven edits each, including stale
versions, missing checks, swapped endpoints and a mutable loan.
All three fixed-size operations refused ten changed clauses and
six changed projections each. The transfer checks rejected three
print edits. The counter probe checks 23 ordered questions and
refuses 13 body edits and three uses of an incomplete contract.
The task probe checks 20 questions from `serve_connection`, one
from `main` and a closure with an empty list. It refuses three missing
effects, six changed signatures and four altered transfers.

## Scalar host replies and continuations

For a generated call with no output buffer, [the step proof](HostScalarStep.lean)
assumes a related caller store, a successful operand and signature check,
and a completed step. [Input correspondence](HostScalarInputs.lean)
supplies the transfer count for Write and Send from the actual operands.
The status and the new version of the destination consume two names.
The resulting valuation agrees at every old name and models the generated
successor. With one symbolic slot per declared local, the proof also
identifies the term installed at the destination.

[The continuation theorem](HostScalarWP.lean) gives both directions
for arbitrary saved callers and every admitted response from the
checked host transition. It requires a typed machine state, successful
preparation and the symbolic statement. It leaves reachability,
preparation from a static invariant and external completion open.

Use a fresh host comparison directory from the Windows release run.

```sh
mkdir /tmp/s1-scalar-probe
export LEAN_PATH=/tmp/s1-scalar-probe:/tmp/s1-task/lean
lean -j1 -s131072 -M6800 -DwarningAsError=true \
  -o /tmp/s1-scalar-probe/HostLiveInputs.olean "$audit/HostLiveInputs.lean"
inputs=/tmp/s1-task/inputs
lean -j1 -s131072 -M6800 -DwarningAsError=true --run "$audit/HostScalarProbe.lean" \
  "$inputs/files.json" "$inputs/echo.json" "$inputs/tls.json"
```

The probe uses the decoded statements with synthetic typed stores.
All 36 scalar sites matched. Six use transfer counts and four take
checked ranges. The probe checks the generated status, version, facts
and destination, and the concrete return of an admitted negative status.
It rejects altered declarations, destinations, effects, out-of-range
replies, extra bytes and missing range evidence.

## Completed host calls with writable buffers

Use the same Lean directory and inputs as in [the scalar
probe](#scalar-host-replies-and-continuations) after compiling the
host comparison with the current sources.

```sh
for test in HostBufferProbe HostFixedModelProbe
do
  lean -j1 -s131072 -M6800 -DwarningAsError=true --run "$audit/$test.lean" \
    "$inputs/gate.json" "$inputs/files.json" "$inputs/echo.json" \
    "$inputs/tls.json" "$inputs/crypto.json"
done
```

[The combined rule](HostSymbolicWP.lean) derives its cases from the
actual statement and successful preparation. For any admitted reply,
the successor models the returned store and agrees with the prior
valuation below the fresh names. [A write](HostBufferStep.lean)
uses five names and preserves the buffer length. With one symbolic
slot per local, the destination and buffer terms denote the returned
status and the complete updated bytes. The continuation equivalence
holds with an arbitrary stack of saved callers.

[Fixed lengths](HostFixedStep.lean) require the reserved observation
slots to agree with the chosen provider. [The model
construction](HostFixedFollows.lean) extends an interpretation after
the last specification declaration. It preserves both truth and
value equations under the table dependency check. This proves
consistency for each supplied observation function. It leaves the
implementation of that function outside the proof.

The buffer probe uses synthetic stores for the decoded statements.
It tries two replies per site for 13 whole buffers, four offsets,
one counted write and three fixed outputs. There was no stat window
in this corpus. It rejected 414 edits to contracts, arguments,
tickets, stores and replies. All five tables passed the model check,
and 70 out-of-table references failed, including unreachable ones.

## Selected bodies in the original Core

Use the full Windows `real_goals.sh` comparison with `--host-questions`
and `--declarations`. Keep the Core, Ukehi transcript and Lean observation
side by side. Use a trusted `data_package.sh` build from the same sources.

```sh
sh "$audit/host_call_audit.sh" subset --work /tmp/s1-subsets \
  --checked /tmp/s1-countdown --inputs /tmp/s1-task/inputs \
  --reviewed "$REVIEWED" --provider "$PROVIDER"
sh formal/native/s1_goals/test.sh
```

[The selection check](DataSubsetCheck.lean) keeps the chosen functions
at their original indices. It hides each other executable body and its
intrinsic tag, leaving existing declarations intact. The smaller program
must pass the ordinary static and dependency checks. The slice bound and
each complete ordered obligation list must agree with the original.
[Layout preservation](DataSpecExtend.lean) transports the contracts.
[The execution theorem](DataSubsetProof.lean) then transfers success to
the unmodified program for all admissible inputs satisfying preconditions
and all streams, given sufficient depth, steps and fuel. It assumes valid
goals for the selected functions. Unselected bodies need no validity proof.

[The certificate rule](DataSubsetCert.lean) takes a sound row checker.
It checks every generated obligation, rejects an empty selection and
requires each named slot to hold a terminating body. Its conclusion
includes a unique decoded program, existence of a meaning and correctness
for every interpretation following the specifications. The [scalar
checker](DataSubsetScalar.lean) proves the arithmetic assertion, reflected
byte comparisons and all branches of the signed credential length check.
It checks the complete syntax of individual rows. Enumeration comes from
the original generator. The executable evaluates the acceptance test on
the release bytes outside the kernel.

[The driver](../../../native/s1_goals/src/subset.mkt) checks each reviewed archive against the
transcripts and saves the selected slots and ordered obligation IDs in
`subsets.json`. Shrinking the selection is an untrusted search. Reinstating
any one omitted body fails, which does not establish maximality. The empty
Crypto selection contributes no coverage.

[The safety proof](DataSubsetSafety.lean) allows overlapping selections.
Each selection must retain the bodies needed for its calls. If every
defined slot appears in a checked selection, the results combine for
the original program. A call satisfying the entry conditions either
returns with its postconditions or exhausts its budget. A potentially divergent
function can still exhaust the budget. [The Octet proof](DataSubsetOctet.lean)
uses the same checked rows for the boundary alone and for the reader
with that boundary. [The budget probe](DataSubsetBudgetProbe.lean)
compares the original and selected executions for Octet, Gate and Codec.

| Rules v2 program | Selected body indices | Release questions | Scalar checker |
| --- | --- | ---: | ---: |
| Gate | 7, 8 | 2 | 2 |
| Files | 5 | 1 | 1 |
| Echo | 6, 11, 12, 17, 19, 20 | 115 | 0 |
| Crypto | none | 0 | 0 |
| TLS | 5 | 13 | 13 |

The [combined Echo check](#six-echo-functions-in-one-program) now
discharges the entire Echo selection alongside the scalar checker
for Gate, Files and TLS.

## Windows call obligations and function graphs

Use the selection build above and the same fifteen Windows inputs.

```sh
sh "$audit/host_call_audit.sh" call-obligations --work /tmp/s1-call-obligations \
  --checked /tmp/s1-subsets --inputs /tmp/s1-task/inputs \
  --reviewed "$REVIEWED" --provider "$PROVIDER"
sh "$audit/validator_bridge.sh" --checked /tmp/s1-call-obligations \
  --work /tmp/s1-validator-bridge
sh "$audit/validator_join.sh" --checked /tmp/s1-call-obligations \
  --work /tmp/s1-validator-join
```

[The loan proof](DataCallSeparation.lean) relates the generated index
and range rows, including empty ranges, to the actual store. [The
call proof](DataCallContexts.lean) uses these rows and the decoded
preconditions at every reached call. See [the slice examples](data_vec.md)
for two different treatments of equal indices. The remaining obligation
is to derive the context invariant for arbitrary callers.

[The localized rule](DataCallLocalContexts.lean) only needs a symbolic
context when a reached call has separation duties. [The index proof](DataCallLocalReached.lean)
recovers the concrete indices and range endpoints from the static
invariant and the reached instruction. [The example](DataCallLocalHole.lean)
establishes the simulation despite an unrelated empty slot, and proves
the earlier global initialization premise false. Calls with no
separation duties still require their heap clauses.

[The store valuation](DataCallStoreBinders.lean) assigns supported
slots directly and binds vector dimensions separately. A symbolic
default for an empty slot does not justify a read. [The source proof](DataCallOrigin.lean)
locates the current instruction in the correct function, across nested
calls, loops and returns. [The scan](DataCallScanBytes.lean) enumerates
the direct call sites, recovering the site and array lengths without
a path invariant. [The checker](DataCallScanVerify.lean) proves literal
index bounds only against the matching array's recovered length.
[The fixed swap](DataCallScanExample.lean) proves the exact return
and the general call guarantees on the same decoded bytes.

[The guarded scan](DataCallGuardScan.lean) remembers unequal indices
in the true arm of `!=` or the false arm of `==`. [The chain proof](DataCallGuardChain.lean)
keeps every direct call in source order, including repeated site
numbers. The fact can cross any number of local computations that
read without consuming operands and leave both indices intact.
[Immediate calls](DataCallGuardPreserve.lean) also preserve it if
neither index is moved, lent mutably or used for the result.
[The slot proof](DataCallGuardSlots.lean) follows the caller's
locals through lending, collection and restoration. A call that
may write either index can use the fact on entry, then the scan
drops it. [The trace proof](DataCallGuardBytes.lean)
checks the origin of both operands at each reached call. An equal
site number in another function cannot supply the fact.

[The return proof](DataCallGuardResume.lean) follows an ordinary
caller through arbitrary nested steps. If neither index is moved,
lent mutably or used for the result, the two values remain distinct
on the first return to the caller's original stack depth.
[The saved continuation](DataCallGuardWait.lean) records the
remaining code for that frame. Each nested step preserves the
return obligation. When the frame resumes, the checker recovers
its fact without transferring it into the callee.

[The branch proof](DataCallGuardArms.lean) checks both arms of a
nested `If` whose condition copies a Boolean slot. The scanner can
use the same guard inside each arm and after the join if all paths
preserve both indices. Calls in a branch can suspend and return.
[The stack invariant](DataCallGuardCode.lean) distinguishes the
continuation inside another arm from the final join. Each nested
conditional uses one level of the remaining scan depth.

[The loop invariant](DataCallGuardLoop.lean) checks the header and
body under the same comparison. It holds on every return to the
header and on exit through a false test. This covers any number of
iterations of an admitted loop. The scan depth still limits the
nesting of the code. [The transfer proof](DataCallGuardControl.lean)
follows breaks and continues across intervening frames of the
control stack. An early return restores the saved caller's own
obligation. A switch must preserve both indices in every arm and
in its pattern bindings. An assignment must leave both slots alone.

[Pair histories](DataCallGuardHistory.lean) give a separate local
rule for multiple comparisons. Any potential write drops every
affected inequality, including argument moves and mutable loans.
On the first ordinary return, unaffected pairs survive. A fresh
comparison uses the written values. Only pairs of declared usize
slots contribute hypotheses. For a reached call, passing the
generated questions supplies its checked site and description.
[The controls](DataCallGuardRefresh.lean) use the swap row generator.
[The traversal](DataCallGuardFlowScan.lean) now derives a list of
available pairs for each reachable call in its fragment. The
[loop check](DataCallGuardFlowLoop.lean) begins with all incoming
pairs, intersects with the back edge and rechecks both blocks after
losing a fact. Only the final traversal supplies rows. A branch
tests the result of an adjacent equality or inequality between
copies and keeps the pairs common to its two exits.

[The proof](DataCallGuardFlowTrace.lean) relates every continuing
machine prefix to a stack of residual blocks and loop phases. The
first return to a saved frame restores its outstanding proof.
[The entry checker](HostEntrySafety.lean) accepts either guarded
scan and requires the same call premise for every input stream.
[Three-index controls](DataCallGuardFlowExamples.lean) check both
pairs before and after a nested call and an index update. The
checker drops the affected pair on a write in just one branch or on
a later iteration. It refuses stale and reversed comparisons even
when the ordinary type check accepts the program.

[Switches](DataCallGuardFlowSwitch.lean) discard facts about moved
operands and pattern destinations before checking each arm. The join
keeps only incoming pairs preserved on every arm. The scanner keeps
[separate requirements](DataCallGuardFlowStack.lean) for the header
and exit of each loop. Unwinding skips blocks and counts the original
loop delimiters. On a successful jump the active facts must cover the
chosen target, including a target outside an inner loop.
[The nested controls](DataCallGuardFlowRoutes.lean) carry two pairs
across calls, both branches of a switch and a depth-one break or
continue. The checker refused stale writes in either arm and just
before the jump, as well as out-of-range depths.

[The series proof](DataCallGuardSeries.lean) checks a decoded caller
that interleaves three swaps with Boolean output and byte input.
[The probe](DataCallGuardProbe.lean) checks both comparison forms
for two, three and eight rounds. All 26 separation rows match their
sites. Fourteen changes block propagation before a later swap.
[The nested caller](DataCallGuardNested.lean) interposes ordinary
functions between two swaps. With one, two, four and eight nested
calls, the probe checks both rows, the result and both depth and
step limits. Eight casts and eight changes that overwrite an index
leave the second row unproved.

[The nested branch tests](DataCallGuardForkProbe.lean) exercise
all four inner swap sites and the swap after the join. Eight runs
take an arm that overwrites an index. Eight more skip it. Both
classes lose the post-join fact. Four casts also lose it even
though the program still passes the ordinary structural checks.

[The loop program](DataCallGuardCycles.lean) takes its counter,
increment and limit as arguments. The header calls an ordinary
function before a guarded swap. A switch chooses between two
more swaps, followed by an update of the counter and a nested loop.
[The tests](DataCallGuardCyclesProbe.lean) cover zero and three
iterations, local and outer breaks, a continue to the outer loop,
an early return and the swap after the loop. They also cover
destructive changes in a header, a body and either switch arm.

[The decoded swap](DataCallGuardRunExact.lean) with an immediate
call fixes the result or first failure for all step, depth and
driver limits.

[The mixed checker](DataCallMixedRule.lean) retains the arithmetic
duties at demanding sites. It accepts ordinary calls with scratch
buffers or immutable byte constants alongside place loans.
[The stream theorem](DataCallGuardInput.lean) permits any sequence of
optional input bytes. The tests cover the released pair and workspace
entries as well as Crypto's two ordinary calls with constant slices.
The [byte output rule](DataCallFlow.lean) covers whole and ranged
views. [Its controls](DataCallByteProbe.lean) check site 18 of
Crypto's `sign` and malformed endpoint tickets. The ordinary checker
accepts 59 of 74 individual bodies and ten of the 15 complete
Windows releases. The separate contract check uses a host model.

[The capacity probe](DataCallCapacityProbe.lean) exercises a guarded
push on constructed Core. For each of six lengths it tries a full
vector, one spare slot and maximum capacity with two byte values.
It checks 36 entries from bytes, then crosses three depths with eight
step limits and eight fuel limits for 6,912 runs. It compares the
intermediate locals and exact stopping points. The controls distinguish
a recorded contract mismatch, a rejected call and a well-typed guard
that reaches an invalid push.

[The graph checker](ValidatorBridgeSpecChecks.lean) treats executable
bodies, ghost lemmas, specification functions and refinements separately.
It characterizes rejection by a cycle or a prohibited self-dependency.
The [executable traversal](ValidatorBridgeVisitor.lean) handles nested
arms and blocks. [The type traversal](ValidatorBridgeSpecClosure.lean)
includes dependencies through cyclic type definitions. The package
result still requires the call checker and the entire evidence table.

[The comparison](validator_bridge.sh) builds the [observer](observers/s1_graphs.mkt)
of the [Makoto validator](../../../../toolchain/validate) from a frozen copy
of its modules. It checks all 3,798 ordered function pairs, including
202 self pairs, all seven lemma pairs, 16 specification rows and five
type rows. The Windows examples have no predicate edges. The extra
self-dependency case exercises rejection there. Six changes to the
reference graphs must disagree at the edited positions. The comparison
also checks [linear](ValidatorBridgeLinearity.lean) and [Copy](ValidatorBridgeCopy.lean)
classifications on original types and two modified type tables. The
5,028 results must agree, and the comparison must reject eight changed
answers. [The drop proof](ValidatorBridgeDrop.lean) checks the exact
retired owners. [The copy proof](ValidatorBridgeCopyRun.lean) covers
local reads, projected loads, repetitions and slice extension under
the two record formation premises. Correspondence with Rust on arbitrary
inputs remains open.

[The join proof](ValidatorBridgeJoin.lean) keeps the first hole mark per
place and folds lists of optional branch exits. A store that satisfies
any incoming state also satisfies the merged state. The proof tracks
checked indices separately from known lengths.

[The continuation check](ValidatorBridgeJoinRun.lean) checks a shared
final block once against the merged state. Starting with a store that
satisfies its incoming edge, any live path in this single frame can
continue, return, report a language fault or exhaust its budget.
[The controls](ValidatorBridgeJoinRunCases.lean) accept a nested branch
and reject a missing initialization on either edge, no incoming edge,
fall-through, a break and a continue.

[The entry proof](ValidatorBridgeJoinEntry.lean) recovers the initial
model from argument initialization. [The branch checker](ValidatorBridgeJoinBranch.lean)
handles a function whose first statement is an `If`. It checks the
condition, both arms and the common suffix. The arms and suffix use
the static block checker. The outer join uses the validator's rule.
Given the function slot, successful initialization and acceptance,
`Entry.outcome` excludes invalid and trapped results for every step
limit, depth and evaluator fuel. The [example](ValidatorBridgeJoinBranchCases.lean)
proves this for both values of the Boolean parameter.

[The comparison](validator_join.sh) audits 85 named conclusions and
910 theorem declarations including helpers. The [observer](observers/s1_flow.mkt)
of the Makoto validator compares all 4,225 ordered joins of 65 optional
states with the Lean results. Its states always have the locals of one
body. Where two reference states differ in length, the observer joins them
on the locals of both. It rejects an invented exit, five shortened state
fields and a changed hole mark.

[The branch probe](ValidatorBridgeJoinBranchProbe.lean) emits 48 Core
programs. Each arm can leave the local untouched, initialize it, return
or stop at `Unreachable`. The suffix either falls through or returns
the local or parameter. The validator checks both arm exits, the result of
`Body::stmt` on the `If` and the `validate_partial` verdict for each
program. These programs have no designated entry. The validator accepted 21,
refused seven with E0904 and refused 20 with E0907. Changes to either
arm exit, the merged exit and the verdict failed at the edited fields.

[The nested check](ValidatorBridgeJoinNested.lean) handles branches
and loops in a single frame. [The mark proof](ValidatorBridgeJoinMarks.lean)
requires consistent hole marks so that keeping the first entry by
place agrees with keeping the first place and mark pair. [Merging
the exits](ValidatorBridgeJoinPaths.lean) and [iterating the loop
state](ValidatorBridgeJoinLoops.lean) preserve the static checks.
[The byte theorem](ValidatorBridgeJoinSlots.lean) covers each selected
body for admissible arguments and arbitrary budgets and fuel. It
allows bounds, overflow, division, shift, variant, unreachable and
limit faults.

[The nested cases](ValidatorBridgeJoinNestedCases.lean) take a
continue and a break in 10 and 7 ticks. The validator agreed on all six
programs, accepting one. The slot check accepted 12 of 74 executable
bodies across nine Windows packages. No complete package passed
this restricted check.

[The call check](ValidatorBridgeJoinHost.lean) shares the control
flow traversal across ordinary and host bodies. It delegates other
operations to the selected rules. [Ordinary calls](ValidatorBridgeJoinCalls.lean)
use the existing loan and constant byte rules. [The selection theorem](ValidatorBridgeJoinHostSlots.lean)
requires a nonempty set of entries closed under direct calls. Whole
mode checks that every executable body belongs to that set. The host
guarantee uses admissible arguments, positive depth and arbitrary
worlds, input tapes and driver fuel.

[The probe](ValidatorBridgeJoinHostProbe.lean) checked 42 ordinary
and 29 host bodies, including all bodies in 14 packages. It refused
15 missing callees. Echo still excludes slots 7, 10 and 14, whose
declarations use shared or task state. These are results for the
modeled static checks. The comparison with Rust on arbitrary inputs
remains open.

[The trace theorem](ValidatorBridgeJoinTrace.lean) shows that erasing
the outer exits recovers the original validation result. The [length
projection](ValidatorBridgeJoinLengths.lean) reports only dynamic
vector endpoints in insertion order and keeps every static index
witness for validation. [The flag proof](ValidatorBridgeJoinFlags.lean)
permits the host observation to change ownership bits only at types
that own nothing. A sequence ghost declaration can change the reported
initialization bit only for an empty runtime local. [The combined
check](ValidatorBridgeJoinObserved.lean) requires a terminal block and
one observation for entry and each outer statement.

[The Windows probe](ValidatorBridgeJoinTraceProbe.lean) matched all 71
initial states and 764 outer statement exits in order. The independent
[observer](observers/s1_flow.mkt) ran the validator on all 15 programs and
its statement rules on those 71 bodies. It compared both bit
vectors, hole marks, variant facts and vector lengths at each live
position. The 764 live rows have empty hole, variant and length lists.
The 71 terminal positions have no successor state. Nonempty lists
occur in the synthetic join controls. An edited function slot,
entry bit, exit bit and missing final row each failed at the expected
position. Nested statement exits and the three excluded Echo bodies
remain outside this trace comparison.

Use the checked task library from the `task-levels` command and the
completed join audit to compare the remaining Echo slots.

```sh
sh "$audit/validator_service.sh" --checked /tmp/s1-task-levels \
  --join /tmp/s1-validator-join --work /tmp/s1-validator-service
```

The [service check](ValidatorBridgeJoinService.lean) follows the
original loops and branches. It tracks initialization for mutex
operations, atomic increments and loads, task signals, spawn and
detach. The [handle check](ValidatorBridgeJoinHandles.lean) compares
the definite and possible initialization flags for the listener's
resource slots, the service's shared parameters and the closure's
moves. It refuses a missing flag, unequal flags and holes on these
handles. The [handoff theorem](ValidatorBridgeJoinServiceTransfer.lean)
relates the closure's observed handle slots to the runtime move.

[The probe](ValidatorBridgeJoinServiceProbe.lean) and the
[independent validator](observers/s1_flow.mkt) produced identical
ordered states at 14 positions in `serve_connection`, 29 in `main`
and three in the forwarding closure. The seven refusal controls cover
an invalid mutex copy at the local and program checks, a repeated
drop, an altered detach declaration, exhausted fuel, a mismatched bit
and a hole. These 46 observations complete the outer statement
comparison across all 74 bodies. They track static initialization
only. The existing ordinary and host safety theorem still covers
71 bodies.

After the service comparison, run the nested audit.

```sh
sh "$audit/validator_service.sh" --nested --checked /tmp/s1-validator-service \
  --join /tmp/s1-validator-join --work /tmp/s1-validator-nested
```

[The log](ValidatorBridgeJoinLog.lean) visits each branch, switch
arm, loop header and loop body. It keeps the converged pass of each
loop. [Erasure](ValidatorBridgeJoinDeep.lean) recovers the complete
result of the ordinary walk, including failure on exhausted fuel.
[The projection](ValidatorBridgeJoinDepth.lean) pairs each state
with its function, depth and site, and requires the two walks to
agree on the order of all exits. [The order theorem](ValidatorBridgeJoinOrdered.lean)
recovers the outer statement sites and their original static exits
from a complete walk. [The report](ValidatorBridgeJoinReport.lean)
starts at the original initial state. It matches each exit in both
walks by depth and site. Each pair is absent on both sides or has
equivalent store models and the five projected fields. The ghost
bits use the bindings seen through that statement.

[The projection check](ValidatorBridgeJoinOuter.lean) shares the
original walk with the report and uses one separate marked walk.
On success the depth-zero rows reproduce the previous ordinary and
host reports for declared functions, or the service report with
the service transfers. A deeper ghost binding can affect later
flags, so the check rejects that case. [The probe](ValidatorBridgeJoinDepthProbe.lean)
moves a synthetic ghost binding into a branch. It also tests a changed
inner assignment with an unchanged outer join, five malformed loops
and insufficient fuel.

The validator keeps its states private, so [the build](observers/build.sh)
gives the [observer](observers/s1_flow.mkt) a copy of `val_body.mkt` that
also stores the state after each nested statement. The build refuses a
source in which any of the five edited places does not occur exactly once.
The rules themselves stay as they are. The observer skips provisional loop
rounds when the validator suppresses diagnostics. Across
all 15 inputs, 35 of 74 bodies had nested statements. The probe
reconstructs 1,377 observations in traversal order in `ordered.rows`.
It compares the 74 starts and 807 outer exits with the 835 ordinary
and 46 service rows. The nested observer checks the other 496 exits
at depths one to three. Each comparison checks the corresponding
projection byte for byte. Lean supplies the order between projections.
Truncating either outer report also failed the check.
This is a corpus comparison. General correspondence and runtime
safety for the three service bodies still need proofs.

Replay the combined report against the original Core with the
completed nested audit.

```sh
sh "$audit/validator_replay.sh" --checked /tmp/s1-validator-nested \
  --work /tmp/s1-validator-replay
```

[The checker](ValidatorBridgeReplay.lean) checks declarations and walks
each selected body with the actual call restrictions. Its proof recovers
the static decision from the walk, so the caller need not supply a
successful static check. [The source theorem](ValidatorBridgeReplaySource.lean)
relates each frame to its original function and execution contract. It
requires admissible arguments and, for host execution, positive depth.
It checks a nonempty selection without duplicates and requires every
body in whole mode. The report must match the regenerated JSON lines
byte for byte, including row order and line endings.

[The probe](ValidatorBridgeReplayProbe.lean) partitions the combined
report by package, omitting only Echo slots 7, 10 and 14 from
the selected replay. The checker accepted 42 ordinary and 29 host
bodies with 1,235 observations. All 14 other packages passed in whole
mode. On Gate, omitting slot 7 leaves a closed subset while omitting
slot 5 removes a required callee. On Mask, a different constant passed
with the same report. Reading the call's uninitialized destination
instead of its first argument failed even with the original report.
Reports need not identify a unique source. Safety follows from
rechecking the supplied Core. A proof for bare Rust acceptance and
dynamic safety for the three remaining Echo bodies are still open.

The same command runs the [full probe](ValidatorBridgeReplayFullProbe.lean).
The checker derives the selection from Core before comparing the report.
[Widening](ValidatorBridgeReplayLift.lean) preserves every successful
frame in both walks, including the final pass through each loop.
[Pruning](ValidatorBridgeReplayMax.lean) starts with all bodies and
repeats after a failing callee is removed. Each changing pass strictly
shortens the list. [Automatic selection](ValidatorBridgeReplaySelect.lean)
takes a successful whole ordinary replay when possible. Otherwise it
uses the largest closed host set. At the same walk budget, a body
belongs to that selection exactly when some replay admits it.

[Full replay](ValidatorBridgeReplayFull.lean) checks every frame in
source order. The selected frames recover the original replay. A
separate transfer for omitted bodies supplies the initialization
reports only. It cannot enlarge or reduce the safety selection.
The release probe matched all 1,377 observations at budget 256.
Of these, 1,235 covered 42 ordinary and 29 host bodies. The remaining
142 covered the initialization of Echo functions 7, 10 and 14.
The probe also checked the original handle lifetimes on this input.

Breaking Gate function 8 removed 8, 5 and 6 in successive passes.
Breaking Files function 5 eventually emptied the selection. Dropping
Gate function 7 still allowed a smaller closed replay and failed
the full check. Reversed or doubled frames, an exhausted walk,
missing residual frames, an altered nested site in a residual frame
and a missing residual transfer also failed. The residual transfer
was unnecessary on the complete Gate selection.

[The assignment check](ValidatorBridgePlaceStore.lean) retains a
variant or vector-length fact only where the write cannot affect it.
[The controls](ValidatorBridgePlaceCases.lean) include a write through
one index followed by an observation through a different local with the
same value. The complete assignment theorem still requires the Raw
side conditions on types, index values, ownership and initialization.

## Depth from the execution clock

[The frame bound](HostFlowDynamic.lean) charges every saved
frame to an executed statement. With greater depth than steps,
a checked invocation with sufficient interpreter fuel can reach
a limit only by exhausting its statement clock. The argument
includes recursive calls. [The total rule](HostFlowDynamicTotal.lean)
uses a bound on live ticks for sufficiently large budgets.
[The converse](HostFlowDynamicDuties.lean) extracts such a
bound from the execution contract.

[The package result](HostFlowDynamicPackage.lean) gives an
equivalence between these local conditions and the execution
contract for a decoded package with a checked selection covering
every body and admissible legal arguments. It does not show
that the published verification conditions supply the required
invariants. [The tightness proof](HostFlowDynamicTight.lean)
shows why equal step and depth limits are insufficient in the
presence of an unconditional recursive call.

[The uniform rule](HostFlowDynamicSource.lean) requires a single
clock threshold over observations and worlds for each invocation.
[Execution on the host](HostFlowDynamicExecution.lean) supplies the
corresponding local obligations. [The extension](HostFlowDynamicExtended.lean)
handles declaration-only allocator entries. The earlier [reverse
direction](HostFlowDynamicRecover.lean) requires allocator intrinsics
to be absent. [Agreement on a checked selection](HostFlowDynamicDeclared.lean)
uses the stack invariant to exclude the invalid host step, allowing
unused allocator declarations. This preserves limits, named faults
and returned histories at any cursor, stock and oracle.

[The row theorem](HostFlowDynamicRows.lean) recovers uniform execution
from the selected allocation rows at any one cursor. [The residual
list](HostFlowDynamicRest.lean) contains exactly the unselected bodies.
Under the uniform checks the mixed task obligations are equivalent
to checking that list at the requested cursor. [The rules-two
implication](HostFlowDynamicMixed.lean) uses the observed answers or
verified receipts for declarations. It still requires the selected
execution rows at one cursor and the residual rows at every cursor.
It does not derive execution from the answers alone.
[The five service checks](HostFlowDynamicRoutes.lean) supply the
execution side for the four ordinary services. For Echo the
remaining task checks are equivalent to the parent row at all
cursors. The worker and closure have no ordinary input and must
be justified through the parent's scheduler contract.

[Replay and rules two](HostFlowDynamicReplay.lean) derive a closed
selection from the automatic host route on the same Core bytes used
for the public answers or receipt table. This selection is contained
in the permissive candidate list. Its exact complement among the
bodies consists of the residual frames. At every allocator cursor
those frames require mixed rows. At one cursor all retained entries
require allocation rows. With the declarations and model checks,
those duties suffice for the transcript obligations and certified
result. The replay alone does not establish the required executions.

[The ordinary subset theorem](HostFlowDynamicSubset.lean) uses the
generator's priority rule. If the ordinary generator succeeds, its
obligations are exactly the questions chosen for that body. Each
checked part retains its callees and its original rows, so answers
to the published questions imply the allocation contract at every
cursor. The parts may overlap. The same check identifies signatures
with a shared-handle parameter, which have no ordinary entry. It
leaves execution after handoff to the scheduler proof.

[The reduction](HostFlowDynamicReduced.lean) works with published
answers or replayed receipts. Under the checked declarations and
model conditions, the remaining duties suffice for the original
mixed theorem. If the checked parts and entry exclusions cover all
bodies, `Split.complete` needs no separate execution premise.
[The probe](HostFlowDynamicReducedProbe.lean) checks the structural
conditions independently of the service routes. The checked parts
covered ten bodies with 131 questions. All 22 unsupported additions
failed. Moving a shared type from a parameter to the first later
local removed the exclusion.

[The loop theorem](HostFlowDynamicLoops.lean) uses the original
ordered obligations of a checked body with host calls and local
control flow. For every observation, [the joint model](HostFixedFollows.lean)
satisfies the program equations and interprets the host symbols with
that observation. The checked contracts are independent of those
symbols. A bound on the body supplies one time allowance for all
worlds and input streams. [The resulting allocation rule](HostFlowDynamicLoopRows.lean)
holds at every cursor.

The same probe matched all 31 obligations for Echo's sender and
Crypto's status wrapper. Removing the decreasing measure, allowing
divergence and six changes to the wrapper all failed. Changing its
name and moving it to another slot still passed. This reduces the
19 allocation rows left by the ordinary subset to 17 at one cursor.

[The call rule](HostFlowDynamicCalls.lean) checks each caller
together with its ordinary leaf. It recovers the unsorted host
obligations from the published order and validates the ordinary
questions in the same model. A borrowed byte slice uses a bound
over the full admissible input domain. A pair of values uses the
checked cost of the leaf's branches. Both bounds are independent
of host replies. [The allocation proof](HostFlowDynamicCallRows.lean)
accepts the published answers or replayed receipts.

The probe matched the eight caller questions of TLS slot 6 and
Echo slots 8 and 9. The two callees' questions were already counted
in the ordinary subset. All three relocated callers passed. Removing
the leaf body, allowing divergence, dropping a parameter, replacing
the body with caller code or selecting a different slot failed for
each call. This reduced the allocation rows to 14.

[The pair subset](HostFlowDynamicPairs.lean) admits ordinary
and pair rules together. It requires the host generator to decline
each pair body and compares both ordered lists of obligations
before transferring validity. Constructors use the published pair
answers. The update checks the concrete unsigned counter layout
and body of [the record rule](EchoRecordRule.lean). The regression
test uses [the counter trace](StatsCounterRule.lean).

[The forwarding proof](HostFlowDynamicForward.lean) lends the
exclusive pair before copying two shared input words. It recovers
the exact saturated fields and checks their ordering on delivery,
including for an unordered input. This stronger fact comes from
the callee's contract and the restored store. The ordinary
coercion clause alone cannot establish the field order.
[Allocation transfer](HostSubsetReserve.lean) uses correctness
of the projected program for both ordinary and mixed subsets.

The probe matched all 23 pair questions for Echo slots 13, 15,
16 and 18. Swapping or duplicating the words, changing the loan
root, dropping the first instruction of each body and removing
either dependency of the test all failed.
[The residual proof](HostFlowDynamicPairRows.lean) reduces Echo
to the parent task at every cursor.

[The chain rule](HostFlowDynamicChain.lean) composes an arbitrary
number of nullary intermediate calls with either a single-value
helper or a host wrapper with three shared inputs and one mutable
output slice. Each intermediate body can issue host requests and
call its child repeatedly. Each walk must agree with the chosen
questions in order, even if ordinary generation takes precedence.
[The root proof](HostFlowDynamicChainRun.lean) chooses its time
and depth bounds before the first observation.

[The reduction](HostFlowDynamicChainRows.lean) checks each root
separately. The structural probe matched the 11 questions of
Files slots 6 and 7 and the 18 questions of Crypto slots 5, 6
and 8. All five moved roots passed. For each root, truncating
the path, making the first edge cyclic or removing a terminal
parameter failed. Both residual lists are empty for Files and
Crypto.

[The reader proof](HostFlowDynamicReader.lean) uses the ordered
answers in the model of each observation. It checks a shared key
and an exclusive output in slot 6, together with a two-value
helper of cost at most 12 in slot 5. The helper runs while the
output remains on loan. [The branching proof](HostFlowDynamicBranches.lean)
checks two targets at slots 7 and 8, one of which also borrows a
range. The larger child allowance covers either path. The existing
TLS execution proof uses [the same loan transfer](HostReaderEnter.lean).

The probe matched 85 further questions for TLS slots 7, 8 and 9.
The three relocated roots and a renamed reader passed. Truncating
the paths, using cyclic first edges and removing a leaf parameter
failed for all three. Reordering the reader and swapping the two
target signatures also failed. This exhausts both TLS lists.

[The retry proof](HostFlowDynamicRetry.lean) uses a separate
safety rule for the byte loop and its enclosing entry. It checks
the precise layout of the loop, predicate and random request.
The entry also checks the two console operations. The prefix
argument covers every reply tape, including indefinite retry.
Marking either body as terminating or removing the predicate
from either path failed. Renaming the package and the checked
body passed. Removing the entry admitted only the draw path.

[The plan theorem](HostFlowDynamicPlan.lean) verifies all groups
and chains on the decoded source. Once the allocation list is
empty, the remaining mixed tasks at all cursors are equivalent
to the transcript obligations and certified result, given the
ordered answers or a verified rules-two receipt table. The probe
checks the structural premises and task lists independently.
All five allocation lists were empty. The task lists were empty
for Files, Gate, Crypto and TLS. For Echo, the list contains
only slot 10. Its checked declaration reduces the premise to
the parent obligation under one interpretation. Adding a task
to any of the five lists failed. The scheduler proof and a
general argument for arbitrary rules-two programs remain open.

[The general partition](HostFlowDynamicPartition.lean) removes
the requirement that the permissive candidate list be closed. Use
an empty allocation selection to expose the mixed question at each
remaining body. Applying the same reductions to the retained slots
of the full replay recovers all of its execution duties from the
remaining tasks at every cursor. [The frame theorem](HostFlowDynamicReplayPlan.lean)
proves that the order agrees with the source. It also reuses any
previously checked plan without an extra execution premise.

[The search](HostFlowDynamicDiscover.lean) prunes the ordinary
and pair groups independently. For each unresolved caller it
visits internal targets by increasing distance, breaking ties in
reverse declaration order. Every proposed path must pass the chain
checker. A failed proposal leaves the caller open. [The combined
check](HostFlowDynamicUnified.lean) derives its route, groups and
paths from the decoded input. It verifies the ordered receipts on
the same Core bytes and refuses unresolved selected frames. All
tasks that survive are residual frames. Their mixed rows at every
cursor are necessary and sufficient for certification and the
execution duties of the replay theorem.

Run the [combined probe](HostFlowDynamicUnifiedProbe.lean) as
shown in the [native proof tasks](../../../../docs/native-proof-tasks.md#task-allowances-from-decoded-core).
The x64 and ARM64 archive sets each passed 419 receipts for the 32
service bodies and all 933 observations. Only Echo slot 10 remained.
The four refusal controls on each build changed the receipt order,
report length, base digest or question bytes. This check uses the
staged certificates. The Windows release audit remains responsible
for archive identity and the matching build.

[The remaining row proof](HostFlowDynamicReplayModel.lean) takes
an arbitrary interpretation for bodies with empty preconditions
and postconditions. It preserves all admissible arguments, slice
bounds and scheduler requirements, including the same finite
termination witnesses. The receipt supplies an interpretation
of the equations for the reverse implication. On Echo's checked
entry shape the singleton task is equivalent to the existing
parent obligation under just one interpretation.

[Closed host selections](HostFlowDynamicSelection.lean) covered
68 of the 74 bodies, including 39 ordinary and 29 service bodies.
[The ordinary source theorem](HostFlowDynamicRegular.lean) covers all
42 ordinary bodies given the checked answers or a successful receipt
check, under the decoded equations. [Four service routes](HostFlowDynamicServices.lean)
supply 16 more bodies under their execution checks. [The Echo
test](HostFlowDynamicEchoCheck.lean) adds 13 entries with legal
argument examples. [Its classification](HostFlowDynamicEcho.lean)
excludes the two uninhabited worker entries on this machine and
the listener, which stops at the mutex constructor. The combined
result covers 71 distinct bodies. Echo slots 7, 10 and 14 have
separate prefix and handoff proofs. Full execution safety for
those bodies remains open.

## Static preparation of Windows host calls

Use a trusted Windows `real_goals.sh` comparison with `--host-questions`
and `--declarations` from the same sources. The [driver](host_call_audit.sh)
checks the five reviewed archives, reruns the transcript comparisons,
and checks each imported source before reusing its compiled dependency.

```sh
sh "$audit/host_call_audit.sh" host-static --work /tmp/s1-host-static \
  --questions /tmp/s1-task --reviewed "$REVIEWED" --provider "$PROVIDER"
```

[The frame](HostStaticSite.lean) tracks the active declaration, read-only
views, machine shape, static model and types of outstanding index tickets.
Initial stores have no tickets. [Ordinary statements](HostTicketTypes.lean)
maintain the index type. A typed store on its own can contain an extra
stale ticket. [The destination proof](HostTicketClear.lean) excludes such
tickets at signed status and byte output slots. [A reply](HostStaticWrite.lean)
updates the initialization and ownership facts and preserves all index
checks, including when bytes change.

[The static rule](HostStaticSequence.lean) handles arbitrary sequences
of accepted local instructions and host calls as a prefix of the actual
driver. It permits named language faults such as overflow during a cast.
[The symbolic rule](HostStaticWP.lean) gives a continuation equivalence
at a single host call and a sufficient continuation for any host-only
prefix. It needs a related symbolic state, a generated block and a
meaning agreeing with the selected observations. Both proofs allow
saved callers and an arbitrary suffix.

The [Gate setup](HostRandomModel.lean) derives its first store from the
parameterless initialization and a repeated byte. All other site probes
use typed test stores. The four ranged TLS statements use their actual
preceding casts and range checks. The combined probe repeats each call
twice under the declared shared views. Marking any status or buffer
as shared must fail both static and dynamic checks.

## Static safety from function entry

Repeat [the static host run](#static-preparation-of-windows-host-calls)
in a fresh work directory. [The function checker](HostStaticFlow.lean)
starts at the declared parameters. It checks ordinary instructions,
assignments through exclusive parameters, host calls, branches, loops,
loop exits and returns. Direct calls to other bodies remain outside
this pass. Only the checked entry has to pass.

[The driver proof](HostFlowBytes.lean) applies to every admissible
argument list, positive depth, budget, input stream, observation
function and admitted reply tape. All reached states satisfy the
invariant. A successful run gives the ordinary control replay, final
type and ownership checks and a valid history. A rejection identifies
the reached site, the tick count and the cause. Above the initial
control rank, the step budget is the only possible limit. This safety
result still permits named language faults. It does not establish
contract satisfaction, termination or availability of a host reply.

The single-frame [coverage check](HostStaticFlowProbe.lean) accepts
11 of the 32 rules v2 bodies. Only two of those functions contain
host statements. Both tests start directly at the original function.
Neither needs an edited program, a live network or a real signing key.

* [Echo](HostFlowSend.lean) executes nine send loops with 17 replies,
  including short writes, zero progress and errors. It checks the
  final caller-owned progress record and every recorded send. A
  maximal initial attempts count reaches overflow at site 7, tick 9.
* [Crypto](HostFlowInvoke.lean) executes 24 calls with two synthetic
  observations. It checks the exact request, output and untouched tail,
  the next tape element, effects, return and limits. These observations
  test conformance to the host interface only.

## Safety across calls

The [selection check](HostFlowSelection.lean) takes a list of function
indices from one decoded program. [The entry theorem](HostFlowBytes.lean)
applies to every member. Each ordinary call must point to a checked
member. The list may contain cycles. Search for the list is outside
the proof.

[Call entry](HostStackCall.lean) checks value arguments, constants and
shared views. It checks that the caller can accept every allowed result
at its destination. [Return](HostStackReturn.lean) resumes that caller
with its tickets and the retirement records from the child.
[Control transfer](HostStackTransfer.lean) keeps the raw and data stacks
in step. A depth rejection is possible only at a fetched direct call to
a member of the selection, with no space for the next frame. In the
single-frame case there is no such target.

Run [the static host audit](#static-preparation-of-windows-host-calls)
in a new directory. At `ce7ce78c` the [closed selections](HostStackProbe.lean)
covered 19 of 32 service bodies, 10 of 57 host sites, 27 ordinary calls
and two console sites. The current probe checks the exact caller and callee at
each site and tries every excluded body individually.

* [Gate and Files](HostStackInvoke.lean) run seven depth-two cases.
  At depth one the five paths that need another frame stop at the call.
  The other two return before the call. These runs check the original
  suspended and resumed stores and the precise limits.
* [Gate main](HostConsoleGate.lean) uses three synthetic Random streams.
  Each run returns zero. The two reached console operations project
  `nonzero` followed by LF. The model does not assert physical delivery,
  sink capacity or absence of I/O failures.

## Exclusive loans, console bytes and stack depth

Repeat the [static check](#static-preparation-of-windows-host-calls)
with `--jobs 4` in a new directory after replaying the Windows host
questions. Rebuild dependencies after a change to the call machine.
[The stack proof](HostFlowState.lean) records the original argument
sizes, the types of the saved tickets and the outstanding loans in
each caller. On a successful return [the restoration theorem](HostFlowDrive.lean)
recovers the entry length of every exclusive slice. This allows its
contents to change. [The loan rule](DataCallPlaces.lean) can also
pass a byte array constant to a shared slice without creating a
write-back location. The ordinary rules keep the flag disabled.

[The console rule](HostConsoleRule.lean) checks the declaration,
I/O effect and shared view before projecting bytes. The event uses
the actual values read from that view, including its range bounds.
[The console probes](HostConsoleReadyProbe.lean) exercise 23 events
across the five programs, including all ten byte views and five ranges.
Physical output and provider behavior remain outside the model.

The [closed selections](HostStackProbe.lean) now cover 29 of 32
functions, 51 of 57 host sites, 48 direct calls between program
bodies and 21 console sites. Gate, Files, TLS and Crypto are complete
for this check. Echo contributes 13 of 16 bodies.
[The loan probe](HostLoanInvoke.lean) checks the returned bytes after
two Echo shifts and the restoration of three 4,096-byte credentials
through nested TLS calls using synthetic replies.

[The depth theorem](HostFlowCeiling.lean) applies at every depth at
least as large as the checked bound. With driver fuel above the
initial rank, a limit requires an exhausted step budget. Named faults
remain possible. [The scan](HostDepthSelectionProbe.lean) proves
sufficient depths of one, two, three and four frames for 11, 11, 5
and 2 entries respectively. The two deepest entries are TLS and Crypto
main. A smaller scan can fail even if a particular input takes a
shorter path. The scan rejects a recursive Gate variant accepted by
the local checks.

## From local contract checks to execution

Repeat the [static host check](#static-preparation-of-windows-host-calls)
after a fresh Windows question replay. [The local rule](HostFlowDuties.lean)
uses the selection invariant and the actual next instruction. It asks
for an invariant at entry and a proof for every admitted reply at each
step. The invariant cannot depend on the tape. A named fault needs to
be ruled out. A running transition must preserve the invariant and
a returning transition must establish the postcondition.

[The selection theorem](HostFlowContracts.lean) handles all positive
depths for safety. For required termination, give a depth scan and
a uniform tick bound `t` for each entry, argument list, input stream,
observation and initial world. The bound must work for all reply tapes
and all larger control budgets. The proof derives sufficient driver
fuel `10*t + 4`. The package theorem additionally requires coverage
of every executable body, including uncalled ones. Its specification
still needs a connection to the released source clauses.

[The wrapper rule](HostFlowWrapper.lean) discharges both policies for
one checked host call followed by a copy of its status as the return
value. It recovers the exact request, permitted reply, store update,
signed result, effects and buffer frame. The two instructions need
one frame and two ticks. The generic driver bound is 24 and need
not be minimal.

[The Crypto application](HostFlowPrefix.lean) reads the precondition
and four postconditions of `sign_prefix` from the decoded function.
The result holds for all four legal input slices, even for messages
shorter than the required three bytes. It quantifies over all input
streams, observation functions, worlds and admitted replies. It says
nothing about how the provider computes a signature. The
[probe](HostWrapperProbe.lean) rejects 13 changes to the wrapper or
callee and nine to declarations or clauses.

## Echo worker handles

After the Windows comparison with host questions, run
`sh "$audit/host_call_audit.sh" echo-transfer --jobs 4 --work /tmp/s1-workers --questions /tmp/s1-task --reviewed "$REVIEWED" --provider "$PROVIDER"`.
The replay rechecks the Core bytes, the ordered questions and their
identities in the reviewed release after running the probes.

* [Allocation](EchoAllocationSwitch.lean) evaluates the moves and
  optional bindings at sites 12–24 from a zero Stats record, free
  temporaries and supplied constructor handles. Refusing the second
  allocation drops the first handle.
* [Spawn](EchoSpawn.lean) starts with the live mutex and counter,
  a socket, a limit and a matching registry. It runs both clones and
  moves, preserving the parent's handles. The scheduler grants only
  the parent a fresh worker right on success. Both possible control
  choices [resume at site 55](EchoSpawnStart.lean).
* [Dispatch](EchoDetach.lean) moves the optional task through the
  two switches. Failure leaves an allocation error and the incoming
  permissions. Success restores the original local frame and rights.
  [Detaching](HostDetach.lean) leaves the worker in the pool, removing
  its exclusive right from every live stack. The local calculation
  projects the caller through these instructions. The scheduler step
  in the theorem is the spawn.
* [The closure](EchoClosure.lean) copies two scalars and moves both
  handles from slot 14's activation to the service at function 7.
  The first control transition needs at least one tick and two frames.
  [Every returning path](EchoFixedBytes.lean) through the checked
  activation releases exactly the two protected slots. The path
  relation resumes nested calls at their saved continuations.
  It does not require their termination.

These are local projections. They do not establish that an arbitrary
main run reaches the assumed states, that the entire service executes
on the data machine or that the deployed scheduler refines the model.
They leave the closed stack selection at 29 of 32 functions.

## Repeated Echo launches

Run the [worker audit](#echo-worker-handles) in a new directory.
[The iteration theorem](EchoTransfer.lean) applies to any finite
sequence of visits with signed 64-bit sockets and worker identifiers
absent from the caller's existing permissions. The setup proof starts
with a zero Stats argument, free temporaries and supplied cell
identities. After two granted allocations, supplying the scalar
loop inputs and incoming rights gives the required ready state.

Each projected visit clones the handles, consumes the reply through
both switches and returns the parent permissions unchanged. The
ordered output contains one worker per grant. Each worker passes its
captured handles into the service. Any returning service path drops
each of them once. On the parent side only the new socket and the
allocation error scratch slot may differ before the final two drops.

[The probe](EchoTransferProbe.lean) runs eight visits including
consecutive refusals. It also tests collisions with prior worker
rights, unavailable temporaries, a missing permission and a socket
outside the input range. Scalar work between visits, freshness across
the entire pool and the choice of scheduler outcomes are separate
from this iteration proof.

## From host questions to a returned status

Run the host static audit on the Windows question output in a fresh
directory. [The implication](HostFlowGoals.lean) starts with the
canonical bytes and a successful one-slot selection. The code must
call a supported host operation and return a copy of the destination.
The checker regenerates the same ordered list as HostQuestions.goals.
For any meaning that interprets host symbols by the supplied observations,
validity of that list implies execution satisfies the original contract.

The proof takes typed admissible arguments satisfying the entry clauses,
including the slice bounds. It relates the post-call symbolic store and
the saved arguments to the actual exclusive outputs, old values and
returned status. It covers every world and reply tape at positive depth.
Safety allows budget exhaustion. Totality requires two steps and at
least 24 units of driver fuel. Arbitrary base meanings extend to every
observation, so a proof for all meanings needs no choice of host symbols.

[The window checker](HostWindowRows.lean) separately proves eight rules
for arbitrary layouts. It checks every required premise by membership,
then matches the whole conclusion. On the reviewed Crypto program the
rules establish four index checks and four return clauses at slot 7.
[The probe](HostWindowProbe.lean) changes the bytes, layouts, premises,
conclusions and decoded contract clauses. This proves the wrapper against
the modeled operation. The operation's implementation and caller
correctness remain separate proof obligations.

## Six Echo functions in one program

Repeat the Echo row audit with the reviewed Echo archive, its complete
claims and a clean proof directory. The [driver](../../../native/s1_echo_rows/) checks
233 release statements, regenerates candidate syntax and calls the
[combined checker](EchoSelection.lean). Passing this byte check implies
a unique program, a model of its definitions, validity of all 115
selected obligations and correctness under every such model. It uses
the ordinary program with the original calls and function indices.

| Slot | Body | Questions | Proof |
| ---: | --- | ---: | --- |
| 6 | shift | 27 | [Semantic rows](EchoSelectedRows.lean) |
| 11 | parses_ports | 1 | [Literal port calls](EchoPortAssertions.lean) |
| 12 | two shifts | 9 | [Quantified byte transfers](EchoPair.lean) |
| 17 | parse_port | 40 | [Parser and decimal interpretation](EchoRowBridge.lean) |
| 19 | port_boundaries | 5 | [Literal port calls](EchoPortAssertions.lean) |
| 20 | frame | 33 | [Semantic rows](EchoSelectedRows.lean) |

The shift and frame tables use the same interpretation proof as the
parser, with byte replacement and disequality included. The port rules
use both result copies, the option type and the complete postcondition.
The shift caller instantiates a quantified read at each retained index
and uses the returned slice length and copy facts for array bounds.
The second shift uses the first assertion as a hypothesis.

[The joint probe](EchoSubsetProbe.lean) rejects an unclosed call,
two changed offsets with the same question count, nine false claims
and 27 missing premises. Separate probes exercise [the frame delimiter](EchoFrameProbe.lean),
[shift offsets](EchoShiftProbe.lean), [port boundaries](EchoPortAssertionsProbe.lean)
and [parser rows](EchoRowProbe.lean). The evaluator runs the concrete
byte decision. Lean checks the implication for any successful decision.
The remaining ten Echo bodies include the worker and host control flow.

## Sequences of host calls

Rerun the Windows host static audit in a fresh directory. The
[sequence theorem](HostFlowSequence.lean) accepts a nonempty sequence
of marked direct host calls and a return that copies the last status.
It checks the static selection, the depth scan and the unprojected
generator path. The [suffix proof](HostFlowGoals.lean) initializes the
preconditions once, keeps each entry value below the fresh variable
limit and advances the symbolic state on every admitted reply. It
retains the final values of all exclusive parameters.

For any admissible arguments meeting the preconditions, validity
of all ordered questions implies the decoded postconditions for
every admitted tape at positive depth. Safety permits exhausted
budgets. For totality a body of length n including the return
requires n steps and 10n + 4 fuel. The result includes the exact
tick count. The byte checker can supply validity from the window
rules for every interpretation.

[The probe](HostSequenceProbe.lean) first checks the eight original
Crypto rows. It then constructs four longer test programs keeping
only the status range clause. Each final call receives a different
status from earlier calls. The probe checks the result, body length,
buffer, ticks, exhaustion points, stale result aliases, wrong
instructions and a false clause. These test programs do not increase
the number of released bodies covered. Branches, loops and ordinary
calls need more than this straight-line rule.

## Typed Echo entries

Rerun the same Echo row audit after the full Windows claim check.
[The combined theorem](EchoTyped.lean) takes a successful byte
decision and supplies the preconditions, model and row proofs for
the same six functions. The execution results hold for every input
stream, with sufficient depth, steps and driver fuel. Input byte
sequences have length below 2^64. The concrete byte decision runs in
the evaluator.

* [The parser](EchoPortLiteral.lean) returns the computed decimal
  port for one to five digits representing 1 through 65535, and
  no port otherwise.
* [The frame reader](EchoFrameTyped.lean) preserves the input. It
  returns the position just after the first LF within the limit. If
  none occurs there, it returns the maximum unsigned word when the
  limit has been reached and zero otherwise.
* [The shift](EchoShiftTyped.lean) takes offsets k ≤ used ≤ length.
  The returned buffer has the same length and contains the old
  bytes from k through used − 1 as its prefix. No conclusion is
  drawn about later bytes.
* [The three example callers](EchoTestEntries.lean) return Unit with
  no arguments and reject extra arguments at positive depth. The
  check uses their indices, modules, test flags and signatures.

[The combined probe](EchoTypedProbe.lean) executes framing and shifting
on two complete lines followed by an unfinished tail. Seven port cases
include the largest allowed port and its successor. It also removes
each selected body in turn and supplies noncanonical bytes. The
other probes check the declarations, contracts and execution limits
of each entry. The server loop, sockets, workers and scheduler are
outside this six-function result.

## Local instructions between host calls

Repeat the two full Windows and archive comparisons before running
the host static audit. The [local proof](HostFlowLocal.lean) uses
the same [data lemma](DataGoalFlow.lean) for either mode of the
termination check. It covers supported local bindings, assignments,
drops, index checks, variant checks and ghost instructions. The
[ordinary step](HostFlowOrdinary.lean) preserves the caller's view
check. The symbolic state excludes named faults and supplies the
remaining goals after each successful instruction. The static
flow theorem independently excludes invalid execution.

[Return handling](HostFlowKept.lean) takes exclusive parameter
liveness from the checked final state, including when the operand
moves a local. [The contract proof](HostFlowGoals.lean) uses the final
store and the original arguments. [The local row rules](HostLocalRules.lean)
read literal assignments, count the actual list elements and check
option presence. They complement the eight window rules.

[The mixed probe](HostLocalProbe.lean) adds an assignment, a ghost
assertion and array and option checks between two calls in a test
program. It checks four generated questions and tries scalar and
array copies, a constant and a unit return. It refuses a changed
index, wrong option tag and false assertion with the same row count,
plus a move and a drop of a copyable value, a parameter write and
a mutable index destination. These variations do not establish any
additional released body.

## Conditional returns and byte ranges

Repeat the Windows host static audit. [Conditional entry](HostArmAction.lean)
reads the actual Boolean operand. [Branch selection](HostArmSuffix.lean)
carries the observed fact into the chosen arm. Both arms must return
for the terminal rule. [The timing proof](HostFlowTiming.lean) bounds
the final tick count by the shortest and longest paths. A single
straight-line path still has an exact count.

A [local range](HostFlowOrdinary.lean) can use nonmoving endpoints
and a whole byte local. On success it introduces both endpoint
versions. The checker compares literal endpoints with each other
and with the number of actual array elements. Different status
assignments can use different window layouts. Every accepted row
must have a proof from one of them.

[The branch probe](HostArmProbe.lean) uses a test derivative of the
Crypto wrapper. A negative status returns immediately. Otherwise the
function builds an array, checks its range and calls the host again.
Each layout alone leaves a branch unproved. Swapping the endpoints or
extending the range beyond the array is refused even though generation
still succeeds and the question count stays at four.

## Branches that resume their caller

The Windows host static audit also checks [nested branches](HostJoinProbe.lean)
that finish with a shared host call and return. The [pending block](HostPending.lean)
records the obligations required when control falls through. The outermost
block cannot fall through. [Each step](HostPendingHead.lean) preserves the
incoming valuation on the existing variables. At a branch the [observed
test](HostArmJoin.lean) selects the matching symbolic state for the join.

When an empty block [resumes its parent](HostFlowResume.lean), the driver
consumes fuel without spending a statement tick. A return discards the
saved continuations. Timing counts the caller's remaining work exactly
on paths that reach it. The probe makes one branch enter a nested
conditional with empty arms and the other check an array range. Both
paths must report the second host result. The test rejects a reference
to the earlier result, two false ranges and a dropped return.

## Switching on a host result

The [actual selected case](HostSwitchAction.lean) determines the
pattern test and any payload bindings in the [symbolic proof](HostSwitchJoin.lean).
The [timing rule](HostCaseTiming.lean) includes the saved caller
only for arms that finish normally. The [option probe](HostSwitchProbe.lean)
returns a bound payload on one path. The other continues to a second
call. It checks both paths, insufficient ticks and fuel, an invalid
binding, a missing arm and two false byte ranges.

The [Echo guard checker](HostGuardRows.lean) also runs on the released
program. It proves the cast and both slice bounds in each caller from
the two short-circuit tests and the unchanged length of the host buffer.
The fourth row in slot 9 widens a port number. The checker matches
the actual terms at their assigned versions. [Removing any necessary
hypothesis](HostGuardProbe.lean) makes the corresponding check fail.
This establishes the seven rows independently of execution of the
call to the local parser.

## Borrowing a range for an ordinary callee

The Windows host static audit now separates [ordinary direct calls](HostBorrow.lean)
from marked operations. The closed sequence checker still refuses them.
A [single step](HostFlowSequence.lean) can expose the exact callee, saved
continuation, loan and pending symbolic questions. The [call rule](HostLoanJoin.lean)
computes the callee's precondition from the checked slice and uses its
postcondition when control returns.

The [leaf proof](HostLeafLogic.lean) runs the ordinary logic in the
active frame. [Entry](HostDirectStep.lean) suspends the caller with
one immutable slice. [Child steps](HostLeafRun.lean) preserve the world
and restore the caller's frame on return.

[The execution probe](HostLoanProbe.lean) runs the two released Echo
environment readers using simulated replies. It checks the requested
names, initial output, borrowed parser input, optional result, read count
and fallback values. Tests include successful parses, rejected strings,
early defaults, one-short steps, fuel, depth and invalid host replies.

## Total execution of the Echo readers

[The reader audit](host_call_audit.sh) checks the same Echo Core from the
Windows statement and host audits. It rebuilds the released definitions
and all 40 parser row proofs against the same data semantics as the
host caller. [One byte check](HostPortRows.lean) establishes the two
static caller selections, three plus four caller rows, and the shared
parser's declaration and obligations. The parser uses the two original
specification equations. [Extending the meaning](HostPortRun.lean) at
the reserved host slots leaves both equations intact.

[The caller proof](HostBorrowFlow.lean) suspends the remaining work while
the ordinary parser has the borrowed range. It applies the parser's
postcondition on return. The two [nullary entries](HostPortTyped.lean)
need no incoming arguments or preconditions. On a successful run their
values meet the declared integer ranges. At positive depth with an
arbitrary budget the only permitted rejection is a limit.

For total execution, [the leaf bound](HostLeafBound.lean) is independent
of the caller clock and suspended frames. A [finite cover](HostByteBound.lean)
of bounded byte slices gives [one bound](HostUniformBytes.lean) for all
eligible parser inputs. [Caller timing](HostTimedChecks.lean) reserves
that much for each statement still on the longest path. A call can
return unused steps. [The final theorem](HostPortTotal.lean) proves the
existence of a step budget S for each reader, interpretation and
observation function. With depth at least two, at least S steps and at
least 10 × S + 4 fuel, every admitted reply tape returns a U16 for
`listen_port` or a U64 for `connection_limit`. The bound is existential.

The original callers have no explicit postconditions. Which number a
particular environment value selects is tested by [the execution
probe](HostLoanProbe.lean). The theorem establishes termination,
runtime correctness and the return type. Thread scheduling, general
user calls and the other Echo bodies require separate proofs.

## Total execution of the Echo sender

[The loop rule](HostLoopJoin.lean) connects actual entry, guard and
back edges to the invariant and generated questions. The [ranked
case](HostLoopRank.lean) checks the difference of two lifted usize
locals. Charging the nonnegative old value plus one also covers a
last decrease to a negative value. Each normal back edge reduces
the remaining allowance. A failed send can return immediately.

[The control invariant](HostLoopLive.lean) records the questions and
time reserved for each saved block. [The clock](HostLoopTiming.lean)
counts loop entry and every guard attempt, including the final one.
[The implication](HostLoopContracts.lean) covers both limited runs and
total execution under sufficient steps and fuel. This rule applies to
the checked shapes without a break or continue transfer.

[The sender checker](HostSendLoop.lean) binds this rule to all 23
generated questions. [The term checks](HostSendTerms.lean) and
[their proofs](HostSendProof.lean) use the actual progress record,
host status, array length and facts at each version. Four invariant
entry and four preservation checks, one termination condition,
four overflow conditions and five postconditions at each exit are
required. The theorem assumes admissible inputs meeting the two
preconditions and extends the interpretation for host observations.
It covers all admitted replies in the host semantics at depth one or
greater. Its conservative step bound is 16 × (2^64 + 1) + 4 natural
number ticks. This exceeds a 64-bit counter. Operational tests still
use ordinary budgets and check both exits and limits. The caller and
other tasks remain separate.

## Total execution of the Files entry

[The Files audit](host_call_audit.sh) reads the Core checked against the
release and matches all eight questions from `files` and the single
comparison in `expected`. [The row proof](HostFilesRules.lean) uses
the actual status, byte window and preserved values. A changed read
offset or comparison literal leaves the row counts intact and fails
[verification](HostFilesProbe.lean).

[The shared call rule](HostTimedEdges.lean) reserves time for a callee
at each call site. [Value transfer](HostValueJoin.lean) starts with
the operand's actual read and saved store. [The callee check](HostValueTiming.lean)
establishes a cost of two instructions for this helper. The caller's
bound covers every admitted reply, including paths where the helper
is skipped.

[The byte theorem](HostFilesRun.lean) handles entry 6 with no arguments
or preconditions. At positive depth only budget limits are permitted
as rejections. Depth two, 96 steps and 964 driver fuel suffice on
the reviewed program. The result is an in-range U8. The caller has
no explicit postcondition that fixes the result to a particular code.
[The execution probe](HostFilesInvoke.lean) checks the exact value for
all 256 supplied bytes and six bypasses with simulated host replies.
It checks the Core file operations without opening an operating system
file. Entry 7 and its console effects remain separate.

### Total execution of the TLS credential reader

After the Windows host comparison and sender audit run
`sh "$audit/host_call_audit.sh" tls --jobs 4 --work /tmp/s1-host-tls --static /tmp/s1-host-send --questions /tmp/s1-task --reviewed "$REVIEWED" --provider "$PROVIDER"`.

[The byte theorem](HostCredentialRun.lean) decodes the reviewed program
and verifies the declaration, contract and budget of `credential`.
For every key and output byte slice with lengths below 2^64, every
admitted environment reply and every initial world, the returned
slice retains its original capacity. The I64 result is either -22 or
a nonnegative count at most that capacity. Depth two, 65 steps and
654 driver fuel suffice. At positive depth with smaller budgets the
only permitted rejection is a limit.

[The paired argument rule](HostValuePair.lean) evaluates the status
and capacity in order. [The branch bound](HostTreeBound.lean) reserves
12 steps for `credential_size`. [The proof of the caller row](HostTlsRows.lean)
uses the helper's actual postconditions and its 13 scalar questions.
[The entry proof](HostEntryStore.lean) connects the typed store at
return to the original loan. [The contract interpreter](HostCredentialTyped.lean)
reads the source expression against that store.

[The row controls](HostTlsProbe.lean) exercise all five required
premises, a false claim, the wrong buffer and two same-count edits.
[The execution controls](HostCredentialInvoke.lean) use simulated
environment replies. They also reject altered declarations and trailing
bytes. This result covers the reader and its helper. It leaves the
upgrade handshake, server loop and TLS entry point open.

## All three Windows Files bodies and both examples

After the Windows host question comparison run

```sh
sh "$audit/host_call_audit.sh" host-static --jobs 4 --work /tmp/s1-files-static \
  --questions /tmp/s1-task --reviewed "$REVIEWED" --provider "$PROVIDER"
sh "$audit/host_call_audit.sh" files --jobs 4 --work /tmp/s1-files-all \
  --static /tmp/s1-files-static --questions /tmp/s1-task \
  --reviewed "$REVIEWED" --provider "$PROVIDER"
```

[One certificate](HostFilesRelease.lean) checks the canonical Core.
[The function table](HostFilesCover.lean) requires exactly the three
executable bodies below. The [source proof](HostFilesSource.lean)
establishes the preconditions for all admissible inputs and recovers
the decoded result clauses for every interpretation. [The package
theorem](HostFilesWhole.lean) proves `Machine.VC.whole` with the actual
interpreter and a uniform bound chosen before the input oracle, host
observations, world and reply tape.

| Slot | Function | Body questions | Depth | Steps | Driver fuel |
| ---: | --- | ---: | ---: | ---: | ---: |
| 5 | `expected` | 1 | 1 | 2 | 24 |
| 6 | `files` | 8 | 2 | 96 | 964 |
| 7 | `main` | 3 | 3 | 3,298 | 32,984 |

The step and fuel bounds suffice for every admitted reply. They
reserve a callee allowance at every possible statement. At any
positive depth with smaller budgets the only permitted rejection is
a limit. [The nested call proof](HostNestedChecks.lean) suspends the
entry, issues host requests inside `files`, passes the actual byte to
`expected`, and restores both callers. [Console steps](HostFlowConsole.lean)
check projected output events. The machine does not store a transcript
of stdout.

[The comparison](HostFilesExpected.lean) returns true exactly for 37.
[The two examples](HostFilesExamples.lean) supply the remaining four
questions, in declaration order. The first permits true for 37 and
the second forbids true for 7. Both are checked against actual calls.
The two nullary functions have empty ensures lists. Their machine
results are in-range U8 values. The specification does not determine
individual exit codes or file-system effects.

[The entry probe](HostFilesMainInvoke.lean) simulates 19 paths covering
exit codes 0 through 5, 116 host replies and 68 console events. Separate
controls check the signatures, three generated entry assertions, two
examples, call targets and arguments, and a trailing byte. This replay
does not exercise the physical Windows file system.

## Two exclusive calls in Windows Crypto sign

After the Windows comparison and static replay, run
`sh "$audit/host_call_audit.sh" sign --jobs 4 --work /tmp/s1-host-sign --static /tmp/s1-files-static --questions /tmp/s1-task --reviewed "$REVIEWED" --provider "$PROVIDER"`.

[The program check](HostSignRun.lean) proves the source contract and
the precise alternatives 0 or 3 for `sign`. This is a U8 result under
every admitted host reply. Depth two, 57 steps and 574 driver fuel
suffice. Smaller budgets at positive depth can stop at a limit.
[The rows](HostSignRows.lean) are the original 13 questions in the
caller and eight in `sign_prefix`. The caller uses the same helper at
both sites, first with a 95-byte destination and then with 97 bytes.

[The loan rule](HostMutableJoin.lean) treats the two shared locals,
constant and exclusive output as actual arguments.
[Entry](HostMutableEnter.lean) saves the caller after reading them.
[The host action](HostLentAction.lean) establishes the wrapper's
postconditions and [preserves borrowed lengths](HostLentLengths.lean).
[Return](HostLoanReturn.lean) restores the referents and writes the
status. [The caller](HostLentChecks.lean) continues in the updated
host world. The short destination remains unchanged. The longer
destination keeps its last byte outside the 96-byte prefix.

[The probe](HostSignInvoke.lean) checks six synthetic executions
including both console projections on success. The proof assumes
the declared host relation. It covers caller behavior and buffer
handling. The host implementation and the cryptographic operation
itself are outside this theorem.

### Whole Windows Crypto program

[The program checker](HostCryptoRun.lean) reads one Core and binds its
four bodies to their generated questions. The checks include the entry
instruction even though both walks of `main` return no questions. Its
callee must be `vectors` in slot 5. [The table](HostCryptoCover.lean)
rules out any unaccounted body. The program proof quantifies over every
admissible input meeting the original preconditions and over the host
observations and starting world. It proves the original source promises
at return. Small budgets permit the model's limit outcome.

| Slot | Body | Questions | Sufficient depth | Steps | Fuel |
| --- | --- | ---: | ---: | ---: | ---: |
| 8 | `main` | 0 | 4 | 1,974 | 19,744 |
| 5 | `vectors` | 5 | 3 | 986 | 9,864 |
| 6 | `sign` | 13 | 2 | 57 | 574 |
| 7 | `sign_prefix` | 8 | 1 | 2 | 24 |

[The call proof](HostNestedBody.lean) retains the suspended stack across
host events. [The loan rule](HostNestedBorrow.lean) allows `sign` to
lend its own buffer while two callers wait. [Return](HostNestedApply.lean)
resumes the saved continuation in the new host world. The original
[contracts](HostSignWrapper.lean) are independent of the extra symbols
used to give the host observations meaning.

The [six examples](HostCryptoExamples.lean) supply 14 further questions.
These check the specified and excluded outcomes, including unchanged
output where required. They do not select the actual host reply. The
[three private specification declarations](HostCryptoSpecs.lean) each
project their first input and inherit its byte range. Together these
give 26 + 14 + 3 = 43 checked questions. The proof assumes admitted host
behavior and does not verify any cryptographic implementation.

### Files and Crypto with allocation

[The common transfer](HostSourceReserve.lean) uses the finite step
budget to bound fresh names. It applies the existing allocator extension
at the driver's fuel threshold. Every ordinary body must be separate
from the allocator declarations. [Files](HostFilesReserve.lean) and
[Crypto](HostCryptoReserve.lean) both derive this fact from the checked
body table. The byte theorems establish `HostReserve.VC.Package.AllGoals`
and `Correct` for every initial cursor, preserving the source promises.
These two programs do not exercise arbitrary allocating user code or
task interleavings.

## Whole Windows TLS program

[The release proof](HostTlsRelease.lean) checks the ordered questions
of the five decoded functions and [all ten examples](HostTlsExamples.lean).
[The body table](HostTlsCover.lean) requires the declared signatures and
contracts, the TLS entry and no additional bodies. The [whole-program
theorem](HostTlsWhole.lean) checks the source preconditions and promises
under every interpretation and every admitted host observation. The
following budgets suffice for returns. They include the longest allowed
callee at each instruction, so they can exceed the cost of a real run.

| Slot | Function | Body questions | Depth | Steps | Driver fuel |
| --- | --- | ---: | ---: | ---: | ---: |
| 5 | `credential_size` | 13 | 1 | 9 | 94 |
| 6 | `credential` | 1 | 2 | 65 | 654 |
| 7 | `upgrade` | 17 | 3 | 648 | 6,484 |
| 8 | `serve` | 31 | 3 | 1,692 | 16,924 |
| 9 | `main` | 37 | 4 | 243,792 | 2,437,924 |

The [size proof](HostTlsSize.lean) establishes equality of the two
symbolic walks for its branches. [Credential entry](HostReaderEnter.lean)
keeps the caller's destination while the host writes to it. The
[reader](HostReaderStep.lean) carries the type and length of the output
through two local assignments and the [nested call](HostNestedPair.lean).
A nested reader needs 17 steps. The independent entry proof for slot 6
uses the more conservative bound of 65.

The main function [passes](HostTlsJoin.lean) either the mode alone
or two values and a shared range. [The continuation](HostSharedRoot.lean)
covers both calls. [The allocation proof](HostTlsReserve.lean) lifts all
five functions to the finite allocator model for any initial cursor.
The [entry trials](HostTlsMainInvoke.lean) use synthetic replies, including
both full call chains and an invalid port. The proofs make no claim about
the implementation of a TLS protocol or the behavior of a peer.

## Whole Windows Gate program

[The byte theorem](HostGateWhole.lean) ties the ordered questions and
all four execution proofs to the same decoded program. Slot 5 (`draw`)
has two bounds questions. Slot 6 (`main`) has no generated questions.
[The two finite functions](HostGateHelpers.lean) have one assertion
and one postcondition. [Two examples](HostGateExamples.lean) account
for the other four questions. The [table](HostGateCover.lean) admits
divergence only for the random loop and the entry.

The original [execution proof](GateEntryEvery.lean) applies at depth
two for `draw` and three for `main`. To use it at any positive depth,
[the simulation](HostCapacityDrive.lean) pairs runs that agree on
live and saved frames. The reference run has a checked stack bound.
[Matching actions](HostCapacityEffect.lean) preserve the world and
the remaining host tape. Changing depth can cause an earlier resource
stop at a call. [The control proof](HostCapacityControl.lean) shows
that successful transitions at both depths agree. This transport
requires the checked absence of heap operations and byte-input
declarations and applies to empty postconditions. It allows any
input oracle and does not assume eventual success of the random source.

[The capacity trials](HostGateCapacityProbe.lean) supply an error
with a nonzero byte, a successful zero and a successful 251. They
check that the first two cannot end the loop. A never-hitting stream
still exhausts the budget. The [allocation transfer](HostGateReserve.lean)
retains the same distinction between finite and potentially divergent
bodies for every allocation cursor.

## Echo counter questions

[The counter checker](EchoStatsRows.lean) uses the generated obligations
in their original order. It covers two questions in the forwarding
closure, three constructor questions, ten updates and eight checks
in the regression body. The worker closure has an empty projected
question list. Each nonempty row is valid under every interpretation.
The test [changes premises, binders and source bodies](EchoStatsProbe.lean).
These checks concern the counter logic. Interleaved worker execution
needs separate evidence.

## All Windows Echo questions

[The combined certificate](EchoProgramRelease.lean) uses one canonical
program and one interpretation of its recursive specifications. It
supplies an interpretation and proves the result for every interpretation
satisfying those equations. The [body inventory](EchoProgramTable.lean)
requires the original slots and counts, including slot 14 with no rows.
It tries the ordinary and host walks before the paired counter walk.

| Generator or group | Function questions |
| --- | ---: |
| Six typed byte functions and tests | 115 |
| Environment readers | 7 |
| Ranked sender | 23 |
| Counter record and related bodies | 23 |
| [Worker](HostEchoServeRows.lean) and [listener](HostEchoMain.lean) | 21 |
| Total | 189 |

The two specifications contribute four obligations.
[Fourteen declared examples](EchoDeclarations.lean) contribute 40 more,
including before and after refinements. A negative example still needs
valid arguments and preconditions. Its proposed outcome must fail the
conjunction of the postconditions.

The [driver](host_call_audit.sh) binds all original statement identities,
checks the ordered transcript, rebuilds the generated proof tables and
checks the shared imports of earlier replays. The theorem concerns
the questions produced by the independent generator. It also retains
the earlier execution results for the typed calls, readers and sender,
and the launch and worker entry results on projected visits. Executing
the listener and workers together requires a further argument.

## Echo counter execution and lock resumption

[The joint certificate](EchoBoundaries.lean) keeps the Echo release
questions, [counter entry proofs](EchoStatsRun.lean), worker lock
step and listener counter sites on one decoded program.

* The constructor at 15 returns the zero pair at depth one with three
  steps and three fuel units. The update at 16 accepts every admissible
  triple at depth one with 24 of each. It saturates the received count
  and clamps the sent count to the new received count. The proof checks
  the four final claims against the actual returned store.
* [The worker step](HostEchoLockStep.lean) starts at site 47 with live
  word arguments in a typed store, a positive mutex handle and a valid
  counter pair. It derives the two loans, executes the callback at 13
  and the update at 16, publishes the exact result and resumes with both
  handles. The callback needs depth two, 26 steps and 26 fuel units.
* [The listener](HostEchoShutdown.lean) executes initialization and
  sites 45 through 49. Its accepted count saturates. For histories
  aligned on fewer than 2^64 attempts from a zero completion cell, the
  shutdown decision after a fired poll is true exactly when no task is
  waiting to complete. The wrap test demonstrates why the bound matters.

The proof at the lock requires its input store. The counter proof
requires non-counter actions to preserve the accepted slot between
updates. Reaching these states from the full server and establishing
which tasks run remain separate obligations.

## Echo network call projection

[The network theorem](EchoWorkerNetwork.lean) uses the worker's
4,096-byte zero buffer and one million round limit. It checks the
inner loop body and selected outer instructions against the decoded
program. Its projection executes each frame and shift through the
ordinary call engine. It executes each send through the host engine
and gives the next send the actual returned world and reply stream.

The [typed sender](HostEchoSendTyped.lean) returns at most the requested
length, and the exclusive progress record acknowledges exactly that
count. The [drain proof](EchoDrainSafe.lean) accounts for a short
write before stopping. Every complete write removes a nonempty prefix.
When another receive is possible, the live suffix has no line feed,
has room for input and concatenates with the acknowledged prefix to
recover the original bytes. [The receive proof](EchoReceive.lean)
adds only the visible bytes even if the host replaces the whole suffix.

[Across rounds](EchoNetwork.lean), the concatenation of prefixes
selected by acknowledged counts is a prefix of the input. This is
accounting in a projection over admitted responses. It establishes
neither delivery by a remote peer nor the execution of every caller
instruction. The per-call time bounds are independent of the limit on
receive rounds. The lock, actual worker frames and scheduler still need
to be connected to these calls.

## Echo receive, close and interleaved counters

[The service check](EchoWorkerService.lean) identifies the worker at
slot 7 across the receiver, the loop and the closing code. It equates
the listener and worker completion tables. The [receiver](EchoReceiveCode.lean)
uses the original arithmetic and host instructions at sites 10 through
19. At a ready worker frame, the nonpositive branch leaves the live
prefix alone. The [positive branch](EchoWorkerDispatch.lean) supplies
the exact next reply stream and window to the call projection.

[The closing proof](EchoCloseRun.lean) starts with a typed store at
site 50. It handles every admitted close result and both notification
branches, including release of the two shared handles. With an active
worker in the completion model, the zero-parent branch still records
completion. The notifying branch makes the wake transition.

[The counter test](EchoStatsTestRun.lean) executes the constructor and
four real record updates. It extracts the eleven resumed caller frames
and checks the eight generated claims there. [Local trace replay](HostLocalReplayEntry.lean)
transports that execution to arbitrary input, world and reply stream.

### What the ordering condition establishes

A message split across receives can produce an update with more bytes
acknowledged than received. [The prefix proof](EchoWorkerOrder.lean)
tracks previously received bytes that are still available. Every merge
that preserves each worker's order respects that bound at every prefix.
Starting at zero, [the original callback](EchoWorkerTally.lean) therefore
returns the global sums with each capped at the largest unsigned 64-bit
value. [The two totals](EchoWorkerPublish.lean) are independent of how
two such streams are merged.

[The mixed trace proof](EchoWorkerMixed.lean) permits unrelated task
steps between updates. It derives preservation for operations on other
cells and for allocation at a distinct id. Each recorded update must
match the capture and dispatch of the actual lock action. Matching all
source runs to those ordered records remains open, as does reaching the
receiver, lock and close without the respective store premises.

## Echo worker entry and frame loop

[Startup](EchoStartHandoff.lean) recovers the actual scalar arguments and
both handles from the closure, installs the initial buffer and reaches the
first receive. [Subsequent visits](EchoStartRun.lean) test the round limit
and remaining space before starting another receive.

[The inner loop](EchoInnerCheck.lean) starts at site 23 with live inputs,
a nonnegative byte count and room for the next call. It checks sites
24 through 46 on the same worker as the receive and close proofs.
[Each iteration](EchoInnerLoop.lean) tests the guard, passes the live
prefix to the frame scanner and either leaves the loop or starts a send.
A [return invariant](HostReturnSlots.lean) preserves the caller's loan
information and proves that returned mutable arguments have their declared
types. [The sender proof](EchoWorkerRestore.lean) uses it to put the
actual progress record back in slot 26. Its count agrees with the return
value. The short path increments the total and sets the stop flag. After
a full write, [shift](EchoWritebackCall.lean) returns the suffix and the
loop recurs on a strictly shorter prefix.

The final store carries the returned array, its live length, the exact
number of bytes sent plus the initial count and the stop flag. It retains
the socket, round number and received count. The proof threads each send's
remaining replies and world to the next send. The traces use separate
callee executions and budgets. Connecting them to a single nested machine
run with a continuous input oracle is still open.

## Echo worker from entry through close

[The check](EchoTurnSite.lean) identifies one worker body and its outer
loop in the closure, receive, inner loop, callback and closing proofs.
It checks the two range destinations against the function declarations.
[The outer invariant](EchoTurnReady.lean) relates the actual array and
round count to the network projection. Tickets must refer to index
locals. [Local trace preservation](EchoInnerPaths.lean) keeps the
receive and close destinations available across every inner visit.

[Every positive receive](EchoTurnCycle.lean) executes the request and
counter resets, then uses the exact sends and shifts of that batch.
The store after the inner loop has the received and acknowledged counts
of the same record that appears in the network history. Its [lock
request](EchoWorkerCapture.lean) borrows those words. With the cursor
at site 47, a valid acquired cell and sufficient callback budget, [the
update](EchoWorkerPublishStep.lean) publishes the exact result and resumes
on the same worker frame. No readiness assumption for the two arguments
is required.

[The outer induction](EchoTurnRoute.lean) connects consecutive stores
and reply streams. It covers exhausting the round limit, filling the
buffer, receiving a nonpositive status and stopping after an inner
iteration. [The close path](EchoCloseLiveRun.lean) requires the live
socket, parent and free destinations. It works even when an unused
temporary is stale. [The worker theorem](EchoTurnRun.lean) starts at
the zeroed buffer, produces those live inputs at every exit, consumes
the next close reply and proves exact counter replay for its records.

This is a composition of local machine traces and separate call,
lock and control proofs. It assumes the scheduler supplies a valid
cell at acquisition and the old atomic word at completion. Establishing
one continuous nested execution in the scheduler remains open.

## Echo listener and worker handoff

[The parent proof](EchoParentRun.lean) checks entry at slot 10,
both configuration reads, the loopback listen call, error reporting,
the counter constructor and both shared allocations. It uses the
supplied allocation oracle. On success, the listener chooses the wake
identifier from the configured limit and the scheduler's current task,
seeds its count at zero and issues the first accept. The [round
rule](EchoParentRound.lean) also covers later counts through the
unsigned 64-bit ceiling.

[An accept error](EchoParentBridge.lean) leaves the count unchanged.
The host contract makes every successful socket strictly positive.
The accept updates the count before the fork. The [spawn
proof](EchoParentSpawn.lean) reads the socket and parent identifier
from those very slots, checks the two cell handles, and accounts for
both refusal and detachment. [A scheduler grant](EchoParentWorker.lean)
gives the closure its arguments and enters the worker with the same
two handles. The fork rule assumes the dispatch, pool and rights
invariants and a firing step.

[The joint theorem](EchoParentRoute.lean) fixes the same decoded
program and worker for both sides. The handler on a granted child
uses the accepted socket and parent identifier through the bounded
receive history and close. Its host state and budgets are supplied
when the child is scheduled. The independent reader and constructor
executions and the model of shared allocation still need to be related
to a single nested execution. The proof does not establish a global
schedule or termination of an unbounded listener.

## Echo workers and scheduled records

[The ordered stream](EchoWorkerStream.lean) retains the live store at
each lock and the task id assigned to the worker. The [observation
check](EchoWorkerObserve.lean) reads the two borrowed words through
the original instruction. It tests the selected task and compares
the actual cell and counts with the expected record. Every worker
stream from the fork proof passes this check. Merging streams while
retaining each worker's order preserves the byte accounting.

[The schedule proof](EchoWorkerPlan.lean) takes a live dispatch at
each selected worker store. The continuation must work for any successful
outcome. The proof establishes that such an outcome exists. It runs the
decoded callback and proves the sum at each update with the two counts
capped at the largest unsigned 64-bit value. Starting at zero, the
schedule reaches a pool satisfying its final predicate with exactly
the expected mutex value. Unrelated actions may occur between updates
if they leave the cell alone.

Supplying a schedule that reaches each dispatch is still required.
The result does not impose fairness, connect separate task models
automatically or certify arbitrary task programs.

## Allocation across ordinary calls

[The edge check](HostHeapStaticCheck.lean) reads a direct call and its
two-instruction child body. Given a typed frame, a synchronized stack,
a fresh identity and sufficient budget, [the driver](HostHeapCallDrive.lean)
runs the call, the box operation and the return. The caller resumes
three ticks later with its original host stream and saved frames.
The child consumes exactly one allocation answer. The checked response
records the new owner on success or retirement of the moved payload on
refusal. The returned frame satisfies the caller's static postcondition,
including ticket types and the original slice lengths.

[The whole entry](HostHeapCallWhole.lean) checks the case in which
the caller next allocates another box and returns. It starts with
decoded Core and admissible inputs. Depth two, five steps and five
units of interpreter fuel suffice for every allocation stream. The
conclusion includes a successful mixed run, two oracle answers,
control simulation and exact accounting of issued identities. The
compiled example passes the first result into the second allocation.

[The nested rule](HostHeapAcrossInvoke.lean) admits checked straight-line
callees with ordinary calls of their own. [The scan](HostHeapAcrossCheck.lean)
includes each child's step cost and stack height. It declines cycles
and exhausted scan fuel. [The trace](HostHeapAcrossTrace.lean) accounts
for the original operands and retirement on denied box allocations.
[The whole entry](HostHeapAcrossEntry.lean) preserves the host history
and tape through all nested calls. The probe crosses five signed inputs
with the 32 possible choices for the five draws in [deepchain](HostHeapAcross.mkt).

[The vector step](HostHeapStaticVecDrive.lean) covers a whole mutable
vector root with a suspended stack. It returns the exact capacity,
storage identity, Boolean and allocation stream position. It assumes
that the input vector has a storage identity exactly when its capacity
is positive. Static value typing alone does not establish that fact.
The proof preserves this relation where it held before the step.
General propagation through arbitrary programs and a connection to
production obligations remain open.

[The sequence proof](HostHeapSeriesWhole.lean) checks a straight-line
block ending in a return. Each earlier instruction is either a box
operation or a call to a checked helper that boxes and returns.
[Induction on the block](HostHeapSeriesRun.lean) establishes execution
from the actual instruction window, including restoration of the
caller between adjacent calls. The entry needs depth two and the
computed number of ticks and fuel units. Each direct operation and
the final return cost one each. Each helper costs three. For every
admissible input and every stream, the result has exactly the measured
history length. The allocation stream advances once per non-return
instruction of the caller. The host world and reply stream are unchanged.

[The vector constructor proof](HostHeapVecFresh.lean) establishes the
storage invariant for a vector created by the program. It follows the
empty value through its move into a mutable local and the first fallible
reservation. This removes the storage premise for this sequence. The
premise remains for arbitrary external vectors.

## Shared allocation and the last alias

[The table invariant](SharedHeapTable.lean) associates each shared
cell with its payload and the local slots that hold its handles.
These slots are distinct and vacant in the ordinary store. Count the
cell and its payload owners once, independently of how many aliases
exist. [The clone and release rules](SharedHeapAlias.lean) preserve
this accounting through any release order. The last release retires
the cell and then the payload owners.

[The decoded example](SharedHeapCertified.lean) takes a boxed signed
64-bit integer. Allocation refusal retires the moved owner. A grant
enters the optional branch, clones the handle, moves it into another
local and drops both handles. In either case the cursor advances
once. The proof checks the instructions in the supplied bytes and
the ordinary return and finish checks. It applies to every in-range
integer and any distinct owner and nonempty fresh stock.
[Entry preparation](SharedHeapPrepared.lean) connects the initial
store to the argument checker.

This separate table covers one frame. General shared projections,
transfer between frames and concurrent ownership still need a proof
in the combined machine.

[The reference count proof](SharedHeapCounts.lean) relates active
slots to cell multiplicities. [The frame rule](SharedHeapFrames.lean)
handles suspension and return when ordinary and external inventories
start disjoint. [The scheduling proof](SharedHeapSchedule.lean)
counts both running and finished tasks. A completed worker can own
a result until join transfers it. The proof follows a finite trace
of scheduler steps paired with local changes in the ownership table.
[The spawn rule](SharedHeapSpawn.lean) covers a captured alias and
cleanup on refusal. The local correspondence is still a premise for
arbitrary Core dispatchers.

### Shared owners under the scheduler

[The local obligations](SharedHeapDispatch.lean) describe the before
and after multiplicities for each action. They cover both spawn
outcomes, completed worker slots, join, permitted host answers,
cell creation and extraction, successful lock callbacks and atomic
responses. [The trace proof](SharedHeapReachable.lean) derives the
ownership trace from those local rules and scheduler validity. Every
running prefix has an aligned ownership table. With handle discipline
and responsive hosts it can step. A local decreasing budget also
bounds all enabled schedules.

[The forwarding program](SharedHeapForward.lean) proves these rules
for every depth and starting reference list drawn from a valid
table. Each grant moves the entire list to a fresh worker. The
caller retains only a join right. A refusal returns the list
locally. Each completion retains its owners until join. Every
schedule returns the original list within `3 * depth + 1` transitions.
This is a scheduler program. Applying it to arbitrary decoded
instructions still requires their local transfer proofs. The view
counts owners in frames and completed slots, with no independent
owners hidden in host or cell values.

### Ownership through calls and returns

[HostTaskOwners](HostTaskOwners.lean) projects the live call stack to the
driver's task pool and keeps the same reference list during an ordinary
call. [The source theorem](HostTaskOwnersSource.lean) requires package
goals at every fresh location, valid requests and continuations, reference
balances at driver actions and returns, and an initially aligned table.
The selected steps then admit an ownership trace exactly when the
scheduler can replay them. [For two entries](HostTaskOwnersPair.lean)
the proof discharges the balances for any two lists whose concatenation
matches the initial reference multiset. This includes a rejected spawn,
a completed worker waiting for join and the final return. References
here name cells in a separate shared table. They are independent of a
callee's private allocation indices.

### Echo worker frames and the ordinary execution boundary

[The package inspection](HostEchoBoundary.lean) binds the complete
release question table, an interpretation and the execution results
to one decoded program. The declaration proof uses the full example
transcript including its refinement questions. The scalar examples
predicate cannot certify this table. [The entry check](HostEchoEntrants.lean)
exhibits admissible arguments meeting the preconditions of each of
the 13 ordinary bodies. Their proofs cover all initial allocation
cursors. The worker and closure take shared parameters that no
ordinary store can supply. The parent has a stronger obstruction.
[The replay](HostEchoFailure.lean) follows an admitted listener
success to the actual call of `Sync.MutexNew` at site 12, tick 29.
The ordinary engine rejects it as invalid. This refutes its `Correct`
and `AllGoals` predicates at cursor zero for this program. It says
nothing about failure of a native executable.

[Decoded spawn](HostSpawnProgress.lean) uses the frame operand evaluator.
A successful check and the corresponding dispatch admit exactly the
two scheduler outcomes at the selected live task. An initially aligned
valuation and frame remain aligned after the moves and the answer.
[The argument theorem](HostSpawnSupplied.lean) accounts for every
parameter and every moved cell. The logical answer erases the task id,
while the scheduler retains the actual id and its exclusive right.
[The Echo instance](EchoSpawnFrames.lean) recovers the same request
from the actual launch instruction and two clones.

[The mutex driver](HostTaskMutexEcho.lean) schedules two finite lists
of captured updates to a single newly allocated mutex, including
spawn denial. The result assumes aligned external reference counts,
valid captures and initial statistics. Completion needs sufficient
callback budgets. The dispatch comparison also covers failed calls,
mapping diagnostics to an invalid operation without publishing an
update. [The terminal check](EchoTerminalCheck.lean) validates the
single-worker projection from an already accepted socket through
the worker and listener exit. Its witness uses listener 11 and socket 17.
None of these component checks supplies the missing ordinary execution
of the three threaded bodies.

### Worker arguments and repeated accepts

[The worker projection](HostSpawnEntry.lean) preserves integer widths
and erases each shared argument to unit in the question signature.
For any accepted by-value worker the projected arguments meet the
ordinary input and precondition predicates of that signature.
[Relay](HostClosureTransfer.lean) transfers those predicates to a
direct callee with the same checked parameter types. [The launch
proof](HostEchoLaunch.lean) derives both results for Echo, preserving
the live handles during the actual transfer from function 14 to 7.
The probe checks that the projected values alone cannot enter the
original signatures.

[The finite service proof](EchoManyTerminal.lean) starts at the
listener loop with a registered mutex and counter. It takes a nonempty
list of positive signed 64-bit descriptors, up to the unsigned
64-bit counter limit. Repeated descriptors are allowed. Each accepted
connection gets a fresh task and completes before the next accept.
The proof carries the task table, cells, accepted count and the
remaining worker tape through each round. It follows the shutdown
poll and close request to exit zero. It assumes an admitted successful
accept per round and a grant for every worker. Dispatch is specialized
to each worker's event stream. Close issuance gives no guarantee
of host success. A single dispatcher from program entry through
arbitrary interleavings remains open.

### Echo setup with registered cells

[The checked setup](HostCellSetup.lean) follows one admitted path
with two failed environment lookups and a successful listener.
[The prefix](HostMutexPrefix.lean) reaches the original rejection for
every allocation oracle. The extended dispatcher starts with that
same control cursor and ordinary memory. It keeps synchronization
handles in a separate frame. A live auxiliary slot requires an empty
ordinary local. The two constructors register the statistics mutex
and zero counter. Each wrapper attempt uses one oracle reply.

[The scheduler](HostMutexSequence.lean) reaches a running parent with
both cells after two grants. Either denial takes the return branch
with status 2. A switch groups the checked Core steps for its selected
arm in one scheduler action. [The frame comparison](HostCellProjection.lean)
checks every resulting local and the exact allocation cursor against
`EchoShared.build`. [The accounting proof](HostCellDraws.lean) distinguishes
ordinary stock consumed from the shared attempts and their grants.
A refused wrapper leaves its cell registered until cleanup on return.
The correspondence of every possible host path remains open.

### Echo first accept and worker dispatch

[The replay driver](../../../native/s1_host/scheduler.sh) checks the same reviewed Echo Core
and its ordered source claims. With both wrappers granted, the parent
runs ten setup transitions and sixteen more through its first successful
accept. The admitted host replies give capacity zero, no wake target
and socket 1. [The spawn step](HostCellScheduled.lean) reads both scalar
arguments and both handles from this state. Refusal leaves the next
task ID at 2. Grant creates task 2 and increments the next ID to 3.
[Selecting that child](HostCellDispatch.lean) on the same scheduler moves
both handles to function 7, saves the closure in function 14 and preserves
the parent and its registered cells. The dispatcher checks the launch
cursor, scalar slots, two registered IDs, worker depth and closure
argument plan. [The two orders](HostCellTurns.lean) of the parent's
reply conversion and the worker's first call produce the same pool.
On refusal the caller reaches its limit with no child. The check rejects
surplus closure arguments in slots 4 through 47. Across the parent's 48
auxiliary slots it permits the two handles in 12 and 17 and, on reply,
the optional task in 35. The ordinary store must leave both handle slots
and the launch and reply temporaries free. The first worker must receive
the accepted socket, wake value and allocation cursor from this run.

[The capture check](HostCellRelayStore.lean) compares each argument
and the ordered grant list with the request produced by the spawn.
It checks the cell tags even though the local values omit them.
[The call rule](HostCellRelayStep.lean) accepts a direct unit call
from a closure with signed and unsigned 64-bit numbers and shared
handles. It checks distinct positive cell IDs, the corresponding
types, the worker's cleanup plan and the available time and depth.
The worker receives the handles. Each corresponding ordinary slot
stays empty. The saved caller can neither move nor drop the same
capture again. The rule assumes the parent already owns the grants.

[The Echo instance](HostCellRelayEcho.lean) proves that a delivered
request and the checked worker yield the same child and worker as
the scheduler, including both stacks and the ordinary stores.
[The probe](HostEchoChildProbe.lean) also exchanges the two function
IDs and adjusts the direct call. The same check runs on both layouts.

[The frame proof](HostCellRelayFrame.lean) follows a worker activation
through ordinary calls and returns, including calls made by a callee.
[The worker proof](HostCellRelayWorker.lean) shows that typed ordinary
memory has a hole at every shared slot. An ordinary drop there would
need a live value, so no successful ordinary step can drop a worker
handle. [The lock proof](HostCellRelayLock.lean) identifies the request
with the captured mutex and follows the suspended frame through the
callback and publication.

[The rounds proof](HostCellRelayRounds.lean) starts from the decoded
program and reaches the same worker in either granted launch order.
After choosing a host tape and capacity, each successful sequence of
worker turns keeps the two original handles apart from ordinary
values. On completion the worker returns unit and its entire auxiliary
frame is empty after release.

[The registry proof](HostCellRelayOwners.lean) assigns distinct names
to the mutex and counter and counts their references across the whole
task table. Each appears twice while both tasks hold a pair. After
the worker releases the counter and then the mutex, only the parent's
pair remains. Every split of an accepted replay gives the reference
counts at that prefix and the net registry change for the rest of the
replay. [The probe](HostCellContinuousRoundsProbe.lean) checks every
prefix of six runs. It also checks wrong handles and invalid ordinary
values in either worker slot, and detects missing, substituted and
stale references after completion.

[The commutation proof](HostCellRelayCommute.lean) shows that updating
another task's continuation leaves both acceptance and refusal of the
worker replay unchanged when the shared cells are untouched.
[The combined scheduler](HostCellRelaySelect.lean) starts after the
worker receives its tape and capacity. Only the worker holds the mutex
in slot 1 at these boundaries. The scheduler uses that fact to select
the continuous worker action or the checked parent action.
[The parent](HostCellRelayParent.lean) converts the spawn answer to
the source option, advancing from tick 62 to 64. A further parent
selection faults at its original limit.

[The insertion proof](HostCellRelayInsert.lean) places this conversion
at any boundary of a successful worker replay, even after completion.
It identifies the exact result and preserves the reference counts.
[The step proof](HostCellRelayAdvance.lean) covers every task choice
when a complete worker replay exists, including a second parent
selection before worker completion. [The bound](HostCellRelayBounds.lean)
for a worker that finishes in `n` turns is `n+2` scheduler actions if
the conversion is pending and `n+1` otherwise. Both bounds are attained.
Every maximal schedule in this phase ends at the parent limit.
[The initial states](HostCellRelaySchedule.lean) follow from inspected
bytes in both granted orders.

[The payload proof](HostCellRelayCells.lean) starts with a valid
statistics record and a 64-bit counter. It proves that a selected
live worker has a continuing scheduler step exactly when the replay
returns that table. Updates preserve the two cell conditions.
[Each continuing action](HostCellRelayBudget.lean) reduces the sum
of the worker's remaining ticks and the possible parent selections.
[Every running state](HostCellRelayPartial.lean) matches a successful
worker prefix with at most one parent conversion. The reference counts
remain aligned, including on paths where the next worker turn fails.

[For any admitted tape](HostCellRelayTapes.lean) and worker step budget
`B`, the worker starts at tick one. The schedule has at most
`max(0, B - 1) + 2` actions with the parent conversion pending or
`max(0, B - 1) + 1` after conversion. [The verdict](HostCellRelayFinal.lean)
separates the parent's actual cutoff from the model's invalid fallback.
The latter is reachable exactly when the replay refuses a live worker
turn. A complete worker replay rules out that fallback. The parent
still has its original 64-tick budget.

[The deadline proof](HostCellRelayDeadline.lean) identifies two causes
of worker refusal. The checked dispatch uses one tick to enter the worker.
An allowance of zero or one tick leaves the first instruction unpaid.
[The raw step and full interpreter](HostCellRelayExit.lean) both
report exhaustion there.

[The return threshold](HostCellRelayTail.lean) starts from a successful
worker ending after the counter write. At fixed depth, exactly seven
additional ticks suffice. [The prefix proof](HostCellRelayWindow.lean)
preserves the ordinary data, saved frames and both raw drops when
changing the allowance. With six ticks the worker reaches its saved
caller. The caller's return now exceeds the allowance and the scheduler
publishes no completion. [The search](HostCellRelaySearch.lean) and
[atomic update](HostCellRelayCounter.lean) replay from the live worker
before the counter, with the new allowance and its own search bound.
Other refusals still need individual explanations.

[The task entry proof](HostCellRelayEntry.lean) starts with the
reviewed bytes and the 64-tick, depth-three scheduler. When both
allocations and the spawn succeed, [the closure check](HostCellRelayAdmission.lean)
and the actual selection of task 2 agree on the first call from
function 14 into function 7. The parent can convert the spawn answer
either before or after that call.

[The worker invariant](HostCellRelayProtection.lean) covers every
admitted worker tape and every reachable pool after the grant. A live
worker has one enabled result. The registry counts both references
to each object. A completed worker returned unit, cleared its rights
and left one reference to each object. Each continuing selection
preserves the counts and handles required in its new state. Every
schedule ends at a named limit within five selections after the
grant, or four after the parent converts first. This bound includes
the terminal action. The parent can reach its limit before the worker
finishes.

[The staged proof](HostCellRelayOrigin.lean) starts earlier, at
function 10 with [a matching listener history](HostCellEntryStreams.lean).
It follows the 32-step ordinary startup and both constructors. A
[forced prefix](HostCellRelaySolo.lean) cannot introduce another task.
Every spawn has a refusal alternative, so a unique next state must
agree with that alternative. A denied allocation leaves only the main
task through the exit at step 35 or 38.

With two grants, [both spawn replies](HostCellRelayEvery.lean) can
occur at step 40. Refusal keeps the worker absent. On success the
closure can call the service at step 41, or step 42 if the parent
converts the spawn result first. Every reachable pool with another
task descends from the successful fork and satisfies the same worker
and reference-count invariants. These counts of transitions begin at
the program entry. They differ from the Core clock.

[External wrapper accounting](HostCellAliases.lean) uses distinct names
for the mutex and counter, with their payloads kept in the scheduler.
Copying the handles into slots 1 and 2 increases each count from one to
two. Refusal drops both copies, leaving the caller's references intact.
Neither path consumes a fresh name or retires a payload. [The live pool
proof](HostCellOwners.lean) matches these counts to the actual table of
scheduled tasks through both orders. The view scans all 48 auxiliary
slots of each live task at the turn boundaries. The probe checks nine
pools and detects two missing handles, an extra handle in each of the 46
other positions on each task, and a substitution that preserves the total
count.

[Raw control replay](HostCellFuel.lean) takes 31 prefix transitions,
12 wrapper transitions, 26 ordinary transitions and five launch
transitions. A replay allowance of 64 stops at site 45, tick 53.
The 74-transition replay reaches site 55, tick 62. The program's
separate 64-tick budget stops the [parent continuation](HostCellReturnPath.lean)
at site 59 on grant or site 58 on refusal. An explicit 66-tick comparison
reaches the loop after detach or the pending close at site 61.
[The parent allowance proof](HostCellAllowance.lean) counts 77 parent
transitions on grant and 76 on refusal at the original limit. The two
extended paths use 82 and 79 respectively. Increasing replay fuel
alone cannot change the exhausted step budget.

[The budget proof](HostCellRunBudget.lean) replays the prefix and the
continuation with one allowance from entry. [The second accept](HostCellRunBytes.lean)
uses the same ordinary store, slot checks and host history after detach.
This listener has limit zero. It accepts a second connection and reaches
site 55 after 106 transitions. With the same depth it needs exactly 84
ticks. Every smaller allowance aborts. The proof also projects the
window trace onto source control. [The extended dispatcher](HostCellRunFork.lean)
can issue the second request before task 2 runs. Both replies preserve
the first task and both cells. The executable probe checks both replies
with task 2 newly created, in service, returning or done.
[The scheduling proof](HostCellRunBoth.lean) starts just after the
first grant. The first worker may run before or after the second
accept. In this bounded dispatcher, all schedules reach the step
limit within nine more turns. [The worker proof](HostCellRunSchedules.lean)
counts a worker exactly when its fetch-add fires. If the first worker
has yet to run at the second grant, the two three-turn workers can
complete in any of 20 orders. A refused second launch leaves only
the first worker.

[Refusing the first launch](HostCellDeclineBytes.lean) has a different
continuation. A single 70-tick allowance from entry covers the close
attempt, saving its result and incrementing the counter. The reviewed
tape returns −1 for the close. Only the parent remains, with counter
one, at the loop test after 86 transitions.

[The cleanup projection](HostCellLifetimeProbe.lean) accounts for each
owner on both wrapper denials. Dropping the last reference retires the
first granted wrapper when the second fails. [The frame proof](HostCellDrained.lean)
shows that every accepted projection has the same references as the
48-slot scan. The check rejects 378 extra direct or optional references,
six wrong allocation cursors and two wrong mutex IDs across the pending
and cleared frames. The first eight probes cover nine denial runs,
four scalar inputs, both spawn outcomes, 318 dispatch controls,
38 short replays and four short tick limits.

At the main task's return, [the retirement
check](HostCellRetireExit.lean) removes the unreferenced cells from the
discarded pool and preserves the next allocation key. This projection
does not add a scheduler step. The retirement probe checks nine exits,
26 changes to the task or registry, three live releases and the
granted path.

[The scheduler proof](HostCellChoicesSafety.lean) covers the available
task choices from launch to the first worker service. A fault other
than exhaustion in this prefix requires a service step by task 2.
[With the setup checks](HostCellChoicesProgram.lean), any sequence of
eleven continuing actions from the initial pool includes a service
action by task 2 with the original registry intact. [The choice
probe](HostCellChoicesProbe.lean) rejected 70 absent selections and
checked both worker orders and counter wraparound.
[Worker startup](HostCellWorkerStart.lean) checks the saved caller
and reaches the first loop body in function 7. [The service step](HostCellWorkerProgram.lean)
uses the worker's first reply. Given the checked handoff and close
conditions, a positive status resumes the worker with the socket open.
A nonpositive status closes the socket and increments the registered
counter in that same turn. [The return proof](HostCellWorkerFinish.lean)
checks both returns, the saved caller and the release of each handle.
[The ownership proof](HostCellWorkerBalance.lean) reaches completion
with the parent at either tick 62 or tick 64. The worker drops the
counter first, then the mutex. The completed task has no references
and cannot run again. The parent retains both handles.

[The byte check](HostCellDecisionBytes.lean) also checks that the
first worker reply is nonpositive. It is `-1` on the reviewed tape.
From the statistics constructor, every schedule reaches a unique
outcome for each allocation oracle. Denying the first or second
allocation gives status 2 after three or six turns. With both grants
the parent reaches its step limit within 13 turns. No fairness premise
is required. The parent can exhaust its budget before worker completion.

[The positive path](HostCellPositiveProgram.lean) first reaches each
worker order, then substitutes an admitted tape locally. At tick 27
the parser has the exact written prefix as its loan. Both callers
are saved and the worker's handles are parked outside the parser frame.
The probe checks lengths 1, 2, 257 and 4,096 in both orders and rejects
32 handoff edits. [The parser step](HostCellParserProgram.lean) instantiates
the continuation using the actual saved callers and residual budget. It
restores the handles and writes the checked answer to slot 22 or reaches
the step limit at tick 64. The probe observed 12 returns at ticks 41, 50,
54 and 63, and six cutoffs across both orders. The reviewed tape itself
supplies no positive reply.

[The incomplete line proof](HostCellBufferProgram.lean) follows a
local reply with no newline and fewer than 4,096 bytes. The probe
found four parser cutoffs, two worker cutoffs and two depth failures.
The last two paths reach the lock but cannot enter the callback with
the remaining depth. They commit no protected update.

[The ordinary listen-error proof](HostEchoListenContract.lean) uses the
source contract at entry 10, depth three, and two failed environment
lookups followed by a failed listen. At least 27 ticks and 29 units of
driver fuel suffice for exit code one. Any smaller allowance stops at
its limit. The result permits arbitrary further replies and allocation
answers. A successful listen still reaches the ordinary interpreter's
unsupported mutex operation at site 12.

[The finite path](HostCellFiniteProgram.lean) changes only the second
environment reply to ASCII `1` in the eight-byte output window. The
ordinary driver runs out of fuel at site 16, tick 53, on the original
allowance. With 256 units of fuel and a 128-tick limit set at entry,
the parent reaches the mutex constructor after 91 transitions and 74
ticks. The specialized scheduler grants both cells. [The task ID
proof](HostCellFiniteId.lean) follows the nonzero path at site 28.
[The first accept](HostCellFiniteBytes.lean) supplies socket one, both
handles and task ID one through closure 14 to worker 7.

[The load proof](HostCellFiniteResults.lean) starts at this granted
fork with the worker's original first read of −1. The parent detaches
task two, attempts to close the listener and reads the shared counter.
Its four possible poll positions are before worker entry, before the
increment, before the return and after the return. The first two read
zero and stop at site 72. The last two read one and stop at site 71.
The continuation saves the observed word even if the worker increments
later. Every maximal schedule ends at the 128-tick parent limit within
five more scheduler turns.

[Notification](HostCellFiniteNotify.lean) requires the worker to read
the target from the instruction at site 56, release both handles and
return through the closure. The task table records completion. The
separate cooperative model posts the notification to task one. Neither
model establishes shutdown of a live Windows listener or a successful
host close. The checked listener close reply is −1.

[The worker-first proof](HostCellFiniteFinish.lean) joins the
scheduled load of one to the parent control trace. At depth three,
one allowance at entry covers all 167 transitions, including the break
at site 71, drops of locals 17 and 12 at sites 74 and 75, and the
return of zero at site 76. [The threshold](HostCellFiniteThreshold.lean)
is 132 ticks. Every smaller step allowance faults on this advice.
[The ownership projection](HostCellFiniteRetire.lean) requires the
worker to be done and the two wrapper names to differ. The counter
and mutex releases leave no registry entry. [A load between the increment
and worker return](HostCellFiniteLate.lean) reads one as well.
The table refuses cleanup while task two is live.

[The early schedules](HostCellFiniteParkTask.lean) commute the load
with worker entry. Both save zero. [The wake model](HostCellFiniteParkWake.lean)
delivers the worker's permit before or after the parent parks and
restores the same slot at tick 129. [The resumed poll](HostCellFiniteRetry.lean)
checks the previous word, comparison flag and accepted count before
overwriting the two temporaries. [The return](HostCellFiniteRetryBytes.lean)
uses the worker's actual cell and replays 178 transitions with one
138-tick budget. The wake model and ownership projection use that
same schedule. A general refinement to live listener execution and
scheduler fairness remain open.

[Joint cleanup](HostCellFiniteDropMachine.lean) uses the actual
parent control and auxiliary frame in the worker-complete pool. The
decoded drop determines the wrapper slot. Reading its live handle
identifies the registry key. [The count proof](HostCellFiniteDropOwners.lean)
matches the heap against the parent and worker after each drop.
[The executor](HostCellFiniteDropResult.lean) preserves the cursor,
retires both names and returns the byte produced by the source
return instruction. [Both direct orders](HostCellFiniteDropPaths.lean)
and [both early orders](HostCellFiniteDropRetry.lean) end this way.
The latter preserve the entire registry across the second poll.
The earlier 128-tick run still stops at its resource limit.

[The cooperative machine](HostCellFiniteMeeting.lean) advances the task
table and the parent’s wake state together from the incremented table.
If the worker posts first, two selections suffice. Otherwise the blocked
parent needs a third selection to resume. [The bound](HostCellFiniteMeetingBound.lean)
requires progress at every nonterminal node and covers every enabled
choice. [The replay](HostCellFiniteMeetingPoll.lean) reads the load site
and counter from the resumed state. [The release theorem](HostCellFiniteMeetingFinish.lean)
equates successful cleanup with the unique terminal state for every
reachable prefix. [Earlier scheduling](HostCellFiniteMeetingEarly.lean) includes both
worker steps before the notification. Every enabled order from the
zero poll, with the parent at its park site, reaches the same resumed
pool in at most five selections. The probe exercises all four park
positions before handoff and all three after it, at three clock values.

[The complete-line proof](HostCellCompleteProgram.lean) uses a local
positive read containing a newline. The parser and seven charged
caller instructions share the original worker budget. On a successful
call the suspended sender owns the progress record, borrows the
buffer and saves both callers. [The continuation](HostCellCompleteReport.lean)
checks the first activation against the independently budgeted drain.
The final report counts the input, a prefix sent and the attempts.
Publication requires the lock and the callback's own preconditions.
[The probe](HostCellCompleteProbe.lean) checks the original clock in
both orders, including four returns at tick 62 followed by a cutoff
at tick 64. It rejects 12 malformed entries and 14 short clocks.

[The nested host proof](HostCellNestedDrive.lean) replays a successful
standalone call over suspended callers on a clock with an arbitrary
starting offset. The static pass admits ordinary local statements,
console output and host replies but excludes calls of further bodies.
A limit gives a corresponding live prefix. [On return](HostCellNestedSender.lean)
the actual progress loan is collected and the caller resumes with
the new host state. [Both task orders](HostCellNestedProgram.lean)
now use this continuation for every admitted complete line. Removing
the loan or redirecting the count into it fails the entry check.

[The generic constructor](HostCellConstructorPair.lean) handles a
moved refined mutex payload or a literal U64 and its publication.
[The scheduler proof](HostCellConstructorPolicy.lean) covers arbitrary
interleavings of checked pairs, even if a task is suspended with a raw
handle. Its premises include the continuation for each oracle answer
and the rules for other actions. The [Echo application](HostCellConstructorService.lean)
runs those constructors before continuing with the existing launcher.
Every eleven-action run with a live pool reaches the selected worker.

[After sending](HostCellAfterProgram.lean), the count update keeps the
restored worker frame and both handles. The trace stops at the spent
cursor or reaches shift or lock. [The callback proof](HostCellPostCountTrace.lean)
computes the remaining depth and steps at the lock and recovers the
absolute unlock tick. The 64-tick examples expire earlier.

[The worker clock audit](../../../native/s1_host/scheduler.sh) proves a lower bound
for the reviewed first line, checks the shift and guard, and replays
[worker turns](HostCellContinuousSteps.lean) on a chosen allowance.
Each accepted trace uses actual scheduler actions, preserves the
other task and costs at least one tick per turn. The [composition
theorem](HostCellContinuousPlay.lean) covers all results of repeated
worker selections. It does not guarantee that the trace search
succeeds on every input.

[The first-read scheduler](HostCellRaceFinish.lean) fixes the tape
at the worker's first action and then keeps the reached state.
[The incomplete-line proof](HostCellPrefixTime.lean) covers every
positive length, including 4,096. [The joint proof](HostCellRaceProgram.lean)
includes every scheduler interleaving from the constructor pool
under the reviewed 64 ticks and three frames. Allocation denial
returns 2. Otherwise every maximal run reaches a resource limit.
[The probe](HostCellRaceProbe.lean) exercises the counter, short
incomplete lines, a full buffer, a complete line and both fork answers.

[The erased-block check](data_erased.sh) compares ordered goals for
nested assertion blocks and lemma calls. [The semantic rule](DataErasedGoal.lean)
retains the branch guard and requires the instantiated lemma law.
[The control replay](DataErasedControl.lean) accounts for ghost
instructions even when their execution leaves the store unchanged.
[The entry rule](DataErasedEntry.lean) carries the remaining budget
into the executable suffix. [The verifier](DataErasedVerify.lean)
checks a unary `u32` function with a Boolean result. It proves a true
return or a resource limit for every input, with a sufficient budget
for the return. [The probe](DataErasedRuntimeProbe.lean) also tests
75 inputs to `digit_count`. [The decimal verifier](DataErasedDecimalVerify.lean)
checks the original precondition, postcondition, 11 body questions
and six lemma laws. For every input in the declared range it proves
an exact decimal width or a resource limit, with sufficient resources
guaranteeing return. [The width proof](DataErasedDecimal.lean)
establishes the recursive specification equation and the thresholds
at powers of ten.
[The interleaved proof](DataErasedMatchCalls.lean) carries the same
execution through arbitrary outer-block proof sites while keeping
the original callee bodies and failure locations.

[The stack theorem](DataErasedTableEntry.lean) handles those sites
throughout a selected closure of ordinary calls. It proves return
on the original Core from valid questions, admissible input, entry
requirements and checked call levels for a terminating entry.
[The signed verifier](DataErasedShapes.lean) checks the two
[specification bodies](DataErasedEquations.lean) and discharges the
78 questions at prost slots 9, 10, 11, 12, 15, 17, 41, 42 and 44.
The three round trips return `true` on every in-range input with
sufficient depth, steps and evaluation fuel. [The probe](DataErasedTableProbe.lean)
also checks a three-level call with interleaved lemma calls.

[The universal rule](DataErasedForall.lean) discharges the closed
assertion from its guarded body for every choice of
[typed and ranged variables](DataErasedArbitrary.lean). Later ranges
may depend on earlier choices. Local assertions stay inside the proof.
[An array snapshot](DataErasedSnapshot.lean) preserves the old sequence
through later assignments while its executable slot stays empty.
[The verifier](DataErasedForallVerify.lean) checks the 13 questions of
[a two-function fixture](DataErasedForall.mkt), including
[a read after overwriting the original array](DataErasedSnapshotRead.lean).
Both entries return true for every `u32` input given sufficient resources.
[The probe](DataErasedForallProbe.lean) compares another 44 published
questions from prost slots 21 and 47.

[Nested proof steps](DataErasedTree.lean) under a quantified assertion
can use branches, local proofs and lemma calls. The branch tests guard
their exported facts. All instantiated lemma conclusions have separate
obligations. [The nested fixture](DataErasedTree.mkt) checks this rule
under dependent bounds and an optional guard. Its 13 body questions
and three lemma laws hold, with a true return for every `u32` input
given sufficient resources.

[The ghost match proof](DataErasedChoice.lean) covers any number of
tests followed by a wildcard, with no payload bindings. Every arm
contributes only implications guarded by its test.
[The match fixture](DataErasedChoice.mkt) exercises five matches,
including one inside a local assertion proof. It discharges 14 questions
for an entry that returns true for every `u32` with enough resources.

[The snapshot rule for local proofs](DataErasedLocals.lean)
supports snapshots of integer arrays and slices between steps of
`assert ... by`. It keeps the fresh variables and facts inside the proof.
[A fixture](DataErasedLocals.mkt) uses three such bindings, including
one in a branch, and checks the empty ghost slots at every runtime step.
[A second fixture](DataErasedOrder.mkt) adds snapshots after an assertion
and a branch, uses both in quantified reads and finishes with a named
option match. All 13 questions hold.

[The recursive rule](DataErasedForall.lean) allows universally
quantified assertions to nest through branches and local proofs.
It uses the maximum nesting depth of the supplied statements and
proves each guarded conclusion with its own variables in scope.
[The fixture](DataErasedDeep.mkt) checks eight questions at three
quantifier levels and returns true for all `u32` inputs given enough
resources.

[The finite coverage rule](DataErasedCoverage.lean) derives
exhaustiveness from the simulated Boolean, option or enum value
of the matched local. [A fixture](DataErasedFinite.mkt) discharges
nine questions across three matches without wildcards.

[The option proof](DataErasedNamed.lean) checks a named `Some` payload
in a match that finishes a local assertion proof. Its equation and
type bounds stay under the arm test. [The fixture](DataErasedNamed.mkt)
checks 11 questions for both option values, with a quantified snapshot
read in the first match.

[The whole-table theorem](DataErasedOriginal.lean) verifies the
original contracts and ownership for every executable body accepted by
the terminating checker. It allows arbitrary admissible arguments
satisfying the preconditions and direct calls with statically disjoint
loans. The [source interpretation](DataErasedContracts.lean) and
[obligation interpretation](DataErasedTruth.lean) agree across ghost
projection given identical type tables and slice bounds. The
[exchange fixture](DataErasedOriginal.mkt) checks ten questions across
three bodies, including the returned old value and final destination
after a mutable loan.

[The resource proof](DataErasedLimits.lean) preserves the site and tick
of a limit through nested calls when omitted functions are restored.
[The safety rule](DataErasedSafety.lean) covers every input stream and
budget, including [recursive entries](DataErasedSafety.mkt) that may
diverge. [The package rule](DataErasedPackage.lean) establishes the
ordinary `Goal.Package.Correct` predicate on the original program, with
eventual return required for total functions. [The evidence rule](DataErasedEvidence.lean)
checks every proof against its regenerated goal and refuses missing or
extra proofs and rows. [The two-program probe](DataErasedEvidenceProbe.lean)
uses verified equality and binder checks.

[The release rule](DataErasedReceipts.lean) binds each file to the
profile, supplied base and goal digest and the regenerated function,
site, class and ordinal. The `--releases` run of [the driver](data_erased.sh)
also checks Core and evidence digests against independently verified
local Ofudas. [The probe](DataErasedReceiptsProbe.lean) replayed all
54 direct receipts from seven programs and rejected 98 edits to the
evidence tables and their inputs.
The theorem assumes the release metadata supplied to it. The external
Ofuda checks used unreviewed local releases on Linux under WSL and on macOS.

[The declared lemma route](DataErasedSourceProof.lean) proves existence
of an interpretation and checks package correctness under all models
of the specification definitions. It replays the declaration and
function receipts and also requires each instantiated call law.
[Two more local releases](DataErasedSourceProofProbe.lean) checked
23 receipts, including four declaration questions, plus five separate
call laws. All five false laws and 16 table changes were refused.

[The transfer rule](DataErasedTransfer.lean) derives call laws by
[specializing verified declarations](DataErasedRename.lean) with
caller variables and [checked integer expressions](DataErasedArguments.lean).
[The order check](DataErasedDerive.lean) uses the
caller's proven preconditions and requires every hypothesis before
adding each conclusion. The final declaration claim must match
the instantiated law. [A third release](DataErasedTransfer.mkt)
uses reversed parameters and [a fourth](DataErasedExpression.mkt)
uses addition and subtraction. Together the four releases checked
35 receipts and seven call laws. The probe rejected 28 invalid
derivations, four incorrect maps and 32 table changes. Substitution
of arbitrary expressions remains open.

[The alternate proof rule](DataErasedAlternative.lean) requires the
same static projection. [The stricter verifier](DataErasedDemand.lean)
uses it to prove assumptions in ghost instructions and nested proof
trees as additional assertions, even inside executable branches. It returns the
original program and proves package correctness for those bytes.
[The fixture](DataErasedStrengthen.mkt) has 13 ordinary goals.
The compiler still refuses a source assumption. On decoded mutations
the stricter verifier proved 31 combinations of assumptions at five
sites and rejected the 31 corresponding false edits.

[The conditional rule](DataErasedBranch.lean) supports nested
executable branches with ghost instructions in either arm. The
[projection](DataErasedMatch.lean) and [callee scan](DataErasedTableStack.lean)
follow both arms. [The fixture](DataErasedBranch.mkt) calls a helper
on one path. [The probe](DataErasedBranchProbe.lean) verified 11 goals,
matched five returns and 15 limits, and rejected 11 false claims,
eight missing contexts and eight changed bodies. The probe also
checked 14 combinations of branch assumptions and rejected the
14 matching false edits.

[The switch proof](DataErasedSwitch.lean) checks the walk for each
arm of an executable match and preserves pattern selection and payload
binding. [The three-arm fixture](DataErasedSwitch.mkt) added 11 goals,
five returns, 15 resource limits, 27 negative controls and 14 pairs of
valid and false assumption edits.

[The loop proof](DataErasedIteration.lean) allows independently
checked generators in the header and body. Runtime projection keeps
the loop phase and preserves the corresponding execution on both
sides of direct calls. [The countdown](DataErasedLoop.mkt) verified
nine receipts, with [seven returns and 21 limits](DataErasedLoopProbe.lean)
matching. The release probe rejected seven changed loops including
a stalled counter and an incorrect return value.

[The scalar rule](DataErasedBinding.lean) admits immutable integer
and Boolean locals. It takes a machine integer copy's range from
the executable slot. [The entry proof](DataErasedReserved.lean)
checks the original questions against the complete regenerated
list using empty reserved sequence slots. The base interpreter
refuses unmodified scalar ghost declarations. Execution uses the
checked slots and preserves the original code and contracts.
[The fixture](DataErasedNumber.mkt) supplied six native receipts.
[The probe](DataErasedNumberProbe.lean) matched five returns and
15 limits and rejected 16 edits. Six altered programs regenerated
all questions but failed release replay.

[The divisor proof](DataErasedDivide.lean) checks definedness in
the incoming scope before adding the new local equality. The
[division and remainder fixture](DataErasedDivide.mkt) has ten
questions checked by the Lean rule. The [guarded copy](DataErasedGuardedDivide.mkt)
has three questions with independently replayed native receipts.
[The probe](DataErasedDivideProbe.lean) matched all 13 questions,
including six definedness checks, eight returns and 24 limits.
It rejected 13 false claims, five missing premises and four
unguarded programs. The file checker still lacks general support
for division in hypotheses.

[The subrange proof](DataErasedSubrange.lean) takes a snapshot of an
integer buffer and emits the required endpoint checks. In the
[amount formatter](../../../../examples/0.2/amount/src/amount.mkt),
[the index proof](DataErasedLastIndex.lean) discharges the bound at
site 23 from the preceding write. It leaves 103 other questions in
the table. [The probe](DataErasedSubrangeProbe.lean) compared 73
ordinary questions and counted 14 added laws for the formatter and
writer. It matched 18 returns and 54 resource limits and rejected
14 changed inputs, including changed endpoints and missing premises.

[The formatter proof](DataErasedMoneyProof.lean) answers 68 ordinary
questions independently of the meaning of specification functions.
These include the bound at site 23 and [the quantified agreements](DataErasedMoneyAgreement.lean)
outside the writes. The probe rejected 68 false claims and 58 missing
contexts. The table retains 36 questions, including 17 for digit
counting, 14 added laws and five ordinary questions involving the
definitions of width, digit membership and decimal decoding.

[The public formatter theorem](DataErasedCurrencyBytes.lean) closes
all 104 questions for the three functions, including 20 added laws.
It verifies [the nine decoded definition equations](DataErasedCurrencyEquations.lean).
[The transfer theorem](DataErasedMeaning.lean) reuses the width proof
after checking every specification call in a question. For every
positive unsigned 128-bit amount and a sufficiently large byte slice
shorter than `2^64`, adequate execution resources yield the canonical
prefix, the original amount, its exact byte count and an unchanged
suffix. The probe rejected 104 false claims, 82 missing contexts,
104 unsupported calls, nine altered definitions and eight changed
declarations. This theorem does not cover the parser.

[The fixed-width writer proof](DataErasedLittleVerify.lean) covers
prost slots 20 and 21 on the original bytes. It checks the
[source contracts](DataErasedLittleContract.lean) and the
[specification equations](DataErasedLittleEquations.lean) of
`le` and `wrote` at their declared arities. All 56 obligations,
including the four instantiated lemma laws, follow from
[the indexed updates](DataErasedLittleWrites.lean) and
[the two successive writes](DataErasedLittleLaws.lean).
For a byte list shorter than `2^64`, an offset with room for the write
and a payload in range, the theorem guarantees return with sufficient
resources. It proves the result offset, the encoded value, preservation
outside the interval and the original runtime ownership guarantees.
[The probe](DataErasedLittleProbe.lean) includes a changed divisor that
computes the wrong bytes.

[The field theorem](DataErasedVarintVerify.lean) checks all 28 caller
questions at prost slot 47, including three instantiated laws. It uses
[the original value equations](DataErasedVarintValues.lean) and
[the source predicates](DataErasedVarintPredicates.lean). It shows that
the key bytes survive the second write and that both canonical reads
recover the written values and advance to the expected positions.
[The complete verifier](DataErasedVarintComplete.lean) discharges the
149 questions for slots 7, 8, 23, 30 and 31, including seven lemma laws.
Its `verified` theorem derives return of `true` on the original bytes
for every legal field number and `u64` payload given sufficient resources.
The `member` theorem also gives termination of a selected nondiverging
body for admissible inputs satisfying its projected precondition.
[The caller controls](DataErasedVarintProbe.lean) include a changed
multiplier that makes the runtime return `false`.
[The callee controls](DataErasedVarintCompleteProbe.lean) change each
of the five callees separately. Every change passes the caller checks,
fails the callee proof and makes the round trip return `false`.

[The public entry theorems](DataErasedVarintPublicVerify.lean) derive
the reader and writer preconditions for arbitrary byte slices shorter
than 2^64, given an in-bounds cursor and limit or sufficient room to
write. [The return proofs](DataErasedVarintPublicBytes.lean) recover
the result variant, payload and cursor, including an unchanged cursor
on a failed read. [The composition](DataErasedVarintPublicRoundtrip.lean)
shows that either mode recovers every written `u64` at an arbitrary
offset with arbitrary surrounding bytes. [The probe](DataErasedVarintPublicProbe.lean)
also checks truncated, overflowing and non-minimal inputs.

[The projection theorem](DataErasedTableFailures.lean) compares every
budget and fuel value for a checked entry with valid obligations and
inputs. It preserves the successful result and trace or the exact
resource failure. [The formatter](DataErasedCurrencyLimits.lean) and
[the varint reader and writer](DataErasedVarintLimits.lean) derive
the entry conditions from their public inputs. [The probe](DataErasedFailureProbe.lean)
matched three returns, 453 resource shortfalls and two bounds errors
and rejected one table with a hidden reachable body.

General proof-local bindings, other named patterns and arbitrary
specification functions also remain open.

[The entry theorem](HostCellJoinedProgram.lean) connects that
scheduler to the real ordinary entry at slot 10. It uses the
[engine step](HostCellJoinedStep.lean) until the statistics
constructor. [The main contract](HostCellJoinedMain.lean) excludes a
refusal or stuck intermediate state on every path and checks every
return against the entry's postconditions. [The release](HostCellJoinedRelease.lean)
retains the separate failure of the ordinary package predicate.
The entry theorem still fixes the parent tape, clock and depth.
[The timed proof](HostCellJoinedSchedule.lean) fixes the switch at
32 transitions, bounds every path by 45 and checks the resources
released on both allocation failures.
[The probe](HostCellJoinedProbe.lean) replays the switch on each
allocation combination and rejects changed entry points, signatures,
parser code and clock readings.

[The constructor entry check](HostCellEntryEcho.lean) establishes the
handoff from the original request. [The probe](HostCellEntryProbe.lean)
also requires the ordinary machine to refuse at the same site in
each case. The scheduler's [general entry rule](HostCellEntryGoals.lean)
assumes the frame invariant, local step proofs and task rights.
[The combined rule](HostCellEntrySystem.lean) also proves inventory
conservation along every ordinary prefix and exact task reachability.
[The staged release](HostCellEntryRelease.lean) verifies the Echo setup
with the generic constructor decoder. It checks agreement on the full
task and cell tables before continuing the service proof. Under the
reviewed parent request this gives the same 45-transition bound for
any worker tape and either answer at each wrapper.
[The fuel proof](HostCellEntryExact.lean) establishes the least fuel
of 32 for every allocation oracle. [The bound](HostCellEntryLeast.lean)
also applies to arbitrary searches. Extending a successful search
preserves the node except for an unused suffix of fresh identities.

[The recorder](HostCellEntryScan.lean) stops at the first constructor
or a checked return. It declines allocation instructions. [Replay](HostCellEntryRepeat.lean)
uses just the recorded answers at the requests actually made. The
[extension proof](HostCellEntrySupply.lean) constructs a matching input
for any remaining tape. [The listener check](HostCellEntryListener.lean)
preserves that suffix, the allocation cursor and the unused stock.
With the reviewed missing environment values a checked listen error
returns 1 at tick 27. A checked success transfers at tick 28.
These results say nothing about tapes for which recording failed.

[The observed history](HostCellEntryRecorded.lean) matches its
originating tape. A [replacement](HostCellEntryResume.lean) can
change replies to requests that were never made. When the actual
replies and the remaining tape agree, it reaches the same constructor
with the same control, memory and reserved identities. For the
reviewed Echo listener, [the entry theorem](HostCellEntryStreams.lean)
starts with this replacement in memory. Each scheduler prefix
can finish within the remaining part of the bound of 35, 38 or 45
transitions, according to the allocation oracle. The service tape
can still vary independently.

[The setup proof](HostCellEntryPublishedBytes.lean) allows an arbitrary
suffix on the parent tape. It takes the decoded program through both
allocations, under any allocation oracle. Either refusal terminates
with the original postconditions. [Two grants](HostCellEntryPublication.lean)
reach a single parent with the new tape, the same allocated cells and
next identity 2. This result stops at publication for the changed suffix.
The probe exercised four suffixes under each of four pairs of decisions
and checked all 16 paths with one fewer transition.

[The ordinary path proof](HostCellRelayPath.lean) records only the
requests issued between publication and the first handle copy. Each
replay with the same answers reaches the same control, data, host
world and rights. The unread tape can differ. On the reviewed input
the log contains one accept request returning socket 1.

[The staged result](HostCellRelayStreams.lean) takes every such suffix
through the spawn and the admission of function 14. The call to
function 7 receives exactly the remaining parent tape. The scheduler
can supply any admitted worker replies independently. The bound of
45 transitions, per-task progress and registry counts hold in both
orders. An allocation denial still needs only the three startup
answers.

[The changed-reply proof](HostCellRelaySockets.lean) starts with
the sole parent actually reached after 38 transitions. Its
[scan](HostCellRelayResponse.lean) follows the ordinary instructions
and reads the accept replies from that execution. The result applies
to every tape agreeing on those replies. A short scan or a log that
fails the branch checks leaves the path open.

For a positive reply the [descriptor proof](HostCellRelayDescriptor.lean)
uses the socket in the live store and both registered handles to
verify the launch. The [closure proof](HostCellRelayAccepted.lean)
carries that same socket and the remaining tape into function 7.
The scheduler bound for socket 1 has not been extended to workers
serving other descriptors.

After a negative reply the parent retries. For a checked retry the
[raw step and full interpreter](HostCellRelayRetry.lean) both report
a limit at tick 64. A successful retry reaches site 46. Another
failure reaches site 32. This result concerns the ordinary parent
execution before the copy.

[The scan bound](HostCellRelayScanBound.lean) removes the choice
of search fuel. The initial Core rank plus one suffices whenever
any bound succeeds. A successful path of length `n` first succeeds
at `n + 1`. The [segment proof](HostCellRelayBoundary.lean) follows
the decreasing rank to a stop or the first refused instruction.
The other possible failures are occupied or missing local slots
at entry and a stop whose replies or state fail classification.

[Replay](HostCellRelayScanReplay.lean) preserves the exact sites and
requests on every tape agreeing with the observations. Starting from
[the inspected package](HostCellRelayScanVerdict.lean), scanning the
replacement tape yields the same replies and exact cutoff with the
new unread suffix. The bound does not show that every allowed reply
passes the branch checks.

[The service proof](HostCellRelaySocketWorkers.lean) uses the parent
table published by the constructor and the descriptor handed to
function 7. It applies the task rules for the checked grant and call,
then follows decisions selecting only the worker. The original budget
and unread tape preserve the reached state. The
[registry proof](HostCellRelaySocketLedger.lean) accounts for both
copies of each handle. Every continuing turn preserves the registry,
the saved caller and the cell payload types until worker return.

[The longest prefix](HostCellRelaySocketLimit.lean) exists for every
worker tape and budget. A live refusal gives an invalid dispatch.
A worker returning unit releases both handles and has no next
selection. The remaining parent actions under the original dispatcher
still require socket 1.

[The descriptor-aware scheduler](HostCellRelaySocketMachine.lean)
keeps the scalar, handle and frame checks for each positive socket.
It reads the descriptor from the live parent and captured arguments,
runs the evaluated request and checks the optional task in slot 35.
[The choice table](HostCellRelaySocketChoices.lean) covers the
declined spawn, both launch orders, conversion of either reply and
the parent's tick limit. The service action for a live worker
agrees with the existing continuous worker dispatcher after the
closure call.

[The package theorem](HostCellRelaySocketOrders.lean) requires a
successful scan and validated conversion paths for both replies.
It starts from the published parent's task table and carries the
matching tape into the service. Later parent and worker interleavings
under this dispatcher remain open.

[The budget theorem](HostCellEntryLimits.lean) covers both outcomes
at arbitrary program and evaluator allowances with fixed call depth.
Each bound is necessary. Together they suffice. [The ordinary driver
proof](HostCellEntryPaid.lean) preserves the full execution history
when the program budget covers the last tick of a successful run.
[Echo startup](HostCellEntryStartup.lean) yields cutoffs of 29 and
27 for a checked failure, 32 and 29 for a checked success, in units
of evaluator steps and program ticks respectively.

[Dispatch](HostCellEntryCombined.lean) uses the full ordinary machine
and changes modes only at a decoded constructor. An ordinary execution
keeps its entire history. [One-step obligations](HostCellEntrySingle.lean)
compose for arbitrary streams and reduce to the ordinary generator
when handoff is refused. [Safety](HostCellEntryMixed.lean) includes
the original source postcondition on both kinds of return. The caller
still supplies the local task rules. The proof covers task progress
and leaves task termination as a separate obligation.

[The total rule](HostCellEntryTotal.lean) disallows ordinary limits.
The remaining ticks of each thread have a positive price determined
by its function. [Two local decreases](HostCellEntryCost.lean) follow
from decoding the constructor and its wrapper. [The other actions](HostCellEntryRank.lean)
require separate cost proofs. [Adding the live thread allowances](HostCellEntryDistance.lean)
bounds every interleaving from the actual handoff. Even when the
returned value depends on the schedule, every maximal path reaches
a return satisfying the source contract. This rule does not cover
the step-limited service run.

[The strict check](HostTaskLevels.lean) requires a lower level on
[every call, lock callback and spawn](HostTaskEdges.lean) in the
decoded package. A nonempty [cycle](HostTaskDescent.lean) precludes
success. [The spawn check](HostTaskStrata.lean) also permits equal
levels on calls and lock callbacks. It rechecks the computed levels
against every edge. No cycle through a spawn can pass. Both checks
require declared targets and permission for their effects.

[The allowance proof](HostTaskAllowance.lean) sets the lowest price
to one unit per tick. At the next level, one tick covers a worker's
entire lower-level allowance with a unit left over. A
[fetched spawn](HostTaskNested.lean) in an enclosing source block
selects a checked edge. [Both package theorems](HostTaskStratified.lean)
retain the mixed safety goals and the clock premise for residual actions.

[Frame provenance](HostTaskLevelSource.lean) identifies code in live
and saved frames. It survives [one step](HostTaskLevelStep.lean) and
[execution from entry](HostTaskLevelReach.lean). For continuing
[fetched instructions](HostTaskLevelEarn.lean), this connects an
aligned driver step to the checked edges. [Two counterexamples](HostTaskLevelCuts.lean)
explain why that argument alone cannot cover the full driver. A lock
wait can spend zero ticks. A callback can return to a higher caller
without a forward edge to that caller.

[The stack bound](HostTaskPeak.lean) uses the highest level in the
live frame and every saved caller. A [nonempty run of Core steps](HostTaskPeakCost.lean)
decreases the control rank even for a lock wait. A spawn must supply
[the exact target and its initial control](HostTaskPeakTrace.lean).
The graph now requires both allocation and thread effects at launch.
[Lock resumption](HostTaskReplies.lean) charges only replies allowed
by the actual callback from a valid cell. [Every scheduler step](HostTaskPeakPool.lean)
preserves the origin of the code and spends from this bound.
[The combined theorem](HostTaskPeakFinal.lean) applies from the original
entry when all residual actions have these paths and the mixed safety
goals hold.

[The Echo driver](HostTaskEchoDriver.lean) supplies those paths
for every socket action if the common budget covers both local
budgets. Limits and invalid dispatches still fail the safety goals.
In particular the path theorem alone cannot prove that the Echo
service returns.

[Callback review](HostTaskCallback.lean) checks synchronous calls to
functions that may diverge separately from worker launches. Every lock
body must be total and declare at most allocation. [All active and saved
frames](HostTaskCallbackFrames.lean) satisfy that restriction from a
fresh callback entry. [At a fetched site](HostTaskCallbackReach.lean)
the only possible links are ordinary calls with the same restriction.
This covers arbitrary primitive replies under the raw machine. It
does not prove that a declaration marked total actually terminates.

[Checkpoint search](HostTaskCheckpoint.lean) explores every admitted
scheduler successor. At zero steps a live pool must meet the chosen
invariant. For every bounded table satisfying the invariant, the proof
must supply a new accepted segment of positive length. [Induction on
reachability](HostTaskSustained.lean) then gives a successor or a
checked result after every finite prefix. An unavailable host reply
list leaves the decision open. A fault or blocked pool fails. With
the invariant always false this is exactly the bounded decision.

[An incrementing task](HostTaskRecurring.lean) meets its invariant
again after one step and has no finite completion bound. [The service
rule](HostTaskService.lean) checks a real handoff obtained from
the ordinary entry generator. It carries the source postcondition
through every reachable state, for every allocator and tape.

[The package rule](HostTaskProgram.lean) fixes the remaining driver
and applies to every declared body on admissible arguments meeting
the precondition. The allowance is chosen before either oracle.
[The decoded flag](HostTaskContract.lean) selects the segment rule
for functions that may diverge. Total functions need an additional
completion proof. This theorem is for the mixed driver. Equivalence
to arbitrary rules v2 programs and their Ukehi obligations is open.

[The Echo observer](HostTaskEchoWitness.lean) preserves the original
actions. [Worker exhaustion](HostTaskEchoDiagnosis.lean) needs a live
prefix reaching a spent ordinary cursor. A rejected dispatch alone
does not establish exhaustion. [Retry](HostTaskEchoRetry.lean)
reproduces that prefix with a larger budget. The observer leaves
the original result unchanged and supplies no return proof beyond it.

[The parent extension](HostTaskEchoResume.lean) checks the reached
handles, scalar descriptor copies, clock, history length and cursor.
Both launch replies can advance with a larger budget. On refusal
the parent first closes the old descriptor and then increments the
failure counter. [Each firing](HostTaskEchoFiring.lean) preserves
other tasks. The probe reached the next handle copy at tick 79 after
a grant and 83 after a refusal. Equal copies alone cannot identify
the original descriptor. Its provenance depends on reaching that
frame from the input tape.

[The stronger package rule](HostTaskCoverageTable.lean) requires safety
at every positive depth, every step count and every fuel allowance.
A total declaration also needs a return beyond uniform depth and step
thresholds with at least the original control fuel. A [limited result](HostTaskCoverage.lean)
must be an ordinary interpreter limit in the safety judgment. A
scheduler fault still fails. [The entry obligations](HostTaskCoverageChecks.lean)
allow a purely ordinary derivation, a segment invariant for safety or
a ranked scheduler for completion.

[Declaration transfer](HostTaskCoverageDeclared.lean) preserves the
same meaning for every function and declaration question. The
[Gate proof](HostTaskCoverageGate.lean) recovers the full mixed
function table from the existing Gate byte check. All four bodies
stay in the ordinary interpreter, so no choices made by a residual
scheduler affect this result.

[The Windows check](HostTaskCoverageWindows.lean) starts from the
complete contract route for each set of bytes. It adds the missing
declaration checks. The six definition routes already establish these
facts. Crypto supplies a question for each projection, TLS and the two
array routes prove their examples, and the remaining routes require
the scalar example checker. A route must rule out every specification
or lemma it does not check. The theorem provides a model, then proves
all declarations and the mixed table at every allocation cursor for
every model of the decoded definitions. These entries do not hand off
to the residual driver.

[The probe](HostTaskCoverageWindowsProbe.lean) reads the 15 release
inputs. The task replay checks the extra imports against the contract
tree and stages Transfer's receipts again from its archive. Fourteen
packages pass. Echo requires a separate proof after handoff.

[The second launch](HostTaskEchoIssued.lean) checks both outcomes
after either first reply. The descriptor and worker tape come from
the parent. A new task takes the next free ID and the other live
tasks keep their entries. This result needs the reached frame, the
separation condition and the decoded launch and worker checks. It
does not supply package goals for every possible schedule.

### Scheduler limits and repeated Echo launches

[The failure rule](HostTaskCoverageFault.lean) starts from a real
handoff. If any reachable selection faults, the corresponding call
and package checks fail. [At the original clock](HostTaskCoverageExcluded.lean)
the parent reaches a limit after ten selections on both branches.
The result concerns this driver and this budget.

[The extension rule](HostTaskGrowthEntry.lean) preserves every mixed
path ending outside a limit, including every other fault. The
[accept step](HostTaskGrowthAccept.lean) follows a nonempty ordinary
path from tick 38 to a launch. At tick 64 the descriptor-aware
[drivers](HostTaskGrowthFlow.lean) share one pool. After two launches
the grant-first path stops at 84 with four ticks available. The
refusal-first path stops at 88 with no remaining steps. The [new
check](HostTaskGrowthBudget.lean) requires a real cycle transition to
replace a premature cutoff. [The table theorem](HostTaskGrowthTables.lean)
keeps the same worker roster and shared cells. At 84 it consumes the
second reply. At 88 it retains the exact pool. The next parent turn
hits a genuine limit, so even this longer trace cannot supply the
all-budget scheduler proof.

[Round replay](HostTaskRoundEntry.lean) handles any finite accepted
sequence of parent selections. Each pair supplies a launch decision
and a proposed number of missed accepts. The checker tests the poll
value, clock, host history and fresh task index against the decoded
frame before and after each round. The [accounting rule](HostTaskCycleClock.lean)
requires an unsaturated poll counter. With k prior launches, d denials
and e missed accepts the clock is 57 + 22k + 4d + 10e and the history
has 4 + k + d + e entries. The next free task is 2 + k − d.

The [pool proof](HostTaskRoundRun.lean) retains each earlier worker,
adds exactly one new worker on a grant and leaves every index beyond
the new cursor empty when started from entry. The [counter rule](HostTaskCycleCharge.lean)
permits reuse of an old copied scalar only after checking its other
copy and both ownership slots. A failed check gives no execution
theorem. This result covers the parent selections. It leaves arbitrary
interleaving, poll saturation and the full service invariant open.

### Echo worker turns and the shared counter

[Mixed replay](HostTaskRoundMixed.lean) starts from the decoded entry.
An event either completes one parent round or selects a worker once.
The worker step permits the actual host or lock choice when its
admission is proved. The executable uses the default choice and refuses
to invent a reply. At every cut, the same prefix produces one table.
Each granted worker has a live continuation or its original returned
value. [Completed rows](HostTaskRoundRetain.lean) survive subsequent
events and cannot be selected again. These worker turns exclude spawn
and join. A worker can run between two parent rounds in this replay.

[Initialization](HostTaskRoundCounterStart.lean) checks the actual
zero operand of the atomic constructor and the seven setup selections.
[Counter accounting](HostTaskRoundBill.lean) then applies to every
running scheduler suffix, including interruptions within a parent
round. The log records the selected task and dispatched action at
each step. Each atomic operation adds one to cell 2 modulo 2^64.
At any cut of a successful mixed replay the count equals the number
of launch denials plus the worker atomic operations, modulo 2^64.
The theorem counts actual operations. It makes no assumption that
every granted worker has already run or will eventually finish.

The Windows Echo probes check six worker selections after three
launch attempts and a separate mixed schedule with 15 cuts. They
also test wraparound, a nonzero constructor and missing or mistyped
cells. These results do not establish progress or fault freedom for
all schedules, resource limits or host inputs.

### Echo interruptions and lock execution

For the original driver the [issuer proof](HostTaskRoundIssuer.lean)
follows every running suffix after the initial handoff and setup.
Workers may interrupt a parent round at any selection. Every issued
worker can be traced to a grant by task 1. The grant starts slot 14
with the captured socket, mutex 1 and atomic 2. Each live worker
retains its mutex marker, cannot grant or join and keeps its index
after return. The [interruption probe](HostTaskRoundSuffixProbe.lean)
selects both workers within three interrupted rounds.

[Worker provisioning](HostTaskRoundProvision.lean) gives the worker
its own step and depth limits. It checks the socket entry and runs
the closure call with the original host tape. The previous 64-step
worker path stops when the first read yields a byte. With 106 steps
and four frames, the same input reaches the callback, adds to the
counter and returns. [Lock selection](HostTaskRoundLockPay.lean)
reads the current payload and invokes the decoded callback to obtain
the replacement value and the actual number of ticks.

[The statistics theorem](HostTaskRoundLockRelease.lean) starts at
the first constructor and applies to any running continuation of
this driver. Received and sent counts never decrease. Both fit in
64 bits and sent never exceeds received. Every update records the
selected thread and the actual callback evidence. No fault can arise
from the checked lock on a valid first cell. A missing action,
invalid handle or insufficient budget can still prevent completion.
The original issuer theorem and the provisioned lock theorem have
different driver premises.

### Echo declaration transcript and scheduler progress

[The combined table](HostMixedWindows.lean) retains all 14 ordinary
package results and admits the Echo declaration transcript. Echo has
four specification questions and 40 example questions. Six questions
require refinements, so the earlier scalar table cannot cover this
packet. The [remaining entry](HostMixedEcho.lean) is slot 10 at all
positive depths, clocks, fuels, observation functions, worlds, inputs
and allocation cursors. Slots 7 and 14 still execute as scheduled
calls. They have no ordinary invocation with admissible arguments.
The transcript supplies the declaration part of the goal. The
all-budget execution obligation remains open.

[The four-step setup](HostTaskRoundInstall.lean) checks the actual
constructors for the first mutex and the zero atomic word. From a
successful setup, the [combined invariant](HostTaskRoundJoint.lean)
retains issued workers, mutex statistics and atomic counts on every
running suffix. It works with both the original and separately
budgeted workers. [The lock identity proof](HostTaskIdentityLock.lean)
follows the real slot through the closure call and every selection.
Every reachable lock dispatch addresses cell 1.

For the separately budgeted worker, [the entry theorem](HostTaskRoundAligned.lean)
shows that every reachable running state has a successor, including
the four forced steps. A fault is reachable exactly when a live task
after setup reports the same fault. This proves absence of deadlock
for those handoffs. It does not imply termination or fault freedom.
With one byte of input, [the worker control](HostTaskRoundWorkerCut.lean)
finds a real invalid dispatch at worker tick 1 with the 64-step
allowance. Every family using that residual driver for the checked
300-step parent request fails the package judgment. Increasing the
worker allowance admits this input without settling other traces.

### Echo startup and the first exhausted constructor

[The initial call](HostMixedStart.lean) from slot 10 to slot 8
determines two frames. [The entry reduction](HostMixedBudget.lean)
checks the generated continuation, including both stores. For every
observation function, world, allocation cursor and input, an entry
with positive depth and at most one unit of depth, steps or fuel is
already covered by the ordinary rules. The remaining entry requires
at least two units of each resource.

[The checked parent driver](HostTaskClockParent.lean) distinguishes
an expired constructor from an invalid action. It checks the option
branch at the requested budget, including the return on allocation
refusal. A diagnostic replay with a longer clock cannot provide a
successful action. [Every parent next action](HostTaskClockBound.lean)
leaves a successor within the step bound.

[The cut at tick 29](HostTaskClockCut.lean) follows the mutex creation
at tick 28. The publication needs one more tick. The old driver reports
an invalid action and the checked driver reports a limit. Both reach
a scheduler fault. [The same release bytes](HostTaskRoundClockBridge.lean)
therefore refute the reduced entry obligation for every family with
either behavior. The independent worker budget cannot repair this
parent failure. The all-budget proof is open.

### Echo scheduler suffixes

[The listener proof](HostTaskClockListener.lean) separates all step
allowances on one observed tape with depth three, fuel 64 and every
allocation granted. [Through 28 ticks](HostTaskClockWindow.lean)
the byte dispatch returns an ordinary limit. At 29 the parent must
make progress in the one-cell pool. [From 30 ticks](HostTaskClockPositive.lean)
the same two selections are forced for every residual driver. They
publish the same option, consume one allocation answer and leave
the same pool. [The suffix obligation](HostTaskClockSuffix.lean)
requires progress and absence of faults from the appropriate pool.
The package equivalence retains every other input and oracle.

[The reviewed setup](HostMixedCertificate.lean) separately considers
all oracles at the original clock with the inspected driver. Both
allocation denials end in exit 2. Granting both requires progress
and freedom from faults in every state reached after construction.
The executable check refused four constructor edits and reproduced
two limits after three more selections.

[Worker 2](HostTaskRoundStopped.lean) reaches a source step abort at
tick 64 on the one-byte request. [Replaying the prefix](HostTaskWorkerReplay.lean)
at depth three with 65 steps preserves the memory and executes one
more charged operation. The original scheduler fault still rules
out certification. A lock refusal with time left fails this test.

### Echo entry and service allowances

[The transcript reduction](HostMixedSelected.lean) covers the
inspected parent using the separately budgeted worker. It asks for
absence of reported faults after successful setup, the scheduler
duties of matching listener transcripts and the remaining unrecorded
inputs. A failed listen and an ordinary limit before handoff require
no scheduler continuation.

[The checked setup](HostTaskClockSetup.lean) takes the actual
host request. For a successful setup [the clock classification](HostTaskClockChoices.lean)
fixes the result before the first spawn. Through tick 28 the ordinary
interpreter returns a limit. From 29 through 56 the scheduler is
forced to report a limit fault. From 57 it takes seven selections to
reach the same launch state. [The launch proof](HostMixedVerdict.lean)
uses the checked entrants to rule out deadlock on the suffix.
Explicit fault exclusion remains necessary.

[The spawn check](HostTaskClockSpawn.lean) charges five ticks on
both parent continuations for every possible task identifier. It
also proves that the launch instructions can be replayed at the
requested allowance when the stack depth matches the recorded one.
The first launch needs 62 ticks. A second observed launch needs 84.
Both overlong calls stop before allocating a new task.

[An explicit service allowance](HostTaskClockProvision.lean) may
extend the deadline at handoff. It retains the original tick count,
control, host memory and tape. This is a different driver from the
one that faults in the 29 through 56 window. The ordinary scan still
uses the entry allowance. For the fixed grant input,
[the package rule](HostTaskClockAllocation.lean) takes a service
minimum of at least 57 and uses the larger of that minimum and the
entry ceiling. It requires fault exclusion at every such ceiling,
including failures of the first spawn, and the original obligations
on all other inputs. It establishes no successful minimum by itself.

### Echo worker delivery and service clocks

[Delivery](HostTaskClockDelivery.lean) checks the actual offer, the
return of task 2 to the parent and the worker's argument conversion.
[The first two turns](HostTaskClockFork.lean) can occur in either
order and lead to the same table. The parent has spent 64 ticks, the
worker one. [The result](HostTaskClockReply.lean) moves into slot 37
and [the shared handles](HostTaskClockHandles.lean) survive on both
sides. This does not force the scheduler to select each task once.

With the caller's clock, [the exact split](HostTaskClockBranches.lean)
accepts the ordinary limit through 28. For a prepared delivery, clocks
29 through 63 admit a scheduler fault. At 64 or more the remaining
conditions are safety after refusal, after parent conversion first
and after worker entry first. Each quantifies over every continuation.

[A separate service](HostTaskClockRenew.lean) may instead use the
larger of a minimum and the live task's ticks plus a positive slice.
It preserves the current state, allocation oracle and worker budget.
[Entry](HostTaskClockRenewEntry.lean) still uses the caller's clock.
For a checked setup, accepted entrants and a minimum of at least 57,
[one launch check](HostTaskClockRenewListener.lean) suffices for
all entry clocks. With a slice of at least five ticks a prepared
delivery has [the same three duties](HostTaskClockRenewFork.lean).
Neither a service limit nor an invalid selection by the dispatcher
counts as success.

[The family](HostMixedFamilies.lean) fixes an allocation policy
before observing the tape. The policy sees the input with the step
count set to zero, so varying this count does not select a different
oracle. [Installation](HostMixedInstalled.lean) uses classical equality
of observations. The service itself is executable. The
[package theorem](HostMixedDispatch.lean) retains the launch check
on every setup without a prepared delivery and preserves uncovered
inputs, including other allocation choices. For instance, the fixed
service rejects a launch starting at allocation cursor 17 even
though setup succeeds at that cursor.

### Ordered service questions

[The service table](HostMixedOrdered.lean) retains the original
index of each body, including an empty row when the body has no
questions. It also records specification, lemma and example groups.
For gate, files, crypto, TLS and Echo, a successful release supplies
one table for every interpretation satisfying the definitions.
[The TLS proof](HostMixedTlsTable.lean) covers all five bodies and
20 examples. The comparison checks generated Lean questions. Rust
generation, production evidence and Echo's outstanding scheduler
condition remain separate obligations.

### Allocation cursors at the scheduler boundary

Use [the relative driver](HostMixedZero.lean) to run a service
written for a zero initial allocation cursor. At origin `k` the
local answer at index `i` is the actual oracle's answer at `k+i`.
The driver restores `k` on every task state returned to the scheduler.
It rejects a cursor below the origin. The unshifted service still
serves as a control for the original invalid offer.

[Entry evaluation](HostMixedCursorScan.lean) commutes with this
translation. Ordinary results retain their value, choices and
translated memory history. Faults keep the same site and tick count.
[The scheduler relation](HostMixedReach.lean) preserves and reflects
steps, blocked states, faults and exits, including worker births.
[The certificate reduction](HostMixedCursorCertificate.lean) therefore
needs only the zero initial cursor. It holds for every observation
function, tape, input and allocation stream, including requests outside
the selected listener transcripts. The existential version constructs
a driver for arbitrary initial cursors from a driver at zero.

[The single-parent replay](HostMixedDeterministic.lean) follows
deterministic steps and cell publications up to the chosen bound.
It stops before a choice such as a spawn. Return discharges the
scheduler duty and a fault refutes it. Every live result still needs
progress and fault exclusion for all continuations. The
[pending cases](HostMixedPending.lean) keep the other oracle answers,
the admitted service suffixes and the unmatched inputs.

### Ordered Ukehi identifiers

[Identifier checking](HostMixedCorrespondence.lean) uses the same
Core bytes as the five service releases. The scheduler stages each
`.ukehi` inventory with its Core and compares both again after replay.
For a release passing the additional checks, every identifier in
the observed sequence is unique and names a valid generated claim
at that position for every interpretation following the definitions.
The proof keeps empty bodies, checks owner and class, and numbers
occurrences within each item by site and class. The supported subset
excludes lemma duties and unrecognized refinements. Printed text,
the inventory reader and the binding of production evidence to the
release still require independent checks.

### The next listener copy

[The denial check](HostTaskClockDeny.lean) reads the parent
continuation with no task ID. After conversion at tick 64 the
parent closes the socket and increments the failure count by tick
69. [The next copy](HostTaskClockDenyResult.lean) needs tick 83.
With this checked denial path, every caller clock from 29 to 82
admits a scheduler fault on the fixed service when the service
uses the caller's own clock.

[An admitted parent](HostTaskClockAdmitted.lean) can run again
before the worker gets a turn. It reaches the next copy at 79.
For a renewable service with a slice of at least five and both paths
checked, [the clock requirement](HostTaskClockAdmittedBudget.lean)
is one of the following.

* A minimum of at least 83.
* A minimum of at least 79 and a slice of at least 14.
* A slice of at least 15.

These bounds pay for the two parent paths. The proof retains the
later denial continuation and all schedules after either first move
on admission. A slice of 14 with a minimum of 57 fails if the parent
is chosen twice after the first grant.

[Allocation alternatives](HostMixedForkPoint.lean) only require
new checks at reachable first differences. Compare the two oracles
at the actual wrapper cursor on the common prefix. For a lone
listener, [the opposite answer](HostMixedComplement.lean) sometimes
leads immediately to return. [The combined rule](HostMixedRefusal.lean)
keeps all other outcomes, including faults, uncovered listener
setups and other inputs. This still leaves universal continuation
safety open.

### Startup limits and outstanding tasks

[The prefix interpreter](HostMixedPrefixCut.lean) separates
permanent depth exhaustion from an unfinished recording.
[The entry proof](HostMixedPrefixCases.lean) transfers the limit
across allocation oracles, cursors and step allowances. [A check
at the caller's fuel](HostMixedPrefixAdaptive.lean) keeps the
unrecognized cases open. [The reply log](HostMixedPrefixReplies.lean)
only constrains queries actually consumed. The terminal guard
therefore covers every suffix of the recorded input.

[The task rule](HostMixedLocalLaunch.lean) starts with the launch
frame, the mutex and the atomic cell. A task specification with
closed transition rules that excludes the raw constructor handles
supplies both progress and absence of new allocation queries at
every reached state. [The receipt theorem](HostMixedLocalReceipt.lean)
uses these local obligations on the renewed driver. It retains
the missing setups and unmatched inputs. Constructing that
specification for every launch remains open.

[The first spawn](HostMixedLocalFork.lean) allows separate task
specifications for the two actual replies. When admitted, the
new task has identifier two. [The scheduler proof](HostMixedLocalBranches.lean)
rules out a new allocation query at the offer. [The admission
rule](HostMixedLocalActivated.lean) extends an invariant for the
converted listener and activated worker to include both entry
frames, in either order. [The refusal proof](HostMixedLocalRejected.lean)
checks all three forced transitions up to the next copy. The
[retry rule](HostMixedLocalRenew.lean) starts its invariant there
with the original mutex and a counter of one. [The receipt
rule](HostMixedLocalResume.lean) retains the full continuation
obligation if any preparation or budget check fails. The task
specifications still have to be supplied.

[The port reader](HostMixedReaderEntry.lean) transfers the
standalone totality proof to the saved listener frame at parent
depth three or greater. This covers arbitrary admitted host
replies, including rejected environment reads. A short clock
gives the original limit. Otherwise [the remaining obligation](HostMixedReaderListener.lean)
uses the actual U16 result, world, tape and caller continuation.
Depth two retains the earlier entry check.

[Both readers](HostMixedReaderBoth.lean) use the two independent
environment replies. At depth three or greater, under the paired
layout check, their continuations pass the actual port and limit to
the listener at PC 4. [Listener preparation](HostMixedReaderPrepared.lean)
also checks the loopback operation and obtains the signed result
from the next reply. [The receipt rule](HostMixedReaderReady.lean)
retains the residual runtime and scheduler duties.

[The listener decision](HostMixedListenCases.lean) proves that a
negative descriptor returns U8 one after the diagnostic, subject
to the original clock limits. A funded nonnegative descriptor
runs the zeroed Stats constructor and hands off to the scheduler.
[The first turn](HostMixedListenIssued.lean) installs mutex one.
[The second turn](HostMixedWrapResult.lean) consumes the next
allocation response, clears the raw handle and stores the optional
shared handle, including on refusal. [The strengthened receipt
rule](HostMixedWrapReady.lean) requires safety from this state
whenever both turns are funded. A budget exhausted by the first
turn retains its one-turn obligation. [Depth two](HostMixedShallowWrapReady.lean)
now uses the same table after checking the reader and Stats call
frames with one fewer slot. [The depth cuts](HostMixedShallowCut.lean)
identify the failing instruction in either reader.

[The option check](HostCellOptionCheck.lean) gives necessary and
sufficient clocks for both paths through each switch, including
the atomic refusal's drop and the grant's zero-tick block pop.
[The listener](HostCellOptionListener.lean) cannot mistake a switch
for an accept or a shared copy even when the clocks coincide.
[The renewed service](HostCellOptionClock.lean) takes the funded
branch with any slice of at least three. For a depth-three caller
with empty observation, [the receipt rule](HostMixedWrapService.lean)
eliminates the first refusal with status two when the caller can
publish the option. A grant leaves the table at the counter
constructor. [The counter turns](HostMixedCounterReady.lean)
preserve the mutex and register the zero word in cell two.
[The renewable rule](HostMixedCounterTwice.lean) chooses the
caller's second answer exactly when its publication tick fits.
Otherwise the service answers at the active cursor, which may
differ from the service request's starting cursor. Refusal drops
the mutex and returns status two. Only two grants require a
continuation at PC 17. [The short caller](HostMixedWrapRenewReady.lean)
also reaches both choices when only the first constructor fits.
[The installed receipt rule](HostMixedCounterCertificate.lean)
reduces all such handoffs to the [same table](HostMixedCounterTableEq.lean)
under exactly two grants. This parent has the real host state,
the next allocation cursor advanced by two, both shared handles,
the two cells and no other tasks. Each choice uses the active
cursor and the caller's policy if its tick fits. The service
policy supplies the remaining choices. Other driver selections,
fallback and later schedules remain explicit.

[The capacity setup](HostMixedCapacityReady.lean) starts at that
parent. Zero selects a sentinel in six ticks. Positive limits use
the current task and take seven ticks. Both paths preserve the
host state and handles and establish the poll at the loop header.
The [probe](HostMixedCapacityProbe.lean) checks the installed
drivers separately. With nonempty configuration replies, the
parent can arrive after tick 38. The fixed-clock model reported
a limit there in six cases. The configured model reached the
first shared copy on all seven inputs.

[The minimum-cost proof](HostMixedListenMinimum.lean) derives a
lower bound from successful executions of both readers and the
statistics constructor. Their costs are at least eight, eight
and three ticks. Main pays another nine, so both grants reach
PC 17 at tick 38 or later. [The service selection proof](HostCellOptionDispatch.lean)
excludes accidental listener dispatch at the two option switches
and the constructor sites.

[The configured receipt rule](HostMixedCapacityConfigured.lean)
uses that lower bound and a service slice of at least seven ticks.
It applies at the empty observation on every reply tape and every
caller depth of at least three. The driver rebases the allocation
cursor. Each refusal exits with status two. With both grants, the
listener takes a separate current-task turn only at a positive
limit. [Each failed accept](HostMixedCapacityRetry.lean) advances
the clock, consumes one reply and keeps the cell table.
[The reachable-state proof](HostMixedCapacitySafe.lean) works even
when every accept is retried. The remaining duties cover a missed
read or launch in the underlying service, both fork outcomes,
depth two and the other observations. A successful launch alone
does not establish safety after the fork.

[The two-frame proof](HostMixedShallowSix.lean) uses the same
allocation decisions with the smaller call stack and the original
frame test. [Capacity and retries](HostMixedShallowRoutes.lean)
then reach the same obligations on the trimmed parent. The
[resuming service](HostMixedCapacityResumed.lean) packages both
depths at the empty observation. It handles the parent response
after a fork and checks an initial worker call when the underlying
driver would reject it. An active option switch, allocation or
publication never invokes those handlers. At site 55 the
[decoded response](HostCellOptionResumed.lean) takes four ticks
and preserves the host state when the resume check succeeds.

[The read cutoff](HostTaskVariableCutoff.lean) compares all
budgets at fixed depth. A renewable slice of 48 covers the
discovery bound. Beyond that threshold [retry and fork duties](HostMixedCapacityBudget.lean)
are unchanged for fixed final and fallback drivers. A read can
still fail its path or source checks. The service still owes those
fallback actions, the two successor schedules and the obligations
at other observations.

[The zero-cap transfer](HostMixedCapacityUncapped.lean) lifts
a checked loop read back to PC 17. Seven discovery positions and
six ticks precede the header, without consuming a host reply.
[The two-frame receipt](HostMixedShallowResidual.lean) retains
the original frame test at this boundary.

[The scheduler rule](HostMixedCapacityOutcomes.lean) uses the
single-parent table and its unused next task identifier through
every retry. At a slice of at least 48 it reduces scheduler safety
to fallback actions and the first turns after a fork. A refusal
leaves only the parent. With a grant, at least one job must be able
to proceed and every possible transition of each job must be safe.
[For local steps](HostMixedFirstTogether.lean), selecting each
job once in either order gives the same table. This still leaves
the schedules that select one job repeatedly.

[The local turn theorem](HostTaskLocalPrefix.lean) covers these
schedules when the parent can take an unconditional local step.
For a live task whose identifier is below the next free identifier,
safety and progress on all finite prefixes are equivalent before
and after that step. [The simulation](HostTaskLocalFire.lean)
uses every firing rule, including faulting locks, fresh spawns and
joins. It requires no fairness assumption.

[Polling](HostMixedPollingAll.lean) reduces the two-grant setup
to socket launches for a slice of at least 19 under the checked
listener layout and prefix bounds. [An all-error tape](HostMixedPollingClosed.lean)
needs only 16. [The return rule](HostTaskReplyReady.lean)
checks the actual option handler with a four-tick allowance.
[The first fork](HostMixedFirstHeaders.lean) starts with a
successful send, the checked return and close paths, one parent
and a typed counter. The refusal state keeps the close effect
and updated atomic word with the sole parent at the header.
On grant the safety-equivalent state takes the parent's local
step first, leaving the child live. This does not imply that the
scheduler eventually selects the parent.
These are the two remaining pool safety tests for that offer. The
theorem still requires the launch guards and safety after each
return, including further accepts while workers are live.

[The integrated listener proof](HostMixedPollingCertificate.lean)
uses the verified receipt, the resuming policy, a slice of at least
19 and a worker budget with positive steps and at least two frames.
The [single rule](HostMixedPollingDuties.lean) covers both the
two-frame reader with its extra guard and the deeper reader.
[The successful send](HostMixedPollingSent.lean) follows from the
reached state and checked layout after any finite retry prefix.
[Replaying the responses](HostMixedPollingTrace.lean) determines
one pair of actual results, including the old atomic value and the
rejoined parent. [The remaining tests](HostMixedPollingReturns.lean)
start at the corresponding two pools. They still require safety for
all later scheduling. The policy retains the original duties at
other observation functions.

[Subsequent polls](HostMixedPollingArrivalCount.lean) keep the
actual unsigned count and the optional error record left by a
declined fork. An admitted accept advances the count up to the
unsigned maximum. [The stop check](HostMixedPollingBoundary.lean)
succeeds exactly at a positive limit no greater than that count.
[The next send](HostMixedPollingSendCount.lean) uses the recorded
free slots. [The recurring round](HostMixedPollingRecurring.lean)
runs the parent dispatch again with an earlier launch reply in
the frame. A retry keeps the count and a successful accept reaches
the next fork. [The two replies](HostMixedPollingTraceCount.lean)
from the first launch supply the corresponding states even after
a finite retry prefix.

At a reached positive limit [the exit](HostMixedPollingExit.lean)
takes seven ticks to get to the close call. [Its arguments](HostMixedPollingReadyClose.lean)
come from that frame, assuming a writable result slot and the
checked close site.

[The next turn](HostMixedShutdownChoiceAt.lean) uses the actual
count and the checked [shutdown source](HostMixedShutdownDecode.lean).
The [restored state](HostMixedPollingLateSlotsDispatch.lean)
retains every slot from 44 onward. When a positive limit is met,
[the close](HostMixedShutdownDispatch.lean) takes eleven ticks
through the entry to the first worker poll. It consumes one tape
entry and [excludes an accept](HostMixedShutdownExclusive.lean)
at the same budget. Otherwise the parent retries or reaches
another fork. [For both initial replies](HostMixedShutdownAdvance.lean)
the next local turn can precede the worker without assuming
fairness. The proof still requires safety in the resulting pools,
including the worker wait.

[The wait round](HostMixedShutdownRound.lean) reads the atomic
counter and compares it with the admitted count. A low reading
leads to the park request. A retry needs an actual notification
or cancellation. [A sole parent](HostMixedShutdownSolo.lean) with
a completed counter has exactly three forced scheduler steps to
return zero from the poll. This [discharges the refusal](HostMixedShutdownRefused.lean)
at limit one. [The first launch reduction](HostMixedShutdownLater.lean)
applies after any finite retry prefix with the initial slot and
time invariants.

[Later forks](HostMixedPollingScheduled.lean) allow arbitrary
finite delays by other tasks, including delays before a refusal
increments the shared counter. The remaining premises include
safety during those delays, a valid counter at each atomic
operation and safety in the resulting pools. No wake or fairness
assumption is implicit.

[The certificate](HostMixedShutdownCertificate.lean) carries the
two reader depths through the first replies and the next parent
turn. [The counter law](HostMixedPollingPoolPreserve.lean) keeps
the shared word valid through all running steps of the installed
driver. [Later work](HostMixedPollingWork.lean) uses that law to
check delayed operations. Safety after a complete count requires
only safety during worker delays before the read. At a short
count the plain pool still has a safety obligation at PC 72.

[Plain dispatch](HostMixedShutdownPlain.lean) delegates PC 72
to the base machine. A limit fault there refutes ordinary pool
safety. All six short reads in [the probe](HostMixedShutdownRoundProbe.lean)
took that fault with slices 19 and 2,000. The cooperative sleep
and wake checks use separate transitions. Those checks do not
prove that the ordinary task pool can park.

[The joint scheduler](HostMixedShutdownJoint.lean) selects the
cooperative park or wake transition at PC 72 and computes the
allowance from the current listener. A parked parent cannot run
without a wake. [The replay](HostMixedShutdownJointReplay.lean)
checks each event and counts the actual wrapping increments.
[Delivery](HostMixedShutdownJointDelivery.lean) includes the
notification and retry when the replay reaches the worker bound
or the parent becomes active. [A sufficient read](HostMixedShutdownJointSufficient.lean)
allows worker turns on both sides of the comparison.

[The finite check](HostMixedShutdownJointExact.lean) accepts
exactly when every successful prefix is shorter than the bound
and ends in a state with the required responses and either a
return or an enabled transition. [Every maximal continuation](HostMixedShutdownJointMaximal.lean)
then has a checked zero return. [The receipt theorem](HostMixedShutdownJointPublished.lean)
binds that result to the released program when the receipt,
handoff and finite check all succeed.

On the one-byte input at limit one, [the joint probe](HostMixedShutdownJointProbe.lean)
closes the parked tree at depth eight and the entire handoff at
depth 22. [The 21-turn witness](HostMixedShutdownJointSharp.lean)
rules out a smaller handoff depth. This covers the selected
clock and tape. Unbounded listeners, arbitrary worker inputs
and the relation to the general Core task rules remain open.

[Prefix inspection](HostMixedShutdownJointBefore.lean) checks
readiness without requiring the listener to terminate. It accepts
at every depth exactly when every finite replay ends ready.
[Finite completion](HostMixedShutdownJointDepth.lean) additionally
requires the absence of infinite schedules. On any infinite run
from the handoff, the first `n * (worker.steps + 1)` turns include
at least `n` listener turns.

[Bounded response](HostMixedShutdownJointWindow.lean) needs only
the remaining worker allowance plus one level of inspection at a
parked listener. It gives a successful continuation with a wake
within that many turns. Every maximal or sufficiently long
continuation delivers a notification, including [each infinite
schedule](HostMixedShutdownJointProgress.lean). The [receipt
theorem](HostMixedShutdownJointResponse.lean) requires the checked
handoff, a successful replay to that wait and the local inspection.
The bound measures successful turns, excluding elapsed wall time.

[Generated service goals](HostFlowDynamicGenerated.lean) start
from the Core bytes alone. The check decodes the program, regenerates
the packet, checks the internal call laws and computes the remaining
task entries. Given validity of every public claim for every model
of the program equations, an empty list gives the source transcript
certificate for every driver. Neither an observer nor a receipt is
an input to this implication. [A separate theorem](HostFlowDynamicGeneratedReceipt.lean)
obtains that validity from matching checked evidence.

[The corpus check](HostFlowDynamicGeneratedProbe.lean) found 847 public
claims, five internal call laws and 74 bodies. Fourteen packages had
no remaining entry. Echo retained only the parent at slot 10. The
inspection can reject a program. Its success alone does not prove
the public claims or cover arbitrary rules version 2 programs.

[The raw projection](HostMixedShutdownJointBoundary.lean)
covers the same ordinary task firings up to the first cooperative
action. With all joint prefixes ready and an active listener, raw
safety is equivalent to two further conditions along ordinary
prefixes. No worker notification may be enabled and any state
enabling a park must be raw-safe. [The negative control](HostMixedShutdownJointRawProbe.lean)
reaches a notification after nine parent selections and three
worker selections, before any park. [This refutes](HostMixedShutdownJointRejected.lean)
the raw certificate for that policy under its receipt hypotheses.
It concerns the modeled dispatcher.

[The shutdown bound](HostMixedShutdownDrainReached.lean) counts
remaining worker turns, the listener phase and stored wake credit.
Under its layout, counter, clock and handoff hypotheses, successful
schedules cannot run forever in the drain. [Before shutdown](HostMixedShutdownDrainLimit.lean)
it suffices to bound listener selections on replays outside that
region. [A decreasing rank](HostMixedShutdownDrainBudget.lean)
gives an explicit inspection depth of `n + 5 * (n * worker.steps) + 11`
for `n = rank v + 1`, assuming a slice of at least four and the
checked duration layout and entry. A rank for the general listener
and universal readiness still require proof.

[The checked worker return](HostWorkerSharedChecked.lean)
also checks the status copy and comparison declarations at slots
12 and 13. This [establishes the store type](HostWorkerSharedStopped.lean)
for any first nonpositive receive in the checked prefix.
With the original two handles, at least two frames, and the
required ticks, the continuous driver returns at tick 27 for
waiter zero. With waiter one it posts at tick 24 and finishes
at tick 28. [Notification](HostWorkerSharedNotify.lean)
requires selection of the corresponding live worker with parent
ID one. The cooperative step retires just that worker, preserves
the other task slots and applies the unpark operation. Scheduling
the selection and consuming the wake are separate duties.

[Independent replay](HostFlowDynamicIndependent.lean) reads
the Core bytes, profile, base and ordered witness files. It checks
one canonical certificate for each regenerated public claim and
the internal call laws. From that successful check it derives
validity in every model and the exact remaining task entries.
An empty list gives the source transcript certificate for every
driver. For Echo the remaining entry is the parent at slot 10.

This establishes the regenerated propositions without consulting
the observer. It does not authenticate the names, digests or the
archive. [The transfer theorem](HostFlowDynamicPortable.lean)
shows that a table accepted by the existing release checks passes
the same source replay whenever task discovery succeeds. Retain
the separate archive and signature checks.

[The listener horizon](HostMixedShutdownPassagePlan.lean)
checks whether the cap is reached within a given number of
polls. A failed accept consumes one reply. For a successful
accept it checks both next positions, including the close
consumed by a refusal. [After setup](HostMixedShutdownPassagePublished.lean),
a passing horizon of `n` polls bounds the listener selections
before shutdown by `5*n + 2`. This uses the checked source,
successful publications, a slice of at least 14 and an uncancelled
listener. [At a recurrent header](HostMixedShutdownPassageHeader.lean)
the bound is `5*n + 1` and prior worker turns are accounted for.
The resulting depth suffices to decide readiness. The bound
alone cannot exclude an earlier deadlock or a failed check.

[The adjusted task driver](HostMixedShutdownJointInterrupt.lean)
handles a checked worker notification. At a listener park it
admits both valid replies. [Simulation](HostMixedShutdownJointInterruptReplay.lean)
projects the cooperative turns to actual task firings. A blocked
park can leave the task table unchanged. [The race theorem](HostMixedShutdownJointInterruptRace.lean)
accounts for cancellation before or after a notification. The
trace checker projects a successful zero return to the source
task machine for this driver.

[The source theorem](HostMixedShutdownJointInterruptSource.lean)
retains the existing transcript judgment. It requires the verified
receipt, startup checks, a caller invariant covering all prefixes
and restart after either park reply, plus the remaining observation
functions. The policy is an overapproximation for safety. The
selected traces do not establish the invariant for every caller.

[Recurring accept replies](HostMixedShutdownPassageRecurring.lean)
give a finite poll horizon at every positive cap within the
counter range. This allows arbitrarily long gaps. At a reached
header under the source and pool hypotheses, [an infinite
schedule](HostMixedShutdownPassageSilent.lean) implies some suffix
on which every candidate accept fails.

[The indexed scan](HostMixedShutdownPassageFast.lean) gives a
sufficient test using the first `2*n` replies. It counts failures
even at positions skipped by a close. If the initial count plus
`n` covers the cap plus those failures, both grant and refusal
paths fit the horizon. Failure of this conservative test leaves
the precise branching check available.

[Two successive worker selections](HostWorkerSharedTwoTurns.lean)
after a nonpositive first receive increment the shared 64-bit
counter modulo its width and retire the selected task. The proof
starts at checked bytes and preserves every other cell and task.
It assumes a live child at the cut and a valid counter cell.

[Interruptible shutdown](HostMixedShutdownJointRestartSource.lean)
now needs readiness of the original handoff and a drain invariant
at the first park on each path. The [restart proof](HostMixedShutdownJointRestartSafe.lean)
carries that invariant across either reply, including cancellation.
[Replay](HostMixedShutdownJointRestartReplay.lean) preserves safety
and accounts for worker notifications. Establishing the first
park invariant and readiness for every input, and covering the
other host observations, remain separate obligations.

[The semantic partition](HostFlowDynamicSelected.lean) works for
any accepted list of task entries. Once the public claims hold,
the package conclusion is equivalent to runtime validity for
just those entries. Each body outside the list is proved directly
from the checked groups. The task rows retain their resource and
termination clauses. They need no particular ranking method.

For the listener, [the zero-cursor theorem](HostFlowDynamicZero.lean)
and [the restart rule](HostMixedShutdownJointRestartCore.lean)
apply to the generated goals or directly to witness bytes. The
only program checks beyond discovery are the entry and startup
checks for the zero-cursor reduction, plus the layout and worker
checks for restarts. The outstanding runtime duties still include
arbitrary host tapes and observations.

[Publication](HostMixedShutdownPublicationDecode.lean) recovers
the listener descriptor, capacity and constructor actions from
the actual dispatch. Both allocation refusals terminate. For an
[infinite replay](HostMixedShutdownPublicationInfinite.lean),
both grants are necessary. Either the capacity is zero or there
is a suffix with no successful accepts.

[The first park](HostMixedShutdownPassageFrontierPublished.lean)
now follows from checked source and a granted launch. At zero
capacity it needs 19 ticks after publication, which a slice of
at least 19 supplies. No fairness or finite horizon is required.
[The runtime proof](HostMixedShutdownPassageFrontierRuntime.lean)
retains readiness after each granted launch. Ordinary scheduler
projection still needs its own boundary condition.

[Host observation transport](HostMixedObservation.lean) checks that
no declared host operation has a deterministic output window. For
such programs, every admitted reply at a checked call stays valid
under any observation function. This preserves the ordinary result,
the whole effect history and the constructor handoff.

[One reference driver](HostMixedObservationSource.lean) now suffices
for the entire observation family. Its normalized form projects
the reply tape at each dispatch. For the original Echo driver,
[the remaining local condition](HostMixedObservationFrontier.lean)
requires continuations from projected tapes to keep projected tapes.
The granted launch readiness obligation still applies.

[Mutually recursive specifications](DataRankedPhase.lean) can
forward a measured argument unchanged to an earlier phase at the
same level. A strictly smaller argument lets the phase reset.
[Inference](DataRankedPhaseInfer.lean) finds the least phases for
the supplied levels, parameter choices and scan depth whenever
a phase assignment works. It does not choose those parameters.

[The source theorem](HostFlowDynamicRecursive.lean) checks this
order against the decoded definitions. The public claims, internal
laws and discovered task list keep their existing meanings. A
[receipt check](HostFlowDynamicRecursiveReceipt.lean) still
requires the same rows in order. [The controls](DataRankedPhaseCases.lean)
include a mutually recursive example that no earlier strict plan
accepts and an inconsistent cycle with no model.

[The listener closure proof](HostMixedObservationClosed.lean)
establishes the local tape condition for the interruptible service.
The calculation follows the parent through launch and retry, the
worker through relay, lock and counter actions, and the listener
through either return from a park. Continuations preserve the
projection even if the earlier operation fails.

For this lifted service, [the remaining launch test](HostMixedObservationFrontier.lean)
needs only projected tapes at the reference observation. There is
no additional execution assumption for other observations. The
test still quantifies over all caller inputs, oracles and budgets
and requires readiness on granted paths.

[The worker proof](HostMixedShutdownWorkerRun.lean) tracks each granted
child along a joint replay, including steps that select a different
task. [The first receive](HostMixedShutdownWorkerSent.lean) supplies
the local proof for a nonpositive reply at the checked budget.
The counter result can lead to return or notification.

[The listener proof](HostMixedShutdownPassageGrantSource.lean) reduces
readiness to worker duties at grant time and two accounting conditions.
At a short load a worker must still be live or an early wake available.
A worker cannot return silently during the two pending listener
positions. These are hypotheses on executions, including the case
where the worker receives a payload.

[The statistics invariant](HostMixedShutdownWorkerStats.lean)
starts with the [actual zeroed mutex](HostMixedShutdownWorkerInitialStats.lean).
Every joint step preserves a valid pair, even if an intervening
worker updates it. A lock duty must cover each checked update
and its continuation. [The fork proof](HostMixedShutdownWorkerFork.lean)
supplies a duty from the source spawn on a nonpositive first read.

For slices of at least nineteen, [the lifted observation proof](HostMixedShutdownPassageGrantCoverage.lean)
needs worker duties at each successful grant and wake accounting
on projected tapes. Positive reads still need the corresponding
continuations.

[Finite search](DataRankedPhaseSynthesis.lean) enumerates combinations
of levels and declared parameters, using slot zero for a nullary
declaration. [Order compression](DataRankedPhaseInvariant.lean)
preserves the scanner's decisions on arbitrary natural levels.
Each trial infers its phases. At fixed scan depth the full grid
covers every such assignment.

[The automatic source check](HostFlowDynamicAutomaticComplete.lean)
retains the ordinary path and admits recursive declarations covered
by this order. Running out of trials can leave a supported group
open. The direct replay still checks each positional witness and
leaves the same task obligations on the original Windows inputs.

[The source clock proof](HostMixedShutdownWorkerTiming.lean)
bounds the statistics callback for every choice of branches.
Two saturating counters cost six or seven ticks each. The clamp,
publication, call and two returns cost nine more.
[Projecting the interpreter trace](HostMixedShutdownWorkerClock.lean)
gives the same three possible charges on the decoded callback.

[The route check](HostMixedShutdownWorkerArrivals.lean) follows all
three continuations at each lock until the atomic increment.
Its depth bounds the number of locks. Each resulting continuation
still needs a valid return or notification for every unsigned
counter value. It imposes no fixed absolute return time.

[The counter invariant](HostMixedShutdownPassageBalance.lean)
counts the live children that have yet to increment the completion
counter. At a capped listener, their number plus the counter equals
the number of accepted connections being drained. The proof follows
the listener through the refusal case and each worker through
resumption, lock, increment and notification. A short load still
has a live worker, and a capped worker cannot silently disappear.

[The lifted proof](HostMixedShutdownPassageBalanceCoverage.lean)
uses the decoded layout, a slice of at least nineteen and a worker
budget of at least twenty-eight steps. Its remaining worker
hypothesis concerns positive first reads at successful grants.
[The nonpositive case](HostMixedShutdownPassageBalanceReceive.lean)
and wake accounting need no separate assumptions.

[Direct Ofuda replay](HostFlowDynamicOfudaSource.lean) reads the
published bytes and regenerates ordered identifiers and classes
from decoded Core. Each [position](HostFlowDynamicOfudaPosition.lean)
links a proved row to its canonical witness and the corresponding
public proposition. It also checks the profile, base and counts.

This uses neither an observer document nor an assumed validator
ordering. Archive signatures, file hashes and the association of
the published base with the source still need independent checks.

[A route certificate](HostMixedShutdownPassageBalanceRoutes.lean)
can now discharge both positive-read duties. For each actual
positive grant, a finite search must cover every lock continuation,
then show that every old value at the increment leads to the
appropriate return or wake. This also proves the worker starts
from the activation reached at that grant.

The number of locks can vary between grants. The theorem requires
the search to succeed. It does not bound arbitrary reply streams
or establish that any fixed worker budget suffices.

[Paired Ofuda replay](HostFlowDynamicOfudaPair.lean) identifies
the same public question at each position on x64 and ARM64.
Each replay checks its own evidence. The plan and rows are
regenerated from the shared Core. The pairing probe checks the
ordered public fields and is separate from the two replays.

[The latest callback path](HostMixedShutdownWorkerLatest.lean)
charges twenty-three ticks at each lock. [The clock comparison](HostMixedShutdownWorkerAllClocks.lean)
proves every earlier callback sees the same host replies, data and
control flow up to the increment. After `l` locks each possible
arrival differs from the latest one only by a clock offset between
zero and `2*l`.

[The reduced test](HostMixedShutdownWorkerSingle.lean) therefore
requires one route and at most `2*l+1` terminal times. It still
requires successful returns or notifications for every unsigned
counter result.

[The loop check](HostHeapLapCheck.lean) searches for a stable
typed header across both branches and checked allocating calls.
[The decoded entry theorem](HostHeapLapEntry.lean) uses the
resulting bounds on ticks, stack depth and fuel. For any chosen
number of visits, the run either returns a correct result or
has a typed path to the next header. A prefix leaves termination
open.

[The terminal check](HostMixedShutdownWorkerTerminalCheck.lean)
executes the increment and tests the final control and waiter
state once. [The return proof](HostMixedShutdownWorkerTerminalStops.lean)
covers arbitrary old counter words, including wraparound. The
[earlier clock lemma](HostMixedShutdownWorkerTerminalEarlier.lean)
transports that result to every earlier arrival.

[One executable test](HostMixedShutdownWorkerLatestExit.lean)
now checks the latest path and one terminal case. The
[grant theorem](HostMixedShutdownPassageBalanceChecked.lean)
reduces the remaining worker premise to finding a successful
test bound for every reached positive activation. A single
successful trace does not instantiate this universal premise.

[The worker reserve](HostMixedShutdownBudgetRun.lean) charges
the decoded call tree, loop iterations and callback entries.
The [lock proof](HostMixedShutdownBudgetLock.lean) preserves
the remaining credit across suspension and resumption.
[The entry theorem](HostMixedShutdownBudgetEntry.lean) starts
from the real activation. The reserve is conditional on `Counts`:
at most one million receive rounds and 4,096 iterations per
invocation of each inner frame, send, shift and scan loop.
Those bounds still need justification from the data.

[The bounded progress theorem](HostHeapLapProgress.lean) carries
the prefix argument to arbitrary step, depth and fuel limits.
[The entry theorem](HostHeapLapSafety.lean) checks declarations
as well as the loop. With admissible arguments, every successful
run has a typed result and accounts for exactly the issued and
incoming owners. Rejection must be a resource limit. Infinite
iteration is still possible.

[Semantic rows](HostFlowDynamicSelected.lean) require a
definition model, the original ordered obligations and the
exact remaining indices. [Ranked replay](HostFlowDynamicRankedRows.lean)
uses the same theorem for a supplied recursive order, phase
search, automatic synthesis and direct Ofuda replay. The sole
remaining behavioral premise covers the returned indices,
with safety for every caller budget and a totality threshold
for each nonpartial entry.

[The nested scanner](HostHeapNestedScan.lean) composes across
sequences and both conditional and switch arms. It accepts
loops in a loop head or body. [Nested entry](HostHeapNestedSafety.lean)
preserves the same arbitrary-budget conclusion. A root still
needs a final return and calls use the existing helper grammar.
Early returns, breaks and continues remain open.

[The depth theorem](HostMixedShutdownWorkerDepth.lean)
charges at least 24 ticks per lock on the latest path.
Divide the unspent ticks by 24 for a sufficient search depth.
[The executable test](HostMixedShutdownWorkerEvaluate.lean)
succeeds exactly when some depth works. In that case all and
only depths at least the observed lock count succeed. This
removes the need to guess a bound for each worker.

[Scanner entry](HostMixedShutdownWorkerForwardLink.lean) takes
an activated worker to its typed store after a positive receive.
[The transfer](HostMixedShutdownWorkerForwardScans.lean) shifts
the search over 25 ordinary positions while preserving the
counter result and exact lock count.
[The listener proof](HostMixedShutdownWorkerForwardGrants.lean)
supplies these entries for every grant and policy. The remaining
premise is worker retirement from all such scanners.

[The guard monitor](HostMixedShutdownGuardsWatch.lean)
tracks a separate sample for each active loop and each
suspended frame. [The path theorem](HostMixedShutdownGuardsPath.lean)
derives the count condition from the real store and branch
effects when that monitor succeeds. The first successful
receive leaves 999,999 outer iterations available.
[The route theorem](HostMixedShutdownGuardsEvaluate.lean)
follows the checked path through repeated lock callbacks to
the counter. A checked path and final terminal test still
have to be supplied.

[The caller proof](HostHeapLayerInvoke.lean) now allows an
execution prefix to stop inside a helper. On a return it
recovers the suspended callers, tape and world.
[The layered checker](HostHeapLayerSafety.lean)
allows the same nested loops at each level of a checked
acyclic call tree, subject to the checked declarations.

[Automatic route inference](HostMixedShutdownGuardsInfer.lean)
recovers the distance to each request by following the worker.
For a paid start and the decoded function, this recovers a
particular counter exactly when some list of guarded intervals
leads to it. [The combined check](HostMixedShutdownGuardsFinish.lean)
also runs the terminal test. [The scanner reduction](HostMixedShutdownGuardsCertificate.lean)
uses this single computation at each typed post-receive cursor
under the canonical reserve. Success for all such cursors
remains open.

[The recursive checker](HostHeapReentrantCheck.lean)
validates a finite set of declarations and outgoing calls.
Its proof uses induction on the observation horizon. A call
consumes a transition, so the callee may be the same function.
[The decoded entry](HostHeapReentrantSafety.lean)
preserves typing and ownership for successful executions
and permits only a resource limit on rejection. This covers
self and mutual recursion without proving termination.

[Scalar progress](HostMixedShutdownGuardsProgress.lean)
connects successful local updates to the decreasing receive,
drain, send, shift and frame samples. [The first parser call](HostMixedShutdownWorkerScannerCall.lean)
takes the typed worker to the suspended caller in seven
positions. [Parser replay](HostMixedShutdownWorkerScannerCases.lean)
uses the standalone result with the real saved worker frames.
[The service theorem](HostMixedShutdownWorkerScannerCertified.lean)
separates ruling out an exhausted parser clock from retirement
after a successful return. Both are needed.

[The early return checker](HostHeapEarlyReturnScan.lean)
tracks whether a statement can fall through. Its
[loop rule](HostHeapEarlyLoop.lean) propagates returns from
the test and body, including nested branches and switches.
[The entry theorem](HostHeapEarlySafety.lean) covers recursive
calls and arbitrary budgets. It establishes safety through
a return or a limit, leaving termination open.

[The parser guard](HostMixedShutdownFrameRules.lean)
checks initialization, the short circuit at the loop head
and the index increment on the back edge. The
[sample proof](HostMixedShutdownFrameSamples.lean) applies
to the parser called on the first positive read.
[The service theorem](HostMixedShutdownFrameCertified.lean)
uses the worker allowance to exclude a spent parser clock.
It still requires retirement from each reached return site.

[The length decision](HostMixedShutdownWorkerDecisionRelay.lean)
takes four ticks for zero, seven for overflow and six for a
positive frame within capacity. The last path stops at the
send call. The others stop at the lock. The
[credit proof](HostMixedShutdownWorkerDecisionCredit.lean)
finds all seven ticks in the checked worker suffix.
[The service theorem](HostMixedShutdownWorkerDecisionGrants.lean)
moves the remaining evaluation obligation past this decision.

[The loop checker](HostHeapUnwindLoop.lean)
distinguishes a fall through from a break or continue
that leaves an inner loop. The
[decoded entry](HostHeapUnwindSafety.lean) handles these
transfers, early returns and recursive box calls at arbitrary
budgets. Jumps cannot leave a function or target the head
currently under evaluation.

[The worker lock](HostMixedShutdownWorkerExitCapture.lean)
captures both U64 totals and the transferred mutex at site 47.
[The return path](HostMixedShutdownWorkerExitResume.lean)
includes the longest callback. With the stop flag set, the worker
leaves the loop after 26 ticks. Otherwise it takes 25 ticks to
reach the loop header. [The evaluation rule](HostMixedShutdownWorkerExitEvaluate.lean)
requires the corresponding continuation to succeed.

[The close path](HostMixedShutdownWorkerCloseEvaluate.lean)
starts when the worker is outside the receive loop. At any
funded clock the two wait modes take ten or eleven ticks
to reach the terminal counter. The proof uses the actual typed
store, the transferred caller and vacant result slot.

[The sender loop](HostMixedShutdownSenderLoopSamples.lean)
uses the actual count and request registers after each checked
send. The [host step](HostMixedShutdownSenderHost.lean)
accounts for the result register and unchanged locals.
[The return theorem](HostMixedShutdownSenderComplete.lean)
uses the caller's remaining budget and guards to rule out a
timeout and restore the result, memory and pending caller.

[The storage checker](HostHeapStorageScan.lean)
tracks the backing names of multiple live vectors. It permits
moves and fallible reservations alongside box allocation in
loops, branches and jumps. [The decoded theorem](HostHeapStorageSafety.lean)
assumes admissible arguments with checked labels. It covers
arbitrary allocations and budgets within one function.
Calls across user functions and projected storage remain open.

[The decision proof](HostMixedShutdownWorkerDecisionRoutes.lean)
uses the receive result to recover the U64 totals, socket and
waiter. Overflow retires through the actual callback. A complete
frame runs the sender on the tape after the receive.
[The round rule](HostMixedShutdownWorkerRoundRepeat.lean)
recovers the live buffer and guard state on an incomplete frame.
[The service proof](HostMixedShutdownWorkerDecisionRound.lean)
still requires subsequent rounds and post-send writeback.

[The paired reader](HostMixedShutdownWindowsPair.lean) checks each
architecture's ordered Ofuda witnesses against one decoded source.
[The conclusion](HostMixedShutdownWindowsChecked.lean) includes
the generated goals, a following model and either certification for
every driver or a single checked service at task 10. The latter
uses the reference budget and still requires the receive and
writeback rules.

[The receive induction](HostMixedShutdownWorkerRoundContinue.lean)
uses the remaining receive count. It checks the next call, deposits
the returned bytes after the retained prefix and accounts for the
reply and both limits. [The lock rule](HostMixedShutdownWorkerRoundExit.lean)
reuses a charged host state at any admissible clock. Positive
reads still require a proof that the worker drains complete lines.

[The recursive reservation proof](HostHeapBorrowSafety.lean)
allows whole-vector loans and moves across a checked set of
direct calls. It tracks backing names through argument transfer,
return and restoration in the caller. Its conclusion is bounded
safety for admissible arguments, supported strides and checked
operations. Termination and projected loans remain separate.

[The writeback proof](HostMixedShutdownWritebackAfter.lean)
returns from a real sender receipt. A short send follows the
worker to the recording lock. A full send calls the shift loop,
which preserves the unconsumed suffix. [The sample bound](HostMixedShutdownShiftSamples.lean)
accounts for the running loop and [the return rule](HostMixedShutdownWritebackSearch.lean)
recovers the caller state and the clock before the next scan.

[The uniform read rule](HostMixedShutdownWorkerRoundUniform.lean)
derives both the initial and all later scans from one frame rule.
It carries the unread prefix, the current world, the available
tape and the remaining clock through a recording lock. The
frame rule must take each positive read through every complete
line to that lock.

[The frame induction](HostMixedShutdownDrainReach.lean) decreases
the unread suffix after a complete send. The parser handles each
suffix and the recording lock handles short sends and incomplete
lines. [The sender proof](HostMixedShutdownSenderCharges.lean)
tracks the actual primitive and preserves a charged world and
tape across the call. [The source theorem](HostMixedShutdownWorkerReady.lean)
checks the worker, parser, sender and shift against the same
decoded program. No separate hypothesis about repeated reads,
frame drainage or writeback remains for the reference service.

[The paired qualification](HostMixedShutdownWindowsQualified.lean)
combines both target headers, the common generated goals and the
worker checks. An empty task list establishes certification for
every driver. At slot 10 the reference driver is certified for all
policies and floors. [The source implication](HostMixedShutdownWindowsSource.lean)
derives certification from the generated goals without a witness
reader. Its companion theorem derives both premises from the
paired result. This only covers programs accepted by the source
checks and the indicated scheduler family.

[The aggregate loan proof](HostHeapFieldSafety.lean) extends the
recursive reservation check to statically indexed nested loans.
It follows backing names through construction, extraction,
projected replacement and drop. The helper still reserves on
a whole vector. Direct projected reservations and dynamically
chosen indices remain open.

[The budget theorem](HostMixedShutdownWorkerRoundRange.lean)
replaces the reference clock with any worker budget covering
the decoded cost and 28 steps at depth four or more. The
listener needs at least 19 ticks. [The request theorem](HostMixedShutdownWorkerRoundAdaptive.lean)
permits those budgets, the policy and the floor to vary per
active input and observation. For every successful admitted
selector replay, [session progress](HostMixedShutdownWorkerRoundSessions.lean)
excludes live dispatch faults and lock errors and gives an
exit or a permitted next step. The scheduler is the modeled
one. No production scheduler equivalence follows.

[The decoder budget](DataFuelDecode.lean) is complete relative to
any successful invocation of the variable-fuel decoder. It tracks
the remaining input through the actual lexers, array elements and
object fields. Every budget at least the input length gives the
same result, including refusal. [Call entry](DataFuelCalls.lean)
inherits that stability. The 256-unit decoder only follows from
this bound when the input has at most 256 bytes. No claim about
parsing every abstract representation is needed.

[The terminal selector proof](HostMixedShutdownWorkerRoundTrace.lean)
includes decisions reporting failed lock callbacks, normal exits
and ordinary dispatch faults. Every admitted replay from the
checked pool avoids faults. At any running prefix there is a
finite continuation to normal exit or one consistent infinite
sequence with every finite prefix replayable. [The paired result](HostMixedShutdownWorkerRoundMaximal.lean)
uses the actual handoff for the reference service and also
applies to the funded request family. It does not assume or
establish fairness or a bound on the time to exit.

[The independent heap audit](HostFlowDynamicHeapSource.lean)
derives the package implication for checked acyclic calls with
box allocation. [The questions](HostFlowDynamicHeapQuestions.lean)
retain the requires clauses and require the postconditions for
every typed result. [The table](HostFlowDynamicHeapTable.lean)
also keeps declaration and example claims. The audit refuses
mutable parameters, unsupported effects and uncovered calls.
These stronger questions have their own audit type. Agreement
with the published Ukehi packet remains open.

[Streamed entry](DataFuelStream.lean) uses the same program as
a successful package check at any decoder budget. It preserves
the input oracle and all execution budgets. [The Windows Octet
reader](DataFuelOctet.lean) instantiates the rule at slot six.
For every stream the call returns a live byte or reaches a limit.
Adequate stack, instruction and driver budgets guarantee success.
This statement concerns completed input events.

[The vector audit](HostFlowDynamicVecSource.lean) generates source
questions for straight-line fresh vector creation, moves, reservations
and return, together with scalar helpers. [The contracts](HostFlowDynamicVecContracts.lean)
connect the logical length to the returned vector across every
allocation response. Reservation preserves the empty sequence.
The audit refuses internal call laws and unsupported effects.
Equivalence with production Ukehi is open.

[The exact Octet result](DataFuelExact.lean) follows by symbolic
execution of slot six with 32 steps, depth two and 128 driver units.
EOF yields 77, 255 wraps to zero and each smaller byte increments.
Exactly one completed input event is consumed, including EOF.
[Repeated calls](DataFuelBatch.lean) transfer the unused oracle
to the next fresh launch for any finite number of calls.

[The cooperative task registry](HostRegistrySource.lean) checks
that the chosen entry and every spawn target have bodies, including
targets inside loop heads, branches and switch arms. At every live
cut from that entry, every unfinished task has a saved stack.
Task numbers are positive, distinct and below the next allocation.
[The switch proof](HostRegistrySwitch.lean) permits a worker result
to outlive its stack. [The control proof](HostRegistryStep.lean)
preserves the scan through jumps, calls and returns for both cursors.
Any seed and answer stream are allowed. The statement is about
live cuts. A deadlock, fault or invalid data operation can still stop
the system. Agreement with the Echo driver remains open.

[The additional admission rule](ValidatorBridgeAdmission.lean)
checks measure presence for total loops and fresh Let destinations
at joins and back edges. It preserves single-frame progress. Measure
descent and agreement with production validation are separate.
[Value depth](ValidatorBridgeAdmissionDepth.lean) proves that each
typed value has a finite unfolding bound. [The chain example](ValidatorBridgeAdmissionChain.lean)
requires three levels per link and two for the base case. At the
runtime limit of 64 the move and return succeeds for 20 links,
while the 21-link value is well typed but rejected at entry.

[The Pair reader](DataFuelPairExact.lean) consumes exactly two
completed events for every stream. Missing replies default to 23
and 7 respectively. The returned byte is the difference modulo 256.
[The table proof](DataFuelPairComplete.lean) checks the declarations,
both examples and all twelve goals against the same decoded program.
It establishes the package, host and allocator conclusions for every
initial cursor under the stated meaning.

[The push audit](HostFlowDynamicPushSource.lean) enumerates
the supported finite inputs and reservation outcomes. It checks
ordered vector contents and length clauses on the original program.
[The policy](HostFlowDynamicPushPolicy.lean) requires canonical
records for VecNew, VecTryReserve and VecPush and refuses unsupported
calls even in an untaken branch. This semantic check is independent
of production goal generation.

[The stream bridge](DataFuelTraceEntry.lean) transfers a verified
ordinary entry to the host and allocation interpreter, including
the state, input position and exact limit site. It requires the
body and allocator declaration checks and legal arguments.
[Octet and Pair](DataFuelTraceExact.lean) instantiate the bridge
for their original bytes and all completed input streams, with
arbitrary host replies and allocation choices.

[The converse](HostRegistryExact.lean) rules out abandoned stacks.
At any live prefix the stack map contains an index if and only if
the task is still unfinished. A completed worker awaiting a join
has no stack. The proof holds for arbitrary cursors, seeds, budgets
and answers, including failed allocation, parked callers, detached
workers and workers that finish before the join.

[Success is monotone](DataFuelMore.lean) when call depth, ticks
and driver fuel are increased. Two successful executions agree
on the live history, value, unused input and choices even when
their budgets are incomparable. [Both Windows readers](DataFuelBudgets.lean)
return the exact specified answers on both interpreters at every
successful budget. Depth two, 32 ticks and 128 driver units suffice
for every stream. The bounds need not be minimal.

[The nested Shared rule](HostHeapRelayEntry.lean) checks private
by-value recipients that clone, move and drop aliases and return
one live alias to a vacant caller destination. A consumed argument
can be that destination. [Reached calls](HostHeapRelayTrace.lean)
preserve the suspended caller slots and identify defined functions
or canonical allocation and clone operations. The rule uses the
original control interpreter with its own ownership engine. It
covers a single cell and a unit-returning root. External escapes
and recursive cycles remain outside the check.

[The quantified ghost rule](DataErasedQuantifiedPackage.lean)
supports exhaustive Boolean matches inside AssertForall proofs.
[The first matching source arm](DataErasedQuantifiedRoute.lean)
retains its obligations and establishes its facts under the selected
guard. Both arms contribute duties. The projection preserves the
original package conclusion. This rule is independent of front-end
support for the corresponding source syntax.

[The control simulation](HostScheduleSource.lean) relates live
cooperative executions to one fixed Tasks machine for each program,
cursor and budget. Each tick takes two steps. The first gets the
tick count, data-dependent decisions and return value. The second
dispatches the original Core, including the actual spawn target.
[The selector proof](HostScheduleReplay.lean) also preserves program
returns and Core faults. It keeps the live stacks and allocation
cursor. It hides cell data, waiting metadata and result reclamation
in the abstract table. Deadlock and invalid scheduler operations
remain separate. No production interpreter simulation follows.

[The Windows entry check](HostScheduleWindows.lean) binds both
receipt sets, the source rules and the task simulation to the same
decoded program. The root comes from the entry index. Scanning all
bodies checks the possible spawn targets before any schedule is
selected. The reference service and the cooperative interpreter
remain distinct execution models.

[The lock invariant](HostLockExecution.lean) holds for every
cooperative run, including rejected operations. Each busy cell
appears once on the lock stack. Fresh identifiers cannot overwrite
a live cell. [At a terminal tick](HostLockTerminal.lean) on a
checked program, the selector replay covers the entire live prefix
and identifies the last instruction. Deadlock means a lock request
for an already held cell, or an empty lock stack with no ready or
timed candidate. This result does not guarantee progress.

[The straight-line reader checker](DataStreamScan.lean) reads
the selected entry directly from Core. It accepts a positive
sequence of read_byte calls into distinct optional-byte slots
and a copy of any selected response. [Both interpreters](DataStreamReserve.lean)
agree on every slot, the remaining input and the limit locations.
For N calls, depth one, N+1 steps and N+1 driver turns are necessary
and sufficient. EOF yields an empty option. The result is about
completed oracle reads.

[The Shared export rule](HostHeapExportEntry.lean) accepts
straight-line public bodies allocating optional Shared values.
The return may select one of arbitrarily many pending options,
with other slots dropped in any order. [The inventory proof](HostHeapExportCaller.lean)
separates exported owners, retired payloads and unused stock.
[A fresh caller](HostHeapExportResume.lean) can import and
drop the returned value once. The engine uses an optional cell
as its return type. General consuming callers remain open.

[The compound call checker](DataErasedCompoundCheck.lean)
supports capture-free substitutions of Boolean and conditional
terms and selected aggregate and slice expressions. The checker
requires a carrier, the preconditions and the exact specialized
law. [The inference pass](DataErasedCompoundInfer.lean) only
proposes substitutions. Successful verification recovers the
original program, the declaration and function duties and
Ranked.Correct. Unrestricted lemma instantiation remains open.

[The rejection test](HostLockDetector.lean) predicts an
invalid operation from the input queue, cell state, lock stack and
Core event. [Its source proof](HostLockSource.lean) is an equivalence
at the selected instruction. [The paired theorem](HostLockWindows.lean)
accounts for every finite cooperative trace on the checked program.
A deadlock or rejected operation comes with a selector replay of
the live prefix and a separate final tick. It is not a Core fault.
Cells and wakeups are still hidden in the task projection.

[The file-backed compound rule](DataErasedCompoundEvidence.lean)
checks counts, regenerated keys, IDs, supplied digests and arithmetic
witnesses at the original positions. Successful inference proves
the generated questions and Ranked.Correct. The fixture supplies
test digests. Authenticating an Ofuda requires a separate check.

[The reader source proof](DataStreamGoals.lean) derives
the ordinary and allocating package conclusions and all-driver
certification from regenerated claims for accepted straight-line
readers. [The result proof](DataStreamPromises.lean) recovers
every original postcondition for any byte or EOF. The executable
[branch checker](DataStreamBranches.lean) accepts a sufficient
subset of the generated formulas. [Closed examples](DataStreamContracts.lean)
include a false postcondition contradicted by EOF.

[The Shared consumer proof](HostHeapConsumePackage.lean)
carries a checked producer result across a Core call and return.
The caller forwards its arguments by move in parameter order.
The populated arm may clone, move and drop handles. It must retire
every alias before returning unit. The final history includes the
producer's retirements. This rule excludes unrelated retained
caller values and arbitrary continuations.

[The callback frame bound](HostLockHeld.lean) counts every
unlock marker in a stack, including suspended calls. A live
cooperative run has no such markers on an inactive task and at
most one for each held cell on the active task. [A switching
return](HostLockRestores.lean) restores a held payload before the
next scheduling attempt. The scheduler rejects this attempt exactly
when another lock remains. A bodyless callee creates no callback
frame, so the general bound is one-sided.

The [registry scan](HostRegistryScan.lean) requires actual
bodies for both spawn and lock targets. In particular a
[lock call](HostLockTargets.lean) cannot silently fall through
as an external primitive. [The exact stack theorem](HostLockTotal.lean)
counts outstanding callback frames on every live trace of a
checked entry. Each held cell accounts for one frame of the
current task. All other tasks have zero unlock markers. The
one-sided bound below still applies without the scan.

[The control rule](DataStreamControl.lean) specializes
conditional integers using facts from the regenerated branch
or constructor path. It accepts a regular package when every
question passes. For a checked finite optional-byte entry the
[return proof](DataStreamReturn.lean) relates both executions
and establishes eventual success on every stream.
[Removing the EOF fallback](DataStreamCounterexample.lean)
refutes the generated goals and the original package conclusion.

[The Shared contract generator](HostFlowDynamicSharedSource.lean)
derives the original promises and ownership partition from
the generated goals for a checked public export. It retains
the original preconditions and emits both branches of the match
on the optional result. The logical image projects the payload.
The ownership theorem tracks physical owners. This rule does
not establish the identity of a production certificate.

[The scalar receipt theorem](DataErasedCompoundRelease.lean)
relates the original Core, prelude, Ofuda and ordered certificate
bytes to the regenerated goals and Ranked.Correct. It checks
each generated ID, class and statement digest. The recorded
toolchain label remains an input. This checks neither a signature
nor a rebuild. The scalar rule excludes examples, user types,
constants, spec functions and unsupported operators.

[The cooperative budget theorem](HostFuelBound.lean) applies to
every initial program, cursor, seed and finite answer list.
After `8 * steps + 3` answers the system has stopped. Every
extension preserves the entire state. A live prefix of length
`k` satisfies `k + savedWork ≤ 8 * spent + 2` at every
finite task cutoff, with `spent ≤ steps` and
`next ≤ spent + 2`. The work counts continuations and lock
waits across the live and suspended frames. The proof permits
faults, rejected operations and deadlock. It makes no progress
claim for an unlimited budget or the Windows runtime.

[The paired termination theorem](HostFuelWindows.lean)
takes the scheduled result for the two Windows releases and
any answer list of length at least `8 * steps + 3`. It locates
the first terminal answer and preserves the whole state for
every continuation. The live prefix has exactly two selectors
per answer. The last answer gives either a diagnosed refusal,
a deadlock with a cause, or two final selectors for the exit
or Core fault. It needs no selector input or fairness guarantee.

[The range proof](DataStreamRangePacket.lean) derives
integer bounds from guards, aliases and literal arithmetic after
a finite sequence of byte reads. It checks all regenerated
obligations for the admitted control fragment. [Paired execution](DataStreamRangeReturn.lean)
gives a result in the claimed interval or matching resource
cutoffs. [A counterexample](DataStreamRangeCounter.lean)
refutes the whole packet at every search budget. Failure of
a single search pass alone leaves the question open.

[The cross-call Shared rule](HostFlowDynamicTransferSource.lean)
checks a contracted producer and its consumers together. Each
consumer moves the inputs in order, calls the producer, binds
the optional result and returns unit. The successful arm may
clone, move and drop the aliases. The packet includes the actual
call requirements and both postconditions. [Failed contracts](HostFlowDynamicTransferRefusal.lean)
refute the generated goals even when allocation succeeds.
This audit does not require published certificates.

[The return proof](HostLockReturn.lean) uses the bottom
frame of every task. That frame never requests a callback
unlock, including after a spawn, call, wait or resume. For
a registry-checked program, a normal outer return has an empty
lock stack and no busy cell. The return preserves all cells,
clears only that task's stack and cannot be rejected by the
scheduler. A fault inside a lock callback can leave a cell busy.

[Typed cooperative execution](HostTypedExecute.lean)
starts with a decoded function, arguments, a byte oracle and
resource limits. The single-task driver reads each data effect
from the current store before taking the next scheduler step.
It accepts exactly the successful Calls executions. Its result
includes the typed value, tick count, memory, complete store
history and scheduler replies. A forged final answer can change
a bare control replay. The typed driver computes the answer
and checks the return against the original signature.

[The package theorem](HostTypedContractsRegular.lean) derives
the postcondition and execution for every admitted regular
package with valid public goals. For admissible inputs satisfying
the precondition, a run either completes or hits a resource
limit. [For total bodies](HostTypedContractsStable.lean),
one threshold suffices for depth, steps and fuel. Above it
the trace and return stay fixed. The stores record the extra
stack capacity. This covers reached ordinary effects, including
nested calls. It leaves spawned tasks, lock callbacks and
general host effects open.

[The typed worker theorem](HostTypedWorker.lean)
starts at a fresh function entry in a live, unlocked pool.
A successful ordinary body charges its ticks on top of the
pool's existing expenditure, leaves the peer stacks unchanged
and hands the typed result to the scheduler. [Clock translation](HostTypedShift.lean)
also preserves the site and reason of a rejection.
[The contract](HostTypedWorkerContracts.lean) gives a local
resource threshold for total functions under the regular
package rule. [For one waiting parent](HostTypedWorkerJoin.lean)
the reply contains the exact value in the typed postcondition.
The caller supplies the worker arguments. This does not yet
prove their transfer at an arbitrary spawn or execution across
blocking effects within a body.

[The allocating engine](HostTypedReserve.lean) includes
the host tape, world, allocation decisions and remaining stock.
[An exact check](HostTypedHost.lean) decides whether the
scheduler can recognize a clock instruction among the accepted
host operations. When it cannot, [paired Windows receipts](HostTypedMixedPaired.lean)
give the result of each total body on both cursors at sufficient
budgets. The result satisfies the decoded postcondition.
A separate [safety rule](HostTypedMixedRuns.lean) covers resource
refusal and smaller budgets outside the discovered task list.
The only possible handoff is at a service entry that may diverge.

**Replacing a Windows service driver**

[The handoff proof](HostTypedMixedSuffix.lean) starts with an admissible
request that satisfies the decoded preconditions. It uses the dispatcher
on the original Core bytes to recover the initial task pool. Ordinary
success and a resource refusal cannot account for this transfer.

[The replacement rule](HostTypedMixedPolicy.lean) keeps the reference
depth and step thresholds for total bodies. When the service has no
postconditions, its remaining obligation is precise. No reachable pool
may fault, and each running pool must have a next step. These conditions
are necessary and sufficient for the checked Windows pair. They do not
imply that a particular thread eventually runs.

[The restriction proof](HostTypedMixedRestriction.lean) lets a driver
narrow the choices at a reached reference pool. Each new move must be a
reference move, and at least one move must remain whenever the reference
can step. Checking inclusion alone would allow a driver to deadlock.
Agreement on active task actions and the atomic wrapping operation
suffices, even when the drivers differ on unreachable states.

[The paired theorem](HostTypedMixedReplacement.lean) derives the service
slot and its empty postcondition list from the checked program. It applies
to every observation, allocation oracle and initial cursor. A driver that
faults on demand fails whenever an admissible request reaches a handoff.
The theorem leaves correspondence between a native Windows scheduler
and these transitions open.

[Terminal selection](HostTypedMixedMaximal.lean) gives an equivalent
condition on the actual service handoffs. Each accepted finite prefix
has a return or a coherent infinite continuation. The release theorem
allows a different funded policy for each request. It preserves the
typed main result for the same entry on both targets.

**Ownership at worker shutdown**

[The Windows model](WindowsWorkerSlot.lean) distinguishes reservation
from collection. If the worker finishes while the joiner waits, the
cooperative protocol can already record a return. The native model
keeps the exact recipient and value until collection. No second join
or detach is admitted in the meantime. With detach, whichever party
arrives last takes responsibility for disposal.

[The history theorem](WindowsWorkerHistory.lean) accounts separately
for delivery to the joiner and removal of the value. The
[registry projection](WindowsWorkerTable.lean) permits arbitrary
interleaving with other workers, even when a failed thread launch
consumes an identity. Each successfully launched worker has one finish
and one consumption of the handle at removal. This uses atomic changes to the
registry and the source ownership discipline.
[Lookup and removal](WindowsWorkerLinks.lean) use the first matching
link. [The registry theorem](WindowsWorkerRegistry.lean) derives fresh
identities from the initial list, covers insertion followed by rollback
and excludes self-join. Execution of the pointer operations, waits
and callbacks is a separate obligation.

[While waiting](WindowsWorkerWait.lean), the reserved worker
can finish at most once. From then on, only collection by the
original joiner can change its row. A trace from the root establishes
both the worker ID bound and its distinction from the joiner.
[At a checked worker return](WindowsWorkerDelivery.lean), a mapping
of the two IDs and a corresponding reservation suffice to publish
the returned value. At each buffered cut, any list trace postponing
collection preserves the result. At the first selection, a matching
copy step removes the row and it stays absent throughout every suffix.
This constructs a possible list execution. An actual OS wait can
take longer than the cooperative run.

[The name assignment](WindowsWorkerNames.lean) folds over a trace
starting at the root. Each successful start advances the cooperative
counter. Rolling back thread creation shifts only the names of
unissued handles. The assignment stays strictly increasing, fixes
the root and never reuses a rollback gap. [The launch rule](WindowsWorkerLaunch.lean)
relates this assignment to the handle actually reported by
`Network.spawn`. Allocation failure leaves both counters unchanged.

[The join rule](WindowsWorkerJoin.lean) reads the matching cooperative
worker. It accounts for an immediate return or a pending join, and
for both orders of completion and detach. [The paired example](WindowsWorkerPair.lean)
matches a cooperative retry to the Windows list even when IDs
differ. [The combined check](WindowsWorkerMatched.lean) derives the
earlier pool's ID bounds from the checked Core prefix. Given matching
IDs, a synchronized counter and space for the launch, it constructs
the local spawn and immediate join followed by publication of the
later return value. That result leaves the intervening instructions
unspecified. [The live join proof](WindowsWorkerReceipt.lean) starts
with an empty peer queue and a decoded spawn, followed by local
caller steps and a decoded join. If the join leaves the system live,
the allocation succeeded, the join consumed the fresh handle and
the caller held no locks.

[The fork transfer](HostTypedForkTransfer.lean) starts
at a decoded spawn with [checked arguments](HostTypedSpawnSite.lean).
A lone parent may perform any finite sequence of local steps
before joining its new child. The checker charges those steps
and the join against the same global budget as the worker.
An independent worker run suffices at every larger budget.
[Ownership at return](HostTypedSpawnJoin.lean) includes the
residual parent at transfer, child retirements and the value
that wakes the parent. Handles reside in scheduler state.
The result covers ordinary arguments. It does not justify
the caller's intervening store updates or arbitrary blocking
operations.

[Clock playback](HostTypedClockRun.lean) removes the
timer scan as a prerequisite for predicting a single task.
A signed steady reading remains in the result log even when
it falls below the current clock. A sleep must agree with
the scheduler's wake code and have a finite deadline.
[The paired theorem](HostTypedClockWindows.lean) gives the
postcondition of the host result for every total body at
sufficient budgets. On either cursor the scheduler reproduces
the predicted result or [identifies a conflicting sleep](HostTypedClockRefusal.lean).
This does not model a peer waking or cancelling the sleeper.

[Refused spawns](HostTypedSpawnDenied.lean) move the
arguments' owners to the retired list. No task identity is
issued. The checked caller must declare both thread and
allocation effects, as well as every effect of the callee.

[Timed prefixes](HostTypedClockPrefixEntry.lean) distinguish
an exhausted driver, insufficient call depth and exhausted
step budget. A prefix ends at a precise site and tick count.
Both cursors replay the compatible initial segment, including
clock updates and completed host effects. A conflicting sleep
has a first position. [Windows safety](HostTypedClockPrefixWindows.lean)
also keeps the service handoff distinct from an ordinary refusal.

[Byte-level join replay](HostTypedForkVerify.lean) starts
at the decoded entry and returns the actual worker and parent
results. The hints supply only segment lengths and fuel.
[Protected segments](HostTypedFloorFrame.lean) keep the handle
in its activation across nested calls. On join, [the installed
value](HostTypedRejoinInstall.lean) and the worker's retired
owners come from the same execution. The worker uses the next
input after the parent and [the parent resumes](HostTypedForkResume.lean)
with the remaining input and global budget. Both cursors replay
the return and the handle log. [The refusal checker](HostTypedDeclinedCheck.lean)
covers the alternative arm from an active spawn site, including
the task limit. This is a direct, single handle match and join
with ordinary code before and after it. Echo takes a separate
path through a result wrapper and detaches its worker.

[The Echo launch](HostTypedDetachBytes.lean) uses the decoded
parent and registered mutex and counter after two successful
allocations. [The replay](HostTypedDetachRun.lean) follows the
two clones, worker argument moves and spawn. It reaches the same
live cut at tick 64 on both scheduler cursors. At the original
bound the next step faults. Starting again from the live cut with
two more ticks, the parent either detaches worker 2 and returns
to the loop or reaches the socket close with no worker. The
[permissions](HostTypedDetachOwnership.lean) allow both shared
cells to be used and neither to be destroyed. This covers the first
checked reply and the parent running through these instructions.

[The continuous replay](HostTypedDetachWhole.lean) takes one
budget for that whole window. At the setup depth or above, every
step limit below 66 gives a step fault. At 66 and above it reaches
the same live continuation. [Budget extension](HostTypedDetachBudget.lean)
also preserves arbitrary cooperative runs that avoided both
resource traps. [The constructor proof](HostTypedDetachOpening.lean)
starts at the statistics constructor and supplies the launch state
or an early exit on either allocation denial. [The paired rule](HostTypedDetachWindows.lean)
uses unique decoding to connect that proof with the residual
entry in the two-target check. The additional launch check is only
needed for a nonempty residual. It covers this first reply and the
specified scheduling choices, leaving later worker turns separate.

[A joined entry](HostTypedForkEnd.lean) preserves shared views,
checks mutable arguments, restores the call stack and conserves
the original ownership inventory without duplicates. [The postcondition
check](HostTypedForkPost.lean) also reads the nonempty list of
ensures clauses from the decoded function. It checks supported
scalar expressions against the original inputs, final store and
actual return. The result holds for the checked invocation under
every interpretation. Unsupported expressions or exhausted
evaluation bounds refuse this stronger check.

[The Windows invocation check](WindowsWorkerChecked.lean) adds a
scan of spawn and callback targets, including the untaken arms.
[Replay](WindowsWorkerReplay.lean) uses the same answers for the
parent's handle, the actual blocking join and the worker's
[last tick](WindowsWorkerCut.lean). The final task-machine response
records the typed value. The [list trace](WindowsWorkerSequence.lean)
reserves the worker, publishes the result, copies it to the caller
and rules out a later use of the row. Earlier failures may have
advanced the Windows counter.

[The paired check](WindowsWorkerBranches.lean) computes the caller
prefix once and checks both replies at the same captured spawn.
[Recovery](WindowsWorkerRecovery.lean) leaves no new stack or
handle and distinguishes allocation failure from a failed creation
after ID assignment. [Both paths](WindowsWorkerOutcomes.lean) run
from the entry on both cursors for every scheduler seed and satisfy
the same nonempty postcondition list. This covers the checked
arguments, oracle and bounds. Other peer queues, arbitrary service
interleavings and the OS implementation still need separate proofs.

[The list decomposition](WindowsWorkerFamily.lean) works in both
directions for any finite set of previously issued workers. The
[reverse simulation](WindowsWorkerRealize.lean) realizes every registry
commit as a change to the ordered list. [Lookup equality](WindowsWorkerExt.lean)
determines that list uniquely, even with holes. [Retirement](WindowsWorkerRetire.lean)
can therefore compute the exact final list after interleaved joins
and detaches, including a worker that finishes first.

[The join checker](WindowsWorkerInspect.lean) compares the projected
publication with the expected result. It also checks the full history
against the list transitions. Removing the worker leaves the same
list and ID counter as executing only the other operations after
a rollback. The [combined theorem](WindowsWorkerConcurrent.lean)
derives the expected result and the cooperative handle from the
checked invocation. It permits other Windows list changes around
the join. It still requires the cooperative blocking path.

[Exhaustive exploration](WindowsScheduleTree.lean) handles a choice
of runnable tasks. Each task has its own answers, with no prescribed
interleaving. The [one-step inclusion](WindowsScheduleTick.lean)
forgets only the scheduler seed. It preserves the actual stacks,
queues, clocks, locks, cells and result history. Induction on fuel
puts every concrete run in a successful tree. Different decisions
in the tree may require incompatible seeds. A refusal can therefore
be conservative. [Single-step realizability](WindowsScheduleChoices.lean)
for at most two ready tasks makes no claim about whole paths.

[Universal coverage](WindowsScheduleUniversal.lean) uses the same
task order and answers on the machine and source cursors, including
the registry invariant at each live cut. For a fixed seed and
per-task streams, [prefix determinism](WindowsScheduleDeterministic.lean)
identifies the unconsumed inputs and remaining execution at every
cut. No suffix changes the terminal state.

[The yielding caller](WindowsScheduleTyped.lean) spawns at entry,
switches on the optional handle and yields once before joining.
[The grant check](WindowsScheduleJoin.lean) constructs both streams
from the typed executions and checks every leaf against their
results. The fourth task selection distinguishes a worker finishing
first from a caller reserving first. [The copy proof](WindowsSchedulePrefix.lean)
uses that order and the actual worker result, conditional on the
Windows list history having the corresponding projection.
[The combined check](WindowsScheduleCombined.lean) requires the
same caller clauses on launch refusal. [The packet theorem](WindowsSchedulePacket.lean)
identifies program and entry when the Windows goal check and the
raw scheduler accept the same bytes. The original Codec entry
passes both checks with a 45-tick execution. The typed entry with
a yield is a separate example. Its nonempty postconditions are
outside the current projected task rule, which requires an empty
list. The model check accepts those clauses and the task scan
identifies entry 13 as the one outstanding body.

The general task theorem still needs a derivation of the inputs for
arbitrary concurrent bodies, including allocation choices and effects.
The cooperative model does not establish native OS scheduling.

[Branching scripts](WindowsOracleScript.lean) specify an answer at
an ordinary instruction and two continuations at a spawn. A missing
frame, missing input or wrong instruction kind gives no choice and
[rejects the tree](WindowsOracleChecked.lean). A grant advances the
task counter. A denial, including a positive draw at the live task
limit, selects the [refusal continuation](WindowsOracleCapacity.lean).
Only the running task advances its script.

[Concrete replay](WindowsOraclePlay.lean) shares one allocation
cursor across tasks. The number of bits read equals the number
of spawn instructions reached. Moving the consumed bits to another
offset and changing all other bits leaves the terminal state, task
order and remaining scripts unchanged. [Every concrete prefix](WindowsOraclePrefix.lean)
of a successful tree extends to a return under every future oracle,
within the remaining step bound. [The source cursor](WindowsOracleReplay.lean)
replays those decisions and records the same bits. Both interpreters
have checked frames at every live cut.

[Exact membership](WindowsOracleExact.lean) checks the reverse
inclusion for a chosen observation of the seed-free leaf. For each
reported value a supplied seed must reproduce it with the allocation
bits read from that leaf. Only witnesses need come from this finite
set. Coverage quantifies over all seeds. A Boolean condition holds
on all the reported values exactly when it holds on every concrete
return. This concerns the supplied operands. It leaves their
derivation from arbitrary typed bodies open.

[Invocation.translate](WindowsInvocationGenerate.lean) handles a
single immediate launch with a successful switch, one yield and a
join. It also requires a terminating refusal path. The ordinary plan
must leave exactly the entry pending. [Its companion](WindowsInvocationTable.lean)
keeps every other function with a body and all specification, lemma
and example rows. It requires a model and checks every retained row.

[The invocation theorem](WindowsInvocationSound.lean) fixes the
arguments, ordinary input stream and bounds. It quantifies over
all scheduler seeds, spawn allocation streams and initial draw
positions. [Reconstruction](WindowsInvocationRuns.lean) recovers
each consumed answer from the typed continuations. On refusal
the worker contributes no answers. Every original clause has one
[closed obligation](WindowsInvocationClaims.lean) at each return,
including repeated clauses. Their validity and that of the ordinary
public claims are equivalent to the checked invocation contract.
The [comparison](WindowsInvocationVerify.lean) also checks the
ordered terms, sites, binders and hypotheses of both supplied lists.
This leaves arbitrary task entries and general call coverage open.

### Complete scalar calls to a yielding task

[Domain.prepare](WindowsDomainPlan.lean) decodes the program and checks
the ordinary companion once.
[The product](WindowsDomainProduct.lean) checks each scalar cardinality
and the overall limit before constructing the tuples. The list contains
[exactly the admissible inputs](WindowsDomainAdmissible.lean), once
each. Signed integers use machine word order. The empty product has
one tuple. [Domain.selected](WindowsDomainSelect.lean) preserves the
order and keeps exactly the calls satisfying the original `Requires`.
It checks every clause at the initial view, even when an earlier one
is false. Undefined scalar expressions and an empty selection fail.
Each row agrees with translation from the original bytes, including
when translation fails.

[Domain.equivalent](WindowsDomainContract.lean) assumes a successful
plan and no declaration recognized as a byte reader. It relates all
generated obligations on one input stream to correctness on every
stream, for every admissible call satisfying the original preconditions.
The proof obtains a model from the ordinary check. It transports the
[successful and declined executions](WindowsStdinReturn.lean) and keeps
the same postconditions, launch observations and schedule tree.
The depth and execution budgets remain fixed. A missing computation
fails the check.

[Domain.record](WindowsDomainRecord.lean) includes false obligations.
[Domain.replayedAt](WindowsDomainReplay.lean) recovers a unique row
and its two verified return lists for each argument tuple.
[Domain.verified](WindowsDomainCertificate.lean) characterizes successful
replay with the stream check. The transcript here is a list of Lean
values. Serialized package evidence and other task shapes still need
separate justification.

### A finite table for all byte streams

[Prefix.equivalent](WindowsPrefixCertificate.lean) replaces the
no-reader check with successful generation of a complete table.
[The alphabet](WindowsPrefixWords.lean) has 257 symbols. EOF uses
one position and may be followed by another byte. The two caps
limit the full scalar product and the number of words separately.
At width `n`, each selected tuple is checked `257^n` times.

[The drive proof](WindowsPrefixDrive.lean) counts completed reads
from the actual instructions and recorded advice, including calls
and returns. [The join](WindowsPrefixFork.lean) passes the worker's
remaining stream to the parent. [The bound](WindowsPrefixReturn.lean)
takes the larger of their combined count and the refusal count.
A read beyond the width rejects the row even if the extra input
would have been ignored.

[Prefix.coverage](WindowsPrefixCoverage.lean) gives a unique prefix
whose entire argument transcript replays on an arbitrary stream.
[Prefix.atCall](WindowsPrefixCertificate.lean) identifies the unique
argument row and verifies both original lists. Unread input and
histories may vary. The result covers completed reads at fixed
budgets for the immediate yielding fork. Blocking and arbitrary
interleavings still need separate semantics.

### Deriving the input width from the execution budgets

[Prefix.decoded](WindowsPrefixUniversal.lean) identifies the program
from the original bytes and checks its ordinary companion and task
registry. The proposition `Questions` quantifies over the original
argument and precondition premises. Neither `Questions` nor its
correctness conclusion inspects the list of sample inputs. For every
such call, translation must generate a report with valid obligations
on all words of the specified width.

[Each drive](WindowsPrefixFuel.lean) reads at most once per unit of
fuel. [The combined bound](WindowsPrefixBound.lean) therefore uses
`max (workerFuel + afterFuel) deniedFuel`. This explains why an
arbitrary suffix cannot change the result. [The construction](WindowsPrefixConstruction.lean)
relates these universal goals to the existence of a verified finite
table when argument enumeration succeeds. A shorter table must pass
the read-count check on each path. These results still require the
specific fork, switch, yield, join and refusal structure, the supported
postcondition generator and sufficient execution budgets.

### Immediate joins and repeated yields

[Pauses.obligations](WindowsPausesGoals.lean) starts with the original
bytes and a successful finite domain and transcript construction.
The validity premise reads only the ordered obligations for the
two exits at each leaf. The conclusion is [Contract](WindowsPausesContract.lean)
for every admissible argument satisfying the source preconditions,
every input stream and every scheduling seed and allocation stream.
[Pauses.decoded](WindowsPausesContract.lean) gives the corresponding
statement without requiring an executable argument enumeration.
The companion functions still use the ordinary proof table.

[The scan](WindowsPausesTypedScan.lean) checks the builtin declaration,
instruction and switch at each yield. [The typed path](WindowsPausesTypedBody.lean)
charges exactly one tick per yield before the join, preserves worker
accounting and installs the returned value. A zero count requires the
join at the beginning of the success arm. [Refusal](WindowsPausesTyped.lean)
retains the original rollback proof. [The scheduler](WindowsPausesRun.lean)
uses both continuations to generate the scripts and checks delivery,
the final clock, tape consumption and removal of both frames. A worker
can start after a yield or when the join blocks. The optional
[exact set check](WindowsPausesRunsExact.lean) witnesses each of the
`k + 1` granted orders and the refusal at both cursors. Establishing
this set alone makes no claim about the truth of a postcondition.

[The work list](WindowsPausesTree.lean) initially contains only the
empty word. Each probe costs one unit and uses the prefix with EOF
as the default suffix. When both paths stay within that prefix,
[the input theorem](WindowsPausesInput.lean) preserves the obligations
and the decision on any other suffix. Otherwise all 257 one-symbol
extensions replace the pending word. [Each stream](WindowsPausesPartition.lean)
matches exactly one final word. [Pauses.atCall](WindowsPausesSelect.lean)
replays the matching evidence on the original stream. Changing the
word, the return site or the order of the obligations can invalidate
the record even if every replacement proposition holds.

[The capacity proof](WindowsPausesCapacity.lean) bounds the work by
the number of nodes in the complete tree at the fuel-derived width.
[Pauses.existsReplay](WindowsPausesCertificate.lean) uses this bound
to relate existence of an accepted adaptive record to the universal
goals. The executable check can use a smaller work budget. It fails
on an unfinished traversal, a missing return or a failed exploration.
Nested spawns, instructions interspersed with yields, blocking reads
and native runtime correspondence are outside this rule.

### Ordinary execution before spawn

[Prelude.decoded](WindowsPreludeUniversal.lean) permits the number
of instructions before the spawn and the number of yields on success
to depend on the argument and input. Translation must succeed and
the actual generated obligations must hold for each admitted call
and each word of the proved width. There is no assumption about
which prefix length the program takes on any particular stream.

[The typed walk](WindowsPreludeTypedWalk.lean) records a control
answer for each ordinary step. [The two arms](WindowsPreludeTyped.lean)
start from the same captured transfer. They share all changes to
the caller's store and input. [The contract](WindowsPreludeSound.lean)
retains the original argument values for old expressions. Before
the spawn [the caller runs alone](WindowsPreludeRunSolo.lean).
[The scheduler](WindowsPreludeRun.lean) must consume exactly the
recorded answers at task 1 before using the first allocation bit.
A block exit can take a scheduler decision without costing a raw tick.

[The bound](WindowsPreludeChoices.lean) uses scheduler fuel for the
prefix plus the larger of the refusal fuel and the sum of the worker
and continuation fuel. [Each prefix step](WindowsPreludeWalkInput.lean)
reads at most one input symbol. [The suffix theorem](WindowsPreludeTransport.lean)
recovers the same ordered evidence and scheduler leaves for any
stream agreeing through this bound. Unread input may differ. This
rule does not require a finite argument product. It still requires
a single fork in the entry, a handle switch and a consuming join
after zero or more yields on the successful path.

### Schedules for ordinary Windows launches

[LaunchTape.sourceSound](WindowsLaunchReplay.lean) takes the original
public obligations and the same validation, launch and retry checks
as the Windows program theorem. It keeps the Echo result and the
original total launch bounds. The paired theorem retains every
public witness position on both architectures.

[The induction on drive](WindowsLaunchTapeDrive.lean) constructs the
singleton scheduler tree for a successful typed execution with local
effects. [The entry rule](WindowsLaunchTapeEntry.lean) applies it
under the timer scan. Both cursors consume exactly the typed answers
for every seed and spawn allocation stream. No spawn bit is consumed.
[Gate](WindowsLaunchTapeRetry.lean) retains the condition on a usable
reply and the original behavior when it never arrives.

[The executable check](WindowsLaunchObserved.lean) also handles a
specific host run outside the timer scan. It checks the return type,
schedule, result, ticks and complete consumption. [The proof](WindowsLaunchObservedRuns.lean)
recovers every answer on both cursors, including the absence of
leftovers on other tasks. [The threshold](WindowsLaunchThreshold.lean)
is exact for every replay budget. For programs with timers, the
separate [clock theorem](HostTypedClockMixed.lean) uses the history
of the actual run to decide whether the clock replies are compatible.
An observed return alone cannot establish clock compatibility.

### Exact replay with clock replies

[Timed.check](WindowsLaunchClockCheck.lean) reads the declared entry
from the request and checks that function in the decoded registry.
It reconstructs the clock readings from the typed execution and
forecasts wakeups with the actual scheduler codes. With the registry
check in place, success is [equivalent](WindowsLaunchClockVerified.lean)
to a successful clock launch on the machine cursor.

[The step proof](WindowsLaunchClockStep.lean) includes suspension and
resumption of the single runnable task. [Induction](WindowsLaunchClockDrive.lean)
gives a singleton tree for a compatible forecast. [The entry theorem](WindowsLaunchClockEntry.lean)
preserves the return, seed, elapsed ticks, final clock and reply log
on both cursors. It excludes every shorter tree budget. Every spawn
stream and offset gives the same run because no spawn bit is consumed.
The [public implication](WindowsLaunchClockPublic.lean) also preserves
the original release positions when the paired hypotheses hold.
It covers successful HostReserve calls, including those outside the
timer scan. It leaves simultaneous timers on multiple tasks open.

[The file check](HostTypedBindingsPair.lean) recomputes each Core
digest, ordered base and certificate address. It checks the build
record of the kernel against the toolchain, compares definition
and prelude labels and excludes duplicate IDs and addresses.
[The position theorem](HostTypedBindingsPosition.lean) starts from
any published claim and recovers the actual two canonical witnesses
at that index. The existing source replay supplies the proof of the
claim. Definition, prelude and goal labels come from the packet.
This check does not authenticate a compiler or an operator.

[The statement pass](HostTypedGoalCheck.lean) regenerates
the public question and its exact statement before comparing
the digest on both targets. It uses the [binder names](HostTypedGoalNames.lean)
from the decoded program and refuses an unresolved ambiguity.
[The printer](HostTypedGoalStatement.lean) uses no observer
text. This check still takes the definition and prelude hashes
from the ledger.

[The source implication](HostTypedClockSource.lean) takes
generated goals and service proofs only for the residual rows.
[The table](HostTypedClockTable.lean) requires every total
function to deliver its own contracted value above the established
bounds. On each invocation [the safety predicate](HostTypedClockPackage.lean)
matches the decoded dispatch result. An ordinary failure must
name a real resource limit. A handoff requires membership in
the residual set and the service proof. [The Windows rule](HostTypedClockBound.lean)
discharges these conditions for the empty set under any driver
and for the single Echo entry under the reference policies.
The result quantifies over admitted calls and supported programs.
It does not cover arbitrary rules v2 Core or the entire runtime.

[The combined release rule](HostTypedRelease.lean) checks the
supplied prelude bytes and [regenerates the definitions](HostTypedDefsBinding.lean)
from the same decoded Core used to prove the packet. At each public
position [the source statement](HostTypedGoalWindows.lean), goal
digest and addressed proof bytes agree on the claim. Certificate
addresses are computed separately on the two targets.

[The entry consequence](HostTypedReleaseMain.lean) instantiates
the package proof at the decoded main function, checking its body,
empty parameter list and empty preconditions. For every input stream,
allocator and budget it derives [ordinary store safety](HostTypedMainStores.lean)
up to return, limit or service handoff. The service judgment excludes
refused and stuck non-exit states and task faults. It does not prove
preservation of every worker's local store after handoff. For a total
entry the result additionally gives return above sufficient bounds.
These are conditions of this checked fragment. General rules v2
coverage and correspondence with production validation remain open.

[The executable check](HostTypedExecutable.lean) works from Core alone.
It reads the entry and regenerates the logical packet and residual
tasks. Two successful searches on the same bytes agree on all three,
even with different search limits. [The source theorem](HostTypedExecutableSource.lean)
needs validity of the regenerated public claims. It derives entry and
function correctness for every driver on ordinary programs. It derives
the service result for every reference policy and floor and for
[every slice of at least 19 steps](HostTypedSlice.lean). This threshold
belongs to the service checks. It is distinct from the initial launch
budget. A paired release can discharge the source theorem even when
its search used other bounds. Arbitrary service implementations and
Core operations outside the checker remain open.

[The worker invariant](HostTypedFollow.lean) follows the handoff
through every finite schedule of the checked Echo reference service.
[Live workers](HostTypedFollowLedger.lean) have typed current and
saved frames and the designated mutex and atomic handles. Their
ordinary ownership and retirement lists are empty. Completed workers
return unit. This result does not describe the parent store after
handoff or the lifetime of the shared cells.

[The specification interpretation](HostTypedMeaningWindows.lean)
checks the definitions on the same Core as both release packets.
Every model satisfying the decoded equations agrees on the checked
argument domains. This restriction matters. On an empty byte list
at index zero [the Workspace equations](HostTypedMeaningTotal.lean)
give one and the guarded recurrence gives zero. The public
[visit precondition](HostTypedMeaningVisit.lean) requires an index
strictly below the byte count. It excludes that input. The result
for calls alone leaves expressions in inactive branches separate.

[The exact scheduler clock](HostTypedChargeExact.lean) works for
any Core program, entry index, seed, fixed depth and finite stream
of answers. Running with one step per answer cannot exhaust the
step budget. The final charged count of that run is the minimum
step allowance, on either cursor. Paying it preserves the entire
result, including other faults. [A smaller budget](HostTypedChargeCut.lean)
reaches a common state on the same prefix and fails on the next
charged instruction. Lock waits and unpaid control transitions
remain in the prefix. This result gives no fairness guarantee.

[The Workspace transfer](HostTypedMeaningRestored.lean) checks
every public claim for calls to the guarded recurrence. It uses
[the active path](HostTypedMeaningPaths.lean) for conditionals and
implications. It proves the original claims under the guarded
interpretation without requiring that interpretation to satisfy
the unrestricted equation on an empty list at zero. It requires
an empty internal list and checks every published position.

[The frame check](HostTypedFramedSource.lean) adds two conditions
to the executable search. The [carrier scan](HostTypedCarrierPacket.lean)
constructs an environment over the original variable names, using
slice carriers for logical sequences. The [listener check](HostTypedParentWrite.lean)
verifies the two atomic destinations on the service branch.
For all reference policies, floors and supported slices the
[main task](HostTypedParentMain.lean) stays live in each reachable
running pool. It retains a typed store, unused allocation stock and
the same ordinary owners up to permutation. The proof includes the
worker invariant and the type of each atomic cell. It does not
require termination or scheduling fairness.

[The false-claim control](HostTypedCarrierControl.lean) distinguishes
the two binder interpretations. The original unrestricted Fit
judgment has no constructor for a sequence. In a context with one
such binder it accepts even a false proposition without premises.
The corrected carrier check admits every list of element images of
the required type and rules out that false claim. This is a control
on the Lean transcript judgment. The call laws have separate proofs.
An inhabited binder environment alone says nothing about whether
all hypotheses can hold together.

[The source implication](HostTypedProgram.lean) reads only Core and
search limits. Its conclusion combines entry and frame safety with
the [ordered interpretation](HostTypedMeaningPacket.lean) of the
regenerated claims. The [paired reader](HostTypedProgramRelease.lean)
gets the same premise and all public goals from the two original
releases. [Each statement](HostTypedMeaningPublished.lean) has a
position in both ledgers, the corresponding two addresses and a
meaning on the original declared names.

[Scope independence](HostTypedCarrierClosed.lean) holds for every
interpretation. Two valuations that agree on the declarations agree
on every premise and conclusion. Quantifiers use the unmodified
domain check. A payload declaration only binds the selected arm.
[The transfer](HostTypedMeaningQuestions.lean) checks the bounds
required by the interpretation or proves the sequence questions
directly with list values. It does not infer those questions from
the empty sequence domain. The interpretation covers the supported
definitions and their guards. It is not a semantics for arbitrary
recursive specifications or a proof of every source postcondition.

[The checked execution rule](HostTypedRunning.lean) uses one
interpretation for the regenerated questions and for calls in the
contracts of all executable functions. The [scan](HostTypedMeaningContracts.lean)
checks the guards on the four clauses that need them. It uses
[returned loan slots](HostTypedMeaningLoans.lean) for Ledger,
[both parser results](HostTypedMeaningPortPost.lean) for Echo and
[the traversal domain](HostTypedMeaningVisitPost.lean) for Workspace.
Its [package conclusion](HostTypedMeaningScheduled.lean) includes calls
outside the entry point and uses the same scheduling hypotheses as
the frame proof. Five Echo field comparisons pass through a conversion
represented by a unit value in the current specification model. This
theorem alone does not establish the intended field comparisons.

[Shared frames](HostTypedSharedMain.lean) link the worker's two
handles to the published cells. Every reachable running pool with
a live worker retains the mutex and the atomic cell. Neither identity
can be removed or reassigned in later running states, even if that
worker has retired. The sent and received counts stay bounded with
sent at most received. Both grow monotonically. The separate atomic
counter is a residue of a nondecreasing natural count and can wrap.
The proof does not describe reclamation after final exit.

[The strict rule](HostTypedStrict.lean) applies an extra check to
the actual field comparisons in the two Echo preconditions and three
postconditions. [The callback](HostTypedStatsEntry.lean) returns the
saturated and clamped values on every successful execution, including
on an unordered pair. [The contract table](HostTypedStatsTable.lean)
requires the comparison on entry and proves the corresponding
postconditions on ordinary returns and task exits. A conversion
outside the recognized cases makes this check fail. This stronger
rule covers the gap in the original interpretation described below.

[The oracle result](HostTypedStreamLimit.lean) considers any answer
stream at fixed depth, independently of the contracts. At each step
budget `k` the [result](HostTypedStreamResult.lean) depends on at most
`8*k+3` replies. If every prefix stays live with sufficient steps, the
amount spent at prefix length `n` satisfies `n ≤ 8*spent+2`. Every
finite clock then fails on its first unpaid instruction. Otherwise
there is a unique terminal state and an exact minimum step budget
for it. [Both cursors](HostTypedStreamCursors.lean) agree up to
erasure. Terminal states include faults, rejected operations and
deadlocks. The control result alone neither classifies the actual
Windows process nor equates this interpreter with the host service.

[The lifetime rule](HostTypedLifetime.lean) extends the strict rule
with the lengths of the mutable slices at each successful return.
[The slice proof](HostTypedSpans.lean) first checks a closed set of
call targets and excludes the two allocation intrinsics that could
change the projected run. It transfers the actual result to the
host machine and applies its saved length invariant. The same rule
covers the two loans in Pair and the recursive call in Workspace.

[The exit proof](HostTypedExitMain.lean) recovers the two Core drops
on the listener's successful zero exit. [The heap calculation](HostTypedExitSettle.lean)
uses the remaining references in the task rows, including auxiliary
slots. A live worker prevents erasure of either published cell.
An unreferenced cell can be erased once. The scheduler exposes only
the exit value. These statements concern the projected heap and
do not observe native deallocation or cleanup on a fault.

[The joint budget proof](HostTypedHeightBoth.lean) determines the
least depth and the least step allowance for each finite answer
stream. The [event check](HostTypedHeightStep.lean) counts an extra
frame only for a push. It covers calls, lock callbacks, waits and
scheduling across stacks. With either limit too low the result is
a depth or step fault. With both met the entire state agrees with
the reference run. The [stream theorem](HostTypedHeightOracle.lean)
removes the need to fix a depth in advance. Either every invocation
exhausts a resource, or one terminal state has a least budget pair.
A terminal state may itself be a different fault.

[The contract result](HostTypedSpecReturn.lean) starts with the
decoded program, the accepted checks, valid goals and admissible
arguments meeting the preconditions. A successful call then yields
the typed input and output clauses, together with the slice lengths.
[The expression proof](HostTypedSpecVerified.lean) checks regular
clauses, and the five recognized refinements still read the actual
fields. Sequence lookup has the documented default in the model.
A type proof alone does not show that every index is in range.

[The cursor transfer](HostTypedHeightTransfer.lean) preserves the
least pair of limits and the terminal result after erasing the
cursor. The two interpreters can use any common stream of answers.

[The refusal proof](HostTypedRefusalDisposed.lean) follows the
captured Shared clone into the destructor on a refused spawn.
It keeps the two parent cells, the task registry and the next
identifier unchanged even with other live or completed workers.
[The source result](HostTypedEnforced.lean) applies the check for
all the admitted drivers and slices.

[The read proof](HostTypedIndexed.lean) uses the successful call
to recover the return conditions. For each guarded index directly
in an executable clause, [the path proof](HostTypedIndexPath.lean)
supplies the actual child. The check follows implications, ordered
conjunctions, option cases and bounded universal quantifiers. This
uses admissible inputs satisfying the preconditions. Indexing inside
the bodies of called definitions requires a separate argument.

[The guarded evaluation](HostTypedReadRelation.lean) uses a
successful list lookup at each reached sequence index in a clause.
It evaluates call arguments first. A read-free subtree keeps its
ordinary meaning, including the interpretation of any call inside.
[The soundness proof](HostTypedReadSound.lean) establishes uniqueness
and excludes any result for a negative or out-of-range index.

[The ordered check](HostTypedReadCases.lean) establishes the next
evaluation using only earlier read-free premises. Input checking
does not require the input contract to hold. Output checking uses
valid inputs and the actual successful call. With all the generated
goals, each ordinary clause of that call evaluates uniquely to true.
The five field refinements keep the separate record interpretation.

[The definition check](HostTypedDemandPackage.lean) tests the
original guards in the specification table. It checks each reached
read, update and subrange in the supported bodies, including the
recursive arguments. Division and remainder require a nonzero
divisor. [The combined rule](HostTypedReadProgram.lean) checks this
on the same program as the clause proof. A permitted domain witness
supplies arity and explicit guards. This does not yet give a typed
witness for every recursive use or termination of general recursion.

[The single-target check](HostTypedSingleSource.lean) takes one
Windows target, the original Core, prelude, one Ofuda and its
ordered certificates. It regenerates the goals and definitions and
checks the original labels. [The position proof](HostTypedSinglePosition.lean)
recovers the canonical bytes, statement and meaning at every
published position. The same file cannot pass for both targets.
[The pair proof](HostTypedSinglePair.lean) shows that the paired
run entails both individual results. Matching production inputs
and signatures still require the release comparison.

[The recursion check](HostTypedSingleRecursive.lean) uses the same
input bytes and table. Each declaration has a permitted argument
list with all the declared carriers. On admissible inputs meeting
the preconditions, [the first calls](HostTypedDemandRoots.lean)
start from the actual arguments of the clauses. After return they
use the successfully restored store. In each supported recursive
body an active edge preserves the input types and decreases a
natural measure. [The chain](HostTypedDemandClosure.lean)
ends within the original measure, for both snapshots and all
binder valuations. These are specification calls, separate from
termination of the service itself.

[The field proof](HostTypedExposedFields.lean) recovers the two
actual children of the record from successful concrete reads.
[The comparison](HostTypedExposedOrder.lean) gives both true and
false results. It removes the outward coercion only on the checked
field operands. Ordinary expressions stay unchanged. The original
bytes, labels and counterexamples stay unchanged too.

[The uniform clause proof](HostTypedExposedSource.lean) now gives
each requirement and guarantee the same guarded evaluation with a
unique true answer, for admissible calls that meet their precondition
and return successfully. It uses the incoming value for a requirement,
the final exclusive slot for a mutable argument and the actual result
for the constructor.

[The call proof](HostTypedExposedPaths.lean) starts from the clauses
in both views, for every binder assignment. A selected site supplies
the argument list and the result type of its declaration. The domain
is preserved along every path. [The descent proof](HostTypedStrictNestedPath.lean)
orders different declarations by index and recursive calls by the
measure of the arguments. It includes only active recursive edges
and conservatively includes both branches for other calls. These
checks concern the supported specification shapes and do not prove
that the executable service terminates.

[The entry proof](HostTypedEntryEquivalence.lean) reads requirements
from left to right before starting the function. For an admissible
input within the declared slice bounds it either finds every clause
true or produces [one first failing position and value](HostTypedEntryDecision.lean).
No prior precondition proof, receipt or returning run is needed
for this decision. In [Pair](HostTypedEntryPair.lean), a mismatch
with the required lengths of four and three fails at the first clause. Only when
both lengths match does the second clause compare the first bytes.
[The contract](HostTypedEntrySource.lean) now uses the same evaluation
relation at both ends of a successful call.

[The exit proof](HostTypedExitWindows.lean) follows Echo after a
zero exit is enabled. Every further running prefix retains the
parent and accounts for both drops against the current worker
values. [Reclamation](HostTypedExitCriterion.lean) requires no live
worker and no other listener alias. Both checked shutdown frames
satisfy the alias condition, including the empty record in slot 38.
This does not require the scheduler to run every worker to completion.

[General lexicographic recursion](HostTypedLexSource.lean) accepts
a finite list of local integer or sequence length measures.
A recursive edge decreases a selected component and preserves
earlier ones. Later arguments can reset without a global bound.
Calls to an earlier declaration also remain possible inside arguments.
[The interpretation proof](HostTypedLexMeaning.lean) constructs a model
of the equations and proves uniqueness. The checker retains the original
generated goals and any outstanding driver obligations.

[The example](HostTypedLexCases.lean) decodes a 3,000-byte program.
Its postcondition depends on a nested call that resets the second
argument. Three decrease claims and the postcondition hold. Changing
the expected answer preserves decoding and generation but falsifies
the goals. [The inconsistent example](HostTypedLexEmpty.lean) has no
model. Quantifying only over models would then make every packet
valid. The explicit interpretation check refuses it at any depth.

[After the final worker](HostTypedExitLast.lean), an enabled exit
of the listener is the only remaining step in the reference model.
The proof permits completed tasks to remain in the table. It does
not assume eventual worker retirement or prove physical reclamation.

[Mutual recursion](HostTypedGroupSource.lean) permits a call to
another declaration in the same group. The measures may occupy
different argument positions. Within one group a call must decrease
the tuple, or preserve it and decrease a finite phase. Calls outside
the group lower the group level. The equation solution is independent
of the accepted hints. [The stronger check](HostTypedGroupAudit.lean)
requires a witness for each binder list and confines references to
declared slots. Here a proof in the constructed model suffices for
all solutions. A witness for a binder list does not make every
branch premise satisfiable.

[The two-function example](HostTypedGroupCases.lean) uses different
arities and reordered arguments. A change in the postcondition
leaves a model and changes the verdict. No single coordinate with
a phase proves this example. [A different cycle](HostTypedGroupCycle.lean)
has no model and is rejected.

[After an enabled return](HostTypedExitSchedule.lean) on the Windows
reference machine, the only way to exceed a proposed step bound is
to take that many worker steps without ending the run. A decreasing
allowance on reachable worker actions suffices for a finite bound.
[When all live frames are returning](HostTypedExitDrivers.lean),
the exact worst case is one step per live frame. Some schedules retire
all workers before the listener exits. Other schedules may exit earlier.
This is a bound on that suffix, with no fairness premise.

[Deadlines](HostTypedDurationSource.lean) now start at the original
task handoff. The scheduler has a finite list of observable
successors. [The answer table](HostTypedDurationReplies.lean) includes
both wake and cancellation, as well as checked lock replies. Local
choice transports across observations and allocation offsets, even
when a renaming identifies states. At every reached state either
a single infinite execution exists or an actual path to a legal
exit attains the least uniform bound. The entry proof establishes
progress and return contracts in every model of the equations.
No fairness assumption or worker allowance is needed. This result
allows infinite runs. It does not put a finite bound on arbitrary
listener requests.

[Projected reservations](HostProjectedAll.lean) extend the host
interpreter at direct mutable places. A checked straight-line body
can read dynamic subscripts, build structural values and invoke
vector reservation through an array or vector projection.
[Existing successes](HostProjectedDrive.lean) carry over. For
a named input the static check excludes invalid operations.
A rejected bound identifies the actual subscript at a reached
check. The stronger entry check follows both allocation choices
up to the last subscript check. With sufficient resources it
proves a typed return, exact ticks, distinct ownership and grant
accounting for every allocation oracle. It does not check
arbitrary control flow or borrowed dynamic projections.

[Payload accounting](HostPayloadTrace.lean) sums handles on
stacks, in completed tasks and inside published cells. The local
balance premise counts only the participants in a transition.
[The last drop](HostPayloadRelease.lean) cannot retire an allocation
while a task and a cell both own it. In [the exchange](HostPayloadCost.lean),
a failed launch makes the parent perform the swap. Either way it
gets both lists in order. Seven transitions suffice and there is
a path of length seven. This example supplies its own machine and
lock relation. Other programs still need local balance proofs.

[Affine summaries](HostTypedSymbolicSource.lean) cover groups of
mutually recursive integer functions with a nonnegative leading
argument, arbitrary signed remaining arguments and no declared
preconditions. Induction uses the checked rank. Review depth
bounds the syntax. [The addition example](HostTypedSymbolicExecution.lean)
covers every pair of unsigned 64-bit inputs whose sum fits and
includes a call at the upper boundary. A changed return cannot
pass with any hints under the checked interpretation.

[Direct projected calls](HostProjectedCallsEntry.lean) carry the
borrowed path into the callee and restore the caller on return.
[The ownership proof](HostProjectedCallsInventory.lean) covers
every reached prefix even when recursion continues forever.
[The return guarantee](HostProjectedCallsAll.lean) requires
a checked call table and coverage over allocation responses.

[Recursive preconditions](HostTypedGuardedSource.lean) now come
from the original declarations. For each function the checker
requires a concrete argument list satisfying those clauses. It
then proves domain preservation for every admitted call. The
[changed recursive edge](HostTypedGuardedNegative.lean) decreases
the rank but violates a callee precondition at inputs (1, 1).
The check handles affine comparisons with a nonnegative first
argument. Each arithmetic implication uses up to two premise
rows and a nonnegative constant.

[A control bound](HostProjectedRankBytes.lean) uses the decoded
program to track one false flag and follow the possible branches.
A bound r suffices for the fuel and step limits at any depth
strictly above r. With proved literal indices in fixed-size rows,
[the stronger check](HostProjectedRankAll.lean) establishes return,
ownership and correctness for every allocation policy without
enumerating its outcomes. Other indices may still go out of bounds.

[Slot accounting](HostPayloadCorrect.lean) checks the initial heap,
the references in each reachable pool and the references in its
result. A result check alone can miss [an abandoned worker or
published cell](HostPayloadAbandoned.lean) even when that slot
holds no references. The new rule requires both to be gone at
return. The supplied handle interpretation, initial heap and
response coverage are still premises. The Echo constructor
retains cells on denial. A [separate drop proof](HostPayloadRetire.lean)
shows that cleanup clears them while preserving the cell counter.

[Weighted certificates](HostTypedWeightedSource.lean) allow linear
combinations of premise rows and integer cuts when the divisor
divides every variable coefficient. Replay checks the order of
claims and branches. The [comparison](HostTypedWeightedGains.lean)
keeps every success of the guarded checker at the same budget and
checks two more claims in a mutual definition. Increasing the
joint bound preserves descent but makes claim 4
[false](HostTypedWeightedNegative.lean).

[Checked indices](HostProjectedRangeAll.lean) can come from strict
upper bounds on `usize` inputs in the decoded contract. The proof
tracks copies, tickets and direct calls for fixed-length rows.
[The entry check](HostProjectedRangeAdmit.lean) tests the supplied
values and resource limits. The universal result ranges over
allocation choices and all named inputs that meet the preconditions.
The checker forgets bounds at returns.

[The ownership rule](HostPayloadSettled.lean) starts at the task
pool reached by the decoded entry. Each edge can now request a
sequence of allocations, binds, clones, moves and drops. The
checker executes those requests with the original allocation
oracle and compares the new reference counts with the next pool.
[Every path](HostPayloadHistory.lean) has a corresponding heap
history. At return the rule requires a single remaining task,
a handle-free result and permission to release each occupied
cell. [Any order](HostPayloadSwept.lean) containing each root once
retires the same owners. This is a projection at return. The
policy relating scheduler steps to heap operations and the initial
heap are inputs to the proof.

[Bounded search](HostTypedSearchSource.lean) proposes recursive
equations using the origin and unit vectors. A shared first
coordinate supplies the decreasing rank. The proof checker
[reads the proposal](HostTypedSearchTransport.lean) independently,
reconstructs the claims and checks every cut. Matching the samples
is insufficient. A nonlinear edit multiplies two inputs and
changes the result at (1, 1, 0) while agreeing on all samples.

[Dynamic lengths](HostProjectedLengthAll.lean) extend the index
check to strict comparisons against the length of a whole array,
vector or slice. Moves and loans carry those facts along with
the owner. A [general transfer rule](HostProjectedLengthTracker.lean)
separates progress of the projected machine from the particular
bound analysis. Facts about subranges and nested dynamic rows
still require separate proofs.

[Scheduler handoff](HostSettlementContinue.lean) puts the projected
heap check at the reached Core control point. A bounded task
proof supplies the dispatch deadline from the actual prelude and
the remaining ticks. [Package replay](HostSettlementRows.lean)
can use this rule for any residual body. It retains the safety
checks at small budgets and the common depth and step thresholds
for total functions.

[Echo replay](HostSettlementReleased.lean) checks the original
packet and all bodies other than entry 10. For that entry it
proves the submitted request and, separately, the original setup
request for every allocation oracle denying either wrapper. The
[forced path](HostSettlementForced.lean) ends with status 2 after
exactly three scheduler steps on the first denial or six on the
second. When both wrappers succeed the continuation depends on
the driver. [The renewable reference service](HostMixedShutdownWorkerReady.lean)
has a separate proof. The per-request result alone cannot supply
the required quantifiers over all environments.

[Multiple helper calls](HostTypedBridgeSource.lean) can use
different argument counts, contracts and branch lengths. For
each covered call the proof recovers the original body and the
callee from ordered declarations. The [five-claim example](HostTypedBridgeReplay.lean)
uses the Files clock declaration. Omitting either helper leaves
the caller pending. The [false return](HostTypedBridgeFalse.lean)
disagrees with the computed value by one. The new rule covers
by-value calls in finite branching code.

[Projected execution](HostProjectedClockPackage.lean) preserves
the two scheduler cursors and owner inventory for certified total
entries. [The Windows rule](HostProjectedClockWindows.lean)
uses a separate check that the original program has no projected
reservation intrinsic. It preserves ordinary returns, exact
resource refusals and the original service obligations on handoff.
All fifteen Windows inputs satisfy the absence check. A wrapper
around Files exercises an actual reservation separately.

[The parent inventory](HostParentTransfer.lean) counts live and
retired ordinary owners in the active frame and every suspended
caller. With empty arguments this count is exactly the number of
allocation grants since entry. A refusal advances the draw cursor
without creating a name. [The paired rule](HostParentRelease.lean)
applies at every ordinary prefix reaching handoff and retains the
worker theorem for subsequent schedules.

For a reached shutdown poll, [the continuation proof](HostParentReached.lean)
recovers worker credits from the replay. Every successful continuation
has a bounded number of turns and preserves the listener descriptor,
capacity and accepted count. [The executable check](HostParentCheck.lean)
is equivalent to the full account, including the two handles in the
auxiliary frame and the corresponding empty ordinary slots. This
permits retired identities, while the live ordinary owner list and
loan list must be empty. A shutdown poll with its layout, counter and
budget premises is required. This leaves the earlier listener loop
between handoff and shutdown to be connected.

[Grant accounting](HostGrantedRelease.lean) checks the two successful
setup draws for the original Echo request. The reference service
retains its existing correctness result. Separately, the shared heap
projection opens two wrappers, clones their references for each worker
and retires the worker references. [Transport](HostGrantedReach.lean)
allows every allocation oracle that grants both setup draws. The
ownership check covers every permitted selection through the specified
depth. It tracks identities and reference counts, leaving payload
values to the source semantics. The concrete check uses twelve
dispatches and space for two workers.

[Projected return obligations](HostProjectedGoalQuestions.lean)
pair every symbolic return route with every original postcondition.
A route names the parameter whose logical image is returned. Moves
can change its slot. Reserving space at a projected address preserves
that image even when the physical vector and retired names change.
[The source implication](HostProjectedGoalCorrect.lean) applies the
corresponding claim to the reached return under the given input
conditions and budgets. The [table check](HostProjectedGoalTable.lean)
does this for every executable declaration. The checker can compare
fields, lengths and typed sequence reads under conjunction and
universal quantification. It forgets an origin if the operation has
no transfer rule. It assumes the modeled term interpretation and
does not check general clause formation or production agreement.

[The nested length check](HostProjectedRowsChain.lean) reads a strict
upper bound on an index from the length of a selected sequence.
It follows arbitrarily many index projections, matching the copied
indices and the moved container to their original parameters.
[The path theorem](HostProjectedRowsResolve.lean) follows the real
tickets at the resolved offsets and proves that each logical read
selects that same child. [Input admission](HostProjectedRowsInput.lean)
rejects a missing element even if the logical default would make
the final comparison true. [The execution rule](HostProjectedRowsAdmission.lean)
retains the earlier literal and whole-row checks, the control price
and exact allocation accounting. The extra rule concerns copied
subscripts on index paths. Slices with computed endpoints and other
projections still need their own bounds.

[Worker lifetimes](HostGrantedFamilySource.lean) also admit a
path proof without a fixed schedule depth. After the six setup
dispatches, the frame condition requires a live listener, the issued
worker roster, two references per live frame, cursor two and no
pending atomic option. [The lift](HostGrantedFamilyLift.lean)
accounts for each new worker and retirement in the actual task table.
The required workspace depends on the number of issued workers,
including retired workers. It is independent of the number of turns.

For a checked trajectory the scanner supplies the frame condition at
each step. For all finite schedules the theorem assumes the condition
at every reachable running state after setup. At each such endpoint,
[the account](HostGrantedFamilyTrail.lean) records both setup draws,
the live reference counts and the balance after releasing all roots
in any order. This last operation is a projected cleanup. The rule
does not prove that arbitrary service inputs reach cleanup or that
the native runtime performs that operation.

[The issued worker proof](HostIssuedPairSource.lean) checks both shared
wrappers across all 48 auxiliary slots at birth and follows the
worker through suspension and retirement. It supplies the worker
premise of [the frame argument](HostGrantedPreserveTransport.lean)
for a paired release. [The setup rule](HostGrantedSeedRelease.lean)
forces the six pre-fork turns for every oracle granting the first
two allocations. Together these proofs cover the running prefixes
from handoff, including the interval between publications, if subsequent listener
actions preserve the frame at task 1. This last condition is separate
from worker preservation.

[The direct call rule](HostProjectedCalleeCorrect.lean) tracks the
origin of a reserved length across a move, a shared loan and whole
exclusive writeback. It forgets the affected root on interior
writeback. [The package theorem](HostProjectedCalleeTable.lean)
checks every executable body in the decoded table. For an
[admitted input](HostProjectedCalleeAdmission.lean), the row
conditions and resource checks yield a scheduled return satisfying
the postcondition for every oracle and interpretation. This covers
the supported projections and calls. A general derivation of each
callee precondition and agreement with the released Ukehi goals
remain open.

[The uncapped listener](HostGrantedBirthListener.lean) discharges
the slot-one condition above. Its proof reads the limit from the
decoded handoff and tracks the two live shared wrappers through the
accept loop, successful forks and charged refusals. It aligns the
scheduler's six forced steps with the source publication chain.
[The resulting theorem](HostGrantedBirthRelease.lean) combines a
paired Windows release and a successful uncapped setup check. For the
original Echo request and every oracle that grants both allocations,
it covers every finite running prefix from handoff, with workspace
chosen by the issued worker count at that cut. It imposes no bound on
scheduler depth.

[No exit is reachable](HostGrantedBirthEnd.lean) from this specific
handoff on two grants. In particular there is no finite termination
bound. The absence of an exit alone cannot rule out blocking or
establish fairness.

[All four answer pairs](HostGrantedRefusalComplete.lean) now use
the same heap policy on the original uncapped Echo input. The
[combined reader](HostGrantedRefusalTimeBound.lean) consumes both
Windows archives, the shared Core and the checked prelude. Every
running cut balances for every allocation oracle. A task exit is
reachable exactly when either allocation fails. On the first refusal
every schedule returns byte 2 in three steps. On the second it takes
six. All cleanup orders release every wrapper. Neither path issues a
worker. These deadlines refer to scheduler steps from handoff.

[Call-site preconditions](HostProjectedEdgeTable.lean) are generated
at each covered direct call in the projected fragment. The checker
constructs typed binders and closed precondition obligations, using
slice carriers for vector arguments. [The execution proof](HostProjectedEdgeCorrect.lean)
recovers the arguments actually lent at a reached call and establishes
the callee requirements from validity of the generated obligations.
This covers the tracked argument origins and supported control paths.
The complete Ukehi transcript and general contract definedness still
need independent proofs.

[Metered handoffs](HostGrantedGeneralRelease.lean) can start with
a nonzero allocation cursor, a different observation and a separate
caller budget. The six checked publication steps establish the
starting account. The projection rebases the allocation tape and
records the two granted allocations at their original offsets.
[Progress](HostGrantedStreamHandoff.lean) for decoded Echo handoffs
with no arguments and positive starting depth does not require grants.

[The scheduler construction](TaskFairSchedule.lean) starts at any
reachable running cut of a machine that can always step and cannot
terminate or fault. It requests every task ID arbitrarily late.
Every continuously enabled task therefore runs again. A
[counterexample](TaskFairStarvation.lean) shows why this is an existence
result. Always selecting the first of two runnable tasks is legal.
[The application to Echo](HostGrantedStreamAll.lean) supplies such a
continuation in the original semantics for every accepted uncapped
handoff with both grants. Every projected cut on that same schedule
balances. This establishes neither a response deadline nor fairness of
the Windows runtime.

[The concrete account](HostGrantedTrackRelease.lean) follows the
original Echo driver from the checked handoff. It reads all 48 owner
slots, charges on the relative cursor and uses the number of issued
worker IDs as the workspace allowance. It covers every reachable
running table even after workers retire out of order.

[The precondition checker](HostProjectedDutyLive.lean) also establishes
definedness on the actual argument lists of reached direct callees.
For the admitted syntax, [the generator](HostProjectedDutySame.lean)
agrees with the ordinary premise and demand rules when both succeed.
[The observer](HostProjectedDutyPair.lean) matches the ordered rows
against Core and Ukehi bytes. Selected reads must be safe under the
preceding facts for any typed, length-admissible arguments. This does
not assume the truth of the preconditions, nor does the comparison
authenticate the observer digests.

[The compound checker](DataCompoundSemantics.lean) now admits
quantified ghost branches, checked lemma substitutions and recursive
specification equations in one program. It infers phases for supplied
levels, measured arguments and scan depth. Every accepted interpretation
agrees on the values and truth of the declared specifications. The
regenerated goals do not depend on which successful plan was chosen.
Under those goals, the original decoded package meets the ordinary
call theorem at every entry.

[Closed predicates](DataCompoundClosed.lean) can be computed in either
polarity from literal integer and Boolean arguments. The computation
follows the selected conditional branch and rebinds every argument on
each call. [The proof](DataCompoundEquation.lean) is relative to the
original defining equations. It leaves unsupported forms and exhausted
bounds open. The [ordered file route](DataCompoundFiles.lean) replays
the existing arithmetic evidence on identical rows when both routes
succeed. Its goal and base digests are inputs. The test files do not
establish the identities of a release.

[Automatic publication](HostGrantedPublishRelease.lean) derives the
six startup observations from an accepted Echo handoff. Entry shape,
depth, frame types, the two grant answers and the cap field suffice.
[The scheduler result](HostGrantedPublishFair.lean) carries the direct
account on the same original tables as the fair continuation, without
a supplied startup trace.

[Postcondition reads](HostProjectedEnsurePackage.lean) now use the
entry arguments, the result and the returned versions of exclusive
arguments. The ordinary checker connects the generated declaration
rows to reached returns and resource limits. For the admitted
clause grammar and nonslice results a successful call satisfies the
postconditions, with sufficient budget thresholds for total bodies.
For Echo's parent the [observer result](HostProjectedEnsureObserver.lean)
establishes declaration correspondence separately.

[Symbolic specification calls](DataEquationApply.lean) expand using
the original parameter slots and actual arguments. Agreements between
values and between predicates use separate renderings. The
[checker](DataEquationPackage.lean) accepts a common expansion on
either side of an equation, or a hypothesis yielding the same formula.
[The host generator](DataEquationGenerated.lean) proves that the
remaining positions suffice exactly for all its public claims. It
retains every scheduler duty. [Receipt replay](DataEquationEvidence.lean)
still binds the original bytes and statement at each position, also
when the source check succeeds independently.

[The Windows checker](DataCarrierWindows.lean) takes just the original
Core bytes. It decodes the program, reconstructs its entry, regenerates
the packet and checks its definitions, frames, and call domains.
[A route hint](DataCarrierRoutes.lean) can only suggest a library
proof to rerun on the same bytes. If it fails or there is no hint, the
checker must prove every row directly. It needs no Ukehi output, Ofuda,
receipt file, or supplied digest. The array rules include the checked
recipes, and the octet rule compares the input to its proved instance.
The result does not authenticate a binary or a release.

[The arithmetic method](DataArithmeticMethod.lean) preserves the 79
equation proofs and closes 592 of 847 public positions on its own,
including all 28 transfer positions. The other 255 are open to this
method. With the library proofs the [entry theorem](DataCarrierDecision.lean)
applies to all fifteen inputs, including the 233 public Echo claims
and the separate service entry at slot 10. The supported Echo drivers
still require a slice of at least 19 and the modeled worker budget.

[The typed interpretation](DataCarrierModels.lean) covers all 852 rows,
including the five internal obligations. Every context has a valuation.
The 13 contexts containing sequences allow arbitrary simultaneous lists
of typed elements while retaining other variable bindings. A method
may [weaken the solver context](DataCarrierRelax.lean) by discarding a
sequence typing premise. The actual claim and its hypotheses must
still hold at every original typed valuation. These checks concern the
accepted program class. The rules for arbitrary v2 Core remain open.

[Echo on the source bytes](HostGrantedCoreAll.lean) now obtains
positive depth from the actual handoff. At every reachable running
pool the checked service has a next step. An exit is reachable or
there is a weakly fair continuation. This includes refusal and does
not require a funding assumption. With both grants, sufficient depth
and no cap, [the stronger result](HostGrantedCoreFair.lean) excludes
exit and supplies such a continuation with both heap accounts at every
cut. The proofs quantify over supported slices from 19 upwards, the
renewal minimum, policy and input tape.

[Postcondition calls](HostProjectedAppliedPackage.lean) use the
arguments and returned store. Generated duties supply the guards.
The interpreted definition must have a defined body and the call must
respect the recursive domain and rank. Six further ordinary functions
qualify. The remaining three use Option matches in Divrem and Search.

[Guarded arithmetic](DataArithmeticGuarded.lean) proves the remaining
ten direct positions in Files, Crypto, Pair and Octet, including reads
outside updated regions. The four checks use the regenerated packet
and compare the previous open positions before solving them.

[The cooperative result proof](HostScheduleResultWindows.lean)
strengthens the two-decision replay of each live prefix. Every slot
still in the concrete pool has the same live continuation or returned
payload in the replay table. An immediate join delivers that payload.
Detach discards it. Both remove the concrete slot. The table can keep
a completed entry after its concrete slot disappears. Neither the
cell store nor the runtime scheduler is identified by this proof.

[Option matches](HostProjectedOptionPackage.lean) cover both Divrem
bodies and binary search. The postcondition checks for ordinary
packages now reach all 23 bodies with nonempty postconditions and
all 52 clauses. The parent route checks the matching branches in
Echo's port parser. [The field rules](HostProjectedFieldsPackage.lean)
also use the actual projections in the sender, callback, constructor
and recorder. Each comparison still checks the observed rows.

[Arithmetic branch selection](DataArithmeticBranching.lean) extends
the direct method. Guarded substitution and reads brought its total to
604 public positions, and branch reasoning added 38. The remaining
205 refer to this general method alone. The combined Windows checker
continues to use the separate library proofs.

[Join handoff](HostScheduleResultWindowsTransfer.lean) follows a worker
return when the cooperative pool has a blocked joiner. The first waiter
has no old result or wake. Its saved continuation remains available as
the worker retires. The scheduler either delivers the value immediately
or preserves it through each intervening live step and delivers it on
the first selection of that waiter. A finite run can end with the value
still queued. This proves neither fairness nor agreement with the Windows
context switch.

[Postcondition coverage](HostProjectedAllPostsPackage.lean) takes the Core
bytes alone and checks each function with a body and at least one
postcondition. [The return theorem](HostProjectedAllPostsAnswers.lean)
assumes admissible inputs, the refined precondition and a meaning that
satisfies the declaration equations. It gives a matching resource refusal
or a replay of the return with the postconditions and recursive domains
established. For nondivergent functions a sufficient budget works for all
host and allocation replies. The four field cases use the separate field
interpretation. Observer comparison is a separate check.

[Interval and case analysis](DataArithmeticDecision.lean) discharges
16 further public claims, including the last 15 in TLS. This brings
the direct method to 658 of 847. The remaining 189 positions still
use other proofs in the combined Windows checker.

[Reclamation](HostReapWindows.lean) extends the cooperative replay
with explicit join actions. A live prefix admits one replay with the
same saved stack, held result or absent slot at each cut. The replay
uses two decisions per original tick and two per collected value.
A collection may consume a completed result only after the concrete
queue has released it. The auxiliary machine makes these joins explicit.
It does not model the native context switch or cell contents.

[Runtime bounds](HostHeapResidueEntry.lean) allow an index computed by
a remainder immediately before a bounds check. [A guarded branch](HostHeapIndexGuardEntry.lean)
can instead use the original index after comparing it with a positive
literal within the array extent. Only the true arm receives this fact.
Both routes retain the stock accounting for projected vector loans
and recursive calls. Other index expressions remain open.

[All ordinary bodies](HostProjectedOrdinaryBodiesPackage.lean) share
one interpretation. For admissible, size-bounded inputs, the proof
identifies a failed precondition or gives typed execution with ownership
restoration, checked postconditions and explicit limits. Nondivergent
calls have a sufficient budget. The stronger return guarantee requires
a supported result type, which all 73 ordinary bodies have. Echo's one
scheduled entry has no preconditions or postconditions and retains
its separate task semantics.

[Division](DataArithmeticDivision.lean) and [read aliases](DataArithmeticReadAlias.lean)
discharge 22 more public claims. The standalone method reaches 680
of 847 public positions. The combined audit also uses separate proofs
for 167 public positions and five internal call laws.

[Translation from Core](WindowsSourceGoals.lean) regenerates a packet
for the accepted Windows fragment and checks the five local call laws
against their definitions. [Soundness](WindowsSourceSound.lean) uses
validity of the public claims as its sole logical premise after translation.
The proof takes no certificates, solver outcome or archive. Correctness
names the unique decoded program, its typed frames and recursive calls,
ordinary call behavior on admissible inputs within the bounds, service
safety and progress from handoff, and a live cooperative replay with
reclamation. The two scheduler models retain separate guarantees.
The publication result uses the checked worker and a slice of at least
19. The cooperative result does not assert native heap correspondence.

[Proof search](WindowsSourceCheck.lean) can then establish those public
claims. [The final theorem](WindowsSourceVerified.lean) identifies the
same program, generated packet and original propositions. Run the
`--core-only` check for this route. The fragment still requires checked
structural and rank conditions, a supported body scan and either no
scheduled entry or the verified service at slot 10. The general rules
v2 implication remains open.

[Either Windows archive](WindowsSourceArchive.lean) can supply the public
premise of the source theorem. On the regenerated definitions, public
validity agrees with the predicate that quantifies over arbitrary typed
lists. [The paired reader](WindowsSourceQualified.lean) implies both
individual acceptances with identical program, packet, entry, task set
and model table. It checks the two target labels and rules out reusing
one Ofuda as both targets. [Every witness index](WindowsSourcePositions.lean)
on either side has a corresponding claim. Conversely every public
position has two canonical replays with matching public labels and an
inhabited context. These conclusions refer to the modeled checker and
the submitted bytes.

[Definition expansion](DataArithmeticExpansion.lean) rewrites value
positions below comparisons. It compares finite lists pointwise, tracks
the bounds of joined halves and checks low bits and repeated exclusive-or.
This raises independent coverage to 700 public claims and all five
local laws. The 147 remaining public positions under this method use
other proved routes in the full source check.

[Entry validation](WindowsSourceExecutionChecks.lean) adds the
[standalone analysis](ValidatorBridgeStandaloneBytes.lean) to source
and archive replay. It starts with the original Core and selects the
direct call table. It checks the declared entry and all spawn and lock
targets without reading a validator report. At each accepted call,
[every prefix](ValidatorBridgeStandaloneCut.lean) preserves typed state
and distinct ownership. The [driver](ValidatorBridgeStandaloneDrive.lean)
locates a permitted stop or gives a typed result and the owner inventory.
These rules allow named language faults. The 14 ordinary programs
have complete tables. Echo omits slots 7, 10 and 14. Its service
entry uses the handoff proof and the other two bodies are included
in the ordinary contract checks.

[The two cursors](HostProjectedCursorPackage.lean) agree at every
recorded effect for ordinary calls in the checked domain. With
initial memory and stock fixed, a shorter driver budget locates the
corresponding prefix. Sufficient fuel yields the same return. Changing
the request's initial fuel may change the initial allocation stock.

[Closed terms](DataArithmeticGroundMethod.lean) discharge 31 of the
147 positions left after definition expansion. Checked interpretation
under a finite environment preserves failure on an unknown subterm.
The independent method reaches 731 of 847 public claims and all five
internal instantiations.

[Executable launches](WindowsLaunchCheck.lean) need no arguments or
external proofs of preconditions. The checked program selects its own
entry and every test. [The bound](WindowsLaunchBudget.lean) is shared
by the total ordinary launches for a fixed starting allocation index and
call input. For all budgets above it, with sufficient fuel, every
host tape and allocation oracle gives a return with matching cursor
histories. Tests return unit. [The result](WindowsLaunchFinished.lean)
asserts existence of a bound. It does not identify the least bound
or prescribe a duration for the scheduled service. Gate declares its
entry as potentially divergent. Every finite budget still gives a typed return or a
precise limit for it.

[Measured indices](HostHeapMeasuredEntry.lean) use the current row
length for a projected mutable loan. The checker follows the length
and unsigned comparison to the true arm and matching bounds check.
The measurement remains valid across the two temporary writes. The
returned stock plus grants accounts for the initial fuel. This rule
also works on ragged vectors. General intervening writes and arbitrary
index expressions remain open.

[Interval transport](DataArithmeticRegionMethod.lean) keeps invariants
for the untouched and written parts of a sequence. It proves the last
seven Fill claims for the independent arithmetic method. The method
now covers 738 public positions and five local laws.

[The program theorem](WindowsAllLaunches.lean) starts with the
decoded source and public goals. The same program, entry and task
IDs serve every part of the conclusion. Its executable check rejects
an ordinary launch marked mayDiverge unless it has a [retry proof](WindowsRetryLaunch.lean).
For Gate, at call depth three, a run can return exactly when the
chosen response stream provides a usable byte. Successful zero replies
and errors can continue indefinitely. A successful run with enough
fuel and steps preserves every allocation index and the stock, charges
one random effect per sample and consumes exactly that prefix.

[Echo startup](WindowsServiceSource.lean) permits every initial world,
input, budget, fuel, response stream and allocation oracle. It covers
a resource limit or a restored ordinary return before handoff. If
the dispatcher publishes, the scheduler has a safety result from
that very state. For slices of at least 19 each reached running
state admits an exit path or a weakly fair continuation. This is
an existence claim about schedules.

[Disjoint loans](HostHeapApartEntry.lean) use a branch comparing
two live indices before a direct call. The checked arm can borrow
both elements, restore them and preserve the unique owners. Unrelated
comparisons and intervening instructions remain outside this rule.

[Optional values](DataArithmeticOptionMethod.lean) add eleven public
positions to the independent arithmetic method. It now covers 749
public claims and all five local instantiations. The remaining 98
public claims still use other proved rules.

[The allocating package proof](HostHeapAcyclicPackage.lean) derives
the existing package goals and correctness at every initial allocation
index. For acyclic bodies, the cost counts the longer branch, direct
calls and block returns. This bounds every live prefix for either
cursor. The proof preserves the lengths of exclusive slices. It checks
the argument types to exclude incoming vectors whose storage labels
are unconstrained. The alternative for an explicitly divergent body
allows no postconditions and gives safety only.

[The entry check](HostHeapAcyclicNamed.lean) checks the actual
argument trees instead of deriving backing names from the parameter
types. This admits nested vector storage. At positive depth,
the generated obligations and their bounded interpretation agree
with limits allowed. At depth at least `n+2` and step allowance
at least `n+1`, they hold with limits excluded. Giving the entry
at least `n+1` fuel also yields a successful execution with the
original promises, remaining stock and owner permutation for that
same execution. Here `n` is the checked acyclic cost. The
package rule still quantifies over all admissible arguments.

[The arithmetic extension](DataArithmeticPremiseMethod.lean)
handles vacuous intervals, a new endpoint and signed projections.
These rules prove 16 further positions across Divrem, Echo and Search.
That brings the independent method to 765 public claims plus five
local laws. The combined source check still covers every claim.

[The general scheduler rule](HostTypedQuotaTable.lean) retains
the original quantifiers for every function in the checked table.
At a handoff, a bound on the complete Core path bounds the tasks
after that handoff. With [renewable segments](HostTypedQuotaBound.lean),
each reached cut starts another nonempty segment. Its next-step
answers are finite, so the same deadline criterion holds even
without a bound. The caller still needs all generated claims and
any [remaining task rows](HostTypedQuotaSource.lean).
[The negative control](HostTypedQuotaCounter.lean) allows a host
to choose any natural number and then counts down. Every execution
returns zero, but no finite deadline works for all responses.

[Recursive expression replay](HostTypedDriverSource.lean) checks
the original bytes and regenerated claims with an explicit bound
on evaluating integer calls. It handles selected branches, equalities
from the premises, arithmetic and checked decreases. A
[decoded example](HostTypedDriverExecution.lean) returns the
specified byte for each Boolean input and each read stream given
sufficient resources. Changing the true return preserves the
termination measure and the interpretation, but falsifies an
obligation. [The task-aware reader](HostTypedQuotaAudit.lean)
retains any required scheduler rows even when every expression
check passes. Empty residuals suffice for all drivers.

[Projected control flow](HostProjectedFlowEntry.lean) checks
both arms and loop back-edges using an inferred static invariant.
Arms and loop bodies complete normally, with a return at the
root. [The stronger input check](HostProjectedFlowAll.lean) follows
both allocation outcomes within the supplied fuel. An infinite
loop may pass the safety scan, but cannot pass this check. Success
establishes the typed return and exact ownership across allocation
oracles. General calls, early jumps and source-level loop contracts
are outside this result.

[The shared worker](HostWorkerSharedProgram.lean) uses the checked
closure and shared arguments at slots 14 and 7. With a positive I64
socket, waiter zero or one and the installed pair of handles,
22 ticks and two frames suffice to reach the first receive
from a supplied capture. [The two outcomes](HostWorkerSharedPrefix.lean)
enter the frame loop on a positive count, or close and request
the atomic increment otherwise. [The completion rule](HostWorkerSharedComplete.lean)
computes the exact cell change at firing. For every U64 old value
it proves the two local returns in 27 ticks, or 28 with a wake
request. Wake delivery is a separate scheduler duty.

[The first checked delivery](HostWorkerSharedDelivered.lean)
recovers the descriptor and the full captured child from the
issued offer. With 64 parent ticks and sufficient worker budget,
either initial scheduling order can reach the service frame used
by the prefix, with the original cell table. This still requires
successful delivery. [The parser entry](HostWorkerSharedFrameProgram.lean)
checks the positive reply prefix against the frame contract,
including its loan, and leaves both handles with the suspended
worker. From a first receive with 22 ticks and two frames,
the parser call succeeds exactly when the allowance reaches
27 ticks and three frames. [The delivery theorem](HostWorkerSharedFrameDelivered.lean)
uses this case or the nonpositive path on the issued child.
[The parser return](HostWorkerSharedParserReturn.lean) uses the
64-tick worker budget with three frames. It either reaches a
checked limit or returns the parsed size in slot 22 with both
handles and the original closure. [The delivery rule](HostWorkerSharedParserDelivery.lean)
combines these outcomes with the nonpositive path. Other launch
histories, work after parsing, wake delivery and subsequent rounds
remain open.

### Rules v1 inventory and execution

[The ordered check](HostMixedRuleOne.lean) links each published
identifier to its claim and keeps additional call laws in a
separate list. Both lists require validity. Under the static,
model, declaration and execution premises, this gives the package
and task contracts on decoded Core. [The release rule](HostMixedClosed.lean)
covers the fourteen eligible Windows routes. The four host services
use their existing execution proofs. The other ten derive execution
from the ordinary generator and its static premises. The general
heap route is excluded. Echo still needs the scheduler argument.
These inventory checks do not verify the Rust printer or the full
production receipt.

### Windows identifiers and compatible models

[The byte check](HostMixedBoundBytes.lean) requires an eligible
release, its profile, the decoded program, the generated questions
and an ordered match with the observed labels. [The lookup theorem](HostMixedBoundModels.lean)
assigns each published identifier exactly one claim at the same
position. A successful check supplies a compatible interpretation.
Every compatible interpretation satisfies that claim, the separate
call laws and the package and scheduler contracts on the decoded
bytes. Label agreement by itself supplies none of these premises.

The fourteen eligible packages have 614 published questions and
five additional call laws. Every omission removed its lookup and
every duplicate lost uniqueness. Switching profiles failed on each
package. The check rejects Echo, which still needs a scheduler
proof. The proof does not identify the Rust rendering of a term
with the Lean proposition.

### Echo allocation and worker budgets

[The allocation check](HostMixedQueries.lean) restricts the first
different answer to the two checked wrapper sites. For a fixed
request and service, [one scan](HostMixedCeilings.lean) gives a
threshold and at most two starting tables for the remaining paths.
[Seven selections](HostMixedAnalyzed.lean) from a prepared setup
with minimum 57 or more reach the launch. The threshold is 29,
34 or unrestricted. The check retains a failed scan at its initial
state and keeps the caller budget for later allocation decisions.

[The first worker increment](HostTaskClockFirstCount.lean) takes
the old value from the table. [The four schedules](HostTaskClockTwoTurns.lean)
after admission give three residual tables when the checked
increment and parent movements apply. Either task may move twice.
The two mixed orders lead to the same table. [The package rule](HostMixedSchedules.lean)
retains the original obligations on every unrecognized branch.

[The worker check](HostTaskClockWorkerReport.lean) examines the
decoded worker action independently of the listener clock. If the
worker reports an invalid action at this site, every listener
budget leads to a possible fault. Either the offer hits its limit
or the scheduler grants it and selects the worker twice.
[The certificate consequence](HostMixedWorkers.lean) rules out
that failure on every prepared request of the chosen relative
service with at least 32 units of fuel and minimum at least 57.

On the Windows one-byte request, four launch attempts lacked time.
For the five paid launches per worker budget, 64 steps and three
frames always produced the worker failure. With 106 steps and four
frames all five schedules passed through the callback at tick 94,
recorded one received byte, incremented the counter and returned.
This leaves other worker inputs and later interleavings open.

### Windows question text and Echo retries

[The paired reader](HostMixedPrintedPair.lean) checks the canonical
Core and observer bytes. It renders each question independently
from the regenerated line and checks the text at the same position
as the unique identifier. All 847 questions in 15 Windows packages
matched, including the 233 in Echo. The probe detected 847 changed
conclusions, 659 binder renamings, 657 removed hypotheses and 75
reversed example signs. Digest strings are labels here. This check
does not establish that arbitrary Rust output has the right meaning.

[The refusal paths](HostMixedRefusedProof.lean) account for the
two shared allocations. A refusal returns U8 2 at tick 32 or 38,
including the cleanup of the first allocation when needed. With
both grants the first six dispatches lead to a live listener.
Two recorded retry inputs expose a fault in the grant-only driver
at this point. The probe reproduces the fault with all 24 tested
policy choices. A different allocation policy cannot repair it.

[The listener](HostTaskRetryFork.lean) uses the actual host reply.
Each checked miss consumes one answer. From tick 38 the first miss
returns at tick 54. Each further miss costs ten ticks. With k misses
a successful accept reaches the first copy at 57 + 10k and the
fork at 62 + 10k. The check covers both fork decisions and the
captured worker argument. A lower clock can fail inside the loop.
[The progress proof](HostTaskRetryProgress.lean) handles every
finite prefix of misses, including an indefinitely retrying
listener. It makes no fairness or eventual success assumption.

[The combined theorem](HostMixedFuelCertificate.lean) uses a
minimum of at least 57 and a service slice of at least 13. It
retains the suffix obligations on a successful accept, at an
unsupported read and outside the checked startup paths. For each
unrecorded input, [the entry proof](HostMixedFuelWindow.lean)
runs once with the step ceiling set to the fuel. A shorter clock
can stop early. Whenever the scheduler is reached, the proof
uses the exact handoff node and the caller's original clock.

For the earlier renewable driver, [the cursor result](HostMixedPostLaunch.lean)
requires stability on every safe reference run after launch.
A failing reference schedule remains a failure. The executable
check kept the cursor at two across 56 tables with four caller
clocks. Stability for arbitrary continuations is still open.

### Entry transcripts and interleaved workers

[The replay rule](HostMixedReplayCover.lean) uses one reference
execution for a fixed world, input oracle, call depth, host
observation and tape. The reference has an arbitrary recording
limit and refuses every allocation. For a successful recording
the proof recovers every ordinary exit and short run at all fuel
and clock settings. It allows any allocation choices, restores
the caller's stock of fresh names and preserves the remaining tape.
A synchronization still needs the scheduler proof for its exact
starting state. [The transfer](HostMixedReplayBounds.lean) also
allows another tape agreeing on just the recorded answers.
An unsuccessful recording retains the earlier test for every fuel.

The depth 3, 4 and 13 controls used different environment replies,
a nonempty observation and world, two cursors and the two constant
allocation choices. Twelve recordings predicted 24 ordinary exits,
24 handoffs and 72 limits in 120 executions. Cutting each recording
short or removing the entry function made capture fail.

[The worker account](HostWorkerCount.lean) follows an allocated
slot through other tasks' selections. A positive number n of
successful selections costs at least n worker ticks. Completion or
reaping requires at least n + 6. [The log proof](HostWorkerHistory.lean)
retains an explicit unchecked site if the listener driver does not
use the verified worker operation there. The continuous worker
model has no such premise. The test replayed two schedules with
siblings, checked ticks 94, 99 and 106 and rejected a worker with
105 steps even when the listener had 100000. The bound does not
guarantee a worker is ever scheduled.

### Windows receipt replay by identifier

[The Windows receipt audit](windows_receipts.sh) runs both checks
on the same staged receipts. The observed table report is in
`results`. [The observer-free pass](HostFlowDynamicIndependentProbe.lean)
writes `independent.results`. Each output must match its own
baseline. Both passes run between the two archive checks.

[The ordered export](../../../native/s1_contracts/README.md) checks
the archive's Core and declaration identities, the order and
uniqueness of published questions and the bytes for each receipt.
[The source proof](HostMixedReceiptSource.lean) binds a successful
weight check to the question at its original position and proves
that claim for every interpretation. It uses the independently
generated claim. The remaining questions are exactly the ones
where this replay returned false. Rules v1 retain the internal
call laws as well.

[The sequence proof](HostMixedReceiptSequence.lean) measures lists,
fills and replacements, including out-of-bounds replacement. It
weakens eligible sequence equalities in the hypotheses to equalities
of lengths and proves the original conclusion. [The extension](HostMixedReceiptExtension.lean)
tries the earlier replay first. Both routes use the same original
bytes. Scalar questions without a mentioned length variable in
the conclusion can use 4096 search steps. Other questions keep 768.

[The singleton check](HostMixedReceiptSingleton.lean) requires
a proof of the original claim under all its premises and a replay
of the exact canonical witness. It handles some congruence and
contextual receipts as well as more bounds. [The evaluator](HostMixedReceiptOption.lean)
covers concrete expressions, option arms and facts learned from
premises. [The universal rule](HostMixedReceiptWindow.lean)
checks both endpoints and the entire integer range it recognizes.
This is an independent sufficient condition. It does not prove
that the Rust implementation used the same simplification.
[The remaining duties](HostMixedReceiptRemainder.lean) keep
every unsuccessful public question and the internal call laws.

[Windows run 238](https://github.com/soramitsu/makoto/actions/runs/52585055779)
supplied the matching ARM64 reviewed and provider archives. Their
847 receipts agree with x64 apart from the release base. The older
113-question TLS fixture still fails the 119-question input check.
The local Lean replays on native Windows artifacts proved the same
373, 436, 443, 559, 567, 589, 594, 607, 644, 716, 765, 810 and 847 claims on both platforms.
No earlier success reopened. The final reports match byte for byte.
All 847 candidates across sixteen selectors enter the replay.
All 651 receipts outside the contextual family passed, including all
19 focused and 11 tree receipts. All 196 contextual receipts
also passed.

[Premise facts](HostMixedReceiptFacts.lean) added eight Echo bounds.
[Operand selection](HostMixedReceiptOperands.lean) keeps the facts
used by each arithmetic term. [The eager store](HostMixedReceiptStore.lean)
denotes the same interval updates as the original product checker.
These rules added 22 bounds, including 14 in TLS. The remaining
five use [word](HostMixedReceiptWords.lean), [midpoint](HostMixedReceiptMidpoint.lean)
and [alias](HostMixedReceiptResolve.lean) reasoning. [Replay](HostMixedReceiptLimits.lean)
still needs the original claim and weights. Removing duplicate
arithmetic projections [preserves the result](HostMixedReceiptCombined.lean).
[The congruence check](HostMixedReceiptAgreement.lean) added
the last twelve congruence claims and one contextual claim.
It checks known guards, both cases of a disjunction, equal
arguments and reads outside a checked prefix update.

[Length order](HostMixedReceiptOrder.lean) follows the first
occurrence in the claim and then the premises. The [branch
schedule](HostMixedReceiptSchedule.lean) uses weight lengths to
propose cuts. The original weights must pass on all regenerated
branches. This closed the last 37 direct receipts.

[Definition-dependent proofs](HostMixedReceiptModeled.lean)
apply to every meaning satisfying the decoded equations.
[The additional contextual check](HostMixedReceiptGrounded.lean)
establishes the original statement with a body rule, a checked
declaration or an example proof. It then replays the original
singleton certificate. It adds 72 claims, including 12 in Echo.
A separate premise in `inhabited` requires existence of a model.
[Rewriting tests](HostMixedReceiptTestsAlias.lean) and
[checking their rows](HostMixedReceiptContextual.lean) added six
more contextual proofs with nontrivial weights. The proof of each
original claim is independent of branch selection.

[Expanded and computed receipts](HostMixedReceiptSelected.lean)
require a proof about the original statement using decoded
equations as well as ordered replay. Six use multiple weights,
including five [division projections](HostMixedReceiptQuotient.lean)
and a [port comparison](HostMixedReceiptPorts.lean). The remaining
21 use a singleton contradiction. [The tree route](HostMixedReceiptTree.lean)
matches workspace steps against the original statement. Its
constant leaves preserve observed zero padding. The final
[tail projection](HostMixedReceiptTail.lean) regenerates seven
arithmetic branches. [Focused replay](HostMixedReceiptClassified.lean)
keeps positive premises and rewrites aliases in order.

The checks closed every workspace claim. [Complete batches](HostMixedReceiptBatches.lean)
continue collecting dependencies when fewer than eight facts were
available in an earlier round. There is a total limit of 40 facts.
[Auxiliary samples](HostMixedReceiptSampleBounds.lean) are fresh
integer variables that occur only in extra hypotheses. A zero
valuation satisfies all these constraints at once. It leaves the
original valuation intact. [The digit checks](HostMixedReceiptDigits.lean)
instead require the original read values, including the default
outside the slice. [The named checks](HostMixedReceiptNamed.lean)
cover the additional ledger and Echo projections.

[Fields](HostMixedReceiptComponents.lean) and [conditionals](HostMixedReceiptBranchChoice.lean)
close 15 more contextual questions. [Additional service rules](HostMixedReceiptMisc.lean)
check the original statement, selector, component metadata and
ordered weights. [The combined check](HostMixedReceiptPublic.lean)
retains earlier successes.

[Indexed reads](HostMixedReceiptIndexed.lean), [search results](HostMixedReceiptLookup.lean)
and [ordered reads](HostMixedReceiptOrderedReplay.lean) use the
decoded definitions and original premises. [Byte operations](HostMixedReceiptByteReplay.lean)
include prefix updates and the three ways a read can meet a fill
window. [Truncation and transfers](HostMixedReceiptContextPlan.lean)
and [Echo calls and loops](HostMixedReceiptEchoPlan.lean) replay
the projected arithmetic in order. Each proof must still justify
the original statement. A successful projection alone is insufficient.

[The complete check](HostMixedReceiptComplete.lean) visits every
position of the decoded question document. With the program and
observer checked, canonical receipts in order and a meaning satisfying
the decoded equations, this leaves exactly the internal duties of
the generated packet. For version two service rows there are no
such duties. The original observer and the correspondence between
the Lean and Rust generators remain separate obligations.

[The table check](HostMixedReceiptTable.lean) constructs a model
of the decoded equations and checks each internal law. All 15
packages passed. Codec contributed one internal law, Mask and
Ledger two each. Replacing any of their conclusions with false
failed. Release authentication and recomputation of the observed
statement digests remain separate checks.

[The regular rule](HostMixedReceiptRegular.lean) derives the
ordinary and host package contracts from the decoded program,
the checked table, the call and declaration checks and the
generator's coverage of every body. [The source implication](HostMixedReceiptByLabel.lean)
also accepts answers by identifier under a meaning satisfying
the decoded equations. It requires neither prior certification
nor a particular witness representation. Ten packages with
428 published claims passed.

[The body proof](HostMixedReceiptPublicBodies.lean) locates each
service question after the specification prefix and preceding
bodies. It binds its label, rendered text, digest reference and
canonical evidence at that position. All 32 bodies passed across
five programs, including three with no questions. There were
330 body questions among the 419 public service claims.

[Four service checks](HostMixedReceiptServices.lean) additionally
check the execution rules of Files, Gate, Crypto and TLS. For
[Echo](HostMixedReceiptListener.lean), the execution requirement
reduces to the parent at slot 10 and its continuations. Both
checks reuse the decoded program and prove equivalence to the
corresponding byte checks.

[The source check for services](HostMixedReceiptServiceAnswers.lean)
regenerates all questions, independently of proof bytes. For
every meaning that satisfies the decoded equations, answers by
identifier give all the obligations in every generated body,
including in Echo. [The execution check](HostMixedReceiptServiceSource.lean)
additionally checks the route for Files, Gate, Crypto and TLS.
It derives the package and host conclusions for all drivers from
the answers under those equations. A successful verification on
one of these routes also supplies these answers.

### Echo configuration and the first fork

[The single-task proof](HostMixedSoloAll.lean) applies to every
entry state and tape. It reduces certification to the residual
duties for each recorded entry and keeps all fuel cases on a miss.
[The scan](HostMixedSoloRun.lean) follows the sole task until an
exit, fault, missing action, fork or a remaining scheduling choice.
A fork requires both tables. An absent transition fails. Host,
lock and scan limits retain the current table.

[The listener](HostTaskVariableInstall.lean) uses the live program
counter and clock after environment parsing. For a positive limit
it checks the seven steps that obtain the main task ID. It reads
one actual accept reply and checks the launch using the worker's
budget. [The binding](HostMixedSoloConfigured.lean) instantiates
the same driver at every caller depth and relates those duties
to the checked observer. The test reached both spawn outcomes on
nine settings, including four with a positive limit. Eight settings
reproduced the previous fixed-clock failure. An entry cut short by
one tick or one unit of fuel failed in each case.

[The worker audit](HostWorkerRunAll.lean) tracks the issued slots
through a successful selection log under the checked layout and
entry conditions. It derives a bound for each worker from its own
budget, including turns interleaved with other jobs. This bound
does not establish successful entry with every waiter ID or a
successful return on every continuation.

### Echo scheduling after spawn

[The return proof](HostTaskVariableResume.lean) checks the live
option at site 55, the four ticks of conversion, the worker right
and the result after detaching. Refusal leaves a copyable error.
[The denial path](HostTaskVariableDenial.lean) pays for the socket
close, increments cell 2 and resumes at the loop header. It
permits a previous count from an earlier refusal. At the limit
[the shutdown path](HostTaskVariableShutdown.lean) checks the
listener close, the atomic load of the actual cell and the
comparison. A completed count returns zero after dropping both
source handles. A pending park still requires a scheduler choice.

[The schedule replay](HostTaskVariableRelease.lean) requires
the decoded entry, the checked worker layout and successful
selections. It gives a path from the actual initial task to the
reported table. The exit theorem then checks the parent at site
71 against the live dispatcher. A trace supplies task IDs and
spawn choices only. A lock or host choice which requires more
input stops that replay. The probe checked eleven launches and
seven refusals across five schedules. Two ended at a loop header,
two reached the zero return and one was pending at site 72.

[The entry check](HostWorkerActivate.lean) uses the saved waiter
and worker budget. [The worker bound](HostWorkerParentGap.lean)
limits the length of a successful suffix without the parent to
the number of issued worker slots times the worker budget.
[The caller proof](HostMixedSoloContinued.lean) applies this
account to the configured listener and retains the universal
entry and scheduler duties.

[The notification proof](HostWorkerSignalWake.lean) separately
checks the worker's unpark and the listener's permit or wake.
The positive worker notifies at tick 103 and retires at 107.
[The clock test](HostWorkerSignalReturn.lean) distinguishes a
notification from the later retirement. The quiet worker can
retire at tick 106. [The Windows park rule](HostTaskPositiveSignal.lean)
excludes a timeout for an unbounded wait. Cancellation, a
notification before or after parking and a wait with no progress
remain distinct. These checks do not establish total correctness
for an arbitrary host or scheduler.

### Parent decisions and worker intervals

[The trace](HostWorkerSignalTrace.lean) records ordinary selections,
parking, notification and resume with their exact choices.
[The entry check](HostWorkerSignalEntry.lean) ties this trace to the
released bytes and checks both drops for a final return. The
paired probes verified both orders of two sibling notifications,
the listener's unchanged state through six worker turns and an
early permit. [The interval rule](HostWorkerSignalBound.lean)
also includes prior worker turns when charging an interval with
no parent selection. A notification before a later clock cutoff
can be valid even when the whole retirement step is unavailable.

For the task table, [the induction rule](HostTaskSegmentProof.lean)
places an invariant at entry and after every continuing parent
turn. Before the next parent turn it checks every worker-only
interval up to the number of issued slots times the worker budget.
Each reachable table still needs progress and exclusion of all
faults. [The certificate rule](HostMixedSoloParent.lean) applies
this equivalence to handoffs for the configured observation and
retains the complete obligations for other observations. Finding
such an invariant for the ordinary driver fails on a real handoff.

### Exhaustive checks between parent turns

[The worker list](HostTaskSegmentComplete.lean) contains exactly
the running tables of worker-only prefixes within the given depth.
[The progress check](HostTaskSegmentProgress.lean) separately
requires an enabled task and excludes every fault, including a
failed mutex callback. [Parent renewals](HostTaskSegmentRenew.lean)
check both outcomes at a fork. [The decision rule](HostTaskSegmentDecision.lean)
equates safety to passing at every parent depth. A closed tree
also [bounds running logs](HostTaskSegmentBudget.lean). At depth
zero an incomplete check may pass but a closed check never does.
[The suffix rule](HostTaskSegmentRelease.lean) starts at any recorded
prefix from the decoded entry.

Run the three HostTaskSegment probes with `task-levels`. They
checked five one-worker prefixes and seven two-worker prefixes
through two turns. For a limit of one, the spawn refusal closed
at depth seven. With worker budget (107,4), the whole tree
passed at depth eight and failed at depth nine. The worker at
tick 99 needs a notification. The ordinary table driver returns
invalid there. The cooperative trace successfully consumes the
notification and records a permit. [The driver rejection rule](HostMixedSoloRefusal.lean)
excludes a certificate using the failing driver when the policy
selects the replayed oracle. It says nothing about runtime failure
on Windows. Complete cooperative coverage for all inputs, clocks,
allocations and reply tapes is still open.

### Cooperative closure at a decoded handoff

[The joint search](HostWorkerJointSearch.lean) checks all live
slots before taking any next choice. Only the parked parent may
remain suspended. All child notifications require the source
posting and retirement. [Every enabled continuation](HostWorkerJointCandidates.lean)
is considered, including both grant choices at a spawn. For
no-deadline parking the wall time cannot change the result.
A cycle that outlives the search or an idle pool without a
verified exit fails. The [fault rule](HostWorkerJointCertificate.lean)
accounts for a fault in the ordinary projection with an actual
cooperative action or a suspended parent.

[The decoded execution](HostWorkerJointSource.lean) starts with
the original allocation history and entry. Every accepted
prefix extends to a maximal schedule. Each maximal schedule
ends with the two source drops and the zero return. [The receipt
connection](HostWorkerJointReceipts.lean) retains all unproved
public questions under their original meanings. This is a result
for the joint interpreter on one request. The full package still
requires arbitrary requests and a general scheduler refinement.

The task-levels probe replays every continuation at the park
site, a blocked prefix and the early permit. For both spawn
outcomes from the initial handoff, run the larger check with
the task-levels directory on LEAN_PATH and an unrestricted
stack as in the other replays.

```sh
LEAN_PATH=/tmp/s1-task-levels lean -j1 -M6800 -s131072 -DwarningAsError=true --run \
  "$audit/HostWorkerJointProbe.lean" --whole /tmp/s1-task/inputs/echo.json
```

With a limit of one, the one-byte tape, caller fuel 92 and
clock 75, worker budget (107,4) and parent budget (150,3), the
search closed within 24 levels. It needs nine at the park site
and four after early notification. The probe rejects a short
budget, a suspended parent without a worker and a missing cell.

### Replaying worker time limits

[The lock retry](HostWorkerRefillReplay.lean) quotes the missing
budget against the actual mutex callback. The [automatic search](HostWorkerReserveSearch.lean)
also checks the pre-lock deadline and the last return. A parent
fault, broken callback or missing counter stays open. Each trial
replays the launch from the original bytes and checks every worker
prefix under one immutable budget. [The coverage theorem](HostWorkerReserveCoverage.lean)
excludes faults throughout the accepted interval. [Every maximal
worker-only log](HostWorkerReserveLimits.lean) finishes the
issued workers. [Launch preservation](HostWorkerReserveLaunch.lean)
covers an already successful launch at the same depth. A check
of one worker interval leaves subsequent parent actions open.

The two task-levels probes checked three sends at successive lock
thresholds 114, 221 and 328, retirement at 348, and automated
recovery from clocks 64, 105 and 106. They rejected three
malformed mutex requests and preserved the three unrelated
failures above.

### Cooperative clock limits and finite depth

[The joint clock search](HostWorkerCoopQualify.lean) checks a
proposed pair of worker and listener ceilings by replaying all
choices from the original input. It preserves the call depths.
It keeps the existing clocks when the suffix already closes.
[The release theorem](HostWorkerCoopRelease.lean) transfers an
accepted search at the empty prefix to the decoded execution.
[The depth criterion](HostWorkerJointCriterion.lean) proves the
converse for fixed clocks. Some finite depth suffices exactly
when every reachable state is ready and no infinite path exists.
This is a characterization. The bounded search can leave an
instance undecided.

[The prefix check](HostWorkerJointBefore.lean) inspects the
states at distances strictly below its depth. A failed check
has a [shortest failing trace](HostWorkerJointEarliest.lean).
[The joint result](HostWorkerJointPublished.lean) identifies
the program in the receipt proof with the one executing the launch.
At the checked one-byte prefix with worker budget 106 and listener
budget 150, depth three passed and depth four failed. With the
listener budget reduced to 128, depth one already failed.

[A delivered wakeup](HostWorkerJointDelivered.lean) includes an
actual worker notification, retirement and listener retry. For
a listener parked without a deadline and with no result, the
[wait bound](HostWorkerJointWait.lean) subtracts prior worker
turns from the total step allowance of all issued workers and
adds one for the retry. Every continuation reaching that length
contains a delivered wakeup, including the prefix of any infinite
schedule. If progress holds to that bound, a continuation exists
and shorter maximal paths also deliver the wakeup. These results
apply to the checked cooperative transition rules.

[The launch proof](HostWorkerJointListening.lean) preserves the
listener identifier and the empty result over every trace. A
check of the opening and progress at all finite depths therefore
suffice for the bound at every reachable no-deadline park. The
[trace probe](HostWorkerSignalTraceProbe.lean) checks progress
up to the computed limit of 108 steps from one such park on
the one-byte input. This local check does not cover all parks.

[The wait check](HostWorkerJointUntil.lean) follows all worker
alternatives only until the first listener step. It preserves
the worker identifier when coalescing grant decisions. For an
open no-deadline park on a checked path, [success](HostWorkerJointMaximal.lean)
is equivalent to delivery on every maximal finite continuation.
It also constructs a continuation delivering the wakeup within
the allowance. Failure means there is a shorter stuck trace
without delivery. The result uses no progress assumption after
the retry. On the same input, a listener budget of 130 reaches
the notification after four worker selections but cannot resume.
The depth-four check passed and the depth-five check failed.

Run the larger form of the task-levels probe from the checked
tree with the stack settings above.

```sh
LEAN_PATH=/tmp/s1-task-levels lean -j1 -M6800 -s131072 -DwarningAsError=true --run \
  "$audit/HostWorkerCoopProbe.lean" --whole /tmp/s1-task/inputs/echo.json
```

Both spawn outcomes for the one-byte input closed within 24
levels. The worker moved from 106 to 107 ticks and the listener
from 128 to 150. A closed prefix retained both clocks and the
probe refused three invalid requests. Arbitrary input and tape
coverage remains open.

## Package checks for boxes and vectors

[The step comparison](HostHeapStepBudget.lean) applies to every
full engine. At fixed depth a shorter allowance either stops at a
limit or gives the identical outcome, including its histories.
[One sufficient step budget](HostHeapLarger.lean) that guarantees
return therefore gives safety below it and a required return at and
above it. The fuel cutoff handles the different lengths of initial
stock. A safety check that permits exhaustion cannot by itself
establish a sufficient bound.

[Entry safety](HostEntrySafety.lean) requires a nonempty closed
set of bodies. [The driver](../../../native/s1_host/subset.sh) checks 42 ordinary and
29 host entries on the reviewed Windows inputs. A whole-program
claim requires every body. The accepted Echo selection omits slots
7, 10 and 14. This result allows named faults and limits.
[The separate proof for function 14](HostCellRelayEntry.lean) uses
the delivered captures and task scheduler. It leaves this ordinary
entry count unchanged.

[The shared wrapper check](HostHeapSharedPackage.lean) chooses
between the ordinary package contracts and a three-statement
wrapper. [The execution proof](HostHeapSharedDrive.lean) covers
both allocation replies, the optional drop and unit return.
[The driver](../../../native/s1_host/heap.sh) checks the source fixture with
a compiler from the same checkout. It requires empty postconditions
on the wrapper. Both routes quantify over all initial allocation
positions and prohibit calls from one route into the other.

[The alias driver](../../../native/s1_host/heap.sh) adds one private allocation
and a checked optional match. [The execution theorem](HostHeapAliasDrive.lean)
tracks the live slots through clones, moves and drops in the success
arm. [The history check](HostHeapAliasContract.lean) binds each
published clone record to the source and destination slots. The
alias route requires all handles to be released before returning.

[Direct calls](../../../native/s1_host/heap.sh) let the suspended caller
retain aliases. A recipient can clone, move and release the
transferred handle. [The entry proof](HostHeapHandoffEntry.lean)
tracks both allocation answers and conserves the owner inventory
through each return. The probe includes three transfers in a row.

[The package proof](HostHeapDelegatedPackage.lean) requires its
own entry proof for every public, main and test body. A private
recipient can be covered through an exposed wrapper's checked
transfer. [The replay](../../../native/s1_host/heap.sh) tests changes that
would leave a recipient without a qualifying call.

[The nested package check](HostHeapAcrossPackage.lean) applies the
computed bounds independently to every body. It uses the same decoded
program to prove the package goals and contracts at any allocation
cursor. [The loan rule](HostHeapAcrossLoan.lean) checks the decoded
postcondition, links its current and old operands to the same
exclusive parameter and proves the equality on logical images of
typed slice values. The probe checks two distinct mutable slices
through four allocations and a negative source edit comparing the
wrong lengths. Other postconditions still need a separate proof.

[The branch scan](HostHeapForkCheck.lean) checks both sides of each
conditional and all arms of each exhaustive switch, including calls
with further branches. It joins their live local facts and takes
separate maxima for steps, depth and allocation replies. [The execution
proof](HostHeapForkBranch.lean) follows the actual arm, spends no tick
on the pop and returns the unspent names to the caller. The driver
needs at most twice the step count in fuel. [The package theorem](HostHeapForkPackage.lean)
checks the same exclusive slice length clauses and covers every
initial allocation cursor. It requires each arm to rejoin normally
before the final return. It does not handle loops or recursive calls.

[The four-body fixture](HostHeapFork.mkt) has a nested call that takes
6, 10 or 13 steps. In a separate function a box grant selects the
six-step arm and a refusal takes eight steps, including the final
return. The first case makes two requests and the second makes three.
The probe checked all eight reply triples starting at index 23 and
tested step, depth and fuel limits independently.

[The early-return scan](HostHeapEarlyScan.lean) places the unexecuted
suffix of the current block on a stack when it enters an arm. A
normal exit resumes that suffix at the static state reached by this
arm. A return skips every pending suffix of the current function.
[The path rule](HostHeapEarlyPaths.lean) tracks the actual saved
windows, including when the caller is suspended. The scan may revisit
a suffix for each path. Fuel bounds its descent along a single path.

[The second fixture](HostHeapEarly.mkt) checks nesting, calls and a
return in a switch selected by the first allocation reply. Its caller
can take 6, 7, 9 or 10 steps with zero, one or two uncharged pops.
The [package theorem](HostHeapEarlyCertified.lean) uses the same call,
entry and budget proofs as the checker for arms that rejoin.

[The bounded checker](HostHeapBoundedPackage.lean) retains the static
proof for bodies that pass the early-return scan. For other bodies it
[enumerates](HostHeapBoundedInputs.lean) the product of unit, Boolean,
signed byte and unsigned byte inputs. It uses the original machine for
calls, loop control and fresh names. Every path must return within the
supplied steps and stack depth. At each return the checker accepts only
[clauses](HostHeapBoundedContract.lean) equating the result to an integer
or Boolean literal.

The checker rejects a declared byte reader and any reached host site.
[Replay](HostHeapBoundedReplay.lean) transports the checked tree to
arbitrary worlds, observations, byte streams and starting allocation
cursors. [The budget comparison](HostHeapDepthEntry.lean) then handles
all positive depths and all step budgets, allowing an explicit limit
under an insufficient budget. Enumeration can grow exponentially in
the number of inputs and allocation sites along a path.

[The example](HostHeapLoop.mkt) uses scan fuel 12, 40 steps and depth
three. A successful first allocation returns in six steps. A refusal
with a nonzero retry count enters the same function again. A grant then
takes 14 steps overall and a second refusal takes 15. The counted loop
takes 17 steps with a break and 40 with all three iterations. The
[probe](HostHeapBoundedProbe.lean) checks the actual execution history,
stack depth, draw count and owner inventory. Reusing the retry count,
forcing a loop guard true and changing either return arm are rejected.

[The countdown rule](HostHeapCountPackage.lean) computes a budget from
the input to [a decoded loop](HostHeapCount.mkt). The [layout check](HostHeapCountLayout.lean)
matches the copied counter, strict positive guard, allocation call,
drop, subtraction, assignment and return. It checks the declaration of
the called primitive and the mutable counter slot. The theorem retains
the original spans, invariants and decreases clauses in the loop frame.

[Induction on the remaining count](HostHeapCountBody.lean) covers all
`usize` inputs. At a positive counter the [allocation step](HostHeapCountAllocate.lean)
consumes one draw, retires a fresh name on success and preserves the
stock on refusal. [Checked subtraction](HostHeapCountDecrease.lean)
establishes the next count. A test takes two charged steps and four
driver transitions. The body and its back edge add four steps and six
transitions. The prelude, final test and return add five steps and
seven transitions in total.

[The execution theorem](HostHeapCountRun.lean) proves that, for any
representable input `n`, depth one and `10*n+7` fuel suffice for a
return at tick `6*n+5`. The final cursor has advanced by `n`. The final
inventory is duplicate free and its length equals the number of grants
between the initial and final cursors. [The probe](HostHeapCountProbe.lean)
checks the complete history length and retirement order at small
inputs and checks the interpreter limit with a maximum counter.
The package still requires a supported proof for every other body.

[The recursive rule](HostHeapRecurDescent.lean) composes a prefix,
a smaller recursive call and the cost of restoring the suspended
caller. Both the control stack and the data stack are explicit.
[Its first instance](HostHeapRecur.mkt) tries to allocate the
current argument, drops the option and decrements the argument.
[The entry theorem](HostHeapRecurRun.lean) checks the decoded
procedure for every unsigned 64-bit argument, starting cursor,
allocation stream and host tape. For input n it returns zero
at tick 7n + 3 after n draws. Depth n + 1 and 7n + 4 fuel suffice.
The inventory is duplicate free and its length equals the number
of grants in that interval. [The package theorem](HostHeapRecurPackage.lean)
reuses the existing checks for every remaining body.

[The interpreter probe](HostHeapRecurProbe.lean) checks 918
combinations of fuel, depth and ticks over 34 allocation streams.
It includes two short runs at the largest argument and refuses
17 program edits, an application of the loop checker and two
byte changes. The maximum argument is covered by induction.
The probe does not execute that many calls.

### Adjacent loans with copied endpoints

[The partition](HostLoanPartition.mkt) passes two mutable slices
of one root, or a slice and an element, through direct and nested
calls. The compiler uses different temporaries for the same midpoint.
[The endpoint map](HostLoanPartition.lean) records a common source
for those reads. [The step rule](HostLoanPartitionStep.lean) tracks
copies, length reads and tickets while preserving the original value
when a temporary is overwritten. [The scan](HostLoanPartitionScan.lean)
forgets local facts at control joins. [The trace](HostLoanPartitionTrace.lean)
establishes separation at every reached call.

[The byte theorem](HostLoanPartitionBytes.lean) uses the usual
place checks as well as this scan. Every admissible input in an
accepted body has a typed, conserving, length-preserving return or
a named fault or resource limit. Heap operations needing separate
preconditions and general arithmetic inequalities remain outside
this result. Run the [probe](HostLoanPartitionProbe.lean) with
`heap-bounds`. It checked 120 writebacks, 36 bounds faults and
360 resource limits. The new case occurs in the partition fixture.
The same eight of the 15 Windows packages pass this rule and the
previous static rule.

### Index offsets and the split example

[The offset rule](HostLoanOffset.lean) compares two indices based
on one slot after adding or subtracting a constant. It uses the
result of the checked arithmetic step. An overflow stops execution
before the call. [The table theorem](HostLoanPartitionTable.lean)
applies the separation proof to a decoded program with ghost steps.
It transports the result back to the original call, retaining the
fault site and tick count. The theorem concerns runtime locations.
Static assertions still need their own proofs.

Run the [split probe](HostLoanSplitProbe.lean) under `heap-bounds`.
It checks all nine bodies of [split](../../../../examples/0.2/split),
including two quantified ghost assertions in the input program.
It compares four example results and 36 merges including empty
inputs and duplicate elements. Offset tests cover successful calls,
bounds, overflow and resource cutoffs.

[The box package check](HostHeapSeriesPackage.lean) covers all
executable functions. Direct allocations need depth one. A helper
call requires depth two. [At depth one](HostHeapShallow.lean) the
first such call stops at a limit after executing the direct prefix.
[The vector extension](HostHeapVecPackage.lean) allows functions to
use the box check or track a fresh local vector, including moves,
repeated fallible reservations and whole-local drops. The proof
starts at ordinary argument admissibility and derives the storage
invariant from creation. It tracks at most one such vector at a time.
The two automatic byte checks require empty source contracts on
executable bodies. The separate table theorems allow source clauses
with a proof for all typed results and admissible final slice lengths.

[External vector arguments](HostHeapVecArguments.lean) require
additional checks on names and capacity, including nested values.
[The two-instruction reserve proof](HostHeapVecConditions.lean)
establishes the actual bit, elements, capacity, backing name,
retired owners, cursor and unchanged world for either answer.
The fixture has no explicit source postcondition. The stronger
contract is proved separately.

## Comparing depth and steps in the mixed machine

[The budget proof](HostHeapDepthPackage.lean) gives a necessary and
sufficient condition for the original mixed package judgment. It
requires bodyless host, box allocation and vector reservation
declarations. It places no syntactic ceiling on ordinary calls.
For each admissible entry, source precondition and input stream,
a terminating function needs one positive-depth budget that gives
a required return for all initial worlds, observations, replies and
allocation choices. The budget may depend on the input. For a
function permitted to diverge, it suffices to check safety at each
positive equal pair of step and depth bounds.

[Depth transfer](HostHeapDepthProof.lean) keeps the active frame,
suspended callers, console input, world, allocator cursor and stock
in agreement. It changes only the remaining room. A deeper stack
preserves a required return. A shallower stack preserves safety and
can refuse a call. The proof uses synchronization between the raw
control stack and live data frames. [The entry theorem](HostHeapDepthEntry.lean)
combines this with the step comparison and fuel cutoff. The source
postcondition cannot inspect stack room or unused stock.

[The integer check](HostHeapKeepPackage.lean) also accepts source
equalities between the result and a by-value integer parameter.
The proof follows the actual returned copy after fallible allocation,
moves and drops that leave this parameter alone. An accepted function
can have multiple such clauses. The check retains the source
preconditions. It does not infer an arbitrary relation between a
returned allocation and its payload.

## Scheduler selections and the Echo worker pool

[The selection rule](TaskSelection.lean) checks one proposed task
and its supplied choices. Continuing steps correspond exactly to
permitted successful selections. [The finite replay](TaskSelectionProgress.lean)
extends the correspondence to reachability between running pools.
The host predicate and lock callback still constrain supplied answers.
[Terminal selections](TaskSelectionExit.lean) add entry returns,
ordinary faults and failed lock calls. [Full replay](TaskSelectionTrace.lean)
consumes exactly the decisions it receives. The host predicate and
lock body must admit the supplied results. With a proved cost bound,
[every accepted prefix](TaskSelectionBound.lean) extends to a list
that returns within the same allowance. [Mixed entry](HostCellEntryDecisions.lean)
connects this result to the actual constructor and the original
postcondition. The proof does not require a unique result across
different schedules.

[The bounded entry rule](HostCellEntryBounded.lean) can discharge
progress and termination by enumerating the enabled steps. The
[reader](HostCellEntryJudgment.lean) takes the initial store from the
decoded function and its supplied arguments. It [counts](HostCellEntryMeasure.lean)
each control step through the handoff. A definitive verdict is exact
for this combined allowance. A missing list of host replies or lock
outcomes leaves the check open. Every list supplied must cover exactly
the possible continuations. A successful result predicate must imply
the source postcondition for every store.

[The universal rule](HostCellEntryMixedBound.lean) uses this check
at reached handoffs in the ordinary verification conditions. It
quantifies over all allocation streams and host tapes. For each
ordinary return it preserves the memory and ownership conclusion.
For a handoff after `k` transitions, a scheduler bound of `n` gives
every prefix of length `j` a terminating extension of at most
`k + n - j` transitions. This rule requires no separately chosen cost
for each function. The result depends on the supplied driver, the
meaning of the source contracts and proofs of response coverage.

[The Echo parent](EchoParentChoice.lean) admits either fork outcome.
[The worker script](EchoWorkerChoice.lean) derives lock transitions
from live dispatches and captured word values. [The joint trace](EchoPoolRun.lean)
uses one pool from the granted fork through the closure handoff and
the worker's record callbacks. It keeps the parent right and unrelated
tasks and cells. It derives the new task id and saturated counts.

The pool starts with valid permissions and a live parent at the fork.
The trace uses the worker's proved stream to represent its network
activity. It stops before detach and shutdown. This does not establish
fairness or every concurrent execution of the service.

## Completing a scheduled pair of source calls

[The call rule](HostTaskSource.lean) applies to two entries of the
same checked program. Each gets its own input, world and allocation
stock. A completed call delivers its original postcondition, a
nondecreasing allocation cursor and distinct owners. A refused spawn
omits the worker. A grant suspends the parent at join if necessary.
An input with a smaller budget can report a limit.

[The completion theorem](HostTaskCompletion.lean) converts each
permitted transition of this driver into a scheduling decision.
After any list of supplied decisions there exists an executable
continuation that exits. The prefix's completed transitions plus
the length of the continuation are bounded by the sum of the two
fuel allowances plus ten. Disabled decisions count zero. The proof
gives the source postconditions without a limit outcome for two
terminating functions with sufficient resources. It also covers the
released Gate driver with its own result predicates.

This is an existence result after any finite prefix. A stream that
always selects blocked or absent tasks can still make no progress.
The driver forks independent calls. It does not implement the full
shared service runtime.

### Last worker and listener shutdown

[The shutdown proof](EchoPoolTerminal.lean) extends the joint trace
in the case of one pending completion. The worker closes the stream,
updates the counter and returns before the parent detaches it. The
parent reaches its target count, closes the listener and returns
`U8 0`. [The scheduler projection](EchoPoolTail.lean) treats the
notifications as acknowledged host actions. [The source checks](EchoPoolListener.lean)
tie the parent branch and the last close to the decoded entry.

This is one reachable exit. The proof needs a granted fork with
parent id 1, a live worker and sufficient budgets, a well-typed
counter whose next value is nonzero, a matching poll state and
an available result slot. It does not show that every scheduling
order or every network history leads to shutdown.

## Contracts of complete Windows packages

[The package checker](WindowsContracts.lean) accepts Core bytes and a
hint selecting a derivation. The byte decoder fixes the program. Each
accepted result has at least one interpretation of the specification
functions. For every such interpretation and starting allocation cursor,
the checker implies the depth and step conditions, all the package
obligations and the source contracts. Its scheduling theorem uses the
independent pair driver above, including the sufficient resources
result for terminating functions.

[The replay](host_call_audit.sh) binds each input to the reviewed
x64 Windows transcript and Core from one compiler build. It requires
the names of accepted and refused programs to match its inventory.
It can reuse the service imports of an earlier trusted run via
`--services` after checking each source against the current tree.
A fresh run rebuilds these modules. The supplied parent proof directory
and any reused compiled imports must be trusted.

* Gate, Files, Crypto and TLS use their whole-program host derivations.
* Transfer uses 20 function receipts. The Octet route uses the checked
  constant package and compares its Core and two boundary receipts.
* [Mask](HostFiniteMaskDecl.lean) checks the XOR interpretation, both
  generated call laws and the separate declaration and example goals.
* [Pair and Fill](HostPair.lean) match each regenerated claim with a
  Lean proof that uses a sufficient subset of the original premises.
  The [example evaluator](HostArrayExamples.lean) checks both signs of
  closed array examples and requires exhaustive bounded quantification.
  The evaluation limits are 128 levels and 64 indices.

These are independent source derivations for the supported routes.
They do not establish that the Rust receipt replay or interpreter
implements the Lean semantics. The heap route requires the checked
preservation fragment. In particular it refuses Echo, whose worker
traces have separate proofs.

### Specification functions and declarations

[The certificate](HostDeclared.lean) requires a model and proves
both declaration validity and the package contracts for every model
satisfying the decoded definitions. [Codec](HostCodecDecl.lean) checks
both round trips. [The word equations](HostCodecWords.lean) connect
masking and combining the two bytes to remainder and division.
[DivRem](HostFiniteDivDecl.lean) covers signed division and remainder
with both defined and undefined results. [Workspace](HostWorkspaceRelease.lean)
checks recursive byte updates with its own model. Each of these
routes checks the specification, lemma and example questions apart
from the regenerated body table.

[Search](HostSearchRelease.lean) checks the sortedness interpretation,
loop and callers as well as the declarations. [Ledger](HostLedgerProof.lean)
checks its transfer and sum laws and the claims at the call sites.
The driver checks the original body count for every accepted table.
[The staging tests](../../../native/s1_contracts/test.sh) exercise receipt
ownership, ordering, file identity and mixed-build refusals.
