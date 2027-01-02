#!/bin/sh
# Pins are independent of the native checker. They cover the ordered jobs
# and the Lean assumption audit from each original Windows host driver.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/s1_calls
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
reject() {
    rc=0
    "$bin" "$@" >partial 2>error || rc=$?
    test "$rc" = 1
    test ! -s partial
    test -s error
}
while read -r job plan audit; do
    "$bin" plan "$job" >plan.json
    "$bin" audit "$job" >audit.lean
    printf '%s  plan.json\n%s  audit.lean\n' "$plan" "$audit" | shasum -a 256 -c - >/dev/null
done <"$here/cases.tsv"
printf '%s\n' 'Task levels checked 251 edges in 14 packages and refused recursive workspace.' \
    'Echo levels refused 2 cycles, 1 absent target and 6 missing effects.' \
    'Spawn levels checked 255 edges in 15 packages, permitted 2 same-task cycles and refused 2 launch cycles.' \
    'Callback rules checked 15 packages and 1 lock site, accepted 2 legal changes and refused 5 invalid changes.' \
    'Contract modes checked 71 total bodies and 3 bodies allowed to diverge across 15 packages.' >levels
"$bin" probe task-levels HostTaskStratifiedProbe levels >result
test "$(cat result)" = ok
sed 's/251 edges/250 edges/' levels >bad
reject probe task-levels HostTaskStratifiedProbe bad
sed 's/5 invalid changes/4 invalid changes/' levels >bad
reject probe task-levels HostTaskStratifiedProbe bad
sed 's/255 edges/254 edges/' levels >bad
reject probe task-levels HostTaskStratifiedProbe bad
sed 's/2 launch cycles/1 launch cycle/' levels >bad
reject probe task-levels HostTaskStratifiedProbe bad
sed 's/1 lock site/0 lock sites/' levels >bad
reject probe task-levels HostTaskStratifiedProbe bad
sed 's/6 missing effects/5 missing effects/' levels >bad
reject probe task-levels HostTaskStratifiedProbe bad
sed 's/71 total/70 total/' levels >bad
reject probe task-levels HostTaskStratifiedProbe bad
reject probe echo-worker-clock HostTaskStratifiedProbe levels
printf '%s\n' 'Echo limits checked 2 parent cuts, 19 worker cuts, 1 counter and 7 invalid cases.' \
    'Echo segments checked 3 exits, 3 shorter checkpoints, 3 wrong results and 1 fault beyond setup.' >stops
"$bin" probe task-levels HostTaskEchoWitnessProbe stops >result
test "$(cat result)" = ok
sed 's/19 worker cuts/18 worker cuts/' stops >bad
reject probe task-levels HostTaskEchoWitnessProbe bad
sed 's/3 wrong results/2 wrong results/' stops >bad
reject probe task-levels HostTaskEchoWitnessProbe bad
reject probe task-levels HostTaskEchoWitnessProbe levels
printf '%s\n' 'Gate mixed driver checked 4 returns, 16 limits, 2 invalid requests and 1 changed packet.' >gate
printf '%s\n' 'Echo resumed 2 parents, checked 2 counter values and refused 24 stale or short continuations.' >resume
"$bin" probe task-levels HostTaskCoverageProbe gate >result
test "$(cat result)" = ok
"$bin" probe task-levels HostTaskEchoResumeProbe resume >result
test "$(cat result)" = ok
sed 's/16 limits/15 limits/' gate >bad
reject probe task-levels HostTaskCoverageProbe bad
sed 's/24 stale/23 stale/' resume >bad
reject probe task-levels HostTaskEchoResumeProbe bad
reject probe task-levels HostTaskEchoResumeProbe gate
printf '%s\n' 'Windows mixed contracts checked 58 bodies, 14 specs, 5 lemmas and 61 examples across 14 packages. Refused Echo, 3 added declarations, a changed packet and a missing row.' >windows
printf '%s\n' 'Echo checked 4 second spawn outcomes, entered 2 new workers and refused 47 stale or short launches.' >issued
"$bin" probe task-levels HostTaskCoverageWindowsProbe windows >result
test "$(cat result)" = ok
"$bin" probe task-levels HostTaskEchoIssuedProbe issued >result
test "$(cat result)" = ok
sed 's/58 bodies/57 bodies/' windows >bad
reject probe task-levels HostTaskCoverageWindowsProbe bad
sed 's/47 stale/46 stale/' issued >bad
reject probe task-levels HostTaskEchoIssuedProbe bad
reject probe task-levels HostTaskEchoIssuedProbe windows
printf '%s\n' 'Echo listener returned to site 32 after 0, 1, 2, 9, 32 and 64 retries. Checked 11 clock limits and rejected 4 advice edits, a break and a changed callee.' >loops
"$bin" probe task-levels HostTaskRetryBodyProbe loops >result
test "$(cat result)" = ok
sed 's/11 clock limits/10 clock limits/' loops >bad
reject probe task-levels HostTaskRetryBodyProbe bad
printf '%s\n' 'Echo consumed 0, 1, 2, 3 and 9 negative accepts before 5 grants. Checked 10 forks, 10 conversions, 18 short clocks and 5 changed entries.' >negative
"$bin" probe task-levels HostTaskRetryPaymentProbe negative >result
test "$(cat result)" = ok
sed 's/18 short clocks/17 short clocks/' negative >bad
reject probe task-levels HostTaskRetryPaymentProbe bad
printf '%s\n' 'Matched 847 Ukehi question texts and unique lookups across 15 Windows releases, including 233 Echo questions. Detected 847 changed conclusions, 659 renamed binders, 657 missing hypotheses and 75 reversed example signs.' >printed
"$bin" probe task-levels HostMixedPrintedProbe printed >result
test "$(cat result)" = ok
sed 's/657 missing/656 missing/' printed >bad
reject probe task-levels HostMixedPrintedProbe bad
printf '%s\n' 'Echo returned U8 2 at ticks 32 and 38, including atomic cleanup. Checked 3 unrestricted thresholds, 4 limit faults, one missing lock and launch at tick 57. Matched 72 alternative schedules with 30 denials, 14 limits and 28 launches.' >refused
"$bin" probe task-levels HostMixedRefusedProbe refused >result
test "$(cat result)" = ok
sed 's/30 denials/29 denials/' refused >bad
reject probe task-levels HostMixedRefusedProbe bad
printf '%s\n' 'Echo checked 2 first-accept retries, 6 unrestricted prefixes and 24 original grant-only faults after 6 dispatches. Matched 24 policy overrides and rejected 5 changed inputs.' >before
"$bin" probe task-levels HostMixedPairProbe before >result
test "$(cat result)" = ok
sed 's/24 policy/23 policy/' before >bad
reject probe task-levels HostMixedPairProbe bad
printf '%s\n' 'Echo detected both original wrapper reads and two unprepared exits. The allocation cursor stayed at 2 across 56 tables and four entry clocks.' >later
"$bin" probe task-levels HostMixedPostLaunchProbe later >result
test "$(cat result)" = ok
sed 's/56 tables/55 tables/' later >bad
reject probe task-levels HostMixedPostLaunchProbe bad
printf '%s\n' 'Echo at depth 13 checked 84 entry runs, 20 listener exits, 6 handoffs and 58 limits. Rejected a changed program and a missing function.' >fuel
"$bin" probe task-levels HostMixedFuelCertificateProbe fuel >result
test "$(cat result)" = ok
sed 's/58 limits/57 limits/' fuel >bad
reject probe task-levels HostMixedFuelCertificateProbe bad
printf '%s\n' 'Echo replayed 12 reference transcripts over 120 budget and oracle combinations. Checked 24 exits, 24 handoffs, 72 limits, 12 short captures and a changed entry.' >replay
"$bin" probe task-levels HostMixedReplayCoverProbe replay >result
test "$(cat result)" = ok
sed 's/72 limits/71 limits/' replay >bad
reject probe task-levels HostMixedReplayCoverProbe bad
printf '%s\n' 'Echo checked worker ticks 94, 99 and 106, two schedules with live siblings and six refusals including a 105-step worker with a 100000-step listener.' >duration
"$bin" probe task-levels HostWorkerProbe duration >result
test "$(cat result)" = ok
sed 's/105-step worker/106-step worker/' duration >bad
reject probe task-levels HostWorkerProbe bad
printf '%s\n' '32 decoded spawn, blocking join and return runs with exact wake logs.' \
    '128 wrong handle, refusal, detach and return budget controls.' >joined
"$bin" probe task-levels WindowsWorkerExecutionProbe joined >result
test "$(cat result)" = ok
sed 's/128 wrong/127 wrong/' joined >bad
reject probe task-levels WindowsWorkerExecutionProbe bad
printf '%s\n' '4480 registry shuffles ended at ID 5 with no workers.' \
    '11 malformed histories and counter overflows rejected.' >joined
"$bin" probe task-levels WindowsWorkerOrdersProbe joined >result
test "$(cat result)" = ok
sed 's/4480/4479/' joined >bad
reject probe task-levels WindowsWorkerOrdersProbe bad
printf '%s\n' 'Two orders at five Codec inputs matched ten seeded runs, exact logs and caller results.' \
    'Rejected short fuel, missing parent and worker returns, a changed yield and an extra caller step.' \
    'Rejected one deadlocking order despite a successful sibling. Both orders passed with a deadline.' \
    'Five contracts held for both orders and launch failure. Rejected 15 bad fallbacks or short budgets.' \
    'Checked 52 ordinary public claims and 20 ordered postconditions for five yielded Codec inputs.' \
    'Matched 20 allocation replays on both cursors. Rejected five changed lists and a false recovery.' >scheduled
"$bin" probe task-levels WindowsScheduleProbe scheduled >result
test "$(cat result)" = ok
sed '6d' scheduled >bad
reject probe task-levels WindowsScheduleProbe bad
sed 's/20 ordered/19 ordered/' scheduled >bad
reject probe task-levels WindowsScheduleProbe bad
sed '3d' scheduled >bad
reject probe task-levels WindowsScheduleProbe bad
sed 's/15 bad/14 bad/' scheduled >bad
reject probe task-levels WindowsScheduleProbe bad
printf '%s\n' 'Checked 256 U8 calls and 512 Bool, I8 and Unit tuples in order.' \
    'Rejected short budgets, partial domains and a contract false only at input 255.' \
    'Replayed 1,024 obligations on two streams. Rejected eight edits and a false transcript.' \
    'Verified 255 guarded inputs. Rejected a changed guard, stale rows and four invalid selections.' >domain
"$bin" probe task-levels WindowsDomainProbe domain >result
test "$(cat result)" = ok
sed '3d' domain >bad
reject probe task-levels WindowsDomainProbe bad
sed 's/256 U8/255 U8/' domain >bad
reject probe task-levels WindowsDomainProbe bad
sed 's/two streams/one stream/' domain >bad
reject probe task-levels WindowsDomainProbe bad
sed '4d' domain >bad
reject probe task-levels WindowsDomainProbe bad
sed 's/255 guarded/256 guarded/' domain >bad
reject probe task-levels WindowsDomainProbe bad
printf '%s\n' 'Checked EOF and 256 bytes read by the caller or worker, including unread suffixes.' \
    'Rejected five transcript edits, short caps, two overreads and a claim false only at byte 255.' >prefixes
"$bin" probe task-levels WindowsPrefixProbe prefixes >result
test "$(cat result)" = ok
sed '2d' prefixes >bad
reject probe task-levels WindowsPrefixProbe bad
sed 's/256 bytes/255 bytes/' prefixes >bad
reject probe task-levels WindowsPrefixProbe bad
sed 's/two overreads/one overread/' prefixes >bad
reject probe task-levels WindowsPrefixProbe bad
printf '%s\n' 'Checked 0, 1, 2, 5 and 12 yields, every worker position and both allocation outcomes.' \
    'Replayed both cursors and EOF. Rejected wrong counts, malformed calls and short budgets.' \
    'Rejected stale or altered evidence and a false contract on each branch.' \
    'Verified 513 input prefixes in 515 probes. Rejected 514 and a false claim after EOF.' \
    'Witnessed all four orders at two yields with seeds 0, 2 and 6. Rejected incomplete sets.' >pauses
"$bin" probe task-levels WindowsPausesProbe pauses >result
test "$(cat result)" = ok
sed '1d' pauses >bad
reject probe task-levels WindowsPausesProbe bad
sed 's/515 probes/514 probes/' pauses >bad
reject probe task-levels WindowsPausesProbe bad
sed 's/0, 2 and 6/0, 2 and 2/' pauses >bad
reject probe task-levels WindowsPausesProbe bad
printf '%s\n' 'Replayed a five-step byte read, branch and mutable update before zero or three yields.' \
    'Checked both input cursors, worker positions and old values. Rejected false and stale claims.' \
    'Rejected wrong prefix lengths, short budgets and an uninitialized local.' \
    'Matched five and six steps on the same Core. Rejected swapped lengths and preserved unread input.' >prelude
"$bin" probe task-levels WindowsPreludeProbe prelude >result
test "$(cat result)" = ok
sed '4d' prelude >bad
reject probe task-levels WindowsPreludeProbe bad
sed 's/five and six/five and five/' prelude >bad
reject probe task-levels WindowsPreludeProbe bad
sed 's/old values/new values/' prelude >bad
reject probe task-levels WindowsPreludeProbe bad
printf '%s\n' '13 total entries, 19 tests and one Gate retry consumed 3,315 answers in 2,666 ticks.' \
    'Rejected 33 short schedules, 132 changed observations and a Gate run without a usable byte.' >launched
"$bin" probe task-levels WindowsLaunchReplayProbe launched >result
test "$(cat result)" = ok
sed '2d' launched >bad
reject probe task-levels WindowsLaunchReplayProbe bad
sed 's/3,315/3,314/' launched >bad
reject probe task-levels WindowsLaunchReplayProbe bad
sed 's/33 short/32 short/' launched >bad
reject probe task-levels WindowsLaunchReplayProbe bad
printf '%s\n' 'Five Files schedules matched 40 clock replays on both cursors.' \
    'Rejected 20 short replays, five wrong codes and five incompatible wake replies.' >clocked
"$bin" probe task-levels WindowsLaunchClockProbe clocked >result
test "$(cat result)" = ok
sed '2d' clocked >bad
reject probe task-levels WindowsLaunchClockProbe bad
sed 's/40 clock/39 clock/' clocked >bad
reject probe task-levels WindowsLaunchClockProbe bad
sed 's/20 short/19 short/' clocked >bad
reject probe task-levels WindowsLaunchClockProbe bad
printf '%s\n' 'Four grant pairs, nine orders and 64 seeded replays matched logs, IDs and results.' \
    'Rejected short fuel, a skipped retry ID, an incomplete refusal and two wrong script tags.' \
    'Matched 64 shifted oracle windows on the source cursor. Rejected two incomplete sets of seeds.' >draws
"$bin" probe task-levels WindowsOracleProbe draws >result
test "$(cat result)" = ok
sed '3d' draws >bad
reject probe task-levels WindowsOracleProbe bad
sed 's/nine orders/eight orders/' draws >bad
reject probe task-levels WindowsOracleProbe bad
printf '%s\n' 'Ten interleaved joins returned the checked Codec value. Rejected 40 changed histories.' \
    'Both launch outcomes met two shared postconditions at five inputs. Rejected five success-only claims and two fuel cuts.' \
    'Windows checked five joined invocations and refused zero scan depth and a missing spawn target.' \
    'Five caller postconditions at five inputs, including both sides of U16 wrap.' \
    'Rejected false, unsupported and empty contracts with successful ordinary runs.' \
    'Rejected wrong inputs, mutable stores, results and unsupported expressions.' >joined
"$bin" probe task-levels HostTypedForkPostProbe joined >result
test "$(cat result)" = ok
sed 's/missing spawn target/valid spawn target/' joined >bad
reject probe task-levels HostTypedForkPostProbe bad
sed '1d' joined >bad
reject probe task-levels HostTypedForkPostProbe bad
printf '%s\n' 'Echo reached both spawn alternatives on 9 environment settings. Checked 9 handoffs, 18 entry limits, 4 positive waiters and 8 old driver failures.' >variable
"$bin" probe task-levels HostTaskVariableProbe variable >result
test "$(cat result)" = ok
sed 's/18 entry limits/17 entry limits/' variable >bad
reject probe task-levels HostTaskVariableProbe bad
printf '%s\n' 'Echo task_current: 4 positive setups, 2 zero paths, main job 1, 7 ticks, u64 bounds, 6 rejections' >positive
"$bin" probe task-levels HostTaskPositiveProbe positive >result
test "$(cat result)" = ok
sed 's/6 rejections/5 rejections/' positive >bad
reject probe task-levels HostTaskPositiveProbe bad
printf '%s\n' 'Echo worker tracker checked two listeners, two sibling retirements, five changed declarations, denial, a retired slot and two refused provisions.' >tracker
"$bin" probe task-levels HostWorkerAllProbe tracker >result
test "$(cat result)" = ok
sed 's/five changed/four changed/' tracker >bad
reject probe task-levels HostWorkerAllProbe bad
printf '%s\n' 'Echo closed after 1 and 2 accepts and checked 6 poll outcomes and 4 budget cuts.' >waiting
"$bin" probe task-levels HostTaskPositiveWaitProbe waiting >result
test "$(cat result)" = ok
sed 's/4 budget cuts/3 budget cuts/' waiting >bad
reject probe task-levels HostTaskPositiveWaitProbe bad
printf '%s\n' 'Echo checked a pending park, early and repeated notification, two cancellations and both exits.' >waking
"$bin" probe task-levels HostTaskPositiveWakeProbe waking >result
test "$(cat result)" = ok
sed 's/two cancellations/no cancellations/' waking >bad
reject probe task-levels HostTaskPositiveWakeProbe bad
printf '%s\n' 'Echo checked the positive waiter at 84 and 91, two refused entries followed by Core calls, positive-worker ticks 94 and 99, a four-turn quiet retirement and five controls.' >installed
"$bin" probe task-levels HostWorkerInstalledProbe installed >result
test "$(cat result)" = ok
sed 's/five controls/four controls/' installed >bad
reject probe task-levels HostWorkerInstalledProbe bad
printf '%s\n' 'Echo checked 11 launches, 7 refusals, 2 shutdowns, 1 pending park, 2 loop headers and 5 absent tasks.' >parent
"$bin" probe task-levels HostTaskVariableReturnProbe parent >result
test "$(cat result)" = ok
sed 's/7 refusals/6 refusals/' parent >bad
reject probe task-levels HostTaskVariableReturnProbe bad
printf '%s\n' 'Echo worker notified at 103 and retired at 107 with three listener exits, two wake races, six clocks and four refusals.' >notified
"$bin" probe task-levels HostWorkerSignalProbe notified >result
test "$(cat result)" = ok
sed 's/six clocks/five clocks/' notified >bad
reject probe task-levels HostWorkerSignalProbe bad
printf '%s\n' 'Echo joint replay checked early and late unpark, a full trace from Core and eight rejected selections.' >together
"$bin" probe task-levels HostWorkerSignalTraceProbe together >result
test "$(cat result)" = ok
sed 's/eight rejected/seven rejected/' together >bad
reject probe task-levels HostWorkerSignalTraceProbe bad
printf '%s\n' 'Echo kept the listener parked through six sibling turns and checked both eight-turn signal orders, two retained permits and three refusals.' >blocked
"$bin" probe task-levels HostWorkerSignalBoundProbe blocked >result
test "$(cat result)" = ok
sed 's/two retained/no retained/' blocked >bad
reject probe task-levels HostWorkerSignalBoundProbe bad
printf '%s\n' 'Echo checked five single-worker prefixes, seven two-worker prefixes through two turns, a cut at 105 steps and three invalid selections.' >enumerated
"$bin" probe task-levels HostTaskSegmentProbe enumerated >result
test "$(cat result)" = ok
sed 's/five single/four single/' enumerated >bad
reject probe task-levels HostTaskSegmentProbe bad
printf '%s\n' 'Echo closed a refusal at depth seven and refuted the ordinary task driver at depth nine with a cooperative notification.' >endcase
"$bin" probe task-levels HostTaskSegmentEndProbe endcase >result
test "$(cat result)" = ok
sed 's/depth nine/depth ten/' endcase >bad
reject probe task-levels HostTaskSegmentEndProbe bad
printf '%s\n' 'Echo verified progress at 106, three reachable driver faults, a failed lock callback, a blocked worker and an idle table.' >badcases
"$bin" probe task-levels HostTaskSegmentProgressProbe badcases >result
test "$(cat result)" = ok
sed 's/three reachable/no reachable/' badcases >bad
reject probe task-levels HostTaskSegmentProgressProbe bad
printf '%s\n' 'Echo closed all park schedules in nine levels, plus a blocked prefix and an early permit, and rejected five changed cases.' >complete
"$bin" probe task-levels HostWorkerJointProbe complete >result
test "$(cat result)" = ok
sed 's/nine levels/eight levels/' complete >bad
reject probe task-levels HostWorkerJointProbe bad
printf '%s\n' 'Echo replayed three successful sends through lock thresholds 114, 221 and 328, checked retirement at 348 and refused three invalid mutex requests.' >refill
"$bin" probe task-levels HostWorkerRefillProbe refill >result
test "$(cat result)" = ok
sed 's/348/347/' refill >bad
reject probe task-levels HostWorkerRefillProbe bad
printf '%s\n' 'Echo recovered a deadline at 64, a short return at 105 and a lock reservation at 106, preserving a parent fault, a callback failure and a missing counter.' >reserve
"$bin" probe task-levels HostWorkerReserveProbe reserve >result
test "$(cat result)" = ok
sed 's/at 105/at 104/' reserve >bad
reject probe task-levels HostWorkerReserveProbe bad
printf '%s\n' 'Echo raised the worker clock from 106 to 107 and the listener clock from 128 to 150, retained both on a closed prefix and refused three invalid requests.' >coop
"$bin" probe task-levels HostWorkerCoopProbe coop >result
test "$(cat result)" = ok
sed 's/from 106/from 105/' coop >bad
reject probe task-levels HostWorkerCoopProbe bad
printf '%s\n' 'Echo rejected 5 allocation layout changes. Cut 5 reference and 4 delegated prefixes at the first spawn, preserving 6 full runs on failed checks.' >query47
"$bin" probe task-levels HostMixedQueriesProbe query47 >result
test "$(cat result)" = ok
sed 's/5 reference/4 reference/' query47 >bad
reject probe task-levels HostMixedQueriesProbe bad
printf '%s\n' 'Echo matched 21 scans and residual states to thresholds 29, 34 and unrestricted. Checked 6 exits, 7 launches and 8 retained handoffs.' >ceilings47
"$bin" probe task-levels HostMixedCeilingsProbe ceilings47 >result
test "$(cat result)" = ok
sed 's/21 scans/20 scans/' ceilings47 >bad
reject probe task-levels HostMixedCeilingsProbe bad
printf '%s\n' 'Echo checked 4 unrestricted entry thresholds and 20 scans from offset 17. Retained 2 refusals and verified both initial cells and 4 launches at tick 57.' >analyze47
"$bin" probe task-levels HostMixedAnalyzedProbe analyze47 >result
test "$(cat result)" = ok
sed 's/20 scans/19 scans/' analyze47 >bad
reject probe task-levels HostMixedAnalyzedProbe bad
printf '%s\n' 'Echo checked 4 two-turn schedules and 2 mixed increments. Rejected a missing counter and preserved the short parent limit.' >turn47
"$bin" probe task-levels HostTaskClockTwoTurnsProbe turn47 >result
test "$(cat result)" = ok
sed 's/4 two-turn/3 two-turn/' turn47 >bad
reject probe task-levels HostTaskClockTwoTurnsProbe bad
printf '%s\n' 'Echo one-byte request kept 4 listener limits and 5 worker failures. With 106 worker steps all 5 callbacks, increments and returns succeeded.' >firstWorker47
"$bin" probe task-levels HostTaskClockWorkerReportProbe firstWorker47 >result
test "$(cat result)" = ok
sed 's/5 worker failures/4 worker failures/' firstWorker47 >bad
reject probe task-levels HostTaskClockWorkerReportProbe bad
printf '%s\n' 'Verified 614 unique question lookups and 5 local call laws across 14 Windows releases. Every omitted key disappeared and every duplicate lost uniqueness. Refused all 14 profile reversals and the Echo heap route.' >bound47
"$bin" probe task-levels HostMixedBoundModelsProbe bound47 >result
test "$(cat result)" = ok
sed 's/614 unique/613 unique/' bound47 >bad
reject probe task-levels HostMixedBoundModelsProbe bad
printf '%s\n' 'Echo denial checked 9 fixed clocks and 6 renewed services. Preserved 10 limits, reached 5 new copies without a worker and rejected a changed counter.' >deny46
"$bin" probe task-levels HostTaskClockDenyProbe deny46 >result
test "$(cat result)" = ok
sed 's/10 limits/9 limits/' deny46 >bad
reject probe task-levels HostTaskClockDenyProbe bad
printf '%s\n' 'Echo grants kept 6 limits and reached 5 new copies at tick 79. Checked 24 mixed launches and 10 worker entries with counter updates.' >admitProbe46
"$bin" probe task-levels HostTaskClockAdmittedProbe admitProbe46 >result
test "$(cat result)" = ok
sed 's/24 mixed/23 mixed/' admitProbe46 >bad
reject probe task-levels HostTaskClockAdmittedProbe bad
printf '%s\n' 'Echo compared 15 allocator mutations. Checked 6 divergent refusal exits, 4 delegated wrappers and 5 unused answers. Retained 6 live and 6 faulting alternatives.' >alt46
"$bin" probe task-levels HostMixedComplementProbe alt46 >result
test "$(cat result)" = ok
sed 's/15 allocator/14 allocator/' alt46 >bad
reject probe task-levels HostMixedComplementProbe bad
printf '%s\n' 'Rules v1 matched 428 ordered identifiers in 42 bodies and declarations. Kept 5 additional call laws. Refused missing bodies, altered labels, 84 cross-item swaps and changes to lemma declarations or call laws.' >one46
"$bin" probe task-levels HostMixedRuleOneProbe one46 >result
test "$(cat result)" = ok
sed 's/428 ordered/427 ordered/' one46 >bad
reject probe task-levels HostMixedRuleOneProbe bad
printf '%s\n' 'Echo offset 17 checked two launches and two counter increments at index 19. Retained 10 clock faults, two invalid dispatches and a refused spawn.' >offset45
"$bin" probe task-levels HostMixedOffsetProbe offset45 >result
test "$(cat result)" = ok
sed 's/10 clock/9 clock/' offset45 >bad
reject probe task-levels HostMixedOffsetProbe bad
printf '%s\n' 'Echo at indices 0, 17 and 100003 preserved 3 launches, 6 wrapper refusals, 6 entry limits and 3 listener exits. Replayed 15 clock faults and both spawn choices.' >pending45
"$bin" probe task-levels HostMixedPendingProbe pending45 >result
test "$(cat result)" = ok
sed 's/15 clock/14 clock/' pending45 >bad
reject probe task-levels HostMixedPendingProbe bad
printf '%s\n' 'Ukehi matched all 419 ordered identifiers and 32 body records across five services. Refused every altered identifier and class, all 63 cross-item swaps, omitted bodies, duplicate identifiers and unsupported refinements.' >ident45
"$bin" probe task-levels HostMixedCorrespondenceProbe ident45 >result
test "$(cat result)" = ok
sed 's/419 ordered/418 ordered/' ident45 >bad
reject probe task-levels HostMixedCorrespondenceProbe bad
printf '%s\n' 'Echo renewal compared 4 entry clocks and 5 service slices. Kept 24 short offers and 1 ordinary limit, checked 16 replies and conversions and 4 pairs of live workers.' >renew44
"$bin" probe task-levels HostTaskClockRenewProbe renew44 >result
test "$(cat result)" = ok
sed 's/24 short/23 short/' renew44 >bad
reject probe task-levels HostTaskClockRenewProbe bad
printf '%s\n' 'Echo conversion matched 16 order and budget combinations and 2 short parents. Rejected 2 short workers, 2 missing handles and 3 malformed task replies.' >delivery44
"$bin" probe task-levels HostTaskClockDeliveryProbe delivery44 >result
test "$(cat result)" = ok
sed 's/16 order/15 order/' delivery44 >bad
reject probe task-levels HostTaskClockDeliveryProbe bad
printf '%s\n' 'Echo checked 3 worker launches and counter updates. Retained 1 offset fault and 12 clock faults and rejected 9 invalid selections.' >profile44
"$bin" probe task-levels HostMixedProfilesProbe profile44 >result
test "$(cat result)" = ok
sed 's/12 clock/11 clock/' profile44 >bad
reject probe task-levels HostMixedProfilesProbe bad
printf '%s\n' 'TLS checked 99 function and 20 example questions. The host extension supplied 86 questions in four bodies. Refused 119 changed claims, altered tables and a same-count body edit.' >tlsTable
"$bin" probe task-levels HostMixedTlsTableProbe tlsTable >result
test "$(cat result)" = ok
sed 's/119 changed/118 changed/' tlsTable >bad
reject probe task-levels HostMixedTlsTableProbe bad
printf '%s\n' 'Five services checked 32 bodies, 330 function questions, 7 specification questions and 82 example questions. Refused every omitted body, including 3 empty rows, altered claims, tags and malformed bytes.' >ordered44
"$bin" probe task-levels HostMixedOrderedProbe ordered44 >result
test "$(cat result)" = ok
sed 's/330 function/329 function/' ordered44 >bad
reject probe task-levels HostMixedOrderedProbe bad
printf '%s\n' 'Echo replayed 6 clock cutoffs, 1 early return, 1 checkpoint and all 4 setup allocations. Refused 2 descriptor changes and 4 absent-task selections.' >selected
"$bin" probe task-levels HostMixedSelectedProbe selected >result
test "$(cat result)" = ok
sed 's/6 clock/5 clock/' selected >bad
reject probe task-levels HostMixedSelectedProbe bad
printf '%s\n' 'Echo listener checked a 26-site path on 8 short clocks and 5 paid clocks, preserved both cells at 2 allocation offsets and rejected 7 changes.' >packet
"$bin" probe task-levels HostTaskClockSetupProbe packet >result
test "$(cat result)" = ok
sed 's/8 short/7 short/' packet >bad
reject probe task-levels HostTaskClockSetupProbe bad
printf '%s\n' 'Echo forced prefix matched 1 ordinary limit, 9 scheduler limits and 1 launch. Checked 50 parent selections and rejected 50 premature worker selections.' >limits
"$bin" probe task-levels HostTaskClockChoicesProbe limits >result
test "$(cat result)" = ok
sed 's/50 parent/49 parent/' limits >bad
reject probe task-levels HostTaskClockChoicesProbe bad
printf '%s\n' 'Echo retained 1 ordinary limit and 3 service limits. Checked 4 paid spawns with both results at tick 62 and no clock reset.' >provision
"$bin" probe task-levels HostTaskClockProvisionProbe provision >result
test "$(cat result)" = ok
sed 's/tick 62/tick 61/' provision >bad
reject probe task-levels HostTaskClockProvisionProbe bad
printf '%s\n' 'Echo rejected 1 spent and 4 overlong initial offers on both choices. Checked 3 paid launches, both reply paths, 5 reply values and 2 repeated launch clocks.' >issued
"$bin" probe task-levels HostTaskClockSpawnProbe issued >result
test "$(cat result)" = ok
sed 's/4 overlong/3 overlong/' issued >bad
reject probe task-levels HostTaskClockSpawnProbe bad
printf '%s\n' 'Echo checked mutex and atomic setup, refused 4 constructor changes, witnessed limits on both 3-selection suffixes.' >setup
"$bin" probe task-levels HostMixedSetupProbe setup >result
test "$(cat result)" = ok
sed 's/4 constructor/3 constructor/' setup >bad
reject probe task-levels HostMixedSetupProbe bad
printf '%s\n' 'Echo worker 2 exhausted 64 steps and replayed to 65 at depth 3. Kept the scheduler fault and refused wrong rows, invalid frames, changed depth and an unspent lock refusal.' >worker
"$bin" probe task-levels HostTaskRoundStoppedProbe worker >result
test "$(cat result)" = ok
sed 's/65 at depth/64 at depth/' worker >bad
reject probe task-levels HostTaskRoundStoppedProbe bad
printf '%s\n' 'Echo verified first call from 10 to 8, initial and post-call stores. Refused 7 changes.' >startup
"$bin" probe task-levels HostMixedBudgetProbe startup >result
test "$(cat result)" = ok
sed 's/7 changes/6 changes/' startup >bad
reject probe task-levels HostMixedBudgetProbe bad
printf '%s\n' 'Echo constructor clock matched the declaration transcript, 1 ordinary limit, 6 spent states, 8 overlong batches, 2 exact denials and 1 exact accept. Reproduced 2 old defects and rejected 3 malformed inputs.' >clocks
"$bin" probe task-levels HostTaskClockProbe clocks >result
test "$(cat result)" = ok
sed 's/8 overlong/7 overlong/' clocks >bad
reject probe task-levels HostTaskClockProbe bad
printf '%s\n' 'Echo checked 4 specification and 40 example questions including 6 refinements. Verified 13 ordinary entries, distinguished 2 shared entries and retained parent safety at 10. Refused 10 changes.' >mixedWindows
"$bin" probe task-levels HostMixedWindowsProbe mixedWindows >result
test "$(cat result)" = ok
sed 's/40 example/39 example/' mixedWindows >bad
reject probe task-levels HostMixedWindowsProbe bad
printf '%s\n' 'Echo tracked 16 selections across 3 interrupted rounds. Only the parent launched workers. Both workers kept a mutex until return. Refused missing mutex, wrong issuer, unissued and completed tasks.' >suffix
"$bin" probe task-levels HostTaskRoundSuffixProbe suffix >result
test "$(cat result)" = ok
sed 's/16 selections/15 selections/' suffix >bad
reject probe task-levels HostTaskRoundSuffixProbe bad
printf '%s\n' 'Echo replayed the lock at 106 and 700 steps, checked saturation and stopped at 64. Refused missing or mistyped cells, a worker grant, a repeated return and changed bytes.' >locks
"$bin" probe task-levels HostTaskRoundLockProbe locks >result
test "$(cat result)" = ok
sed 's/106 and/105 and/' locks >bad
reject probe task-levels HostTaskRoundLockProbe bad
printf '%s\n' 'Echo interleaved 6 moves of workers 2 and 3 through both returns. Refused parent, absent and done rows, spawn, join, missing host answer and missing counter.' >worker
"$bin" probe task-levels HostTaskRoundWorkerProbe worker >result
test "$(cat result)" = ok
sed 's/6 moves/5 moves/' worker >bad
reject probe task-levels HostTaskRoundWorkerProbe bad
printf '%s\n' 'Echo replayed 5 parent rounds and 9 worker turns at all 15 cuts. Preserved 3 results and counter 5. Refused unissued and completed workers, wrong retry counts and trailing data.' >mixed
"$bin" probe task-levels HostTaskRoundMixedProbe mixed >result
test "$(cat result)" = ok
sed 's/15 cuts/14 cuts/' mixed >bad
reject probe task-levels HostTaskRoundMixedProbe bad
printf '%s\n' 'Echo counted one denial and one worker increment. Both wrapped at 2^64 and refused 3 missing or mistyped cells. A nonzero constructor replayed but failed the zero check.' >ctrprobe
"$bin" probe task-levels HostTaskRoundCounterProbe ctrprobe >result
test "$(cat result)" = ok
sed 's/3 missing/2 missing/' ctrprobe >bad
reject probe task-levels HostTaskRoundCounterProbe bad
printf '%s\n' 'Echo mixed coverage found both parent faults after 10 selections and refused 4 invalid traces or packets.' >excluded
"$bin" probe task-levels HostTaskCoverageLimitProbe excluded >result
test "$(cat result)" = ok
sed 's/10 selections/9 selections/' excluded >bad
reject probe task-levels HostTaskCoverageLimitProbe bad
printf '%s\n' 'Echo replayed 4 second replies from Core, extended 2 premature limits to tick 88 and preserved 2 spent states. Refused altered bytes and 2 stale budgets.' >growth
"$bin" probe task-levels HostTaskGrowthProbe growth >result
test "$(cat result)" = ok
sed 's/2 premature/1 premature/' growth >bad
reject probe task-levels HostTaskGrowthProbe bad
printf '%s\n' 'Echo checked 10 launches and 2 five-round traces from Core. Refused 10 inconsistent clocks and 10 stale task ids.' >cycles
"$bin" probe task-levels HostTaskCycleProbe cycles >result
test "$(cat result)" = ok
sed 's/10 launches/9 launches/' cycles >bad
reject probe task-levels HostTaskCycleProbe bad
printf '%s\n' 'Echo verified two five-round schedules, 5 live workers and 5 denials. Refused wrong retry counts, short clocks, missing cells and changed bytes.' >tested
"$bin" probe task-levels HostTaskRoundProbe tested >result
test "$(cat result)" = ok
sed 's/5 live/4 live/' tested >bad
reject probe task-levels HostTaskRoundProbe bad
printf '%s\n' 'Echo checked 4 exact reply tables at tick 88 and refused 16 altered results, ids, cursors or workers plus changed Core.' >tables
"$bin" probe task-levels HostTaskGrowthTablesProbe tables >result
test "$(cat result)" = ok
sed 's/16 altered/15 altered/' tables >bad
reject probe task-levels HostTaskGrowthTablesProbe bad
printf 'Echo rounds completed at ticks 27, 106 and 300 in both orders.\nEcho rounds checked split input, wraparound and 36 refused continuations.\nEcho worker rights: 6 complete releases, 12 occupied slots and 12 wrong handles refused.\nEcho worker ownership matched 26 prefixes and detected 18 edited task tables.\nEcho interleaving checked 13 parent conversions, 26 cutoffs and 3 resumed completions.\nEcho worker replay refused 5 live selections at zero budget or after a counter update.\nEcho deadlines checked 4 launch limits, 6 caller return limits and 6 exact seven-tick endings.\n' >rounds
"$bin" probe echo-worker-clock HostCellContinuousRoundsProbe rounds >result
test "$(cat result)" = ok
reject probe echo-dispatch HostCellContinuousRoundsProbe rounds
sed 's/6 exact seven-tick endings/5 exact seven-tick endings/' rounds >bad
reject probe echo-worker-clock HostCellContinuousRoundsProbe bad
sed 's/26 cutoffs/25 cutoffs/' rounds >bad
reject probe echo-worker-clock HostCellContinuousRoundsProbe bad
sed 's/5 live selections/4 live selections/' rounds >bad
reject probe echo-worker-clock HostCellContinuousRoundsProbe bad
sed 's/26 prefixes/25 prefixes/' rounds >bad
reject probe echo-worker-clock HostCellContinuousRoundsProbe bad
sed 's/12 occupied slots/11 occupied slots/' rounds >bad
reject probe echo-worker-clock HostCellContinuousRoundsProbe bad
printf '%s\n' 'Echo closure checked 14 schedules, 4 capture edits, 2 missing bodies and 8 release refusals.' >closure_entry
"$bin" probe echo-worker-clock HostCellRelayEntryProbe closure_entry >result
test "$(cat result)" = ok
sed 's/14 schedules/13 schedules/' closure_entry >bad
reject probe echo-worker-clock HostCellRelayEntryProbe bad
printf '%s\n' 'Echo setup checked 16 suffix changes, 12 terminal denials, 4 publications and 16 earlier cutoffs.' >suffix
"$bin" probe echo-worker-clock HostCellEntrySuffixProbe suffix >result
test "$(cat result)" = ok
sed 's/12 terminal/11 terminal/' suffix >bad
reject probe echo-worker-clock HostCellEntrySuffixProbe bad
printf '%s\n' 'Echo entry checked 4 allocation denials, 4 declined spawns and 8 service entries at turns 41 and 42.' >origin
"$bin" probe echo-worker-clock HostCellRelayOriginProbe origin >result
test "$(cat result)" = ok
sed 's/8 service/7 service/' origin >bad
reject probe echo-worker-clock HostCellRelayOriginProbe bad
printf '%s\n' 'Echo streams checked 2 unread suffixes, 8 worker entries, 4 declined spawns and 2 changed accept replies.' >streams
"$bin" probe echo-worker-clock HostCellRelayStreamsProbe streams >result
test "$(cat result)" = ok
sed 's/4 declined/3 declined/' streams >bad
reject probe echo-worker-clock HostCellRelayStreamsProbe bad
printf '%s\n' 'Echo accept checked 4 descriptor transfers, 12 retries, 24 interpreter limits and 16 short scans.' >sockets
"$bin" probe echo-worker-clock HostCellRelaySocketsProbe sockets >result
test "$(cat result)" = ok
sed 's/12 retries/11 retries/' sockets >bad
reject probe echo-worker-clock HostCellRelaySocketsProbe bad
printf '%s\n' 'Echo scan checked 6 ranked paths, 12 sufficient bounds, 6 short scans and 3 refusal causes.' >scan_paths
"$bin" probe echo-worker-clock HostCellRelayScanProbe scan_paths >result
test "$(cat result)" = ok
sed 's/3 refusal/2 refusal/' scan_paths >bad
reject probe echo-worker-clock HostCellRelayScanProbe bad
printf '%s\n' 'Echo service checked 3 alternate sockets, 9 worker releases and 15 live refusals.' >socket_workers
"$bin" probe echo-worker-clock HostCellRelaySocketWorkersProbe socket_workers >result
test "$(cat result)" = ok
sed 's/15 live/14 live/' socket_workers >bad
reject probe echo-worker-clock HostCellRelaySocketWorkersProbe bad
printf '%s\n' 'Echo socket orders checked 4 denials, 8 worker returns, 12 parent limits and 16 altered frames.' >socket_orders
"$bin" probe echo-worker-clock HostCellRelaySocketOrdersProbe socket_orders >result
test "$(cat result)" = ok
sed 's/16 altered/15 altered/' socket_orders >bad
reject probe echo-worker-clock HostCellRelaySocketOrdersProbe bad
printf '%s\n' 'Mixed entry checked 3 complete schedules, 6 short bounds, 3 changed results, 4 invalid inputs and 1 fault.' >entry_bounded
"$bin" probe echo-worker-clock HostCellEntryBoundedProbe entry_bounded >result
test "$(cat result)" = ok
sed 's/6 short/5 short/' entry_bounded >bad
reject probe echo-worker-clock HostCellEntryBoundedProbe bad
sed 's/106/105/' rounds >bad
reject probe echo-worker-clock HostCellContinuousRoundsProbe bad
printf '%s\n' 'Constructor entry: 8 handoffs, 8 ordinary refusals and 8 rejected changes.' \
    'Staged entry checked 4 schedules, including 3 clean exits and 1 resource limit.' \
    'Constructor fuel checked 16 short limits and 16 handoffs at or beyond 32.' \
    'Listener replay checked 6 transcripts, 24 short limits, 12 returns and 12 handoffs.' \
    'Startup limits checked 32 budget pairs with 24 limits, 4 returns and 4 handoffs.' \
    'Combined entry checked 32 routes and 5 ordinary refusals.' \
    'Task costs checked 12 constructor and publication steps at 2 rates, with 24 stale ticks rejected.' \
    'Scheduler replay checked 3 Echo exits, 6 model outcomes and 12 disabled traces.' \
    'Matching listener histories completed 8 schedules. Refused 2 changed replies and detected 2 changed suffixes.' >constructor
"$bin" probe echo-worker-clock HostCellEntryProbe constructor >result
test "$(cat result)" = ok
sed 's/3 clean exits/4 clean exits/' constructor >bad
reject probe echo-worker-clock HostCellEntryProbe bad
sed 's/12 returns/11 returns/' constructor >bad
reject probe echo-worker-clock HostCellEntryProbe bad
sed 's/2 changed suffixes/1 changed suffixes/' constructor >bad
reject probe echo-worker-clock HostCellEntryProbe bad
sed 's/12 disabled traces/11 disabled traces/' constructor >bad
reject probe echo-worker-clock HostCellEntryProbe bad
sed 's/24 stale ticks/23 stale ticks/' constructor >bad
reject probe echo-worker-clock HostCellEntryProbe bad
sed 's/32 routes/31 routes/' constructor >bad
reject probe echo-worker-clock HostCellEntryProbe bad
sed 's/32 budget pairs/31 budget pairs/' constructor >bad
reject probe echo-worker-clock HostCellEntryProbe bad
sed 's/beyond 32/beyond 31/' constructor >bad
reject probe echo-worker-clock HostCellEntryProbe bad
for entry in 0 1 2 3; do
    echo "Echo entry $entry switched after 32 transitions at tick 28."
done >joined
printf '%s\n' 'Echo schedules: 2 allocation denials, both fork replies and 21 worker schedules.' \
    'Echo schedules checked parser ticks 50, 63 and 64, two parser edits and 21 absent tasks.' >race
"$bin" probe echo-worker-clock HostCellJoinedProbe joined >result
test "$(cat result)" = ok
"$bin" probe echo-worker-clock HostCellRaceProbe race >result
test "$(cat result)" = ok
sed '4s/tick 28/tick 29/' joined >bad
reject probe echo-worker-clock HostCellJoinedProbe bad
sed 's/21 absent/20 absent/' race >bad
reject probe echo-worker-clock HostCellRaceProbe bad
reject probe echo-dispatch HostCellJoinedProbe joined
printf '%s\n' \
    'Echo finite return: 167 transitions, 132 ticks, counter then mutex, result 0.' \
    'Echo finite return checked 4 budgets and rejected 132 shortages, early poll and 4 edits.' \
    'Echo replayed park and the second poll through return in 178 transitions, 138 ticks.' \
    'Echo retry checked 4 budgets, 138 shortages, 5 cursors and 2 wrong continuations.' \
    'Echo ran both drops and returned zero in 4 poll orders with 3 wrapper assignments each.' \
    'Checked every intermediate registry, 4 live-worker refusals and 12 changed cleanup inputs.' \
    'Echo joined 12 wake schedules to the second load and return. All ended within 3 selections.' \
    'Rejected 30 early releases, 30 duplicate selections and 24 changed counter tables.' \
    'Echo joined 21 earlier schedules in at most 5 selections and rejected 90 early releases.' >cleanup
"$bin" probe echo-dispatch HostCellFiniteFinishProbe cleanup >result
test "$(cat result)" = ok
sed 's/4 poll orders/3 poll orders/' cleanup >bad
reject probe echo-dispatch HostCellFiniteFinishProbe bad
sed 's/90 early releases/89 early releases/' cleanup >bad
reject probe echo-dispatch HostCellFiniteFinishProbe bad
sed 's/30 early releases/29 early releases/' cleanup >bad
reject probe echo-dispatch HostCellFiniteFinishProbe bad
sed 's/12 wake schedules/11 wake schedules/' cleanup >bad
reject probe echo-dispatch HostCellFiniteFinishProbe bad
sed 's/12 changed cleanup/11 changed cleanup/' cleanup >bad
reject probe echo-dispatch HostCellFiniteFinishProbe bad
printf '%s\n' \
    'Echo relayed both handles from slot 14 to 7 on 4 scalar inputs.' \
    'Rejected 4 range violations, 7 invalid frames, 2 exhausted budgets and 2 handle copies.' \
    'Checked 4 spawn requests and 4 with exchanged caller and worker IDs. Rejected 16 relay edits.' >relay
"$bin" probe echo-dispatch HostEchoChildProbe relay >result
test "$(cat result)" = ok
sed 's/16 relay edits/15 relay edits/' relay >bad
reject probe echo-dispatch HostEchoChildProbe bad
reject extend echo-composition "$here/echo-parents.txt" "$here/../../lean/audit/S1"
# Keep the direct imports supplied by the base proof opaque. Check the
# real Lean files beyond them in stack order, with the last four roots
# of the records job included in the same audit.
lean=$here/../../lean/audit/S1
while read -r job plan audit order; do
    "$bin" plan "$job" >plan.json
    "$bin" extend "$job" "$here/echo-parents.txt" "$lean" >stage.json
    jq -j '.audit' stage.json >audit.lean
    jq -r '(.checked | keys_unsorted[]), "-", (.pending | keys_unsorted[])' stage.json >order.txt
    printf '%s  plan.json\n%s  audit.lean\n%s  order.txt\n' "$plan" "$audit" "$order" | shasum -a 256 -c - >/dev/null
done <"$here/echo.tsv"
reject extend echo-service "$here/echo-parents.txt" "$work"
printf 'Shared Shared\n' >repeated
reject extend echo-boundaries repeated "$lean"
reject extend files "$here/echo-parents.txt" "$lean"
reject plan unknown
reject audit unknown
# A shared import must be visited once, and transitive dependencies
# must appear before the next sibling in the original depth-first walk.
{
    printf 'EchoStatsRows\0import EchoStatsCalls Shared\nimport Std Lean.Parser\n\0'
    printf 'EchoStatsCalls\0import EchoStatsRules Shared\n\0'
    printf 'EchoStatsRules\0import Init.System\n\0'
    printf 'HostReadyInputs\0import Shared\n\0Shared\0\0'
} >graph
printf '%s\n' EchoStatsRows EchoStatsCalls EchoStatsRules Shared HostReadyInputs >expected
"$bin" parents echo-stats graph >actual
cmp expected actual
reject parents tls graph
cp graph duplicate
printf 'Shared\0\0' >>duplicate
reject parents echo-stats duplicate
printf 'EchoStatsRows\0import Missing\n\0HostReadyInputs\0\0' >bad
reject parents echo-stats bad
printf 'EchoStatsRows\0\0HostReadyInputs\0\0EchoStatsRules\0\0EchoStatsCalls\0\0' >detached
reject parents echo-stats detached
printf '%s\n' 'Echo Stats 23 questions, 20 false claims, 20 missing binders, 196 dropped premises, 19 edits' >rows
"$bin" probe echo-stats EchoStatsProbe rows >result
test "$(cat result)" = ok
reject probe echo-stats Other rows
reject probe files EchoStatsProbe rows
printf '\n' >>rows
reject probe echo-stats EchoStatsProbe rows
"$bin" core files graph graph >result
test "$(cat result)" = ok
reject core files graph duplicate
# Each parent is present exactly once. With no imports the pending
# modules and the extra parent in finite mode are visible separately.
while read -r job plan replay finite allocator; do
    "$bin" plan "$job" >plan.json
    jq -r '.modules[], .checked[]' plan.json >roots
    case $job in
        reserve-*) printf '%s\n' HostHeapContracts HostSourceReserve >>roots ;;
    esac
    while IFS= read -r name; do printf '%s\000\000' "$name"; done <roots >heap
    "$bin" replay "$job" heap >replay.json
    printf '%s  plan.json\n%s  replay.json\n' "$plan" "$replay" | shasum -a 256 -c - >/dev/null
    reject replay "$job" graph
    if [ "$finite" = - ]; then
        reject finite "$job" heap
        reject allocator "$job"
    else
        "$bin" finite "$job" heap >finite.json
        "$bin" allocator "$job" >probe.lean
        printf '%s  finite.json\n%s  probe.lean\n' "$finite" "$allocator" | shasum -a 256 -c - >/dev/null
    fi
done <"$here/heap.tsv"
printf '%s\n' 'Box branches, 4 bodies, 1728 budget checks, 18 branch mutations, short scan and 2 byte changes rejected' >forkbox
"$bin" probe heap-bounds HostHeapForkProbe forkbox >result
test "$(cat result)" = ok
sed 's/1728/1727/' forkbox >bad
reject probe heap-bounds HostHeapForkProbe bad
reject probe heap-bounds HostHeapAcrossPackageProbe forkbox
printf '%s\n' 'Early box returns, 4 bodies, 864 budget checks, 10 return and continuation edits, previous checker, scan and 2 byte controls' >earlybox
"$bin" probe heap-bounds HostHeapEarlyProbe earlybox >result
test "$(cat result)" = ok
sed 's/864/863/' earlybox >bad
reject probe heap-bounds HostHeapEarlyProbe bad
reject probe heap-bounds HostHeapForkProbe earlybox
printf '%s\n' 'Bounded box calls, 5 bodies, 514 finite inputs, 1188 budget checks, 12 edits, previous checker, 2 budget and 2 byte controls' >loopbox
"$bin" probe heap-bounds HostHeapBoundedProbe loopbox >result
test "$(cat result)" = ok
sed 's/1188/1187/' loopbox >bad
reject probe heap-bounds HostHeapBoundedProbe bad
reject probe heap-bounds HostHeapEarlyProbe loopbox
printf '%s\n' 'Allocation countdown, 34 streams, 918 budget checks, usize limit, 15 edits, bounded checker and 2 byte controls' >countbox
"$bin" probe heap-bounds HostHeapCountProbe countbox >result
test "$(cat result)" = ok
sed 's/918/917/' countbox >bad
reject probe heap-bounds HostHeapCountProbe bad
reject probe heap-bounds HostHeapBoundedProbe countbox
printf '%s\n' 'Recursive countdown, 34 streams, 918 depth and step and fuel checks, usize limit, 17 edits, loop checker and 2 byte controls' >recurbox
"$bin" probe heap-bounds HostHeapRecurProbe recurbox >result
test "$(cat result)" = ok
sed 's/918/917/' recurbox >bad
reject probe heap-bounds HostHeapRecurProbe bad
reject probe heap-bounds HostHeapCountProbe recurbox
reject probe heap-bounds HostHeapRecurProbe countbox
printf '%s\n' 'Partition loans, 120 writebacks, 36 bounds faults, 360 cutoffs, 6 code edits, 2 byte edits and low traversal fuel refused' >partition
"$bin" probe heap-bounds HostLoanPartitionProbe partition >result
test "$(cat result)" = ok
sed 's/120 writebacks/119 writebacks/' partition >bad
reject probe heap-bounds HostLoanPartitionProbe bad
sed 's/6 code edits/5 code edits/' partition >bad
reject probe heap-bounds HostLoanPartitionProbe bad
reject probe heap-bounds HostLoanPartitionProbe recurbox
reject probe heap-bounds HostHeapRecurProbe partition
printf '%s\n' 'Split loans, 9 bodies, 4 example returns, 36 merges, 5 edits refused, 3 offsets checked, bounds, overflow and 3 cutoffs' >split
"$bin" probe heap-bounds HostLoanSplitProbe split >result
test "$(cat result)" = ok
sed 's/36 merges/35 merges/' split >bad
reject probe heap-bounds HostLoanSplitProbe bad
sed 's/5 edits/4 edits/' split >bad
reject probe heap-bounds HostLoanSplitProbe bad
reject probe heap-bounds HostLoanSplitProbe partition
reject probe heap-bounds HostLoanPartitionProbe split

printf 'Root\0import Base Local\n\0Base\0import Init\n\0' >basis
printf 'import Base\n' >Local.lean
"$bin" sources Root basis "$work" >bundle.json
test "$(jq -r 'keys_unsorted | join(" ")' bundle.json)" = 'Root Local Base'
# Keep a distinct root beyond the argument buffer. It must be read even
# after the walk has already visited all the repeated roots.
awk 'BEGIN {for (i=0;i<1024;i++) print "Root"}' >roots
"$bin" sources-file roots basis "$work" >from-file
cmp bundle.json from-file
echo Tail >>roots
reject sources-file roots basis "$work"
printf 'import Local\n' >Tail.lean
"$bin" sources-file roots basis "$work" >from-file
"$bin" sources 'Root Tail' basis "$work" >from-args
cmp from-args from-file
: >empty-roots
reject sources-file empty-roots basis "$work"
reject sources-file absent-roots basis "$work"
printf '../Other\n' >>roots
reject sources-file roots basis "$work"
reject sources ../Other basis "$work"
reject sources Missing basis "$work"
reject sources Root duplicate "$work"
printf 'import Missing\n' >Local.lean
reject sources Root basis "$work"
# Contract controls share the same audit when the four service branches
# are rebuilt or taken from an earlier checked proof.
for name in WindowsContracts HostTaskCompletion HostGateWhole HostFilesReserve HostCryptoReserve HostTlsReserve; do
    printf '%s\000\000' "$name"
done >contracts
"$bin" plan contracts >plan.json
"$bin" replay contracts contracts >replay.json
"$bin" services contracts contracts >routes.json
shasum -a 256 -c - >/dev/null <<'PINS'
c4a83949d57f111493e1ba0318dc028db61b5e59a9f25d5cf70af1cebef345cf  plan.json
1483187297f6e571ac28ebe208a8b75236ea76bda1b43d5ee2cb0bbe6cfd8457  replay.json
478181ca58e207ac6fae74dfafbaf448f8e622af0d085e950b54257d18c4f017  routes.json
PINS
reject services contracts graph
reject services files contracts
printf 'Ledger, 52 body questions, 2 call laws, 110 controls\n' >ledger
"$bin" probe contracts HostLedgerProbe ledger >result
test "$(cat result)" = ok
reject probe contracts HostLedgerDeclProbe ledger
# The full Echo program checks every module reached in source order.
# Cover a graph containing only the minimum fresh proof inventory here.
while read -r job plan audit; do
    "$bin" plan "$job" >plan.json
    if [ "$job" = echo-program ]; then
        jq -r '.checked[], .modules[]' plan.json | while read -r name; do
            printf '%s\000\000' "$name"
        done >base
        "$bin" replay "$job" base >stage.json
        jq -j '.audit' stage.json >audit.lean
        jq -r '.checked[], .modules[1:][]' plan.json | while read -r name; do
            printf '%s\000\000' "$name"
        done >detached
        reject replay "$job" detached
        printf 'HostReadyInputs\000import HostEchoServeTerms\n\000' >borrowed
        jq -r '.checked[1:][], .modules[]' plan.json | while read -r name; do
            printf '%s\000\000' "$name"
        done >>borrowed
        reject replay "$job" borrowed
    else
        "$bin" audit "$job" >audit.lean
    fi
    printf '%s  plan.json\n%s  audit.lean\n' "$plan" "$audit" | shasum -a 256 -c - >/dev/null
done <"$here/services.tsv"

test "$("$bin" inputs host-static HostReadProbe)" = 'gate files echo tls crypto'
test "$("$bin" inputs host-static HostScalarReadyProbe)" = 'files echo tls gate crypto'
reject inputs host-static Unknown
printf 'a\nb\nc\n' >summary
"$bin" probe host-static HostConsoleGate 32 summary >result
test "$(cat result)" = ok
reject probe host-static HostConsoleProbe 32 summary
for name in HostStaticFlowProbe HostStackProbe; do
    if [ "$name" = HostStaticFlowProbe ]; then pass=11; direct=0; extra=6
    else pass=29; direct=20; extra=5
    fi
    awk -v p="$pass" -v d="$direct" -v e="$extra" 'BEGIN {
        for (i=0;i<32;i++) print (i<p?"pass ":"refuse ") i
        for (i=0;i<d;i++) print "direct " i
        for (i=0;i<e;i++) print "summary " i
    }' >rows
    "$bin" probe host-static "$name" 32 rows >result
    test "$(cat result)" = ok
    reject probe host-static "$name" 31 rows
    reject probe host-static "$name" 18446744073709551615 rows
    for change in '1d' '1s/pass/refuse/' 's/^refuse /missing /' 's/^summary /direct /'; do
        sed "$change" rows >bad
        reject probe host-static "$name" 32 bad
    done
done
printf '6 starting pools, 78724 schedules, at most 20 steps\n2306 blocked prefixes, 5420 awakened prefixes\n' >wake
"$bin" probe echo-wake EchoWakeProbe wake >result
test "$(cat result)" = ok
sed 's/5420/5419/' wake >bad
reject probe echo-wake EchoWakeProbe bad
echo 'Checked 39 S1 plans, Lean audits, dependency order, service coverage, allocator probes and changed evidence.'

# Sibling imports are not cache roots. Visit new modules in the caller's
# order, resolving only their external parents against the supplied cache.
printf 'A\0import B X\n\0B\0import Y\n\0MakotoPkg.Defs\0import X\n\0' > fresh
printf 'Unused\0import Missing\n\0X\0import Lean Z\n\0Z\0\0Y\0\0W\0\0' > prior
printf W > extra
"$bin" release-parents fresh prior extra > reused
test "$(cat reused)" = '["X","Z","Y","W"]'
printf 'MakotoPkg.Defs\0import B\n\0' > missing
reject release-parents missing prior extra
printf 'MakotoPkg.Defs\0import Makoto.V2\n\0' > rules
printf 'Makoto.V2\0wrong\n\0' > wrong
: > empty
reject release-parents rules wrong empty
reject release-parents prior fresh extra
printf 'A B' > selected
printf 'A' > roots
printf 'My.first My.last' > targets
"$bin" theorems roots selected targets > source
grep -Fq "for mod in #[\`A, \`B] do" source
grep -Fq '               `My.last] do' source
# Exercise a full group, a partial tail and three declarations. Verify
# both the names in source order and the actual traversal expression.
for count in 768 769 1536 1537; do
    awk -v n="$count" 'BEGIN {for (i=0;i<n;i++) print "Target.n" i}' >long
    "$bin" theorems roots selected long >source
    awk '
      /^private def s1Targets/ { refs = refs sep $3; sep=" ++ "; groups++ }
      /`Target[.]n/ {
        split($0, fields, "`")
        sub(/[], ].*/, "", fields[2])
        print fields[2]
      }
      /^  for key in / { loops++; if (groups && $0 != "  for key in " refs " do") exit 1 }
      END { if (loops != 1 || groups != want) exit 1 }
    ' want="$((count > 768 ? (count + 767) / 768 : 0))" source >actual
    cmp long actual
    # Equal offsets in both lists must not shadow a declaration.
    "$bin" theorems roots long long >source
    awk '
      /^private def s1Modules/ { refs = refs sep $3; sep=" ++ "; groups++ }
      /^private def s1Modules/ || /^  for mod in #/ {
        n = split($0, names, "`")
        for (i=2;i<=n;i++) {
          sub(/[], ].*/, "", names[i])
          print names[i]
        }
      }
      /^  for mod in / { loops++; if (groups && $0 != "  for mod in " refs " do") exit 1 }
      END { if (loops != 1 || groups != want) exit 1 }
    ' want="$((count > 768 ? (count + 767) / 768 : 0))" source >actual
    cmp long actual
done
reject theorems empty selected targets
reject theorems roots empty targets
echo 'Checked proof cache order, theorem inventory, missing parents and the v2 source pin.'
