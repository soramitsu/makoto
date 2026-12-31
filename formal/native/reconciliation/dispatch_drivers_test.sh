#!/bin/sh
# Test the shell drivers of the dispatch and terminal proofs without a
# packet: their options, their refusals and the shared operations of
# dispatch_host.sh. The Makoto readers have their own tests.
# KAMOTSU builds the readers, or PROOF_READERS names a folder with them.
# Every case runs in sh and in bash. The two differ where a step fails
# inside a command substitution or after an unset variable.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
test_work=$(mktemp -d)
test_finished=
trap 'status=$?; rm -rf "$test_work"; [ "$status" = 0 ] || exit "$status"; [ "$test_finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
cd "$test_work"
fail() { printf '%s\n' "$1" >&2; exit 1; }
total=0
# expect STATUS TEXT COMMAND...: TEXT is the last line on stderr
expect() {
    wanted=$1 text=$2
    shift 2
    status=0
    "$@" >out 2>err || status=$?
    [ "$status" = "$wanted" ] || { cat err >&2; fail "status $status instead of $wanted: $*"; }
    [ -z "$text" ] || [ "$(tail -n 1 err)" = "$text" ] || { cat err >&2; fail "wrong refusal: $*"; }
    total=$((total + 1))
}
dispatch() { "$shell" "$here/dispatch_audit.sh" "$@"; }
terminal() { "$shell" "$here/terminal_boot.sh" "$@"; }
archive() { "$shell" "$here/dispatch_archive.sh" "$@"; }

jq_path=$(command -v jq)
mkdir empty
for shell in sh bash; do
refuse_dispatch() { text=$1; shift; expect 2 "dispatch_audit.sh: $text" dispatch "$@"; }
refuse_terminal() { text=$1; shift; expect 2 "terminal_boot.sh: $text" terminal "$@"; }
refuse_archive() { text=$1; shift; expect 2 "dispatch_archive.sh: $text" archive "$@"; }
refuse_dispatch 'supply --out or --archive' empty
refuse_dispatch 'use one of --out and --archive' empty --out new --archive empty
refuse_dispatch 'supply the dispatch packet' --archive empty
refuse_dispatch 'supply --lean-bin and --gmp' empty --out new
refuse_dispatch 'invalid number of Lean workers' empty --archive empty --jobs 0
refuse_dispatch 'choose one mode' --retail --linked
refuse_dispatch 'unknown option --packets' --packets empty
refuse_dispatch '--out needs a value' empty --out
refuse_dispatch '--trusted needs two folders' --retail --trusted empty
refuse_dispatch '--trusted is available only with --retail' empty --trusted empty empty --archive empty
refuse_dispatch 'these options require --reset-faults' --signatures --packet empty --model x --controls --archive empty
refuse_dispatch 'supply --bundle --packet and --dispatch' --retail --packet empty --archive empty
refuse_dispatch 'supply --packet and --model' --signatures --packet empty --archive empty
refuse_dispatch 'supply --packet and --model' --execution --model x --archive empty
refuse_dispatch 'supply --dispatch --wrappers --pending --selection' --linked --dispatch empty --archive empty
refuse_dispatch 'invalid number of Lean workers' --linked --dispatch empty --wrappers empty --pending empty \
    --selection x --jobs 5 --archive empty
refuse_dispatch 'supply --packet --arm --formals --selection' --bindings --packet empty --archive empty
refuse_dispatch 'supply --packet and --reference' --reset-faults --packet empty --archive empty
refuse_dispatch '--controls requires --archive' --reset-faults --controls --packet empty --reference empty --out new
refuse_dispatch 'supply --model and --build' --reset-faults --packet empty --reference empty --archive empty
refuse_dispatch 'supply work, GMP, Clang and Arm object' --reset-faults --packet empty --reference empty \
    --model x --build x --out new
refuse_terminal 'supply --packet' --arm empty --archive empty
refuse_terminal 'supply --out or --archive' --packet empty --arm empty
refuse_terminal 'supply --arm' --packet empty --archive empty
refuse_terminal 'supply --gmp, --lean-bin and the matching --object' --packet empty --arm empty --out new
refuse_terminal 'supply --model and --formals' --edges --packet empty --archive empty
refuse_terminal 'supply --condition and --profile' --matrix --packet empty --archive empty
refuse_terminal 'unknown profile stock' --matrix --packet empty --profile stock
refuse_terminal 'use one of --archive or --native' --matrix --packet empty --condition empty --profile fixed \
    --native empty --archive empty
refuse_terminal 'supply --native and --gmp with --out' --matrix --packet empty --condition empty --profile fixed --out new
refuse_terminal 'supply --objects FIXED NO_FOLD and add STOCK for --registers' --barriers --packet empty \
    --arm empty --objects one --out new
refuse_terminal 'supply --objects FIXED NO_FOLD and add STOCK for --registers' --registers --packet empty \
    --arm empty --objects one two --out new
refuse_terminal '--jobs takes a number from 1 to 5' --calls --packet empty --arm empty --jobs 6 --out new
refuse_terminal 'unexpected build inputs' --flags --packet empty --arm empty --lean-bin empty --archive empty
# Only the flags and the feature bank may trust a completed build. All other
# modes build their parents again.
for mode in --calls --retry --barriers --edges --registers --feature-trials --matrix; do
    refuse_terminal '--checked belongs to --flags and --feature-bank' "$mode" --packet empty --arm empty \
        --checked empty --out new
done
refuse_terminal '--checked belongs to --flags and --feature-bank' --packet empty --arm empty --checked empty --out new
refuse_terminal 'supply --lean-bin --object --gmp' --flags --packet empty --arm empty --checked empty --out new
refuse_terminal 'unexpected build inputs' --feature-bank --packet empty --arm empty --flag-archive empty \
    --dimensions empty --checked empty --archive empty
refuse_archive 'supply the packet'
refuse_archive 'supply the packet' --condition empty
refuse_archive 'unexpected argument other' empty other
refuse_archive 'unexpected argument ' ''
refuse_archive 'unknown option --packets' --packets empty
refuse_archive '--condition needs a value' empty --condition
refuse_archive '--condition needs a value' empty --condition=
refuse_archive 'use one of --condition and --variant' --condition empty --variant empty --model x empty
refuse_archive 'use --model with --variant' --variant empty empty
refuse_archive 'use --model with --variant' --model x empty
refuse_archive '--recordings requires a full packet' --condition empty --recordings x empty
refuse_archive '--recordings requires a full packet' --variant empty --model x --recordings x empty

# A folder without the authenticated files is refused before any output.
for mode in --signatures --execution; do
    expect 1 '' dispatch "$mode" --packet empty --model x --out new
done
expect 1 '' dispatch empty --out new --lean-bin empty --gmp empty
expect 1 '' dispatch --linked --dispatch empty --wrappers empty --pending empty --selection x --archive empty
expect 1 '' terminal --edges --packet empty --model x --formals x --lean-bin empty --out new
expect 1 '' terminal --calls --packet empty --arm empty --archive empty
expect 1 '' archive absent
expect 1 '' archive empty
expect 1 '' archive --condition empty empty
expect 1 '' archive --condition absent empty
expect 1 '' archive --variant empty --model x empty
[ ! -e new ] || fail 'published a refused run'

# The shared operations. Each case is a script that sources the hosts.
cat >prelude <<END
set -eu
[ -z "\${BASH_VERSION:-}" ] || set -o posix
here='$here'
. "\$here/proof_host.sh"
. "\$here/step_host.sh"
. "\$here/dispatch_host.sh"
dispatch_start
END
operation() { # STATUS TEXT: the case is on the standard input
    { cat prelude; cat; } >case.sh
    expect "$1" "$2" "$shell" case.sh
}
operation 0 '' <<'END'
printf 'one\0\0three' >"$work/fields"
dispatch_split "$work/fields" "$work/a" "$work/b" "$work/c"
[ "$(cat "$work/a")" = one ]
[ ! -s "$work/b" ]
[ "$(cat "$work/c")" = three ]
echo '{"a":[1,null,true,false,"x"],"b":{"c":-2}}' >"$work/value"
[ "$(dispatch_shown .a "$work/value")" = "[1, None, True, False, 'x']" ]
[ "$(dispatch_shown . "$work/value")" = "{'a': [1, None, True, False, 'x'], 'b': {'c': -2}}" ]
mkdir "$work/proof" "$work/proof/logs"
printf '0 Zeta\n1 Alpha\n' >"$work/tmp/plan"
echo first >"$work/proof/logs/Zeta.log"
echo second >"$work/proof/logs/Alpha.log"
echo '{"Alpha":"a","Zeta":"z"}' >"$work/tmp/sources.json"
[ "$(dispatch_logs "$work/proof")" = '{"Zeta":"first\n","Alpha":"second\n"}' ]
[ "$(dispatch_signal 134) $(dispatch_signal 86)" = '-6 86' ]
printf '%s\n' '{"B":"theorem b\n","A":"theorem a"}' >"$work/set"
mkdir "$work/modules"
dispatch_modules "$work/set" "$work/modules"
[ "$(cat "$work/modules/B.lean")" = 'theorem b' ]
dispatch_digests "$work/modules" | jq -e '.B == "'"$(printf 'theorem b\n' | shasum -a 256 | cut -d' ' -f1)"'"' >/dev/null
dispatch_done
END
operation 1 'invalid Core inputs' <<'END'
printf 'one\0two\0three' >"$work/fields"
dispatch_split "$work/fields" "$work/a" "$work/b"
dispatch_done
END
operation 1 'different values' <<'END'
echo '[1]' >"$work/a"
echo '[1.0]' >"$work/b"
dispatch_same "$work/a" "$work/b" 'different values'
dispatch_done
END
operation 1 'invalid module name' <<'END'
echo '{"../x":"text"}' >"$work/set"
dispatch_modules "$work/set" "$work"
dispatch_done
END
operation 1 'missing digest' <<'END'
printf '{"absent":"%s"}\n' "$(dispatch_sha "$work/absent" 2>/dev/null)" >"$work/report"
dispatch_done
END
operation 1 'missing output' <<'END'
printf '0 Absent\n' >"$work/tmp/plan"
mkdir "$work/proof" "$work/proof/logs"
dispatch_logs "$work/proof" >"$work/all"
dispatch_done
END
# A plan that leaves out one of the given modules did not check all of them.
operation 1 'missing kernel completion' <<'END'
printf '0 Alpha\n' >"$work/tmp/plan"
mkdir "$work/proof" "$work/proof/logs"
echo first >"$work/proof/logs/Alpha.log"
echo '{"Alpha":"a","Zeta":"z"}' >"$work/tmp/sources.json"
dispatch_logs "$work/proof" >"$work/all"
dispatch_done
END
operation 1 'output is not UTF-8' <<'END'
printf 'a\377b' >"$work/bytes"
dispatch_utf8 "$work/bytes"
dispatch_done
END
# The logs of a replay are those of the parents and of the new modules.
operation 0 '' <<'END'
echo '{"B":"two","New":"x","A":"one"}' >"$work/logs"
echo '{"A":"one","B":"two"}' >"$work/prior"
echo '{"New":"text"}' >"$work/new"
dispatch_added "$work/logs" "$work/prior" "$work/new" "$work/added" 'changed parent '
[ "$(cat "$work/added")" = '{"New":"x"}' ]
dispatch_done
END
operation 1 'changed parent B' <<'END'
echo '{"B":"other","New":"x","A":"one"}' >"$work/logs"
echo '{"A":"one","B":"two"}' >"$work/prior"
echo '{"New":"text"}' >"$work/new"
dispatch_added "$work/logs" "$work/prior" "$work/new" "$work/added" 'changed parent '
dispatch_done
END
operation 1 'different parent reports' <<'END'
echo '{"A":"one","New":"x","Extra":"y"}' >"$work/logs"
echo '{"A":"one"}' >"$work/prior"
echo '{"New":"text"}' >"$work/new"
dispatch_added "$work/logs" "$work/prior" "$work/new" "$work/added" 'changed parent '
dispatch_done
END
operation 1 'different parent reports' <<'END'
echo '{"A":"one"}' >"$work/logs"
echo '{"A":"one"}' >"$work/prior"
echo '{"New":"text"}' >"$work/new"
dispatch_added "$work/logs" "$work/prior" "$work/new" "$work/added" 'changed parent '
dispatch_done
END
# A jq that ends with status 0 and prints nothing must not make a check
# disappear. Silence each call in turn. The case ends with status 1 each time.
mkdir -p quiet
cat >quiet/jq <<END
#!/bin/sh
echo call >>'$test_work/calls'
[ "\$(wc -l <'$test_work/calls')" -ne "\$JQ_SILENT" ] || exit 0
exec '$jq_path' "\$@"
END
chmod +x quiet/jq
silent_jq() { # CALLS: the case is on the standard input
    { cat prelude; cat; } >case.sh
    : >calls
    expect 0 '' env PATH="$test_work/quiet:$PATH" JQ_SILENT=0 "$shell" case.sh
    calls=$(wc -l <calls)
    [ "$calls" -eq "$1" ] || fail "jq ran $calls times instead of $1"
    while [ "$calls" -gt 0 ]; do
        : >calls
        expect 1 '' env PATH="$test_work/quiet:$PATH" JQ_SILENT="$calls" "$shell" case.sh
        [ "$(wc -l <calls)" -ge "$calls" ] || fail "jq call $calls did not run"
        calls=$((calls - 1))
    done
}
silent_jq 10 <<'END'
root=$work
. "$here/packet_host.sh"
echo '[[[["a","1"],["b","2"]],[["c","3"]]],[[["d","4"]]]]' >"$work/plan"
each() { printf '%s\n' "$*" >>"$work/ran"; }
packet_jobs "$work/plan" 1 each
[ "$(cat "$work/ran")" = "$(printf 'a 1\nb 2\nc 3\nd 4')" ] || proof_die 'missing check'
packet_done
END
silent_jq 6 <<'END'
echo '{"B":"two","A":"one","New":"x"}' >"$work/logs"
echo '{"A":"one","B":"two"}' >"$work/prior"
echo '{"New":"text"}' >"$work/new"
dispatch_added "$work/logs" "$work/prior" "$work/new" "$work/added" 'changed parent '
mkdir "$work/modules"
dispatch_modules "$work/prior" "$work/modules"
dispatch_done
END
# An argument or a here document hides the status. The end of the run still
# refuses it, and no output is published.
silent_jq 2 <<'END'
out=unpublished
dispatch_stage
echo '["a","b"]' >"$work/list"
while read -r name; do echo "$name" >>"$work/names"; done <<LIST
$(jq -r '.[]' "$work/list")
LIST
echo "$(jq length "$work/list") names" >"$work/out/report"
dispatch_publish 'report ready'
rm -r "$out"
dispatch_done
END
[ ! -e unpublished ] || fail 'published a run with a silent jq'
operation 1 'no count from jq' <<'END'
echo '{"a":"x"}' >"$work/value"
count=$(json_number .a "$work/value")
dispatch_done
END
operation 1 'no answer from jq' <<'END'
echo '[]' >"$work/value"
jq -r '.[]' "$work/value" >"$work/list"
dispatch_done
END
# The negative answer of jq -e is no failure of the run. An error is one.
operation 0 '' <<'END'
if jq -en false >"$work/answer"; then exit 4; fi
[ "$(cat "$work/answer")" = false ]
dispatch_done
END
operation 1 'an earlier step failed' <<'END'
if jq . "$work/absent" 2>/dev/null; then exit 4; fi
dispatch_done
END
# The last line of a check is printed. The counter prints its summary, and
# a script starts in the shell that its first line names.
operation 0 '' <<'END'
root=$work
. "$here/packet_host.sh"
s1=$work
printf '#!/bin/sh\necho first\necho "last $*"\n' >"$work/plain.sh"
[ "$(packet_tool "$work/plain.sh" one two)" = 'plain.sh last one two' ]
printf '#!/usr/bin/env bash\ncat <(echo "array ${BASH_VERSINFO[0]:+used}")\n' >"$work/other.sh"
[ "$(packet_tool "$work/other.sh")" = 'other.sh array used' ]
printf '#!/bin/sh\necho '\''{"interpreter": {"step": 255, "exits": [1, "x"]}, "refused": 2}'\''\n' >"$work/loan_counter.sh"
[ "$(packet_tool "$work/loan_counter.sh")" = "loan_counter.sh {'step': 255, 'exits': [1, 'x']}" ]
dispatch_done
END
operation 1 'loan_counter.sh printed no summary' <<'END'
root=$work
. "$here/packet_host.sh"
s1=$work
printf '#!/bin/sh\necho {}\n' >"$work/loan_counter.sh"
packet_tool "$work/loan_counter.sh"
dispatch_done
END
# A question about files that cannot be read is not answered with no.
operation 0 '' <<'END'
echo one >"$work/a"
echo two >"$work/b"
if dispatch_equal "$work/a" "$work/b"; then exit 4; fi
dispatch_equal "$work/a" "$work/a"
if dispatch_found two "$work/a"; then exit 4; fi
dispatch_found two "$work/a" "$work/b"
dispatch_done
END
operation 1 'cannot read the files of cmp' <<'END'
echo one >"$work/a"
if dispatch_equal "$work/a" "$work/absent"; then exit 4; fi
dispatch_done
END
operation 1 'cannot read the files of grep' <<'END'
if dispatch_found one "$work/absent"; then exit 4; fi
dispatch_done
END
# Only the answer 1 of a reader refuses an edit. A reader that is missing,
# was stopped or lost its reply, and a step of the shell that failed, are
# errors of the run. Stand-in readers give each answer.
mkdir -p readers
stand() { { echo '#!/bin/sh'; cat; } >"readers/$1"; chmod +x "readers/$1"; }
stand accepts <<'END'
echo '["reply"]'
END
stand refuses <<'END'
echo 'changed value' >&2
exit 1
END
stand mute <<'END'
exit 1
END
stand unwritten <<'END'
echo 'invalid request or input' >&2
exit 1
END
stand full <<'END'
echo 'reader storage' >&2
exit 1
END
stand empty <<'END'
exit 0
END
stand usage <<'END'
echo 'usage' >&2
exit 2
END
stand killed <<'END'
echo '["part'
echo 'changed value' >&2
kill -9 $$
END
stand loops <<'END'
ulimit -t 1
while :; do :; done
END
stand slow <<'END'
exec awk 'BEGIN { while (i < 300000000) i++ }'
END
stand long <<'END'
printf '%05000d' 0
END
cat >stands <<END
PROOF_READERS='$test_work/readers' KAMOTSU='$test_work/readers/usage' MAKOTO_DRIVER=
echo text >"\$work/input"
END
controlled() { # STATUS TEXT: the same with the stand-in readers
    { cat prelude stands; cat; } >case.sh
    expect "$1" "$2" "$shell" case.sh
}
controlled 0 '' <<'END'
if dispatch_trial "$work/refusal" dispatch_call "$work/reply" refuses "$work/input"; then exit 4; fi
[ "$(cat "$work/refusal")" = 'changed value' ]
dispatch_trial "$work/refusal" dispatch_call "$work/reply" accepts "$work/input"
[ "$(cat "$work/reply")" = '["reply"]' ]
dispatch_trial "$work/refusal" dispatch_output "$work/reply" empty "$work/input"
dispatch_trial "$work/refusal" true
dispatch_done
END
# Outside a trial a refusal ends the driver with its own reason.
controlled 1 'invalid Core inputs' <<'END'
dispatch_call "$work/reply" mute "$work/input"
dispatch_done
END
controlled 1 'changed value' <<'END'
dispatch_call "$work/reply" refuses "$work/input"
dispatch_done
END
controlled 0 '' <<'END'
dispatch_call "$work/reply" accepts "$work/input"
dispatch_done
END
for step in 'dispatch_call "$work/reply" absent "$work/input"' \
    'dispatch_call "$work/reply" refuses "$work/absent"' \
    'dispatch_call "$work/reply" unwritten "$work/input"' \
    'dispatch_call "$work/reply" mute "$work/input"' \
    'dispatch_call "$work/reply" full "$work/input"' \
    'dispatch_call "$work/reply" empty "$work/input"' \
    'dispatch_call "$work/reply" usage "$work/input"' \
    'dispatch_call "$work/reply" killed "$work/input"' \
    'dispatch_call "$work/reply" loops "$work/input"' \
    'dispatch_call "$work/absent/reply" refuses "$work/input"' \
    'copied' 'false' 'proof_die "changed value"' 'jq . "$work/absent"' 'jq -e .absent "$work/object"'; do
    { cat <<'END'; echo "if dispatch_trial \"\$work/refusal\" $step; then exit 4; fi"; echo dispatch_done; } >body
echo '{}' >"$work/object"
copied() { cp "$work/absent" "$work/copy" || exit 1; dispatch_call "$work/reply" refuses "$work/copy"; }
END
    controlled 1 'cannot test an edit' <body
done
# A reply that does not fit was not written. A file size limit without its
# signal stands for the full disk.
controlled 1 'cannot test an edit' <<'END'
trap '' XFSZ
short() { ulimit -f 1; dispatch_call "$work/reply" long "$work/input"; }
if dispatch_trial "$work/refusal" short; then exit 4; fi
dispatch_done
END
# A reason is printed once, also when stderr goes to the file that holds it.
# With cat the file grows until the size limit.
controlled 0 '' <<'END'
ulimit -f 64
each() { echo first >&2; "$@"; }
for step in 'proof_call' 'step_read' 'dispatch_call'; do
    kept=$work/reason
    [ "$step" != dispatch_call ] || kept=$work/tmp/why
    code=0
    (each "$step" "$work/reply" refuses "$work/input") 2>"$kept" || code=$?
    [ "$code" = 1 ]
    [ "$(wc -c <"$kept")" -lt 100 ]
    code=0
    (dispatch_trial "$kept" each "$step" "$work/reply" refuses "$work/input") 2>"$work/said" || code=$?
    [ "$code" = 1 ]
    [ "$(wc -c <"$kept")" -lt 100 ]
    [ "$(wc -c <"$work/said")" -lt 200 ]
done
dispatch_done
END
controlled 0 '' <<'END'
ulimit -f 64
code=0
(echo first >&2; proof_attempt sh -c 'echo second >&2; exit 3') 2>"$work/tmp/refusal" || code=$?
[ "$code" = 1 ]
[ "$(wc -c <"$work/tmp/refusal")" -lt 200 ]
dispatch_done
END
# A program that ends with status 0 and prints nothing has not answered. An
# argument hides the status, so there the end of the run refuses it.
mkdir -p silent
for name in proof_archive step_control clang; do
    printf '#!/bin/sh\nexit 0\n' >"silent/$name"
    chmod +x "silent/$name"
done
silenced() { # TEXT
    { cat prelude stands; echo "PROOF_READERS='$test_work/silent'"; cat; } >case.sh
    expect 1 "$1" "$shell" case.sh
}
silenced 'missing digest' <<'END'
printf '%s' "$(dispatch_sha "$work/input")" >"$work/argument"
dispatch_done
END
silenced 'missing digest' <<'END'
printf '%s' "$(dispatch_pin fixed)" >"$work/argument"
dispatch_done
END
# The files of a new run stay in the private folder until each digest is
# known. A run with a silent reader leaves no output folder.
silenced 'missing digest' <<'END'
out=unpublished
dispatch_stage
echo '{}' >"$work/out/report.json"
dispatch_publish "report $(dispatch_sha "$work/out/report.json")"
dispatch_done
END
silenced 'an earlier step failed' <<'END'
out=unpublished
dispatch_stage
: >"$work/broken"
dispatch_publish report
dispatch_done
END
[ ! -e unpublished ] || fail 'published a report without its digest'
operation 0 '' <<'END'
out=published
dispatch_stage
mkdir "$work/out/runs"
echo '{}' >"$work/out/report.json"
echo row >"$work/out/runs/rows"
[ ! -e published ]
dispatch_publish 'report ready'
[ "$(cat published/report.json published/runs/rows)" = "$(printf '{}\nrow')" ]
dispatch_done
END
[ "$(cat out)" = 'report ready' ] || fail 'wrong last line of a new run'
operation 1 'output exists: published' <<'END'
out=published
dispatch_stage
dispatch_done
END
rm -r published
ln -s absent published
operation 1 'output exists: published' <<'END'
out=published
dispatch_stage
dispatch_done
END
rm published
silenced '' <<'END'
value=$(dispatch_sha "$work/input")
dispatch_done
END
silenced 'proof_archive count gave no answer' <<'END'
value=$(dispatch_count "$work/input")
dispatch_done
END
silenced 'no answer from step_control split' <<'END'
dispatch_split "$work/input" "$work/a" "$work/b"
dispatch_done
END
silenced 'invalid Core inputs' <<'END'
proof_call "$work/reply" step_control pretty "$work/input"
dispatch_done
END
silenced 'no compiler version' <<'END'
value=$(dispatch_compiler "$PROOF_READERS/clang")
dispatch_done
END
silenced 'cannot link the reset machine' <<'END'
: >"$work/sail.c"
dispatch_machine "$work" machine machine "$work/input" "$PROOF_READERS/clang" "$work"
dispatch_done
END
silenced 'an earlier step failed' <<'END'
: >"$work/broken"
dispatch_done
END
# A program that takes too long ends at its limit with a status above 128.
controlled 0 '' <<'END'
clang=cc
step_timer
code=0
(dispatch_timed 1 "$PROOF_READERS/slow") 2>"$work/tmp/stderr" || code=$?
[ "$code" = 142 ]
[ "$(dispatch_timed 5 "$PROOF_READERS/accepts")" = '["reply"]' ]
dispatch_done
END
# A failed step inside a command substitution ends the run.
operation 1 '' <<'END'
picked() { false; echo value; }
value=$(picked)
dispatch_done
END
# A run that stops early must not count as success, even where the shell
# would end with status 0.
operation 1 '' <<'END'
exit 0
END
status=0
{ cat prelude; echo 'echo "$absent"'; echo dispatch_done; } >case.sh
"$shell" case.sh >out 2>err || status=$?
[ "$status" != 0 ] || fail 'accepted an unset variable'
total=$((total + 1))
done
[ "$total" = 298 ] || fail "ran $total cases"
echo "$total driver cases"
test_finished=yes
