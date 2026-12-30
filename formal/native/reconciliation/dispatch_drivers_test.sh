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
[ "$(cat "$work/a")" = one ] && [ ! -s "$work/b" ] && [ "$(cat "$work/c")" = three ]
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
# Only a reader can refuse an edit. A failure of the shell is an error.
operation 0 '' <<'END'
refuse() { proof_die 'changed value'; }
if dispatch_trial "$work/reason" refuse; then exit 4; fi
[ "$(cat "$work/reason")" = 'changed value' ]
dispatch_trial "$work/reason" true
dispatch_done
END
operation 1 'cannot test an edit' <<'END'
if dispatch_trial "$work/reason" false; then exit 4; fi
dispatch_done
END
operation 1 'cannot test an edit' <<'END'
broken() { jq . "$work/absent" || exit 3; }
if dispatch_trial "$work/reason" broken; then exit 4; fi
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
[ "$total" = 160 ] || fail "ran $total cases"
echo "$total driver cases"
test_finished=yes
