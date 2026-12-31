#!/bin/sh
# runtime_controls_test.sh [READERS]: run small wrong bodies through the
# control of runtime_replay.sh. A wrong result has to be detected with its
# reason. A step that did not take place has to stop the driver, and so does
# a reader that ends with status 0 and prints nothing. READERS holds
# executables of proof_archive and runtime_runs. Otherwise build them.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/runtime_controls.XXXXXX")
tmp=$(CDPATH='' cd -- "$tmp" && pwd -P)
# macOS /bin/sh ends with status 0 after an unset variable when an EXIT trap
# is set. Only a run that reached its end counts as success.
finished=
trap 'status=$?; rm -rf "$tmp"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    mkdir "$tmp/readers"
    for name in proof_archive runtime_runs; do
        mkdir "$tmp/$name"
        cp -R "$here/$name/src" "$here/$name/Kamotsu.toml" "$tmp/$name/"
        "${KAMOTSU:-kamotsu}" --package "$tmp/$name" build >&2
        mv "$tmp/$name/target/debug/$name" "$tmp/readers/"
    done
    readers=$tmp/readers
else
    readers=$(CDPATH='' cd -- "$1" && pwd -P)
fi

# Small sources with the names of the joint build. The archive stands for GMP.
mkdir "$tmp/files" "$tmp/bodies" "$tmp/gmp" "$tmp/gmp/include" "$tmp/gmp/lib"
for name in $(jq -r '.sources[]' "$here/joint_build/profile.json"); do : >"$tmp/files/$name"; done
echo 'int spare;' >"$tmp/spare.c"
(cd "$tmp" && /usr/bin/clang -c spare.c -o files/armv9.o && echo 'int gmp;' >gmp.c && /usr/bin/clang -c gmp.c &&
    ar rc gmp/lib/libgmp.a gmp.o)
echo 'int answer(void); int main(void) { return answer(); }' >"$tmp/trial.c"
printf abc >"$tmp/recorded"
mkdir "$tmp/silent"
for name in proof_archive runtime_runs runtime_sources gzip_member; do
    printf '#!/bin/sh\nexit 0\n' >"$tmp/silent/$name"
    chmod +x "$tmp/silent/$name"
done
# body NAME STATEMENTS: a runtime whose one function runs them.
body() {
    printf '#include <stdio.h>\n#include <stdlib.h>\n#include <unistd.h>\nint answer(void) { %s }\n' "$2" \
        >"$tmp/bodies/$1.c"
}
body right 'fputs("abc", stdout); return 0;'
body other 'fputs("abd", stdout); return 0;'
body short 'fputs("ab", stdout); return 0;'
body status 'return 3;'
body speaks 'fputs("abc", stdout); fputs("odd", stderr); return 0;'
body absent 'extern int nowhere(void); return nowhere();'
body syntax 'return nothing;'
body header 'return 0; }
#include "nowhere.h"
int more(void) { return 0;'
body crash 'abort();'
body loops 'for (;;) { static volatile unsigned n; n++; }'
body large 'for (int i=0; i<400000; i++) putchar(97); return 0;'

# The real functions, from the first one of the control to `variants`.
{
    cat <<'DRIVER'
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$1 tmp=$2
shift 2
. "$here/closure_host.sh"
DRIVER
    sed -n '/^runs() {/,/^# variants /p' "$here/runtime_replay.sh"
    cat <<'DRIVER'
runtimes=$tmp/bodies
gmp=$tmp/gmp
concrete_seconds=1
cp "$tmp/bodies/$1.c" "$tmp/bodies/broken.c"
staged() {
    folder=$work/links/trial
    mkdir -p "$folder"
    cp "$tmp"/files/* "$tmp/trial.c" "$folder/"
}
plain() {
    staged
    program=$(joint_link_trial "$folder" "$gmp" trial)
    launch "$folder" "$program" /dev/null
    if [ "$code" != 0 ] || [ -s "$work/tmp/stderr" ]; then ended "trial exit status $code"; fi
    matched trial "$tmp/recorded" "$work/tmp/stdout"
    cp "$work/tmp/stdout" "$work/result"
}
uncopied() { cp "$tmp/nowhere" "$work/tmp/copy"; plain; }
unlinked() { rm "$tmp/bodies/broken.c"; plain; }
library() { gmp=$tmp/nowhere; plain; }
tool() { no_such_tool; plain; }
unstarted() { launch "$tmp" ./nowhere /dev/null; ended "trial exit status $code"; }
denied() { echo text >"$work/tmp/text"; launch "$work/tmp" ./text /dev/null; ended "trial exit status $code"; }
unplaced() { launch "$tmp/nowhere" ./trial /dev/null; ended "trial exit status $code"; }
unread() { launch "$tmp" ./nowhere "$tmp/nowhere"; ended "trial exit status $code"; }
unrecorded() { matched trial "$tmp/nowhere" "$tmp/recorded"; }
silent() { PROOF_READERS=$tmp/silent; plain; }
reader() { unset PROOF_READERS; KAMOTSU=$tmp/nowhere; plain; }
# A limit on the size of a file ends the write like a full disk.
unstored() { staged; program=$(joint_link_trial "$folder" "$gmp" trial); ulimit -f 8; launch "$folder" "$program" /dev/null
    matched trial "$tmp/recorded" "$work/tmp/stdout"; }
wrong broken "$2"
finished=yes
DRIVER
} >"$tmp/driver.sh"
grep -q '^wrong() {' "$tmp/driver.sh"

# The Lean controls and the Sail declarations, with stand-ins for both tools.
# TOOL STATUS: a tool that ends with this status, `none` for a missing one.
# silent STEP: a step of the hosts with readers that print nothing.
cat >"$tmp/tools.sh" <<'DRIVER'
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$1 tmp=$2 kind=$3 status=$4
shift 4
case $kind in lean|silent) . "$here/runtime_host.sh" ;; *) . "$here/concrete_host.sh" ;; esac
tools=$work/tools
mkdir -p "$tools/bin" "$work/module" "$work/declarations"
if [ "$status" != none ]; then
    {
        echo '#!/bin/sh'
        echo 'for last; do :; done'
        echo '[ "$last" != calls.sail ] || exit 0'
        if [ "$status" = signal ]; then echo 'kill -ABRT $$'; else echo "exit $status"; fi
    } >"$tools/bin/sail"
    cp "$tools/bin/sail" "$tools/bin/lean"
    chmod +x "$tools/bin/sail" "$tools/bin/lean"
fi
case $kind in
    lean)
        lean=$tools/bin
        echo 'theorem edited : 1 = 2 := rfl' >"$work/module/Mutant.lean"
        runtime_lean "$work/module" '' Mutant
        runtime_rejected "$tmp/nowhere" 0 "$work/module" Mutant ;;
    sail)
        switch=$tools
        concrete_stage() { mkdir -p "$4/arm-v9.4-a"; }
        echo 1 >"$work/declarations/calls.sail"
        echo 2 >"$work/declarations/other.sail"
        concrete_types packet arm library "$work/declarations" "$work/refused" ;;
    silent)
        PROOF_READERS=$tmp/silent
        opt_out=$tmp/published
        case $status in
            digest) pin=$(sha "$tmp/recorded"); echo "$pin" ;;
            copy) take "$tmp/recorded" "$work/copy" 16 ;;
            pin) take "$tmp/recorded" "$work/copy" 16 '' ;;
            edit) runtime_repaired "$tmp/recorded" "$work/edited" ;;
            member) runtime_unpack "$tmp/recorded" 16 "$work/member" ;;
            refusal) code=1; runtime_rejected "$tmp/nowhere" 0 "$work/module" Mutant ;;
            report) deliver "$(printf %064d 0)" ;;
        esac ;;
esac
finished=yes
DRIVER

shells=sh
if command -v bash >/dev/null; then shells='sh bash'; fi
cases=0
# run BODY RUN: the output, the diagnostics and the status in `code`.
run() {
    code=0
    PROOF_READERS=$readers "$shell" "$tmp/driver.sh" "$here" "$tmp" "$1" "$2" >"$tmp/out" 2>"$tmp/err" || code=$?
    cases=$((cases+1))
}
# answers BODY DETECTED REASON
answers() {
    run "$1" plain
    if [ "$code" != 0 ] || [ "$(jq -r '"\(.detected) \(.reason)"' "$tmp/out")" != "$2 $3" ]; then
        echo "$shell $1: expected \"$2 $3\", found status $code $(cat "$tmp/out" "$tmp/err")" >&2
        exit 1
    fi
}
# stops BODY RUN TEXT: no answer, and TEXT in the diagnostics.
stops() {
    run "$1" "$2"
    if [ "$code" != 1 ] || [ -s "$tmp/out" ] || ! grep -Fq -e 'the broken body was not tested, status 1' "$tmp/err" ||
        ! grep -Fq -e "$3" "$tmp/err"; then
        echo "$shell $1 $2: expected \"$3\", found status $code $(cat "$tmp/out" "$tmp/err")" >&2
        exit 1
    fi
}
# stands TOOL STATUS TEXT: the driver stops with TEXT.
stands() {
    code=0
    "$shell" "$tmp/tools.sh" "$here" "$tmp" "$1" "$2" >"$tmp/out" 2>"$tmp/err" || code=$?
    cases=$((cases+1))
    if [ "$code" != 1 ] || [ -s "$tmp/out" ] || ! grep -Fq -e "$3" "$tmp/err"; then
        echo "$shell $1 $2: expected \"$3\", found status $code $(cat "$tmp/out" "$tmp/err")" >&2
        exit 1
    fi
}
for shell in $shells; do
    answers right false ''
    answers other true 'trial differs from the record at byte 2 of 3 (3 observed)'
    answers short true 'trial differs from the record at byte 2 of 3 (2 observed)'
    answers status true 'trial exit status 3'
    answers speaks true 'trial exit status 0'
    answers absent true 'exit status 1'
    answers syntax true 'exit status 1'
    stops header plain 'nowhere.h'
    stops crash plain 'trial exit status -6'
    stops loops plain 'trial exit status -24'
    stops right uncopied 'nowhere: No such file or directory'
    stops right unlinked 'broken.c: No such file or directory'
    stops right library 'trial link failed'
    stops right unstarted 'nowhere did not start'
    stops right denied 'text did not start'
    stops right unplaced 'trial did not start'
    stops right unread 'bad input nowhere'
    stops right unrecorded 'trial was not compared'
    stops right reader 'nowhere'
    stops right silent 'trial was not compared, status 0'
    stops large unstored 'the output of trial was not stored'
    # The shells use other words for a missing command.
    stops right tool 'no_such_tool'
    stands lean none 'Lean stopped with status 127 on control 0'
    stands lean signal 'Lean stopped with status 134 on control 0'
    stands lean 2 'Lean stopped with status 2 on control 0'
    stands sail signal 'Sail stopped with status 134 on other.sail'
    stands sail 127 'Sail stopped with status 127 on other.sail'
    stands sail 0 'accepted other.sail'
    for step in digest edit refusal report; do stands silent "$step" 'invalid Core inputs'; done
    stands silent copy 'no copy of recorded'
    stands silent pin 'no digest for recorded'
    stands silent member 'no member of recorded'
done
echo "Tested $cases runs of a control with $shells."
finished=yes
