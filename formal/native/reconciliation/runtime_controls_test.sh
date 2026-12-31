#!/bin/sh
# runtime_controls_test.sh [READERS]: run small wrong bodies through the
# control of runtime_replay.sh. A wrong result has to be detected with its
# reason. A step that did not take place has to stop the driver, and so does
# a reader that ends with status 0 and prints nothing. The same holds for the
# trials of the joint builds and for the streams of the retail image, with
# small programs in place of the model. READERS holds executables of
# proof_archive and runtime_runs. Otherwise build them.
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
mkdir "$tmp/silent" "$tmp/programs" "$tmp/images" "$tmp/issued" "$tmp/tools"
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

for name in right other status crash; do
    (cd "$tmp" && /usr/bin/clang -o "programs/$name" trial.c "bodies/$name.c")
done
# image NAME STATEMENTS: a program with its two streams.
image() {
    printf '%s\n' '#include <stdio.h>' '#include <stdlib.h>' 'static void put(const char *text, int count) {' \
        'FILE *f = fopen("opening.bin", "wbx"); if (!f) exit(9);' \
        'while (count--) fputs(text, f); fclose(f); fputs("def", stdout); fflush(stdout); }' \
        "int main(void) { $2 }" >"$tmp/image.c"
    /usr/bin/clang -o "$tmp/images/$1" "$tmp/image.c"
}
image clean 'put("abc", 1); return 0;'
image other 'put("abd", 1); return 0;'
image status 'put("abc", 1); return 3;'
image nothing 'return 3;'
image crash 'put("ab", 1); abort();'
image crashed 'put("ad", 1); abort();'
image loops 'put("abc", 1); for (;;) { static volatile unsigned n; n++; }'
image looped 'put("abd", 1); for (;;) { static volatile unsigned n; n++; }'
image large 'put("abc", 40000); return 0;'
image longer 'put("abc", 1); fclose(fopen("0/more.bin", "wbx")); return 0;'
digest() { if command -v sha256sum >/dev/null; then sha256sum; else shasum -a 256; fi | cut -c1-64; }
jq -n --arg abc "$(printf abc | digest)" --arg def "$(printf def | digest)" --arg none "$(printf '' | digest)" \
    '{"steps.log":$none,"opening.bin":$abc,"control.bin":$def}' >"$tmp/issued/streams.json"
jq -n --arg exe "$(digest <"$tmp/images/clean")" '{exe:$exe}' >"$tmp/issued/integrated-build.json"
echo '{"boot_sha256":"image","steps":7}' >"$tmp/issued/integrated-report.json"
# trial_traces words the difference of two states and the end of a program.
# shellcheck disable=SC2016
printf '%s\n' '#!/bin/sh' 'if [ "$1" = failure ]; then echo "$2 $3"; else echo "$1 of a state"; fi' >"$tmp/tools/trial_traces"
chmod +x "$tmp/tools/trial_traces"
for name in proof_archive runtime_runs; do ln -s "$readers/$name" "$tmp/tools/$name"; done
readers=$tmp/tools

# The real functions, from the first one of the control to `variants`.
{
    cat <<'DRIVER'
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$1 tmp=$2
shift 2
. "$here/closure_host.sh"
evidence=$tmp
DRIVER
    sed -n '/^runs() {/,/^# variants /p' "$here/runtime_replay.sh"
    cat <<'DRIVER'
. "$here/runtime_joint.sh"
runtimes=$tmp/bodies
gmp=$tmp/gmp
concrete_seconds=1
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
# The shared trials: a wrong answer, an error status and two ends that say
# nothing about the runtime.
refused() { refuse 'wrong final state'; }
exited() { unexpected 3 'trial exit 3'; }
killed() { unexpected -9 'trial exit -9'; }
untried() { unexpected 127 'trial exit 127'; }
lost() { proof_die 'incomplete trials'; }
# Both programs of a trial of float_traces.sh.
traces() {
    first_program=$tmp/programs/right second_program=$tmp/programs/${1:-right}
    mkdir -p "$stage/trials"
    printf input >"$stage/trials/0.in"
    printf abc >"$stage/trials/0.want"
    run_traces "$stage/trials"
}
states() { traces other; }
statuses() { traces status; }
crashes() { traces crash; }
vanishes() { traces nowhere; }
# BODY is the wrong body and RUN the function that runs it.
cp "$tmp/bodies/$1.c" "$tmp/bodies/broken.c"
wrong broken "$2"
cat "$work/wrong.json"
finished=yes
DRIVER
} >"$tmp/driver.sh"
grep -q '^wrong() {' "$tmp/driver.sh"

# The retail image: a program writes opening.bin, control.bin and nothing to
# steps.log. BROKEN and CANDIDATE name the programs of the two runs.
sed '/^# BODY is/,$d' "$tmp/driver.sh" >"$tmp/retail.sh"
cat >>"$tmp/retail.sh" <<'DRIVER'
issued=$work/issued
mkdir "$issued" "$work/rows"
: >"$work/boot"
cp "$tmp"/issued/* "$issued/"
retail_program() {
    place=$work/program
    rm -rf "${place:?}"
    mkdir "$place"
    case $2 in broken) name=$broken ;; candidate) name=$candidate ;; *) name=clean ;; esac
    [ "$name" = nowhere ] || cp "$tmp/images/$name" "$place/sail-steps"
}
broken=$1 candidate=$2
retail_seconds=1
retail_bytes=8192
retail_build integrated "$tmp"
cat "$work/rows/integrated.json"
finished=yes
DRIVER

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
        given=$PROOF_READERS
        PROOF_READERS=$tmp/silent
        opt_out=$tmp/published
        case $status in
            digest) pin=$(sha "$tmp/recorded"); echo "$pin" ;;
            copy) take "$tmp/recorded" "$work/copy" 16 ;;
            # The real reader refuses a lost digest without a text.
            pin)
                PROOF_READERS=$given
                take "$tmp/recorded" "$work/copy" 16
                (take "$tmp/recorded" "$work/copy" 16 '') || proof_die 'the lost digest was refused' ;;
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
# answers BODY DETECTED REASON [RUN]
answers() {
    run "$1" "${4:-plain}"
    if [ "$code" != 0 ] || [ "$(jq -r '"\(.detected) \(.reason)"' "$tmp/out")" != "$2 $3" ]; then
        echo "$shell $1: expected \"$2 $3\", found status $code $(cat "$tmp/out" "$tmp/err")" >&2
        exit 1
    fi
}
# stops BODY RUN TEXT [OTHER]: no answer, and TEXT or OTHER in the diagnostics.
stops() {
    run "$1" "$2"
    if [ "$code" != 1 ] || [ -s "$tmp/out" ] || ! grep -Fq -e 'the broken body was not tested, status 1' "$tmp/err" ||
        ! grep -Fq -e "$3" -e "${4:-$3}" "$tmp/err"; then
        echo "$shell $1 $2: expected \"$3\", found status $code $(cat "$tmp/out" "$tmp/err")" >&2
        exit 1
    fi
}
# retails BROKEN CANDIDATE DETECTED REASON, and unretailed BROKEN CANDIDATE TEXT.
retail() {
    code=0
    PROOF_READERS=$readers "$shell" "$tmp/retail.sh" "$here" "$tmp" "$1" "$2" >"$tmp/out" 2>"$tmp/err" || code=$?
    cases=$((cases+1))
}
retails() {
    retail "$1" "$2"
    if [ "$code" != 0 ] || [ "$(sed -n '$p' "$tmp/out" | jq -r '.integrated|"\(.broken.detected) \(.broken.reason)
\(.result.files) \(.steps)"')" != "$3 $4
3 7" ]; then
        echo "$shell retail $1 $2: expected \"$3 $4\", found status $code $(cat "$tmp/out" "$tmp/err")" >&2
        exit 1
    fi
}
unretailed() {
    retail "$1" "$2"
    if [ "$code" != 1 ] || grep -q '^{' "$tmp/out" || ! grep -Fq -e "$3" "$tmp/err"; then
        echo "$shell retail $1 $2: expected \"$3\", found status $code $(cat "$tmp/out" "$tmp/err")" >&2
        exit 1
    fi
}
# stands TOOL STATUS TEXT: the driver stops with TEXT.
stands() {
    code=0
    PROOF_READERS=$readers "$shell" "$tmp/tools.sh" "$here" "$tmp" "$1" "$2" >"$tmp/out" 2>"$tmp/err" || code=$?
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
    answers right true 'wrong final state' refused
    answers right true 'trial exit 3' exited
    stops right killed 'trial exit -9'
    stops right untried 'trial exit 127'
    stops right lost 'incomplete trials'
    answers right false '' traces
    answers right true 'difference of a state' states
    answers right true 'conversion trial exit 3' statuses
    stops right crashes 'conversion trial exit -6'
    # exec ends bash 3.2 with status 126 here and other shells with 127.
    stops right vanishes 'conversion trial exit 126' 'conversion trial exit 127'
    retails clean clean false 'exit status 0, 0 of 3 streams differ'
    retails other clean true 'exit status 0, 1 of 3 streams differ'
    retails status clean true 'exit status 3, 0 of 3 streams differ'
    retails nothing clean true 'exit status 3, 2 of 3 streams differ'
    # After a signal a byte has to differ. An early end alone says nothing.
    retails crashed clean true 'exit status -6, 1 of 3 streams differ'
    retails looped clean true 'time limit, 1 of 3 streams differ'
    unretailed crash clean 'not tested, exit status -6, 1 of 3 streams differ'
    unretailed loops clean 'not tested, time limit, 0 of 3 streams differ'
    unretailed large clean 'not tested, exit status -25, 2 of 3 streams differ'
    unretailed nowhere clean 'sail-steps did not start'
    unretailed other other "retail candidate None ['opening.bin']"
    unretailed other longer 'retail stream inventory'
    stands lean none 'Lean stopped with status 127 on control 0'
    stands lean signal 'Lean stopped with status 134 on control 0'
    stands lean 2 'Lean stopped with status 2 on control 0'
    stands sail signal 'Sail stopped with status 134 on other.sail'
    stands sail 127 'Sail stopped with status 127 on other.sail'
    stands sail 0 'accepted other.sail'
    for step in edit refusal; do stands silent "$step" 'invalid Core inputs'; done
    stands silent digest 'proof_archive digest gave no answer'
    stands silent copy 'proof_archive read gave no answer'
    stands silent report 'proof_archive publish gave no answer'
    stands silent pin 'the lost digest was refused'
    stands silent member 'no member of recorded'
done
echo "Tested $cases runs of a control with $shells."
finished=yes
