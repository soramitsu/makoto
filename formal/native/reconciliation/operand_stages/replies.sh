#!/bin/sh
# Give the shell driver replies that a reader must never send: too few or
# too many rows, or a unit entry that only starts correctly. The original
# driver refused each one. Usage: PROOF_READERS=DIR sh replies.sh
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
finished=
here=$(CDPATH='' cd -- "$(dirname "$0")/.." && pwd -P)
readers=$(CDPATH='' cd -- "${PROOF_READERS:?name the directory of the built readers}" && pwd -P)
# shellcheck source=../proof_host.sh
. "$here/proof_host.sh"
proof_start
tmp=$work/tmp
data=$work/data
stages=$here/operand_audit/stages.json
mkdir "$work/stubs"
for name in json_rows proof_archive; do ln -s "$readers/$name" "$work/stubs/$name"; done
PROOF_READERS=$work/stubs
KAMOTSU=$work/absent
MAKOTO_DRIVER=
for name in tables values decoders calls; do
    # shellcheck source=/dev/null
    . "$here/operand_$name.sh"
done
# operand_proofs.sh runs when it is sourced, so take two functions out of it.
sed -n '/^combine() {$/,/^}$/p;/^table() {$/,/^}$/p' "$here/operand_proofs.sh" >"$tmp/functions"
# shellcheck source=/dev/null
. "$tmp/functions"

# answer READER TEXT replaces a reader by one that always sends TEXT.
answer() {
    printf '%s\n' "$2" >"$work/stubs/$1.reply"
    printf '#!/bin/sh\ncat "$0.reply"\n' >"$work/stubs/$1"
    chmod +x "$work/stubs/$1"
}
cases=0
accept() { ("$@") || proof_die "refused: $*"; cases=$((cases + 1)); }
refuse() {
    wanted=$1
    shift
    status=0
    # The subshell must not be the condition of an if: that would clear -e.
    set +e
    (set -e; "$@") >"$tmp/output" 2>"$tmp/error"
    status=$?
    set -e
    [ "$status" = 1 ] || proof_die "status $status: $*"
    printf '%s\n' "$wanted" | cmp -s - "$tmp/error" || proof_die "wrong reason: $(cat "$tmp/error")"
    cases=$((cases + 1))
}

answer operand_sources '[[1]]'
accept traced '["one"]'
for reply in '[]' '[[1],[2]]'; do
    answer operand_sources "$reply"
    refuse 'missing operand observations' traced '["one"]'
done

echo '[["a"],["b"]]' >"$tmp/request.json"
answer inner_events '[[1],[2]]'
accept events source "$tmp/request.json" "$tmp/gathered"
for reply in '[[1]]' '[[1],[2],[3]]'; do
    answer inner_events "$reply"
    refuse 'missing decoder events' events source "$tmp/request.json" "$tmp/gathered"
done

for units in '[]' '["unit zgsz31","unit zgsz3204"]'; do
    echo "$units" >"$tmp/units.json"
    accept unit_entries "$tmp/units.json"
done
for unit in 'unit zgsz3' 'unit zgsz31x' 'unit zgsz31, uint64_t zx' 'uint64_t zgsz31' ''; do
    printf '["unit zgsz31","%s"]\n' "$unit" >"$tmp/units.json"
    refuse 'unit entry' unit_entries "$tmp/units.json"
done

# Two decoders with two and one arms. The comparison pairs them by position.
mkdir "$tmp/arms"
echo '["a","b"]' >"$tmp/arms/keys"
echo '[[["x",[],"1"],["y",[],"2"]],[["z",[],"3"]]]' >"$tmp/arms/observed"
echo '[[[0,"p","q"],[1,"p","q"]],[[0,"p","q"]]]' >"$tmp/arms/generated"
echo '[["",["s","t"]],["",["u"]]]' >"$tmp/arms/scans"
echo '[[false,false],[false]]' >"$tmp/arms/erased"
accept aligned_events "$tmp/arms"
for erased in '[[false],[false]]' '[[false,false],[]]' '[[false,false],[false,false]]'; do
    echo "$erased" >"$tmp/arms/erased"
    refuse 'missing erased arms' aligned_events "$tmp/arms"
done

echo '[1]' >"$tmp/value.json"
accept table rows "$tmp/value.json"
refuse 'duplicate filename' table rows "$tmp/value.json"

stage=realized
mkdir "$tmp/left" "$tmp/right"
echo 'theorem a : True := trivial' >"$tmp/left/A.lean"
echo 'theorem b : True := trivial' >"$tmp/right/B.lean"
for mask in 1 111 ''; do
    printf '%s' "$mask" >"$work/stubs/operand_audit.reply"
    printf '#!/bin/sh\ncat "$0.reply"\n' >"$work/stubs/operand_audit"
    chmod +x "$work/stubs/operand_audit"
    if [ -n "$mask" ]; then reason='module selection'; else reason='invalid Core inputs'; fi
    refuse "$reason" combine "$tmp/left" "$tmp/right"
done
printf 11 >"$work/stubs/operand_audit.reply"
accept combine "$tmp/left" "$tmp/right"

# A changed input counts as refused only when its check refused it. The
# reader below refuses, answers, or fails in the way that the name says.
cat >"$tmp/reader" <<'EOF'
#!/bin/sh
case $(cat "$0.mode") in
    refuse) echo 'invalid example' >&2; exit 1 ;;
    silent) exit 1 ;;
    accept) echo '[1]' ;;
    empty) exit 0 ;;
    usage) echo 'invalid example' >&2; exit 2 ;;
    abort) echo 'invalid example' >&2; kill -ABRT $$ ;;
    kill) kill -KILL $$ ;;
    loop) ulimit -t 1; while :; do :; done ;;
    limit) ulimit -f 0; echo '[1]'; exit 0 ;;
esac
EOF
chmod +x "$tmp/reader"
behave() {
    rm -f "$work/stubs/example" "$work/broken"
    cp "$tmp/reader" "$work/stubs/example"
    echo "$1" >"$work/stubs/example.mode"
}
question() { proof_call "$tmp/answer" example "$tmp/value.json"; }
lost() { proof_call "$tmp/answer" example "$tmp/value.json" "$tmp/absent"; }
unopened() { proof_archive digest "$tmp/absent"; }
unheld() { holds 'wrong table' '["$!equal","$v/0",1]' v "$tmp/absent"; }
copied() { cp "$tmp/absent" "$tmp/copy"; question; }
dropped() { [ "$(question; cat "$tmp/answer")" = '[1]' ] || proof_die 'wrong answer'; }
unwritten() { proof_call "$tmp/absent/answer" example "$tmp/value.json"; }
unread() { proof_archive digest "$tmp/value.json"; question; }
untested() { holds 'wrong table' '["$!equal","$v/0",1]' v "$tmp/value.json"; question; }

# record HELPER COMMAND... adds one refusal with each of the three helpers.
record() {
    helper=$1
    shift
    case $helper in
        reject) reject example "$@" ;;
        refused) refused accepted example "$@" ;;
        rejection) rejection "$tmp/reason" "$@" ;;
    esac
}
records() { cat "$tmp/rejected" "$tmp/refused" "$tmp/reason" 2>/dev/null || :; }
# stops STATUS HELPER COMMAND... requires the end of the run and no record.
stops() {
    ended=$1
    shift
    : >"$tmp/rejected"
    refusals_begin
    rm -f "$tmp/reason"
    records >"$tmp/before"
    status=0
    set +e
    (set -e; record "$@") >"$tmp/output" 2>"$tmp/error"
    status=$?
    set -e
    [ "$status" = 1 ] || proof_die "status $status: $*"
    tail -n 1 "$tmp/error" | grep -qxE "a check of a changed input ended with status ($ended)" ||
        proof_die "wrong end of $*: $(cat "$tmp/error")"
    records | cmp -s - "$tmp/before" || proof_die "recorded a refusal: $*"
    cases=$((cases + 1))
}
for helper in reject refused rejection; do
    : >"$tmp/rejected"
    refusals_begin
    for mode in refuse silent; do
        behave "$mode"
        accept record "$helper" question
        [ "$mode" = refuse ] && reason='invalid example' || reason='invalid Core inputs'
        printf '%s\n' "$reason" | cmp -s - "$tmp/refusal" || proof_die "wrong reason of $mode"
    done
    behave accept
    case $helper in
        reject) reason='accepted example' ;;
        refused) reason='accepted example' ;;
        rejection) reason='accepted changed operand' ;;
    esac
    refuse "$reason" record "$helper" question
    for mode in empty usage abort kill loop limit; do
        behave "$mode"
        stops 1 "$helper" question
        stops 65 "$helper" dropped
    done
    behave refuse
    stops 1 "$helper" copied
    stops 1 "$helper" lost
    stops 1 "$helper" unopened
    stops 1 "$helper" unheld
    # dash ends with 2 where a file cannot be created.
    stops '1|2' "$helper" unwritten
    stops 127 "$helper" absent_command
    # Without the reader the package would be built. The build fails.
    rm "$work/stubs/example"
    stops 1 "$helper" question
    behave refuse
    for name in proof_archive json_rows; do
        rm "$work/stubs/$name"
        printf '#!/bin/sh\nkill -KILL $$\n' >"$work/stubs/$name"
        chmod +x "$work/stubs/$name"
        if [ "$name" = proof_archive ]; then stops 1 "$helper" unread; else stops 1 "$helper" untested; fi
        rm "$work/stubs/$name"
        ln -s "$readers/$name" "$work/stubs/$name"
    done
done
rm -f "$work/broken"

# The same rule for the changed copies of a scalar body.
echo '["a","a","b"]' >"$tmp/bodies.json"
cat >"$work/stubs/compiler_views" <<'EOF'
#!/bin/sh
if cmp -s "$2" "$3"; then echo '[]'; elif [ -e "$0.killed" ]; then kill -KILL $$; else exit 1; fi
EOF
chmod +x "$work/stubs/compiler_views"
accept scalar_match "$tmp/bodies.json" /0 /1 2
: >"$work/stubs/compiler_views.killed"
status=0
set +e
(set -e; scalar_match "$tmp/bodies.json" /0 /1 2) 2>"$tmp/error"
status=$?
set -e
[ "$status" = 1 ] && grep -qx 'compiler_views ended with status 137 and no answer' "$tmp/error" ||
    proof_die "counted a killed reader: $(cat "$tmp/error")"
cases=$((cases + 1))
# A program that ends with status 0 and prints nothing has failed. The stub
# stands for proof_archive, json_rows and operand_audit in turn.
printf '#!/bin/sh\nexit 0\n' >"$tmp/silent"
chmod +x "$tmp/silent"
silence() {
    ln -sf "$readers/proof_archive" "$work/stubs/proof_archive"
    ln -sf "$readers/json_rows" "$work/stubs/json_rows"
    rm -f "$work/broken" "$work/stubs/operand_audit"
    [ -z "$1" ] || { rm -f "$work/stubs/$1"; cp "$tmp/silent" "$work/stubs/$1"; }
}
quiet() {
    wanted=$1
    shift
    status=0
    set +e
    (set -e; "$@") >"$tmp/output" 2>"$tmp/error"
    status=$?
    set -e
    [ "$status" = 1 ] && [ ! -s "$tmp/output" ] || proof_die "status $status without an answer: $*"
    grep -qxF -- "$wanted" "$tmp/error" || proof_die "wrong reason: $(cat "$tmp/error")"
    cases=$((cases + 1))
}
mkdir "$tmp/modules" "$tmp/none"
echo 'theorem a : True := trivial' >"$tmp/modules/A.lean"
echo '{"A":"log"}' >"$tmp/logs.json"
echo '{"a":{"b":""},"c":{}}' >"$tmp/object.json"
echo '["one"]' >"$tmp/list.json"
: >"$tmp/nothing"
silence proof_archive
f=$tmp/object.json
while read -r operation arguments; do
    eval "set -- $arguments"
    rm -f "$work/broken"
    quiet "proof_archive $operation gave no answer" proof_archive "$operation" "$@"
done <<'EOF'
read "$f" 100
digest "$f"
compact "$f"
pretty "$f"
get "$f" /a
text "$f" /a/b
count "$f" /a
lines "$tmp/list.json"
array "$f"
strings "$f"
object name "$f"
named name "$f"
overlay "$f" "$f"
tables "$f" /a "$tmp/none"
tables "$f" /c "$tmp/none"
pinned "$tmp/modules" 00 "$tmp/copy"
manifest "$tmp/modules"
modules "$tmp/modules"
logs "$tmp/modules" "$tmp/logs.json" "$tmp/copy"
seal compact "$tmp/modules" "$f"
publish archive "$tmp/modules" "$tmp/modules" 00
EOF
rm -f "$work/broken"
quiet 'proof_archive pinned gave no answer' proof_pinned key "$tmp/modules" 00
rm -f "$work/broken"
quiet 'proof_archive read gave no answer' proof_recorded "$tmp" 00

# The five answers that may be empty.
silence ''
accept proof_archive read "$tmp/nothing" 100
accept proof_archive text "$f" /a/b
accept proof_archive tables "$f" /c "$tmp/none"
accept proof_archive manifest "$tmp/none"
echo '{}' >"$tmp/logs.json"
accept proof_archive logs "$tmp/none" "$tmp/logs.json" "$tmp/no.logs"

# A lost status still ends the driver, and nothing is published after it.
silence proof_archive
quiet 'proof_archive get gave no answer' sh -c 'set -eu; finished=; here=$1; . "$here/proof_host.sh"
    proof_start; echo "Checked $(proof_json "$2" /a) rows." >/dev/null; finished=yes' sh "$here" "$f"
silence ''
: >"$work/broken"
quiet 'an earlier step failed' proof_archive publish out "$tmp/published" "$tmp/modules" 00
[ ! -e "$tmp/published" ] || proof_die 'published after a failure'

# holds, proof_validate and proof_reject call their readers directly.
silence json_rows
quiet 'json_rows gave no answer' holds 'wrong table' '["$!equal","$v/0",1]' v "$tmp/value.json"
for helper in reject refused rejection; do
    rm -f "$work/broken"
    stops 1 "$helper" untested
done
rm -f "$work/broken"
quiet 'invalid Core inputs' shown python "$tmp/value.json"
silence operand_audit
echo log >"$tmp/modules/A.log"
quiet 'invalid proof dependencies in A' proof_validate "$tmp/modules" "$tmp/modules"
printf '#!/bin/sh\necho 1x\n' >"$work/stubs/operand_audit"
quiet 'invalid proof dependencies in A' proof_validate "$tmp/modules" "$tmp/modules"
# This one writes the false claims and then says nothing about them.
cat >"$work/stubs/operand_audit" <<'EOF'
#!/bin/sh
[ "$1" != examples ] || printf '1\nexample\n'
EOF
mkdir "$tmp/lean" "$tmp/root"
printf '#!/bin/sh\necho wrong\nexit 1\n' >"$tmp/lean/lean"
chmod +x "$tmp/lean/lean"
lean=$tmp/lean
quiet 'unexpected negative replay' proof_reject "$tmp/root" Init "$tmp/list.json"
silence ''
rm -f "$work/broken"

echo "Checked $cases replies."
finished=yes
