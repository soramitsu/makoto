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
echo "Checked $cases replies."
finished=yes
