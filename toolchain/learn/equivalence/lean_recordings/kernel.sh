#!/bin/sh
# Replay Learn's generated questions through the independent pinned checker.
# Usage: kernel.sh SEED ENGINE LEAN_DIRECTORY [REPLAY_TOOLS]
# ENGINE comes from learn/compare_command/build.sh. Optional REPLAY_TOOLS
# contains replay and tests made by equivalence_lean/build-replay.sh.
set -eu
[ "$#" = 3 ] || [ "$#" = 4 ] || { echo 'usage: kernel.sh SEED ENGINE LEAN_DIRECTORY [REPLAY_TOOLS]' >&2; exit 2; }
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
archive=$here/../../../equivalence_lean
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-kernel.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "lean_recordings/kernel.sh: $*" >&2; exit 1; }
seed=$1
engine=$2
installation=$3
unset LEAN_PATH LEAN_SYSROOT
if [ "$#" = 4 ]; then tools=$4
else
    tools=$tmp
    sh "$archive/build-replay.sh" "$seed" "$tools/replay" "$tools/tests"
fi
"$tools/tests"
sh "$here/../../../build-tool.sh" "$seed" "$here/kernel_control.mkt" "$tmp/control" --std 'bytes fs file_args sha256' --

# Replay measures the entire pinned installation before and after checking
# each question. An unfinished replay cannot count as a rejected theorem.
ask() {
    status=0
    "$tools/replay" "$installation" "$2" > "$tmp/verdict" < /dev/null || status=$?
    if [ "$status" != "$3" ] || ! grep -qF -e "$4" "$tmp/verdict"; then
        cat "$tmp/verdict" >&2
        fail "$1 returned $status, expected $3 with '$4'"
    fi
    echo "$1 matched ($3)"
}
proved=0
rejected=0
while read -r form left right loops verdict alignment; do
    digest=$(awk -v f="$form" -v l="$left" -v r="$right" '$1==f && $2==l && $3==r {print $4}' "$archive/cases/texts.txt")
    "$engine" lean "$archive/cases/core.json" "cases::$left" "cases::$right" "$tmp/question.lean" < /dev/null > "$tmp/report"
    grep -qF '"status":"pending"' "$tmp/report" || fail "missing pending report for $left"
    "$tmp/control" check "$tmp/question.lean" "$digest" || fail "changed text for $left"
    case $verdict in
        proved) ask "$left" "$tmp/question.lean" 0 'accepted, axioms:'; proved=$((proved+1)) ;;
        rejected) ask "$left" "$tmp/question.lean" 1 'could not prove the goal'; rejected=$((rejected+1)) ;;
        *) fail "unknown archived verdict for $left" ;;
    esac
    if [ "$left" = l_less_a ]; then
        "$tmp/control" change "$tmp/question.lean" "$digest" > "$tmp/changed.lean"
        mv "$tmp/question.lean" "$tmp/right.lean"
    else rm "$tmp/question.lean"; fi
done < "$archive/cases/verdicts.txt"
[ "$proved" = 8 ] && [ "$rejected" = 3 ] || fail 'incomplete verdict archive'

ask 'changed constant' "$tmp/changed.lean" 1 'could not prove the goal'
cat > "$tmp/axiom.lean" <<'EOF'
namespace MakotoProof
axiom cheat : False
theorem equivalent : 1 = 2 := cheat.elim
end MakotoProof
#print axioms MakotoProof.equivalent
EOF
ask 'unapproved axiom' "$tmp/axiom.lean" 1 'unapproved Lean axiom: MakotoProof.cheat'
printf 'theorem other : 1 = 1 := rfl\n#print axioms other\n' > "$tmp/other.lean"
ask 'another theorem' "$tmp/other.lean" 1 'missing or unexpected Lean theorem dependency report'
installation=$tmp/empty
mkdir "$installation" "$installation/bin" "$installation/include" "$installation/lib" "$installation/share"
ask 'different installation' "$tmp/right.lean" 2 'W0011 Lean distribution does not match'
echo '8 accepted and replayed, 3 rejected and 4 controls matched the pinned Lean checks'
