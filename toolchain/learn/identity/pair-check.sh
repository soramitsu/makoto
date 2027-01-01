#!/bin/sh
# pair-check.sh IDENTITY PREVIEW
# Use the two-function Reading projection produced by lower in check.sh.
set -eu
test "$#" -eq 2 || exit 2
tool=$1
tmp=$(mktemp -d "${TMPDIR:-/tmp}/identity-pair.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
refused() {
    rc=0
    "$tool" pair "$@" > "$tmp/out" 2> "$tmp/error" || rc=$?
    if [ "$rc" != 1 ] || [ -s "$tmp/out" ] || [ ! -s "$tmp/error" ]; then
        echo "expected a clean pair refusal for $*" >&2
        exit 1
    fi
}

# The source projection uses ordinals only. Give its two entries names.
jq '.fns[0].name={module:"tone",name:"preview"} |
    .fns[1].name={module:"tone",name:"exact"}' "$2" > "$tmp/named"
input=$tmp/named
left=tone::exact
right=tone::preview
teacher=$("$tool" digest "$input" 1)
candidate=$("$tool" digest "$input" 0)
"$tool" pair "$input" "$left" "$right" > "$tmp/pin"
printf '%s\n' "$teacher" | cmp - "$tmp/pin"
"$tool" pair "$input" "$left" "$right" "$teacher" > "$tmp/fields"
printf '"teacher_model":"%s","candidate_model":"%s"' "$teacher" "$candidate" | cmp - "$tmp/fields"

# Reordering both declarations must preserve the named pair. A different
# teacher body must invalidate the original pin even if the name is unchanged.
jq '.fns |= reverse | .fns[1].body[0].kind.Call.callee.Fn=0' "$input" > "$tmp/moved"
"$tool" pair "$tmp/moved" "$left" "$right" "$teacher" > "$tmp/again"
cmp "$tmp/fields" "$tmp/again"
jq '.fns[1].body[0].kind.Let.rv.Load.proj[1].Field=1' "$input" > "$tmp/changed"
refused "$tmp/changed" "$left" "$right" "$teacher"
refused "$input" "$left" "$right" "$candidate"
refused "$input" "$left" "$right" ""
refused "$input" "$left" "$right" "$teacher."
refused "$input" "$left" "$right" "$teacher" extra
refused "$input" "$left" "$left"
refused "$input" exact "$right"
refused "$input" "$left" tone::absent
jq '.fns[0].name.module="other"' "$input" > "$tmp/other"
refused "$tmp/other" "$left" other::preview

# Reversing the original pair would replace the teacher's own dependency.
# Also test a hidden dependency through an intermediate function.
refused "$input" "$right" "$left"
jq '.fns += [.fns[0]] | .fns[2].name.name="helper" |
    .fns[0].body = ([{kind:{If:{cond:{Const:{Bool:false}},
        then_block:[(.fns[0].body[0] | .kind.Call.callee.Fn=2)],else_block:[]}}}] + .fns[1].body)' \
    "$input" > "$tmp/hidden"
"$tool" digest "$tmp/hidden" 0 > "$tmp/dependent"
refused "$tmp/hidden" "$right" "$left"
for edit in '.fns[0].test=true' '.fns[1].partial=true' '.fns[2].effects=["Io"]' \
    '.fns[2].intrinsic="ReadByte" | .fns[2].body=null'; do
    jq "$edit" "$tmp/hidden" > "$tmp/bad"
    refused "$tmp/bad" "$left" "$right"
done
