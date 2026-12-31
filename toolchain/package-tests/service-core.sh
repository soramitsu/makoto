# Core programs that no front end produces, each with a defect that the
# validator has to refuse with the stated code (kotowari/09 section 4: S2-4 and
# the Core parts of S2-11, S2-14, S2-19 and S2-21, and S2-43 and S2-44;
# kotowari/03 section 6.3). They are edits of the Core of one small program.
# The validator is the program of toolchain/validate, built with $seed. The
# codes are those of the specification, so they are checks of this script. The
# transcript has only what the driver prints for the program itself.
. "$here/lib-validate.sh"
validator

copy "$fixtures/services_core/base" base
kamotsu=$tool tool=$makotoc
run emit-core base
tool=$kamotsu
cp "$log/$step.out" base.json
# The program refers to its functions by number.
number() { flat base.json | sed -n "s/^\\.fns\\[\\([0-9]*\\)\\]\\.name\\.name \"$1\"\$/\\1/p"; }
h=$(number h) g=$(number g) f=$(number f) peek=$(number peek) set=$(number set) main=$(number main)
must test "$h $g $f $peek $set $main" = '5 6 7 8 9 10'
next=11

span='{"file":0,"hi":502,"lo":473}'
local_() { printf '{"ghost":false,"mutable":false,"origin":{"Source":{"name":"x%s","shadow":0}},"span":%s,"ty":%s}' "$1" "$span" "$2"; }
stmt() { printf '{"kind":%s,"site":%s,"span":%s}' "$2" "$1" "$span"; }
# A function that has one parameter, by value.
fn() { # NAME LOCALS EFFECTS BODY
    printf '{"body":[%s],"decreases":[],"effects":[%s],"ensures":[],"intrinsic":null,"locals":[%s],"name":{"module":"main","name":"%s"},"params":[{"local":0,"mode":"Value"}],"public":false,"requires":[],"ret":"Unit","span":%s,"test":false}' \
        "$4" "$3" "$2" "$1" "$span"
}
drop0='{"Drop":{"place":{"local":0,"proj":[]}}}'
return='{"Return":{"value":null}}'
box='{"Box":{"Int":"U64"}}'
u64='{"Int":"U64"}'

# A program from edits of the base, and what the validator says to it.
made() { # NAME EDITS
    [ "$1" = base ] || cp base.json "$1.json"
    [ -z "$2" ] || graft "$1.json" "$2"
    status=0
    "$keep/core-check" validate "$1.json" > "$1.said" 2>&1 || status=$?
}
validates() { made "$@"; [ "$status" = 0 ] && [ ! -s "$1.said" ] || { echo "$0: $1 is refused:" >&2; cat "$1.said" >&2; exit 1; }; note "$1 validates"; }
refused() { # CODE NAME EDITS
    code=$1
    shift
    made "$@"
    [ "$status" != 0 ] && grep -q "^error\\[$code\\]" "$1.said" || { echo "$0: $1 is not refused with $code:" >&2; cat "$1.said" >&2; exit 1; }
    note "$1 is refused with $code"
}
without() { # CODE NAME EDITS
    code=$1
    shift
    made "$@"
    # It says something for a program without the defect only if it is refused
    # for another reason, never for no reason at all.
    if grep -q "^error\\[$code\\]" "$1.said"; then echo "$0: $1 has $code" >&2; exit 1; fi
    [ "$status" = 0 ] || must grep -q '^error\[' "$1.said"
    note "$1 is free of $code"
}

validates base ''
note 'S2-19: a cycle of calls'
refused E0910 cycle "set .fns[$g].body[0].kind.Call.callee.Fn $f"

note 'S2-4: a payload is read without a check of the variant'
last="set .fns[$main].body[9]"
read='{"Let":{"dst":7,"rv":{"Load":{"local":0,"proj":[{"Variant":1},{"Field":0}]}}}}'
refused E0920 unchecked "push .fns[$main].locals $(local_ 7 "$u64")
$last $(stmt 10 "$read"),$(stmt 11 "$return")"
validates checked "push .fns[$main].locals $(local_ 7 "$u64")
$last $(stmt 10 '{"VariantCheck":{"place":{"local":0,"proj":[]},"variant":1}}'),$(stmt 11 "$read"),$(stmt 12 "$return")"

note 'S2-11 and S2-43: what is dropped twice or never'
consume=$(fn consume "$(local_ 0 "$box")" '' "$(stmt 0 "$drop0"),$(stmt 1 "$return")")
validates dropped "push .fns $consume"
refused E0923 dropped_after_move "push .fns $consume
push .fns $(fn dropped_after_move "$(local_ 0 "$box")" '' \
    "$(stmt 0 '{"Call":{"args":[{"Value":{"Move":0}}],"callee":{"Fn":'$next'},"dst":null,"ghost_args":[]}}'),$(stmt 1 "$drop0"),$(stmt 2 "$return")")"
refused E0923 dropped_twice "push .fns $(fn dropped_twice "$(local_ 0 "$box")" '' "$(stmt 0 "$drop0"),$(stmt 1 "$drop0"),$(stmt 2 "$return")")"
refused E0923 leaks "push .fns $(fn leaks "$(local_ 0 "$box")" '' "$(stmt 0 "$return")")"

note 'S2-14: a task whose function takes a loan'
spawner() { fn spawner "$(local_ 0 "$u64"),$(local_ 1 '{"Option":{"Task":{"Int":"U64"}}}')" '"Alloc","Thread"' \
    "$(stmt 0 '{"Spawn":{"args":[{"Copy":0}],"callee":'"$1"',"dst":1}}'),$(stmt 1 "$return")"; }
refused E0924 spawn_loan "push .fns $(spawner "$peek")"
without E0924 spawn_value "push .fns $(spawner "$h")"

note 'S2-21: an exclusive loan of what others share'
poke() { fn poke "$(local_ 0 '{"Shared":{"Int":"U64"}}'),$(local_ 1 "$u64")" '' \
    "$(stmt 0 '{"Call":{"args":[{"'"$2"'":{"local":0,"proj":["Deref"]}}],"callee":{"Fn":'"$1"'},"dst":'"$3"',"ghost_args":[]}}'),$(stmt 1 "$drop0"),$(stmt 2 "$return")"; }
refused E0927 write_shared "push .fns $(poke "$set" Mut null)"
without E0927 read_shared "push .fns $(poke "$peek" Shared 1)"

note 'S2-44: a total function calls a partial one'
without E0926 total ''
refused E0926 partial "ahead .fns[$h].public \"partial\":true"
