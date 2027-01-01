# Shared by versions.sh and snapshots.sh: a directory for each case, and
# commands that must not depend on the order of the records in an index.
# shellcheck shell=sh disable=SC2034,SC2046
profile=makoto-linear/3 bare=yes
index=../up/index.toml
lock=Kamotsu.sources.lock
none=sha256:$(printf '%064d' 0)
begin() { # DIRECTORY TITLE
    mkdir "$work/$1"
    cd "$work/$1"
    repos=$work/$1/up pins=$work/$1/pins
    mkdir up control
    note "$2"
}
put() { # NAME VERSION [DEPENDENCY ...]
    called=$1 number=$2
    shift 2
    publish "$called" "$number" "$called" "$@"
}
offer() { index "$repos/index.toml" "$@"; }
# Change a field of a pin, which has one line for each.
amend() { # NAME-VERSION FIELD VALUE
    sed "s|^$2 = .*|$2 = \"$3\"|" "$pins/$1" > "$pins/changed"
    mv "$pins/changed" "$pins/$1"
}
# The records of an index, and the fields of each, from the last to the first.
backward() { # FROM TO
    awk '{ line[NR] = $0 } END { print line[1]; print line[2]; end = NR
        for (i = NR; i > 2; i--) if (line[i] == "[[packages]]") {
            print ""; print line[i]
            for (j = end; j > i; j--) if (line[j] != "") print line[j]
            end = i - 1 } }' "$1" > "$2"
}
# A command, and the same from the same lock with the reversed index.
both() {
    rm -f "$work/lock"
    if [ -f $lock ]; then cp $lock "$work/lock"; fi
    json "$@"
    cp $index "$work/forward"
    backward "$work/forward" $index
    if [ -f "$work/lock" ]; then cp "$work/lock" $lock; else rm -f $lock; fi
    again=0
    "$tool" --message-format json "$@" > "$work/out" 2> "$work/err" || again=$?
    if [ "$again" = "$status" ] && cmp -s "$work/out" "$log/$step.out" && cmp -s "$work/err" "$log/$step.err"; then
        note 'The reversed index gives the same'
    else json "$@"; fi
    cp "$work/forward" $index
}
fetch() { both fetch $(reviewed $index) --root root --version ^1 "$@"; }
update() { both update $(reviewed $index) "$@"; }
keep() { cp $lock "$work/kept"; }
kept() { if cmp -s $lock "$work/kept"; then note 'The lock is that of before'; else note 'The lock changed'; fi; }
# The digest of the last preview, made here from its record and the name of
# the form.
named() { # v3
    sed -n '/"kind":"update"/{ s/"applied":[a-z]*,//; s/"kind":"update",//; s/"proposal_digest":"[^"]*",//; s/"schema":"[^"]*",//; p; }' "$log/$step.out" > "$work/record"
    named=sha256:$(printf 'makoto.source.v1\0["makoto.source-update.%s",%s]' "$1" "$(cat "$work/record")" | sha)
    if [ "$named" = "$(member proposal_digest)" ]; then note "The proposal is the digest of its record as $1"; else note "The record has another digest as $1"; fi
}
