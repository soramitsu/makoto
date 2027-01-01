#!/bin/sh
# Stand in for the pinned Lean tools in the process host tests. It proves
# nothing. `lean` prints the transcript that a correct module would print
# and records each source. `leanchecker` requires the compiled module.
set -eu
: "${LEAN_MODEL_LOG:?}"
name=${0##*/}
if [ "$*" = --version ]; then echo 'Lean (version 4.30.0, modeled)'; exit 0; fi
printf '%s' "$name" >>"$LEAN_MODEL_LOG"
printf ' %s' "$@" >>"$LEAN_MODEL_LOG"
if [ "$name" = leanchecker ]; then
    echo >>"$LEAN_MODEL_LOG"
    test -f "$1.olean"
    if [ "${LEAN_MODEL_REPLAY:-}" = "$1" ]; then echo 'modeled replay failure' >&2; exit 1; fi
    exit 0
fi
for source; do :; done
output='' previous=''
for argument; do
    if [ "$previous" = -o ]; then output=$argument; fi
    previous=$argument
done
# Lean must resolve local modules only from the directory being checked.
test "$(CDPATH='' cd -- "$LEAN_PATH" && pwd -P)" = "$(pwd -P)"
hash=$(shasum -a 256 "$source" | cut -d ' ' -f1)
printf ' %s\n' "$hash" >>"$LEAN_MODEL_LOG"
printf '%s' "$hash" >"$output"
if [ "${LEAN_MODEL_ERROR:-}" = "$source" ]; then echo "$source:1:0: error: modeled failure"; exit 1; fi
awk -v omit="${LEAN_MODEL_OMIT:-}" '
    /^namespace /{ names[++depth]=$2 }
    /^end /{ if (depth && names[depth]==$2) depth-- }
    /^(private )?theorem /{
        name=$1=="private" ? $3 : $2; prefix=""
        for (i=1; i<=depth; i++) prefix=prefix names[i] "."
        full[name]=prefix name
    }
    /^#print axioms /{
        name=($3 in full) ? full[$3] : $3
        if (name!=omit) print "\047" name "\047 depends on axioms: [propext, Classical.choice, Quot.sound]"
    }
    /^#eval IO\.println \(toString \(splits/{ print "[[]]" }' "$source"
