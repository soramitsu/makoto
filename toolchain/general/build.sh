#!/bin/sh
# build.sh SEED OUTPUT: build the general compiler with an existing self-hosted compiler.
# The framed source stays beside the result as OUTPUT.in, its C text as OUTPUT.c.
set -eu
seed=${1:?usage: build.sh SEED OUTPUT}
out=${2:?usage: build.sh SEED OUTPUT}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
names=$(sed -n 's/^mod \([a-z_0-9]*\);$/\1/p' "$here/src/main.mkt")
# shellcheck disable=SC2086
sh "$here/../input.sh" "$here/src" $names > "$out.in"
"$seed" < "$out.in" > "$out.c"
cc -std=c11 -O1 -Werror=return-type "$out.c" -o "$out"
