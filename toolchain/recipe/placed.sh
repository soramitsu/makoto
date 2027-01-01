#!/bin/sh
# Print a copy of a recipe module that a test can take apart.
#   placed.sh MODULE.mkt ROOT TOP ...
# A native recipe starts tools at fixed places of its system and keeps its
# steps private. In the copy every absolute path in a string literal whose
# first component is one of TOP is below ROOT, where a test puts stand-ins,
# and functions, constants and fields are public. Nothing else differs, and
# only recipe/check.sh builds tests from it.
set -eu
export LC_ALL=C
module=$1
root=$2
shift 2
case $root in ''|[!/]*|*[!A-Za-z0-9/._-]*) echo "placed.sh: $root is no plain absolute path" >&2; exit 2 ;; esac
tops=$(echo "$*" | tr ' ' '|')
sed -E '/^ *\/\//!s#(["= ])/('"$tops"')([/"])#\1'"$root"'/\2\3#g
s/^(fn|const|struct) /pub \1 /
/^pub struct /s/([{,]) ([a-z_]+:)/\1 pub \2/g' "$module" | awk '
    # The length of a moved constant is counted again.
    /^pub const [A-Z_]+: \[u8; [0-9]+\] = b"[^\\"]*";$/ {
        text = $0
        sub(/^[^"]*"/, "", text)
        sub(/";$/, "", text)
        sub(/\[u8; [0-9]+\]/, "[u8; " length(text) "]")
    }
    { print }'
