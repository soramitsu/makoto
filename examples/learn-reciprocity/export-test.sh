#!/bin/sh
# Native replay of archived evidence. Use one private copy for all passes.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
cd "${1:?private directory required}"
name=${2:?archive name required}
case "$name" in norm|euler) ;; *) exit 2 ;; esac
export LC_ALL=C
input=$name.ndjson
expected=$(awk -v file="$input" '$2 == file {print $1}' "$here/foundations.sha256")
test "${#expected}" = 64
if command -v sha256sum >/dev/null 2>&1; then
    value=$(sha256sum < "$input")
else
    value=$(shasum -a 256 < "$input")
fi
if [ "${value%% *}" != "$expected" ]; then
    echo "Changed proof archive $name" >&2
    exit 1
fi
./closure "$name" "$input"
./statement "$input" > "$name.type"
diff -u "$here/$name.type" "$name.type"
./scope "$input"
case $(ulimit -s) in
    unlimited) ;;
    *) if [ "$(ulimit -s)" -lt 32768 ]; then ulimit -S -s 32768; fi ;;
esac
if [ "${3:-}" = native ]; then
    ./terms "$input" joint < joint.input
else
    ./terms "$input"
fi
echo "makoto-export/1: native replay of $name and its dependencies passed"
