#!/bin/sh
# Compile the public structural check into a disposable test driver.
set -eu
export LC_ALL=C
seed=$1
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
set -- renderer resolver standard manifest digest files symbols tokens number emit lex
for name do
    origin=$here/tools
    if [ -f "$here/src/$name.mkt" ]; then origin=$here/src; fi
    cp "$origin/$name.mkt" "$tmp"
    if [ -f "$origin/$name.spec.mkt" ]; then cp "$origin/$name.spec.mkt" "$tmp"; fi
    echo "mod $name;" >>"$tmp/main.mkt"
done
cat >>"$tmp/main.mkt" <<'EOF'
use renderer::model_weakening;
use files::argument;
use files::read_file;

fn main() -> u8 uses io, fs, alloc, env {
    let mut first: Vec<u8> = vec_new();
    let mut second: Vec<u8> = vec_new();
    let mut plain: Vec<u8> = vec_new();
    let mut expanded: Vec<u8> = vec_new();
    if !argument(1, &mut first) || !argument(2, &mut second)
        || !read_file(&first, &mut plain) || !read_file(&second, &mut expanded) { return 2; }
    if model_weakening(&plain, &expanded) { return 0; }
    return 1;
}
EOF
"$here/input.sh" "$tmp" "$@" >"$tmp/stream"
"$seed" <"$tmp/stream" >"$tmp/check.c"
"${CC:-cc}" -std=c11 -Werror=return-type "$tmp/check.c" -o "$tmp/check"
original='∀ (x0_v : Int),
  (h1 : x0_v = (7 : Int)) →
  (h2 : (0 : Int) ≤ x0_v) →
  x0_v = (7 : Int)'
fresh='∀ (x0_v : Bool) (z0 : Int),
  (h1 : x0_v = true) →
  (h2 : z0 = (7 : Int)) →
  (h3 : (0 : Int) ≤ z0) →
  z0 = (7 : Int)'
printf '%s' "$original" >"$tmp/plain"
check() {
    printf '%s' "$2" >"$tmp/expanded"
    code=0
    "$tmp/check" "$tmp/plain" "$tmp/expanded" || code=$?
    if [ "$code" != "$1" ]; then echo "Unexpected weakening result $code for $2" >&2; exit 1; fi
}
change() { printf '%s' "$fresh" | sed "$1"; }
check 0 "$fresh"
check 0 '∀ (x0_v : Int),
  (h1 : x0_v = (7 : Int)) →
  (h2 : True) →
  (h3 : (0 : Int) ≤ x0_v) →
  (h4 : True) →
  x0_v = (7 : Int)'
check 1 "$original"
check 1 "$(change '1s/z0 : Int/z0 : Bool/')"
check 1 "$(change '1s/x0_v/z0/')"
check 1 "$(change 's/z0/z1/g;s/x0_v/z1/g')"
check 1 "$(change '3s/7/8/')"
check 1 "$(change '4s/0 : Int/1 : Int/')"
check 1 "$(change '5s/7/8/')"
check 1 "$(change '5s/z0/x0_v/')"
check 1 "$(change '4d')"
check 1 "$(change '3s/h2/h1/')"
check 1 "$(change '4s/h3/h03/')"
check 1 "$(change 's/z0/b0_i/g')"
check 1 "$(change '5d')"
echo 'Verified fresh binders, multiple extra premises and rejected changes to the old proposition.'
