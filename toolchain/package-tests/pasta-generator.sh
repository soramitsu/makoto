# The generator that libraries/iroha_pasta ships for its curve Vesta, on a
# fresh copy of the revision in libraries/sources.toml. The part needs a Git
# checkout with that revision: libraries/iroha_pasta, or IROHA_PASTA.
. "$here/lib.sh"
revision=$(awk '/^\[/ { on = $0 == "[libraries.iroha_pasta]" } on && /^revision = / { gsub(/"/, "", $3); print $3 }' "$root/libraries/sources.toml")
must test ${#revision} = 40
checkout=${IROHA_PASTA:-$root/libraries/iroha_pasta}
[ -e "$checkout/.git" ] || skip "there is no Git checkout of iroha_pasta at $checkout"
export GIT_ALLOW_PROTOCOL=file GIT_NO_LAZY_FETCH=1
[ "$(git --no-replace-objects -C "$checkout" cat-file -t "$revision" 2> /dev/null)" = commit ] ||
    skip "the checkout $checkout does not have the revision $revision"
mkdir pasta
local_git() { git --no-replace-objects -C pasta "$@"; }
local_git init --quiet --object-format=sha1
local_git fetch --quiet --depth=1 "$(CDPATH='' cd "$checkout" && pwd -P)" "$revision"
local_git checkout --quiet --detach FETCH_HEAD
must test "$(local_git rev-parse HEAD)" = "$revision"
note "iroha_pasta $revision"
made='src/vesta.mkt src/vesta.spec.mkt'

json --package pasta generate --check
must test -z "$(local_git status --porcelain --untracked-files=all)"
note 'Nothing in the checkout has changed'
"$makotoc" emit-core pasta > core 2> "$log/core"
mkdir first
for name in $made; do cp "pasta/$name" first/; rm "pasta/$name"; done
json --package pasta generate
for name in $made; do must cmp "pasta/$name" "first/${name##*/}"; done
"$makotoc" emit-core pasta 2> "$log/core" | must cmp - core
note 'Both files and the Core of the package are the same again'
json --package pasta generate --check

# The tool of the revision with the same input, but one file is not declared.
# Its first access succeeds, and nothing of a refused run is kept.
input=src/pallas.mkt
digest=$({ printf 'kamotsu.generator.inputs.v1\0%s\0' "$input"; bytes "$(sha < "pasta/$input")"; } | sha)
cp pasta/Kamotsu.toml manifest
limit() { # MEMBER VALUE
    MEMBER=$1 VALUE=$2 awk '/^\[/ { on = $0 == "[generator]" } on && $1 == ENVIRON["MEMBER"] { print $1 " = " ENVIRON["VALUE"]; n++; next } { print } END { exit n != 1 }' pasta/Kamotsu.toml > limited || {
        echo "$0: not one line $1 in the manifest" >&2; exit 1; }
    cat limited > pasta/Kamotsu.toml
}
refused_run() { # WHAT
    note "$1"
    for name in $made; do echo 'previous output' > "pasta/$name"; done
    json --package pasta generate
    for name in $made; do must test "$(cat "pasta/$name")" = 'previous output'; done
    cp manifest pasta/Kamotsu.toml
}
limit inputs "[\"$input\"]"
limit inputs_sha256 "\"$digest\""
refused_run 'src/pallas.spec.mkt is not declared as an input'
limit outputs '["src/vesta.mkt"]'
refused_run 'src/vesta.spec.mkt is not declared as an output'
