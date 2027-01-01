# The generator that libraries/iroha_pasta ships for its curve Vesta, on a
# fresh copy of the revision in libraries/sources.toml. The part needs a Git
# checkout with that revision: libraries/iroha_pasta, or IROHA_PASTA.
# It has no transcript. Every answer that matters is checked here, so check.sh
# only needs the script to end with 0.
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
outputs='"outputs":["src/vesta.mkt","src/vesta.spec.mkt"]'

# Whether one line of the last step has all of these texts.
says() { # TEXT ...
    cat "$log/$step.out" "$log/$step.err" > "$log/said"
    for text do
        grep -F -- "$text" "$log/said" > "$log/left" || return 1
        mv "$log/left" "$log/said"
    done
}
generated() { # [--check]
    json --package pasta generate "$@"
    must test "$status" = 0
    must says '"kind":"generator"' "$outputs"
}
core() { # FILE
    "$makotoc" emit-core pasta > "$1" 2> "$log/core" || { cat "$log/core" >&2; exit 1; }
    must test -s "$1"
}

generated --check
changes=$(local_git status --porcelain --untracked-files=all)
must test -z "$changes"
note 'Nothing in the checkout has changed'
core core
mkdir first
for name in $made; do
    must test -s "pasta/$name"
    cp "pasta/$name" first/
    rm "pasta/$name"
done
generated
for name in $made; do must cmp "pasta/$name" "first/${name##*/}"; done
core again
must cmp core again
note 'Both files and the Core of the package are the same again'
generated --check

# The tool of the revision with the same input, but one file is not declared.
# Its first access succeeds, and nothing of a refused run is kept.
input=src/pallas.mkt
digest=$({ printf 'kamotsu.generator.inputs.v1\0%s\0' "$input"; bytes "$(sha < "pasta/$input")"; } | sha)
cp pasta/Kamotsu.toml manifest
limit() { # MEMBER VALUE. The old value can be an array over several lines.
    MEMBER=$1 VALUE=$2 awk '/^\[/ && !inside { on = $0 == "[generator]" }
        inside { if (/\]/) inside = 0; next }
        on && $1 == ENVIRON["MEMBER"] && $2 == "=" {
            print $1 " = " ENVIRON["VALUE"]
            n++
            inside = $3 ~ /^\[/ && !/\]/
            next
        }
        { print }
        END { exit n != 1 || inside }' pasta/Kamotsu.toml > limited || {
        echo "$0: not one value $1 in the manifest" >&2; exit 1; }
    cat limited > pasta/Kamotsu.toml
}
refused_run() { # OPERATION FILE
    note "$2 is not declared for a $1"
    for name in $made; do echo 'previous output' > "pasta/$name"; done
    json --package pasta generate
    must test "$status" = 1
    must says "undeclared generator $1" "$2"
    for name in $made; do must test "$(cat "pasta/$name")" = 'previous output'; done
    cp manifest pasta/Kamotsu.toml
}
limit inputs "[\"$input\"]"
limit inputs_sha256 "\"$digest\""
refused_run read src/pallas.spec.mkt
limit outputs '["src/vesta.mkt"]'
refused_run write src/vesta.spec.mkt
