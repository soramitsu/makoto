# What a part asks of the generator that libraries/iroha_pasta ships for its
# curve Vesta. The package is in `pasta`. Its Core comes from the front end
# alone: `makotoc emit-core` also proves the package, which is not asked here.
# The part pasta-generator has no transcript, so every answer that matters is a
# `must` here.
. "$here/lib-core.sh"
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
    brief
    must test "$status" = 0
    must says '"kind":"generator"' "$outputs"
}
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
    brief
    must test "$status" = 1
    must says "undeclared generator $1" "$2"
    for name in $made; do must test "$(cat "pasta/$name")" = 'previous output'; done
    cp manifest pasta/Kamotsu.toml
}
vesta() {
    rm -rf before
    cp -R pasta before
    generated --check
    must diff -r before pasta
    note 'A check changes nothing'
    core pasta core
    must test -s core
    rm -rf first
    mkdir first
    for name in $made; do
        must test -s "pasta/$name"
        cp "pasta/$name" first/
        rm "pasta/$name"
    done
    generated
    for name in $made; do
        must cmp "pasta/$name" "first/${name##*/}"
        sha < "pasta/$name" | record "$name"
    done
    core pasta again
    must cmp core again
    note 'Both files and the Core of the package are the same again'
    generated --check

    # The tool of the revision with the same input, but one file is not declared.
    # Its first access succeeds, and nothing of a refused run is kept.
    input=src/pallas.mkt
    digest=$({ printf 'kamotsu.generator.inputs.v1\0%s\0' "$input"; bytes "$(sha < "pasta/$input")"; } | sha)
    cp pasta/Kamotsu.toml manifest
    limit inputs "[\"$input\"]"
    limit inputs_sha256 "\"$digest\""
    refused_run read src/pallas.spec.mkt
    limit outputs '["src/vesta.mkt"]'
    refused_run write src/vesta.spec.mkt
}
