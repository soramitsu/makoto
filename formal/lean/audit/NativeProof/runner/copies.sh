# Sourced by the compiled halves of listing.sh after production/tools.sh.

# production_copy N: the text of the file `module` with change N of those
# that audit.json reviews for it, or for 0 their number.
production_copy() { cp audit.json changes && "$NATIVE_PROOF_AUDIT" copies "$1"; }

# compiled_copies NAME FUNCTION COUNT: `module` is a module of toolchain/ and
# after it a function that compares it with the expected results. Build one
# program with the module and with each of its COUNT changes. The function has
# to find the expected results in the module and in none of the changed copies.
compiled_copies() {
    local name=$1 function=$2 count=$3 i seed pairs=()
    i=$(production_copy 0)
    if [[ $i != "$count" ]]; then
        echo "$name has $i reviewed changes instead of $count" >&2
        return 1
    fi
    mkdir "$name"
    cp module "$name/copy0.mkt"
    for ((i=1; i<=count; ++i)); do production_copy "$i" > "$name/copy$i.mkt" || return; done
    {
        echo 'fn say(x: Option<bool>) uses alloc, io {'
        echo '    let y = match x { Some(v) => v, None => { print_str("error\n"); return; }, };'
        echo '    if y { print_str("same\n"); } else { print_str("different\n"); }'
        echo '}'
        echo 'fn main() uses alloc, io {'
        for ((i=0; i<=count; ++i)); do printf '    let x%d = copy%d::%s();\n    say(x%d);\n' "$i" "$i" "$function" "$i"; done
        echo '}'
    } > "$name/main.mkt"
    for ((i=0; i<=count; ++i)); do pairs+=("copy$i=$tmp/$name/copy$i"); done
    seed=$(production_seed) || return
    MAKOTO_SEED=$seed sh "$here/production/build.sh" "$tmp/$name/main.mkt" "$tmp/$name/program" "${pairs[@]}" >&2 || return
    (ulimit -t 300; exec "./$name/program") > "$name/found" || return
    { echo same; for ((i=1; i<=count; ++i)); do echo different; done; } > "$name/wanted"
    diff -u "$name/wanted" "$name/found" >&2 || { echo "Another result of $name or of one of its changed copies" >&2; return 1; }
}

# schemas_module: `module` with the readers and walkers of recursive
# declarations and the calls of production/countdown_rules.mkt.in. The
# children of a term come from ob_term.mkt. They stand in the same file here,
# because three of the reviewed changes are in them.
schemas_module() {
    local source=$root/toolchain/obligations/ob_schemas.mkt name
    grep -qx 'use ob_term::children;' "$source" || { echo "ob_schemas.mkt does not take the children of a term from ob_term.mkt" >&2; return 1; }
    {
        for name in APP NOT NEG BNOT PROJ INFIX FORALL EXISTS LET ITE DITE CITE CDITE UPDATE LIST MATCH STRUCT kind count arg push; do
            grep -qx "use ob_term::$name;" "$source" || echo "use ob_term::$name;"
        done
        grep -vx 'use ob_term::children;' "$source"
        awk '/^pub fn children\(/ { own = 1 } own { print } own && /^}/ { found = 1; exit } END { exit !found }' \
            "$root/toolchain/obligations/ob_term.mkt" || return
        cat "$here/production/countdown_rules.mkt.in"
    } > module
}
