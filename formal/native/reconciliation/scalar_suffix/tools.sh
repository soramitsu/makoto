# Shared by run.sh, check.sh and test.sh. The caller sets here and dir. An
# environment variable of the caller names a finished build of a package.
tool() {
    src=$here/../$1
    if test "$1" = image; then src=$here/../../image; fi
    case $1 in
        scalar_suffix|path_schedule)
            # These follow the pinned std of the self-hosted driver.
            if test -n "${MAKOTO_DRIVER:-}"; then
                # The ordinary mode builds the program without its examples.
                sh "$here/../../selfhost.sh" --ordinary "$MAKOTO_DRIVER" "$src" "$dir/tool-$1" >&2 || return 1
                echo "$dir/tool-$1"
                return
            fi ;;
    esac
    mkdir -p "$dir/tools" || return 1
    for part in solver_terms instruction_operands instruction_effects access_analysis batch_machine; do
        if test "$1" = scalar_suffix && test ! -d "$dir/tools/$part"; then
            cp -R "$here/../$part" "$dir/tools/$part" || return 1
        fi
    done
    mkdir "$dir/tools/$1" || return 1
    cp -R "$src/src" "$src/Kamotsu.toml" "$dir/tools/$1/" || return 1
    "${KAMOTSU:-kamotsu}" --package "$dir/tools/$1" build >&2 || return 1
    echo "$dir/tools/$1/target/debug/$1"
}

# The refusal of the sum in fragment N, or nothing.
summed() {
    judged=$(cat "$1.state") || return 1
    if test "$judged" = partial; then echo 'partial selector sum'; return; fi
    if ! "$schedule" pairs "$1.pairs" >"$dir/order" 2>"$dir/said"; then
        head -n 1 "$dir/said" | grep . || echo 'invalid Core inputs'
        return
    fi
    if ! cmp -s "$1.order" "$dir/order" || test "$judged" = pairs; then echo 'different selector order'; return; fi
    if test "$judged" != whole; then echo 'wrong selector contribution'; fi
}
