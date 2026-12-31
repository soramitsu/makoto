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
                sh "$here/../../toolchain.sh" --ordinary "$MAKOTO_DRIVER" "$src" "$dir/tool-$1" >&2 || return 1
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

# A program that ends with status 0 but prints nothing has not answered.
answered() { test -s "$1" || { echo 'invalid Core inputs' >&2; return 1; }; }
# Pass on the answer of one program. The status of a failed one is kept.
reply() {
    held=$(mktemp "$dir/reply.XXXXXXXX") || return 1
    "$@" >"$held" || return
    answered "$held" && cat "$held" && rm -f "$held"
}

# Let the proof code ask Z3. A failure without a text gets one. The caller
# also sets z3 and scalar and defines stop.
solved() {
    if sh "$here/../solver_terms/run.sh" "$z3" "$scalar" "$@" 2>"$dir/said"; then return; fi
    if test -s "$dir/said"; then cat "$dir/said" >&2; exit 1; fi
    stop 'incomplete scalar check'
}

# Print the refusal of a reader that ended with status $1. A time limit, a
# signal or a missing program has not refused anything.
refusal() {
    if test "$1" = 1 && head -n 1 "$dir/said" | grep .; then return; fi
    echo "a reader ended with status $1 and no refusal" >&2
    return 1
}
# The refusal of the sum in fragment N, or nothing.
summed() {
    judged=$(cat "$1.state") || return 1
    if test "$judged" = partial; then echo 'partial selector sum'; return; fi
    code=0
    "$schedule" pairs "$1.pairs" >"$dir/order" 2>"$dir/said" || code=$?
    if test "$code" != 0; then refusal "$code" || return 1; return; fi
    answered "$dir/order" || return 1
    if ! cmp -s "$1.order" "$dir/order" || test "$judged" = pairs; then echo 'different selector order'; return; fi
    if test "$judged" != whole; then echo 'wrong selector contribution'; fi
}
