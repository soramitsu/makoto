# Both assumption audits use the same package identity and immutable compiler.
data=$here/assumption_cases
work=$(mktemp -d "${TMPDIR:-/tmp}/assumption-cases.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' INT TERM HUP
if [[ -z $compiler ]]; then
    (cd "$root" && cargo build --release --locked --offline -p kamotsu --bin kamotsu)
    target=${CARGO_TARGET_DIR:-target}
    if [[ $target != /* ]]; then target=$root/$target; fi
    compiler=$target/release/kamotsu
fi
cp "$compiler" "$work/kamotsu"
compiler=$work/kamotsu
chmod 555 "$compiler"
help=$("$compiler" --help 2>&1)
flags=()
if [[ $help =~ [[:space:]]--unreviewed[[:space:]] ]]; then flags+=(--unreviewed); fi
build_reader() {
    local unit=$1
    mkdir "$work/$unit"
    cp -R "$here/$unit"/{Kamotsu.toml,src} "$work/$unit/"
    "${KAMOTSU:-kamotsu}" --package "$work/$unit" build >&2
}
if [[ -z ${ASSUMPTION_CASES:-} ]]; then
    build_reader assumption_cases
    ASSUMPTION_CASES="$work/assumption_cases/target/debug/assumption_cases"
elif [[ $ASSUMPTION_CASES != /* ]]; then ASSUMPTION_CASES="$PWD/$ASSUMPTION_CASES"; fi
start_case() {
    folder=$work/fixture-$1
    pkg=$folder/pkg
    mkdir -p "$pkg/src"
    cp "$data/case.toml.in" "$pkg/Kamotsu.toml"
}
invoke() {
    local want=$1 status=0 action=$2
    shift
    env ELAN_HOME="$pkg/no-elan" KAMOTSU_EVIDENCE_CACHE=off PATH=/usr/bin:/bin \
        "$compiler" --message-format json --package "$pkg" "$@" \
        > "$folder/$action.log" 2>"$folder/$action.err" || status=$?
    if [[ $status != "$want" ]]; then
        cat "$folder/$action.log" "$folder/$action.err" >&2
        echo "fixture ${folder##*-} $action exited $status, expected $want" >&2
        return 1
    fi
}
