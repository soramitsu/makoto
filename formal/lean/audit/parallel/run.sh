# Shared host for the three proof pipelines. The reader and transformations
# live in Makoto. All compiler, Lean and C artifacts stay in the work tree.
audit=$(cd "$(dirname "$0")" && pwd -P)
formal=$(dirname "$audit")
repo=$(cd "$formal/../.." && pwd -P)
here=$audit/parallel
cgen=$repo/crates/makoto-cgen/src
dispatcher=$cgen/parallel.c
emitter=$cgen/parallel_loops.rs
bench=$repo/examples/norito/benchmark

abort() { echo "$*" >&2; exit 1; }
absolute() { (cd "$(dirname "$1")" && printf '%s/%s\n' "$PWD" "$(basename "$1")"); }

prepare() {
    if [[ -n $work ]]; then
        mkdir -p "$(dirname "$work")"
        mkdir "$work"
    else
        work=$(mktemp -d)
        trap 'rm -rf "$work"' EXIT
    fi
    work=$(cd "$work" && pwd -P)
    mkdir "$work/driver"
    cp -R "$here"/{Kamotsu.toml,src} "$work/driver/"
    "$KAMOTSU" --package "$work/driver" build >&2
    driver=$work/driver/target/debug/parallel_audit
    (cd "$formal" && lake build --wfail Makoto.NativeLoops)
    lean=$(cd "$formal" && lake env which lean)
    checker=$(cd "$formal" && lake env which leanchecker)
    imports=$(cd "$formal" && lake env printenv LEAN_PATH)
    PATH="$(dirname "$lean"):$PATH"
    export PATH
}
: "${KAMOTSU:=kamotsu}"
compiler() {
    if [[ -z $tool ]]; then
        (cd "$repo" && cargo build --locked --offline -p makotoc --message-format=json) > "$work/cargo.json"
        tool=$(jq -er 'select(.target.name == "makotoc" and .executable != null) | .executable' "$work/cargo.json")
    fi
    tool=$(absolute "$tool")
    [[ -x $tool ]] || abort "missing compiler $tool"
}
edit() { "$driver" replace "$1" 1 "$2" "$3"; }
render() { local file=$1; shift; "$driver" render "$here/templates/$file.lean.in" "$@"; }
lift_dispatch() { "$driver" dispatch "$1" "$2" "$here/templates/Dispatch.lean.in"; }
build_unit() {
    (cd "$1" && "$lean" -DwarningAsError=true -Dlinter.unusedVariables=false -o "$2.olean" "$2.lean")
}
replay() { (cd "$1" && "$checker" "${2//\//.}"); }
prove() { build_unit "$1" "$2" || exit 1; replay "$1" "$2" || exit 1; }
reject() {
    local status=0
    build_unit "$1" "$2" > "$1/$2.log" 2>&1 || status=$?
    if [[ $status != 1 ]] || ! grep -Eq "^$2\\.lean:$3:[0-9]+: error:" "$1/$2.log"; then
        cat "$1/$2.log" >&2
        abort "unexpected rejection for $2"
    fi
}
write_package() {
    local root=$1 arity=$2 shift=$3
    mkdir -p "$root/src"
    cp "$here/probe/manifest.toml" "$root/Kamotsu.toml"
    "$driver" probe "$bench/map.mkt" "$bench/map.spec.mkt" "$arity" "$shift" > "$root/src/main.mkt"
}
emit() {
    local dir=$1
    shift
    (cd "$dir" && ELAN_HOME="$dir/no-elan" KAMOTSU_EVIDENCE_CACHE=off "$tool" emit-c "$@")
}
