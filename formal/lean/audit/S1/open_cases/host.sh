#!/usr/bin/env bash
# The host freezes tools, stages files and runs subprocesses. s1_open_cases
# selects every input, checks the diagnostics and assembles the reports.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
s1=$(cd "$here/.." && pwd -P)
root=$(cd "$s1/../../../.." && pwd -P)
plans=$here/plans.json
job=$(mktemp -d "${TMPDIR:-/tmp}/s1-releases.XXXXXXXX")
job=$(cd "$job" && pwd -P)
trap 'rm -rf "$job"' EXIT
trap 'exit 1' HUP INT TERM

build_service() { sh "$s1/service_build.sh" "$1" "$job/build-$1"; }
if [[ -z ${S1_OPEN_DRIVER:-} ]]; then
    mkdir "$job/open"
    sh "$here/build.sh" "$job/open"
    S1_OPEN_DRIVER=$job/open/target/debug/s1_open_cases
fi
driver=$S1_OPEN_DRIVER
prelude=$s1/../../Makoto/Prelude.lean
production() {
    S1_PRODUCTION_DRIVER=${S1_PRODUCTION_DRIVER:-$(build_service s1_production)}
    RECEIPT_IDENTITY=${RECEIPT_IDENTITY:-$(build_service receipt_identity)}
    export S1_PRODUCTION_DRIVER RECEIPT_IDENTITY
}

# The self-hosted compiler starts the programs in libexec/makoto beside its own
# directory. A recorded older compiler has none.
freeze() {
    local from
    from=$(cd "$(dirname "$1")/.." && pwd -P)
    mkdir -p "$job/frozen/bin"
    cp "$1" "$job/frozen/bin/kamotsu"
    chmod 0500 "$job/frozen/bin/kamotsu"
    if [[ -d $from/libexec/makoto ]]; then
        mkdir "$job/frozen/libexec"
        cp -R "$from/libexec/makoto" "$job/frozen/libexec/"
        cp "$from/bin/makotoc" "$job/frozen/bin/"
    fi
    "$driver" action compiler "$job/frozen/bin/kamotsu"
    if [[ ${2:-} ]]; then
        cp "$2" "$job/observe"
        chmod 0500 "$job/observe"
        "$driver" action observer "$job/observe"
    fi
}

build_case() {
    local src=$1 work=$2
    mkdir "$work"
    cp "$src" "$work/main.mkt"
    : >"$work/main.spec.mkt"
    PATH="$job/empty" ELAN_HOME="$job/absent" KAMOTSU_EVIDENCE_CACHE=off KAMOTSU_JOBS=1 \
        "$job/observe" "$work" "$work" --aggregate
    cmp "$work/main.mkt" "$src"
    KAMOTSU="$job/frozen/bin/kamotsu" bash "$s1/production.sh" retain "$work"
}

copy_case() {
    local work=$1 folder=$2
    mkdir "$folder"
    cp "$work/"{main.mkt,main.spec.mkt,core.json,definitions.txt,inventory.json,hosts.json} "$folder"
    cp "$work/locked/"{Kamotsu.toml,Kamotsu.lock} "$folder"
    cp -R "$work/locked/target/release/"{arith,arith.ofuda,arith.evidence} "$folder"
}

identity() {
    local folder=$1 fixture=$2 n=$3 pin=$4
    local verdict
    verdict=$(mktemp "$job/identity.XXXXXXXX")
    [[ ! -L $folder/arith.evidence ]] || return 1
    if [[ $pin = counter ]]; then
        "$driver" identity counter "$folder" "$fixture" >"$verdict"
    else
        "$driver" identity sample "$folder" "$fixture" "$n" "$pin" >"$verdict"
    fi
    "$S1_PRODUCTION_DRIVER" observe "$folder/core.json" "$folder/inventory.json" \
        "$folder/definitions.txt" "$folder/definitions.txt" "$prelude" "$n" 0 >"$job/statements"
    "$RECEIPT_IDENTITY" receipt "$folder/arith.ofuda" "$job/statements" "$prelude" \
        "$folder/arith.evidence" >/dev/null
    cat "$verdict"
}

inventory() {
    local family=$1 base=$2 format=$3 key n fixture
    production
    mkdir "$job/reports"
    "$driver" rows "$family" "$plans" >"$job/rows"
    while read -r key n fixture; do
        identity "$base/$key" "$s1/$fixture" "$n" open >"$job/reports/$key"
    done <"$job/rows"
    "$driver" inventory "$family" "$plans" "$base" "$job/reports" "$format"
}

sample() {
    local family=$1 folder=$2 intro=$3 module
    local scalar=$root/formal/native/s1_scalar
    case $family in
        boxes) module=OpenBoxes ;;
        loans) module=OpenLoans ;;
        combined) module=Combined ;;
        *) exit 2 ;;
    esac
    S1_SCALAR=${S1_SCALAR:-$(build_service s1_scalar)}
    if [[ -z ${S1_RENDER_DRIVER:-} ]]; then
        mkdir "$job/render"
        sh "$s1/render/build.sh" "$job/render"
        S1_RENDER_DRIVER=$job/render/target/debug/s1_render
    fi
    export S1_SCALAR S1_RENDER_DRIVER
    mkdir "$job/terms"
    sh "$scalar/packet.sh" Open "$folder" "$job/terms"
    "$driver" binding "$family" "$plans" >"$job/config"
    "$S1_SCALAR" bindings "$scalar/templates" "$folder/arith.ofuda" "$job/terms/inventory" \
        "$intro" "$job/config" >"$job/binding"
    "$driver" sample "$family" "$plans" "$folder" "$job/terms/"{Program,Release,Manifest}.lean \
        "$job/binding" "$here/$module.lean.in" "$here/Case.lean.in"
}

# The original archive is never run or modified. Feed a separately staged
# copy with one changed evidence byte to the authenticated compiler.
probe() {
    local pkg=$1 log=$2
    shift 2
    rc=0
    (cd "$pkg" && PATH="$job/empty" ELAN_HOME="$job/absent" KAMOTSU_EVIDENCE_CACHE=off \
        KAMOTSU_JOBS=1 "$job/frozen/bin/kamotsu" --message-format json "$@" </dev/null) >"$log" || rc=$?
}

record() {
    "$driver" action quoted "$1" >>"$work/refused"
    printf '\n' >>"$work/refused"
    printf ' %s' "$1" >>"$work/log"
}

controls() {
    local work=$1 pkg=$2 kind=$3 input=$4
    local tag goal current first
    mkdir "$work/edits"
    "$driver" action "$kind" "$work/edits" "$input" >"$work/probes"
    while read -r tag goal; do
        [[ $tag = proof* ]] || continue
        current=$work/$tag
        mkdir -p "$current/src"
        cp "$s1/fixture/Kamotsu.toml" "$current"
        cp "$work/edits/$tag" "$current/src/main.mkt"
        : >"$current/src/main.spec.mkt"
        probe "$current" "$current/errors" build --release --unreviewed
        [[ $rc = 1 && ! -e $current/target/release ]] || return 1
        "$driver" action refused "$goal" "$current/errors"
        record "$goal"
    done <"$work/probes"
    # The current compiler publishes target/release as a relative symlink.
    # Copy the contents into a real directory before damaging a witness.
    mkdir "$work/damaged"
    cp -R "$pkg/target/release/"{arith,arith.ofuda,arith.evidence} "$work/damaged"
    local files=("$work/damaged/arith.evidence/"*)
    first=${files[0]}
    [[ -f $first && ! -L $first ]] || return 1
    printf ' ' >>"$first"
    probe "$pkg" "$work/bad" verify --unreviewed "$work/damaged/arith.ofuda" "$work/damaged/arith"
    [[ $rc != 0 ]] || return 1
    "$driver" action refused O0804 "$work/bad"
    record O0804
    while read -r tag goal; do
        [[ $tag = check* ]] || continue
        KAMOTSU="$job/frozen/bin/kamotsu" bash "$s1/production.sh" check "$work/edits/$tag" "$goal"
        record "$goal"
    done <"$work/probes"
}

negative() {
    local family=$1 base=$2 fixture key folder n source title work release
    case $family in
        boxes) fixture=$s1/render/fixtures/Linear.json ;;
        combined) fixture=$here/controls.json ;;
        *) exit 2 ;;
    esac
    inventory "$family" "$base" json >/dev/null
    while read -r key n source; do
        folder=$base/$key
        work=$job/$key
        release=$work/target/release
        mkdir -p "$work/src" "$release"
        cp "$folder/"{main.mkt,main.spec.mkt} "$work/src"
        cp "$folder/"{Kamotsu.lock,Kamotsu.toml} "$work"
        cp -R "$folder/"{arith,arith.ofuda,arith.evidence} "$release"
        "$driver" controls "$family" "$plans" "$key" "$folder/main.mkt" "$fixture" \
            "$folder/inventory.json" >"$work/pairs"
        controls "$work" "$work" controls "$work/pairs"
        title=$key
        if [[ $family = boxes ]]; then
            title=$(printf '%s' "${key:0:1}" | tr '[:lower:]' '[:upper:]')${key:1}
        fi
        echo "$title$(cat "$work/log")"
    done <"$job/rows"
    "$driver" action compiler "$job/frozen/bin/kamotsu"
}

produce() {
    local family=$1 out=$2 format=console key n source
    mkdir "$out"
    production
    "$driver" rows "$family" "$plans" >"$job/plan"
    while read -r key n source; do
        echo "Checking $key"
        build_case "$s1/$source" "$job/$key"
        copy_case "$job/$key" "$out/$key"
    done <"$job/plan"
    "$driver" action compiler "$job/frozen/bin/kamotsu"
    "$driver" action observer "$job/observe"
    if [[ $family = loans ]]; then format=sorted; fi
    inventory "$family" "$out" "$format"
}

if [[ ${BASH_SOURCE[0]} = "$0" ]]; then
    case ${1:-} in
        inventory) inventory "$2" "$3" json ;;
        identity) production; identity "$2" "$3" "$4" "$5" ;;
        sample) sample "$2" "$3" "$4" ;;
        producers|prior-controls) "$driver" "$1" "$2" "$s1" ;;
        variant)
            # Nested, canonical, forwarding and array-length fixtures share
            # the pinned release tools but supply their own source edits.
            [[ $# = 7 ]] || exit 2
            freeze "$2" "$3"
            production
            build_case "$4" "$job/assembly"
            : >"$job/refused"
            if [[ -s $6 ]]; then
                controls "$job" "$job/assembly/locked" controls "$6"
            fi
            copy_case "$job/assembly" "$5"
            cp "$job/refused" "$7" ;;
        *) exit 2 ;;
    esac
fi
