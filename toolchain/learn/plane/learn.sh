#!/bin/sh
# Learn a function of a few numbers, either by calling an existing function
# or from a table of labelled examples. Check every input for finite domains
# and a bounded panel for guarded lookups before publishing. The first
# argument is the family of models, which the scripts in ../general, ../conic,
# ../radial and ../geometry supply.
set -eu
family=${1:-}
case $family in
    general) calls=0 limits=wide shape='' ;;
    conic) calls=64 limits=2 shape='one curved boundary' ;;
    radial) calls=96 limits=2 shape='rings around one center' ;;
    geometry) calls=64 limits=narrow shape='a small tree over sums and differences' ;;
    *) echo 'learn: the family is general, conic, radial or geometry' >&2; exit 2 ;;
esac
shift
usage() {
    if [ "$family" = general ]; then
        cat >&2 <<TEXT
usage: general/learn.sh PACKAGE --item MODULE::FN [--as MODULE::FN] --out NEW_DIR
           [--samples N | --inputs FILE] [--probes N] [--compare] [MODEL]
       general/learn.sh --examples FILE [--as MODULE::FN] --out NEW_DIR [MODEL]
       general/learn.sh PACKAGE --examples FILE [--as MODULE::FN] --out NEW_DIR [MODEL]
       general/learn.sh PACKAGE --item MOD::SEARCH --as MOD::TARGET --keys FILE --out NEW_DIR
           [--optimize latency] [--selection static]
       general/learn.sh PACKAGE --item MOD::TEACHER --as MOD::TARGET --out NEW_DIR
           (--inputs FILE | --samples N) [--architecture auto|affine|fold]
           [--selection static] [--max-error N]    for sequences, graphs and recursive records
           Recursive records require --inputs and auto or affine.
       general/learn.sh PACKAGE --evaluate --item MODULE::FN [--as MODULE::FN [--model DIR] [--max-error N]]
           (--input ROW | --inputs FILE) [--message-format human|json] [--package-review]
       A fit can also take --package-review, --expect-review sha256:DIGEST
       and --message-format human|json. An --item fit accepts --selection static.
MODEL: [--architecture auto|constant|scale|affine|tree|error-tree|boosted|relu|deep]
       [--optimize latency|accuracy|size] [--max-error N]
TEXT
        exit 2
    fi
    prior=''
    [ "$family" != radial ] || prior='
         [--probe-prior subunit [--probe-shift X,Y] | --probe-prior clipped]'
    cat >&2 <<TEXT
usage: $family/learn.sh PACKAGE --item MODULE::FN --as MODULE::FN --out NEW_DIR [--probes N] [--compare]$prior
       $family/learn.sh --examples FILE [--as MODULE::FN] --out NEW_DIR
TEXT
    exit 2
}
refuse() { echo "learn: $1" >&2; exit "${2:-1}"; }
[ "$#" -ge 1 ] || usage
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
tools=${MAKOTO_TOOLS:-$root/target/toolchain}
# A directory with the programs that `parts` names, already built.
built=${LEARN_PARTS:-}
package='' teacher='' target='' out='' probes='' compare='' examples='' prior='' shift=''
architecture='' optimize='' error='' samples='' inputs='' keys='' selection=''
review='' expected='' format=''
case $1 in -*) ;; *) package=$1; shift ;; esac
while [ "$#" -gt 0 ]; do
    case $1 in
        --compare) [ -z "$compare" ] || usage; compare=--compare; shift; continue ;;
        --package-review) [ "$family" = general ] && [ -z "$review" ] || usage; review=yes; shift; continue ;;
        --probe-prior|--probe-shift) [ "$family" = radial ] && [ "$#" -ge 2 ] && [ -n "$2" ] || usage ;;
        --architecture|--optimize|--max-error|--samples|--inputs|--keys|--selection|--expect-review|--message-format) [ "$family" = general ] && [ "$#" -ge 2 ] && [ -n "$2" ] || usage ;;
        --item|--as|--out|--probes|--examples) [ "$#" -ge 2 ] && [ -n "$2" ] || usage ;;
        *) usage ;;
    esac
    case $1 in
        --item) [ -z "$teacher" ] || usage; teacher=$2 ;;
        --as) [ -z "$target" ] || usage; target=$2 ;;
        --out) [ -z "$out" ] || usage; out=$2 ;;
        --probes) [ -z "$probes" ] || usage; probes=$2 ;;
        --examples) [ -z "$examples" ] || usage; examples=$2 ;;
        --probe-prior) [ -z "$prior" ] || usage; prior=$2 ;;
        --probe-shift) [ -z "$shift" ] || usage; shift=$2 ;;
        --architecture) [ -z "$architecture" ] || usage; architecture=$2 ;;
        --optimize) [ -z "$optimize" ] || usage; optimize=$2 ;;
        --max-error) [ -z "$error" ] || usage; error=$2 ;;
        --samples) [ -z "$samples" ] || usage; samples=$2 ;;
        --inputs) [ -z "$inputs" ] || usage; inputs=$2 ;;
        --keys) [ -z "$keys" ] || usage; keys=$2 ;;
        --selection) [ -z "$selection" ] || usage; selection=$2 ;;
        --expect-review) [ -z "$expected" ] || usage; expected=$2 ;;
        --message-format)
            [ -z "$format" ] || usage
            case $2 in human|json) format=$2 ;; *) usage ;; esac ;;
    esac
    shift 2
done
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-learn.XXXXXXXX")
stage=''
messages=''
diagnostic=K0603
cleanup() {
    rc=$?
    trap - EXIT
    if [ "$rc" -ne 0 ] && [ -n "$messages" ]; then
        # A failed fitter may still have its output redirected to a model.
        exec 1>&4 2>&3 3>&- 4>&-
        case $rc in 2) diagnostic=K0001 ;; 3) diagnostic=K0104 ;; esac
        "$messages" error "$diagnostic" "$tmp/diagnostics" || cat "$tmp/diagnostics" >&2
    fi
    rm -rf "$tmp"
    [ -z "$stage" ] || rm -rf "$stage"
    exit "$rc"
}
trap cleanup EXIT
trap 'exit 1' HUP INT TERM
if [ "$format" = json ]; then
    renderer=$built/general-messages
    if [ -z "$built" ] || [ ! -x "$renderer" ]; then
        renderer=$tmp/general-messages
        sh "$here/build.sh" "$tools/makoto-seed" "$renderer" general-messages
    fi
    exec 4>&1 3>&2 2>"$tmp/diagnostics"
    messages=$renderer
fi
[ -n "$out" ] || usage
[ -z "$selection" ] || { [ -n "$teacher" ] && [ "$selection" = static ]; } || usage
if [ -n "$expected" ]; then
    case $expected in sha256:*) ;; *) usage ;; esac
    case ${expected#sha256:} in *[!0123456789abcdef]*) usage ;; esac
    [ "${#expected}" -eq 71 ] || usage
    review=yes
fi
named=$target
if [ -n "$keys" ]; then
    [ -n "$package" ] && [ -n "$teacher" ] && [ -n "$target" ] && [ "$teacher" != "$target" ] &&
        [ -z "$examples$architecture$error$probes$samples$inputs$compare$prior$shift" ] &&
        [ "${optimize:-latency}" = latency ] || usage
    [ -f "$keys" ] || refuse "cannot read $keys" 2
    parts=general-lookup
elif [ -n "$examples" ]; then
    [ -z "$teacher$probes$compare$prior$shift$samples$inputs" ] || usage
    if [ -n "$package" ]; then
        [ "$family" = general ] && { [ -n "$named" ] || [ -f "$package/src/model.mkt" ]; } || usage
    fi
    target=${target:-model::predict}
    parts="link $family-rows exam-input"
    [ "$family" != general ] || parts="$parts general-learn-input"
else
    [ -n "$package" ] && [ -n "$teacher" ] || usage
    [ -n "$target" ] || [ "$family" = general ] || usage
    [ -z "$samples" ] || [ -z "$inputs" ] || usage
    parts="link $family-learn-input exam-input"
    [ -z "$inputs" ] || parts="$parts general-rows"
fi
# Without a name, the learned function stands next to the original.
target=${target:-${teacher}_learned}
# The arguments of a band search. The learner checks the numbers.
case $prior in
    '') [ -z "$shift" ] || usage ;;
    clipped) [ -n "$probes" ] && [ -z "$shift" ] || usage ;;
    subunit)
        [ -n "$probes" ] || usage
        case ${shift:=0,0} in *,*,*|*[!0-9,]*|,*|*,) refuse '--probe-shift needs two whole numbers from 0 to 255' 2 ;; *,*) ;; *) usage ;; esac
        prior="subunit ${shift%,*} ${shift#*,}" ;;
    *) usage ;;
esac
[ "$family" != general ] || [ "$probes" != 0 ] || refuse '--probes needs a whole number from 2 to 256' 2
probes=${probes:-$calls}
error=${error:-0}
case $samples in *[!0-9]*) refuse '--samples needs a whole number from 2 to 65,536' 2 ;; esac
case $architecture in
    ''|auto|constant|scale|affine|tree|error-tree|boosted|relu|deep) ;;
    fold) [ -n "$teacher" ] && [ -n "$named" ] && [ -n "$inputs$samples" ] || usage ;;
    *) refuse '--architecture is auto, constant, scale, affine, fold, tree, error-tree, boosted, relu or deep' 2 ;;
esac
case $optimize in ''|latency|accuracy|size) ;; *) refuse '--optimize is latency, accuracy or size' 2 ;; esac
# These names become part of a path and of the report.
identifier() {
    case $1 in ''|[0-9]*|*[!a-zA-Z0-9_]*) return 1 ;; esac
}
for name in "${teacher:-$target}" "$target"; do
    [ "${name#*::}" != "$name" ] && LC_ALL=C identifier "${name%%::*}" && LC_ALL=C identifier "${name#*::}" ||
        refuse 'name each function as MODULE::FUNCTION' 2
done
module=${target%%::*}
if [ -n "$teacher" ] && { [ "$teacher" = "$target" ] || [ "${teacher%%::*}" != "$module" ]; }; then
    refuse 'choose two different functions of one module'
fi
for name in seed checked package; do
    [ -x "$tools/makoto-$name" ] || refuse "missing $tools/makoto-$name. Run toolchain/bootstrap.sh or set MAKOTO_TOOLS" 3
done
if [ -e "$out" ] || [ -L "$out" ]; then refuse "refusing to replace $out" 2; fi
parent=$(dirname "$out")
[ -d "$parent" ] || refuse "$parent is not a directory" 2
[ -z "$examples" ] || [ -f "$examples" ] || refuse "cannot read $examples" 2
if [ -n "$inputs" ] && [ ! -f "$inputs" ]; then
    case $inputs in /*) refuse "cannot read $inputs" 2 ;; esac
    [ -n "$package" ] && [ -f "$package/$inputs" ] || refuse "cannot read $inputs" 2
    inputs=$package/$inputs
fi
if [ -n "$package" ]; then
    [ -f "$package/Kamotsu.toml" ] || refuse "$package has no Kamotsu.toml" 2
    [ -d "$package/src" ] && [ ! -L "$package/src" ] && [ ! -L "$package/Kamotsu.toml" ] &&
        [ ! -L "$package/Kotowari.toml" ] || refuse 'expected regular package sources'
    [ ! -e "$package/Kotowari.toml" ] || [ -f "$package/Kotowari.toml" ] || refuse 'expected regular package policy'
    unusual=$(find "$package/src" ! -type f ! -type d -print)
    [ -z "$unusual" ] || refuse 'refusing links or special files in package sources'
    if [ -e "$package/proofs" ] || [ -L "$package/proofs" ]; then
        [ -d "$package/proofs" ] && [ ! -L "$package/proofs" ] || refuse 'expected a regular proofs directory'
        unusual=$(find "$package/proofs" ! -type f ! -type d -print)
        [ -z "$unusual" ] || refuse 'refusing links or special files in proofs'
    fi
    # Relative paths to other packages would break in the new location.
    if grep -Eq '^[[:space:]]*\[[[:space:]]*dependencies' "$package/Kamotsu.toml"; then
        refuse 'the package has dependencies, which a copy cannot carry along'
    fi
    if [ -e "$package/Kamotsu.sources.lock" ] || [ -L "$package/Kamotsu.sources.lock" ] || grep -Eq '^[[:space:]]*\[[[:space:]]*generator' "$package/Kamotsu.toml"; then
        refuse 'the package has pinned sources or a generator, which a copy cannot carry along'
    fi
fi

compile() { "${CC:-cc}" -std=c11 -O2 -Werror=return-type -Werror=incompatible-pointer-types \
    -fwrapv -fno-strict-aliasing "$@"; }
if [ -z "$built" ]; then
    built=$tmp/parts
    mkdir "$built"
    parts="learn-publish $parts"
    [ "$family" != general ] || [ -n "$keys" ] || parts="$parts general-digests"
    jobs=''
    for name in $parts; do
        sh "$here/build.sh" "$tools/makoto-seed" "$built/$name" "$name" &
        jobs="$jobs $!"
    done
    for job in $jobs; do wait "$job" || refuse 'could not build the learner' 3; done
fi

# Resolve the parent before making a private stage. In particular, a link
# outside the package can still lead into its sources or proofs.
publisher=$built/learn-publish
if [ ! -x "$publisher" ]; then
    publisher=$tmp/learn-publish
    sh "$here/build.sh" "$tools/makoto-seed" "$publisher" learn-publish
fi
"$publisher" check "$package" "$out" || exit 2

# The numbers of the general learner. It names the options that are wrong.
fit() { "$tmp/learn" "${architecture:-default}" "${optimize:-latency}" "$error" "$1" "$probes"; }
prepare() {
    "$tools/makoto-seed" < "$tmp/learn.in" > "$tmp/learn.c"
    compile "$tmp/learn.c" -o "$tmp/learn"
}

# Work on one copy of the source, so the functions that are learned,
# rewritten and checked are the same ones.
input_identity=''
template_pin=$expected
if [ -n "$review" ]; then
    reviewer=${LEARN_REVIEW_TOOL:-}
    if [ -z "$reviewer" ]; then
        reviewer=$tmp/review
        sh "$here/../review/build.sh" "$tools/makoto-seed" "$reviewer"
    fi
fi
sealed() {
    directory=$(CDPATH='' cd "$1" && pwd -P) || return 1
    "$reviewer" "$directory" "$2" --sealed ${3:+"$3"}
}
review_failure() { diagnostic=O0915; refuse "$1"; }
snapshot() {
    "$tools/makoto-package" lock "$tmp/original" > "$tmp/before.lock"
    "$tools/makoto-package" locked "$tmp/original" "$tmp/before.lock" > "$tmp/before"
    "$tools/makoto-checked" < "$tmp/before" > "$tmp/before.c"
    compile -fsyntax-only "$tmp/before.c"
}
review_candidate() {
    [ -n "$review" ] || return 0
    output_identity=$(sealed "$stage" "$tmp/lock" "$template_pin") ||
        review_failure 'the candidate changed the sealed interface'
}
review_fields() {
    if [ -n "$messages" ]; then printf ',"as":"%s"' "$target"; fi
    [ -n "$review" ] || return 0
    if [ -n "$input_identity" ]; then printf ',"input_sources":"sha256:%s"' "${input_identity%%:*}"; fi
    printf ',"output_sources":"sha256:%s","review_digest":"%s"' "${output_identity%%:*}" "$template_pin"
}
file=src/$module.mkt
promises=src/$module.spec.mkt
specification=existing
mkdir "$tmp/original"
# Copy the package, together with the policy that stays in force.
copy_package() {
    cp "$package/Kamotsu.toml" "$tmp/original/"
    [ ! -f "$package/Kotowari.toml" ] || cp "$package/Kotowari.toml" "$tmp/original/"
    cp -R "$package/src" "$tmp/original/src"
    [ ! -d "$package/proofs" ] || cp -R "$package/proofs" "$tmp/original/proofs"
    "$tools/makoto-package" source "$tmp/original" > "$tmp/source"
    [ -f "$tmp/original/$file" ] || refuse "the package has no $file"
    if [ -n "$review$keys" ]; then
        snapshot
        cmp -s "$tmp/source" "$tmp/before" || refuse 'the original package changed'
    fi
    if [ -n "$review" ]; then
        input_identity=$(sealed "$package" "$tmp/before.lock" "$expected") ||
            review_failure 'the original package has no matching sealed review'
        template_pin=sha256:${input_identity#*:}
        copied=$(sealed "$tmp/original" "$tmp/before.lock" "$template_pin") ||
            review_failure 'cannot check the copied library review'
        [ "$input_identity" = "$copied" ] || refuse 'copying changed the source inventory'
    fi
}

# Check the package itself, without the learner's main or helper modules.
# The pinned compiler must accept the exact stream used for the final exam.
# If it marks a proposal unsupported, the private reader must handle every
# example in that same stream. Never publish with a skipped example.
example_tools=${LEARN_EXAMPLE_TOOLS:-}
package_tests() {
    "$tools/makoto-checked" < "$tmp/finished" > "$tmp/package.c"
    program=$tmp/package.c
    if grep -q '^#error unsupported Makoto example at byte ' "$program"; then
        if [ -z "$example_tools" ]; then
            example_tools=$tmp/examples
            sh "$here/../../maintainer/learner-examples/build.sh" "$tools/makoto-seed" "$example_tools" check >&2
        fi
        program=$tmp/complete.c
        "$example_tools/checked" < "$tmp/finished" > "$program"
    fi
    compile -DMAKOTO_TEST -DMAKOTO_REQUIRE_ALL_EXAMPLES "$program" -o "$tmp/tests"
    run=$(mktemp -d "$tmp/run.XXXXXXXX")
    if ! (cd "$run" && ../tests) </dev/null >> "$tmp/reason" 2>&1; then
        echo "learn: a package test or example failed for $target" >> "$tmp/reason"
        status=1
    fi
}

publish() {
    "$tools/makoto-package" locked "$stage" "$tmp/lock" > "$tmp/final"
    cmp -s "$tmp/final" "$tmp/finished" || refuse 'the checked package changed before publication'
    if [ -n "$review" ]; then
        final_identity=$(sealed "$stage" "$tmp/lock" "$template_pin") ||
            review_failure 'cannot recheck the candidate review'
        [ "$final_identity" = "$output_identity" ] || refuse 'the source inventory changed before publication'
    fi
    cmp -s "$tmp/original/Kamotsu.toml" "$stage/Kamotsu.toml" || refuse 'the package manifest changed'
    if [ -f "$tmp/original/Kotowari.toml" ]; then
        cmp -s "$tmp/original/Kotowari.toml" "$stage/Kotowari.toml" || refuse 'the package policy changed'
    else
        [ ! -e "$stage/Kotowari.toml" ] && [ ! -L "$stage/Kotowari.toml" ] || refuse 'unexpected package policy'
    fi
    if [ -n "$messages" ]; then
        "$messages" learn "$out" "$stage/learn.json" > "$tmp/message"
    fi
    chmod 755 "$stage"
    "$publisher" commit "$package" "$out" "$stage"
    stage=''
    if [ -n "$messages" ]; then cat "$tmp/message"; exit 0; fi
}

# The dynamic fitter and interpreter exchange a private batch of checked
# answers. Compile the staged source independently and replay the teacher
# as well as the target before exposing any output.
learn_dynamic() {
    [ -n "$named" ] && [ "$teacher" != "$target" ] && [ -n "$samples$inputs" ] || usage
    [ "$probes" = 0 ] && [ -z "$compare" ] && [ "${optimize:-latency}" = latency ] || usage
    case ${architecture:-auto} in auto|fold|affine) ;; *) usage ;; esac
    [ -f "$tmp/original/$promises" ] || refuse "the package has no $promises"
    if [ -n "$inputs" ]; then set -- --inputs "$inputs" "$error"
    else set -- --samples "$samples" "$error"
    fi
    front=${LEARN_FRONT:-}
    if [ -z "$front" ]; then
        KEEP="$tmp/front" sh "$root/toolchain/front/check.sh" "$tools/makoto-seed" makotoc >&2
        front=$tmp/front/makotoc
    fi
    mkdir "$tmp/std"
    cp "$root/std/intrinsics.spec.mkt" "$tmp/std/"
    "$front" emit-core --std "$tmp/std" "$tmp/original" > "$tmp/teacher.core"
    identity=$built/general-identity
    if [ ! -x "$identity" ]; then
        identity=$tmp/general-identity
        sh "$here/build.sh" "$tools/makoto-seed" "$identity" general-identity
    fi
    # Inspect the whole executable closure, even calls in unobserved arms.
    teacher_pin=$("$identity" pair "$tmp/teacher.core" "$teacher" "$target") ||
        refuse 'expected two pure, total functions and a teacher independent of the target'
    measure=$built/general-measure
    if [ ! -x "$measure" ]; then
        measure=$tmp/general-measure
        sh "$here/build.sh" "$tools/makoto-seed" "$measure" general-measure
    fi
    "$measure" record "$tmp/teacher.core" "$teacher" "$target" "$@" > "$tmp/labels"
    fitter=$built/general-fit
    if [ ! -x "$fitter" ]; then
        fitter=$tmp/general-fit
        sh "$here/build.sh" "$tools/makoto-seed" "$fitter" general-fit
    fi
    "$fitter" "${architecture:-auto}" "$tmp/labels" "${teacher#*::}" "${target#*::}" "$@" \
        "$tmp/original/$file" "$tmp/model" > "$tmp/replacement"
    stage=$(mktemp -d "$parent/.makoto-learn.XXXXXXXX")
    cp -R "$tmp/original/." "$stage/"
    cp "$tmp/replacement" "$stage/$file"
    "$tools/makoto-package" lock "$stage" > "$tmp/lock"
    "$tools/makoto-package" locked "$stage" "$tmp/lock" > "$tmp/finished"
    review_candidate
    "$front" emit-core --std "$tmp/std" "$stage" > "$tmp/candidate.core"
    "$identity" pair "$tmp/candidate.core" "$teacher" "$target" "$teacher_pin" > "$tmp/models" ||
        refuse 'the staged model is ineligible or the teacher changed'
    "$measure" replay "$tmp/candidate.core" "$teacher" "$target" "$@" "$tmp/labels" > "$tmp/stats"
    cmp -s "$tmp/original/$promises" "$stage/$promises" || refuse 'the specification changed'
    {
        printf '{"schema":"makoto-dynamic/1","teacher":"%s","target":"%s",' "$teacher" "$target"
        printf '"selection":"static",'
        cat "$tmp/models"
        printf ',"model":'
        cat "$tmp/model"
        printf ','
        cat "$tmp/stats"
        review_fields
        printf '}\n'
    } > "$stage/learn.json"
    publish
    echo "Learned $target. Replayed the observations and checked the package tests and examples."
    exit 0
}

# The lookup exam compares exact indices on a bounded prefix. Its report
# has no exhaustive contract check or proof field.
if [ -n "$keys" ]; then
    copy_package
    [ -f "$tmp/original/$promises" ] || refuse "the package has no $promises"
    "$built/general-lookup" fit-fields "$keys" "$teacher" "$target" "$tmp/original/$file" \
        "$tmp/original/$promises" "$tmp/driver" "$tmp/report" > "$tmp/replacement"

    stage=$(mktemp -d "$parent/.makoto-learn.XXXXXXXX")
    cp -R "$tmp/original/." "$stage/"
    cp "$tmp/replacement" "$stage/$file"
    "$tools/makoto-package" lock "$stage" > "$tmp/lock"
    "$tools/makoto-package" locked "$stage" "$tmp/lock" > "$tmp/finished"
    review_candidate
    "$built/general-lookup" exam "$tmp/finished" "$tmp/driver" > "$tmp/exam.in"
    "$tools/makoto-checked" < "$tmp/exam.in" > "$tmp/exam.c"
    compile "$tmp/exam.c" -o "$tmp/exam"
    (cd "$tmp" && ./exam) </dev/null || refuse "the lookup disagrees with $teacher or its contract"
    status=0
    : > "$tmp/reason"
    package_tests
    if [ "$status" -ne 0 ]; then cat "$tmp/reason" >&2; exit 1; fi
    { cat "$tmp/report"; review_fields; printf '}\n'; } > "$stage/learn.json"
    publish
    echo "Learned $target. It matched $teacher on the lookup probes and passed the package checks."
    exit 0
fi

if [ -n "$examples" ]; then
    rows=$built/$family-rows
    cp "$examples" "$tmp/examples.json"
    known=no
    types=''
    if [ -n "$package" ]; then
        copy_package
        known=$("$built/link" known "$target" "$target" - wide < "$tmp/source")
        [ -n "$named" ] || [ "$known" = no ] || refuse "$target already exists. Name the function to replace with --as"
    fi
    # A function that the package declares decides the types of the table.
    [ "$known" = no ] || types=$("$built/link" types "$target" "$target" - wide < "$tmp/source")
    "$rows" model "${target##*::}" ${types:+"$types"} < "$tmp/examples.json" > "$tmp/table"
    "$rows" lines "${target##*::}" ${types:+"$types"} < "$tmp/examples.json" > "$tmp/lines"
    teacher=$target
    fresh=no
    if [ "$known" = no ]; then
        fresh=yes
        alone=$tmp/original
        [ -z "$package" ] || alone=$tmp/alone
        mkdir -p "$alone/src"
        "$rows" stub "${target##*::}" < "$tmp/examples.json" > "$tmp/stub"
        cp "$tmp/stub" "$alone/$file"
        [ "$family" = general ] ||
            "$rows" contract "${target##*::}" < "$tmp/examples.json" > "$alone/$promises"
        cat > "$alone/Kamotsu.toml" <<TOML
[package]
name = "learned"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.1.0"
proof_profile = "makoto-linear/3"

[library]
modules = ["$module"]
TOML
        "$tools/makoto-package" source "$alone" > "$tmp/source"
    fi
    if [ "$family" = general ]; then
        "$built/link" learn "$target" "$target" "$built/general-learn-input" wide < "$tmp/source" > "$tmp/learn.in"
        prepare
        fit labelled < "$tmp/lines" > "$tmp/learned"
    else
        cp "$tmp/table" "$tmp/learned"
    fi
else
    copy_package
    : > "$tmp/lines"
    fresh=no
    known=yes
    [ "$family" != general ] || known=$("$built/link" route "$teacher" "$target" - wide < "$tmp/source")
    if [ "$known" = dynamic ]; then learn_dynamic; fi
    [ "$architecture" != fold ] || refuse 'fold needs a sequence teacher' 2
    if [ "$known" = no ]; then
        fresh=yes
        "$built/link" stub "$teacher" "$target" - wide < "$tmp/source" > "$tmp/stub"
        "$built/link" learn "$teacher" "$teacher" "$built/$family-learn-input" wide < "$tmp/source" > "$tmp/learn.in"
    else
        [ -n "$named" ] || refuse "$target already exists. Name the function to replace with --as"
        "$built/link" learn "$teacher" "$target" "$built/$family-learn-input" $limits < "$tmp/source" > "$tmp/learn.in"
    fi
    if [ "$family" = general ]; then
        pool=${samples:-every}
        if [ -n "$inputs" ]; then
            pool=given
            "$built/general-rows" inputs inputs < "$inputs" > "$tmp/given"
        else
            : > "$tmp/given"
        fi
        prepare
        fit "$pool" < "$tmp/given" > "$tmp/learned"
    else
        prepare
        # The prior is split on purpose.
        "$tmp/learn" "$probes" $prior > "$tmp/learned"
    fi
fi
choices=1
if [ "$family" = general ]; then
    # A line of counts, then the choices with a line for each output and one
    # for the report. The observations end the file.
    read -r choices outputs predicted < "$tmp/learned"
    size=$((outputs + 1))
    sed "1,$((1 + choices * size))d" "$tmp/learned" > "$tmp/rest"
    sed 1q "$tmp/rest" > "$tmp/observed"
    sed 1d "$tmp/rest" > "$tmp/lines"
    # Bind the exact observation order that the final exam consumes.
    # Keep a separate identity for the caller's unmodified table bytes.
    digests=$built/general-digests
    if [ ! -x "$digests" ]; then
        digests=$tmp/general-digests
        sh "$here/build.sh" "$tools/makoto-seed" "$digests" general-digests
    fi
    "$digests" "$outputs" ${examples:+"$tmp/examples.json"} < "$tmp/lines" > "$tmp/pins"
    if [ "$fresh" = yes ]; then
        { echo "$predicted"; cat "$tmp/lines"; } > "$tmp/promised"
        # A policy may ask for more than one example of each kind.
        least=''
        [ ! -f "$tmp/original/Kotowari.toml" ] || least=$(sed 's/#.*//' "$tmp/original/Kotowari.toml" | awk -F= '
            /^[ \t]*\[/ { inside = $0 ~ /^[ \t]*\[[ \t]*specification[ \t]*\]/ }
            inside && $1 ~ /^[ \t]*positive_examples[ \t]*$/ { good = $2 + 0 }
            inside && $1 ~ /^[ \t]*negative_examples[ \t]*$/ { bad = $2 + 0 }
            END { print (good > 1 ? good : 1), (bad > 1 ? bad : 1) }')
        # The two numbers are split on purpose.
        "$built/link" contract "$teacher" "$target" "$tmp/promised" wide "$error" $least < "$tmp/source" > "$tmp/contract"
        specification=$(sed 1q "$tmp/contract")
        if [ -n "$package" ]; then
            # Neither file has to end with a line break, and the second one
            # may not exist.
            [ -f "$tmp/original/$promises" ] || : > "$tmp/original/$promises"
            [ -z "$(tail -c 1 "$tmp/original/$file")" ] || echo >> "$tmp/original/$file"
            [ -z "$(tail -c 1 "$tmp/original/$promises")" ] || echo >> "$tmp/original/$promises"
            [ -z "$examples" ] || echo >> "$tmp/original/$file"
            cat "$tmp/stub" >> "$tmp/original/$file"
            sed 1d "$tmp/contract" >> "$tmp/original/$promises"
        else
            sed 1,2d "$tmp/contract" > "$tmp/original/$promises"
        fi
    fi
fi
# A fresh declaration changes the review subject. Freeze its stub before
# writing any fitted body. An explicit pin applies to both snapshots.
if [ -n "$review" ] && [ "$fresh" = yes ]; then
    snapshot
    declared=$(sealed "$tmp/original" "$tmp/before.lock" "$expected") ||
        review_failure 'the new declaration has no matching sealed review'
    template_pin=sha256:${declared#*:}
fi
# The module and what it promises, for the part that writes the model.
cp "$tmp/original/$file" "$tmp/module"
[ ! -f "$tmp/original/$promises" ] ||
    { printf '\n#spec %s\n' "$module"; cat "$tmp/original/$promises"; } >> "$tmp/module"

# What the final check runs apart from every input of the learned function.
work=run
[ -z "$compare" ] || work=compare
[ -z "$examples" ] || work=rows
limit=''
if [ "$family" = general ]; then
    work=rows
    [ -z "$compare" ] || work=both
    limit=$error
fi

# Write one choice into a package. Compile it with contract checks and run
# every input. A failed package test can also eliminate a choice.
attempt() {
    if [ "$family" = general ]; then
        first=$((2 + ($1 - 1) * size))
        sed -n "$first,$((first + outputs - 1))p" "$tmp/learned" > "$tmp/model"
        sed -n "$((first + outputs))p" "$tmp/learned" > "$tmp/fragment"
    else
        sed 1q "$tmp/learned" > "$tmp/model"
        sed 1d "$tmp/learned" > "$tmp/fragment"
    fi
    stage=$(mktemp -d "$parent/.makoto-learn.XXXXXXXX")
    cp -R "$tmp/original/." "$stage/"
    "$built/link" write "$teacher" "$target" "$tmp/model" $limits < "$tmp/module" > "$stage/$file"
    "$tools/makoto-package" lock "$stage" > "$tmp/lock"
    "$tools/makoto-package" locked "$stage" "$tmp/lock" > "$tmp/finished"
    review_candidate
    "$built/link" check "$teacher" "$target" "$built/exam-input" $limits < "$tmp/finished" > "$tmp/exam.in"
    "$tools/makoto-checked" < "$tmp/exam.in" > "$tmp/exam.c"
    compile "$tmp/exam.c" -o "$tmp/exam"
    status=0
    "$tmp/exam" $work $limit < "$tmp/lines" > "$tmp/check" 2> "$tmp/reason" || status=$?
    if passed; then package_tests; fi
}
passed() { [ "$status" -eq 0 ] && grep -q '^"check":{"inputs":[0-9]*,"contract":true,' "$tmp/check"; }
choice=1
attempt 1
while ! passed && [ "$choice" -lt "$choices" ]; do
    rm -rf "$stage"
    stage=''
    choice=$((choice + 1))
    attempt "$choice"
done
if ! passed; then
    cat "$tmp/reason" >&2
    if [ "$status" -ne 1 ]; then
        echo "learn: the learned function breaks the contract of $target" >&2
    fi
    [ "$family" != general ] || refuse "no package was written. None of the $choices best models passed the final check. Allow more samples or probes, or try another --architecture"
    refuse "no package was written. Allow more probes, or the function may not have $shape"
fi
{
    printf '{"schema":"makoto-%s/1",' "$family"
    [ -n "$examples" ] || printf '"teacher":"%s",' "$teacher"
    printf '"target":"%s",' "$target"
    if [ "$family" = general ]; then
        printf '"specification":"%s","choice":%s,"choices":%s,' "$specification" "$choice" "$choices"
    fi
    tr -d '\n' < "$tmp/fragment"
    if [ "$family" = general ]; then
        printf ','
        tr -d '\n' < "$tmp/observed"
        [ -z "$examples" ] || tr -d '\n' < "$tmp/table"
        tr -d '\n' < "$tmp/pins"
    fi
    printf ','
    tr -d '\n' < "$tmp/check"
    review_fields
    printf '}\n'
} > "$stage/learn.json"
publish
inputs=$(sed -n 's/.*"check":{"inputs":\([0-9]*\).*/\1/p' "$out/learn.json")
if [ "$family" = general ]; then
    used=$(sed -n 's/.*"fit":{"inputs":\([0-9]*\),.*/\1/p' "$out/learn.json")
    exact=$(sed -n 's/.*"fit":{"inputs":[0-9]*,"exact":\([0-9]*\),.*/\1/p' "$out/learn.json")
    worst=$(sed -n 's/.*"fit":{[^}]*"max_error":\([0-9]*\).*/\1/p' "$out/learn.json")
    how='all of them'
    [ "$exact" = "$used" ] || how="$exact of them and at most $worst away on the others"
    echo "Learned $target from $used observations. It is right on $how. It keeps its contract on all $inputs inputs."
elif [ -n "$examples" ]; then
    rows=$(sed -n 's/.*"examples":{"rows":\([0-9]*\).*/\1/p' "$out/learn.json")
    echo "Learned $target from a table. It matches all $rows examples. Other inputs are a guess."
else
    used=$(sed -n 's/.*"used":\([0-9]*\).*/\1/p' "$out/learn.json")
    echo "Learned $target from $used calls. It keeps its contract on all $inputs inputs."
fi
