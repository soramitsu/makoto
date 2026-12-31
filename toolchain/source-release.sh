#!/bin/sh
# Build or check an unsigned package. The caller supplies every trusted
# pin separately. Only compile translations regenerated from source.
set -eu
usage() {
    echo 'usage: sh toolchain/source-release.sh (build|verify) PACKAGE PIN BUNDLE [--payload | --payload-v2 | --library [--selections] | --groups SOURCE_LOCK [--trace-first] [--identity [EXPECTED_ID]]] [--checked] [--link-name NAME]' >&2
    exit 2
}
[ "$#" -ge 4 ] || usage
operation=$1
pkg=$2
pin=$3
bundle=$4
shift 4
groups=
identity=false
expected=
artifact=program
profile=source-evidence-v1
trace=false
selections=false
if [ "${1:-}" = --groups ]; then
    [ "$#" -ge 2 ] && [ -n "$2" ] || usage
    groups=$2
    profile=verify-groups-v1
    shift 2
    if [ "${1:-}" = --trace-first ]; then
        [ "$operation" = build ] || usage
        trace=true
        shift
    fi
    if [ "${1:-}" = --identity ]; then
        identity=true
        shift
        if [ "$operation" = verify ]; then
            [ "$#" -ge 1 ] || usage
            expected=$1
            [ "${#expected}" = 71 ] && [ "${expected#sha256:}" != "$expected" ] || usage
            shift
        fi
    fi
elif [ "${1:-}" = --payload ] || [ "${1:-}" = --payload-v2 ]; then
    if [ "$1" = --payload ]; then
        profile=source-payload-v1
    else
        profile=source-payload-v2
    fi
    shift
elif [ "${1:-}" = --library ]; then
    artifact=library.c
    profile=source-library-evidence-v1
    shift
    if [ "${1:-}" = --selections ]; then
        selections=true
        shift
    fi
fi
action=build
if [ "${1:-}" = --checked ]; then
    action=build-checked
    shift
fi
# Some linkers include the output basename in the final image. Take it
# from the caller, never from the supplied bundle or the source pin.
link_name=program
if [ "$#" != 0 ]; then
    [ "$artifact" = program ] && [ "$#" = 2 ] && [ "$1" = --link-name ] || usage
    case "$2" in ''|.|..|*/*) usage ;; esac
    link_name=$2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
bin=${BIN:-$here/../target/toolchain}
driver=$bin/makoto-package
derive=$bin/makoto-derive
[ -n "$pkg" ] && [ -n "$pin" ] && [ -n "$bundle" ] || usage
case "$bundle" in -*) bundle=./$bundle ;; esac
while [ "$bundle" != / ] && [ "${bundle%/}" != "$bundle" ]; do bundle=${bundle%/}; done

fail() {
    echo "$1" >&2
    exit 1
}

fresh_destination() {
    if [ -e "$bundle" ] || [ -L "$bundle" ]; then
        fail "Output already exists at $bundle"
    fi
}

# The output parent and sources must remain under the caller's control.
# Keep partial files private and publish only after every command succeeds.
umask 077
case "$operation" in
    build)
        fresh_destination
        work=$(mktemp -d "$bundle.build.XXXXXXXX")
        ;;
    verify)
        [ -d "$bundle" ] && [ ! -L "$bundle" ] || fail "Expected a bundle directory at $bundle"
        for item in source.proof "$artifact"; do
            file=$bundle/$item
            [ -f "$file" ] && [ ! -L "$file" ] && [ -s "$file" ] || fail "Invalid bundle file $file"
        done
        if [ "$artifact" = program ]; then
            [ -x "$bundle/program" ] || fail "Program is not executable at $bundle/program"
        fi
        work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-source-check.XXXXXXXX")
        ;;
    *) usage ;;
esac
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

# Use the same external pins through issuance, replay and locked build.
# A grouped inventory commits to source bytes and statement boundaries.
# Its separate lock is needed to authenticate the resolver log as well.
[ -f "$pin" ] && [ ! -L "$pin" ] || fail "Expected a regular source pin at $pin"
cp "$pin" "$work/pin"
pin=$work/pin
if [ -n "$groups" ]; then
    [ -f "$groups" ] && [ ! -L "$groups" ] || fail "Expected a regular source lock at $groups"
    cp "$groups" "$work/source.lock"
elif [ "$selections" = true ]; then
    "$derive" selection-lock-v1 "$pin" > "$work/source.lock"
    profile=source-selected-v1
else
    kind=binary
    if [ "$artifact" = library.c ]; then kind=library; fi
    if [ "$profile" = source-payload-v1 ]; then kind=payload; fi
    if [ "$profile" = source-payload-v2 ]; then kind=payload-v2; fi
    "$derive" evidence-lock-v1 "$kind" "$pin" > "$work/source.lock"
fi
if [ "$operation" = build ]; then
    mkdir "$work/bundle"
    proof=$work/bundle/source.proof
    if [ -n "$groups" ]; then
        "$derive" export-groups-v1 "$pkg" "$work/source.lock" "$pin" "$work/claims"
        set --
        if [ "$trace" = true ]; then set -- --trace-first; fi
        "$bin/makoto-reissue" issue-groups-v1 "$work/source.lock" "$pin" "$work/claims" "$@" > "$proof"
    elif [ "$selections" = true ]; then
        "$derive" issue-selected-v1 "$pkg" "$pin" > "$proof"
    elif [ "$profile" = source-payload-v1 ] || [ "$profile" = source-payload-v2 ]; then
        "$derive" "issue-${profile#source-}" "$pkg" "$pin" > "$proof"
    elif [ "$artifact" = library.c ]; then
        "$derive" library-inventory-v1 "$pkg" "$pin" > "$work/claims"
        "$bin/makoto-reissue" issue-library-v1 "$pin" "$work/claims" > "$proof"
    else
        "$driver" locked "$pkg" "$work/source.lock" > "$work/input"
        "$derive" inventory-full "$work/input" > "$work/claims"
        "$bin/makoto-reissue" issue-v1 "$pin" "$work/claims" > "$proof"
    fi
else
    proof=$bundle/source.proof
fi

# Re-resolve and regenerate all statements independently of issuance.
# Replay the serialized witnesses before emitting C from the same input.
if [ -n "$groups" ]; then
    set -- "$work/source.lock" "$pin"
else
    set -- "$pin"
fi
"$derive" "$profile" "$pkg" "$@" "$proof" "--$action" > "$work/program.c"
[ -s "$work/program.c" ] || fail 'Empty verified translation.'
"$driver" "$action-locked" "$pkg" "$work/source.lock" > "$work/locked.c"
cmp -s "$work/program.c" "$work/locked.c" || fail 'Verified and locked translations differ.'
# Libraries carry the complete translation for a downstream host.
# Never pass C from an incoming bundle to the host compiler.
output=$work/program.c
if [ "$artifact" = program ]; then
    mkdir "$work/link"
    output=$work/link/$link_name
    "${CC:-cc}" -std=c11 -Werror=return-type -O2 "$work/program.c" -o "$output"
    [ -f "$output" ] && [ ! -L "$output" ] && [ -s "$output" ] &&
        [ -x "$output" ] || fail 'Host compiler did not produce an executable.'
fi
if [ "$operation" = verify ]; then
    if [ "$artifact" = library.c ]; then
        cmp -s "$output" "$bundle/library.c" || fail 'Rebuilt library translation differs from supplied C.'
    else
        # Never run the supplied program, even when all proofs check.
        cmp -s "$output" "$bundle/program" || fail 'Rebuilt executable differs from supplied program.'
    fi
fi

# A caller may pin the exact issued evidence as well as the rebuilt
# bytes. The identity never substitutes for replay or supplies inputs.
if [ "$identity" = true ]; then
    set -- "$action" "$link_name" "$work/source.lock" "$pin" "$proof" "$work/program.c" "$output"
    if [ "$operation" = verify ]; then set -- "$@" "$expected"; fi
    id=$("$bin/makoto-release-id" "$@") || fail 'Grouped release identity check failed.'
    case "$id" in sha256:*) ;; *) fail 'Invalid release identity.' ;; esac
    case "${id#sha256:}" in *[!0-9a-f]*) fail 'Invalid release identity.' ;; esac
    [ "${#id}" = 71 ] || fail 'Invalid release identity.'
    [ "$operation" = build ] || [ "$id" = "$expected" ] || fail 'Release identity differs.'
fi
if [ "$operation" = build ]; then
    mv "$output" "$work/bundle/$artifact"
    fresh_destination
    mv "$work/bundle" "$bundle"
fi
if [ "$identity" = true ]; then
    printf '%s\n' "$id"
elif [ "$operation" = build ]; then
    echo "Built unsigned $profile bundle at $bundle"
elif [ "$artifact" = library.c ]; then
    echo 'Replayed source evidence and matched the locked library translation.'
else
    echo 'Replayed source evidence and matched the locked translation and executable.'
fi
