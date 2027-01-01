#!/bin/sh
# Compare the proof goals of the exported configuration reader with the study.
#   check.sh compare PROOFS REPORT
#   check.sh prove KAMOTSU PROOFS [NEW_DIRECTORY]
# `compare` reads a coverage report of iroha_config_base. The source tree and
# the ordered identities, classes and digests of its goals must be those of
# expected.json, and every goal must be replayed. `prove` first exports the
# package at the pins of revisions.json, measures the report and then changes
# single expressions of the TOML reader: each change must reopen exactly the
# goals of controls.tsv. NEW_DIRECTORY keeps the sources and coverage.json.
# PROOFS is the program of ../proofs.sh. PYTHON runs the exporter.
set -eu
export LC_ALL=C
usage() { echo "usage: check.sh compare PROOFS REPORT | prove KAMOTSU PROOFS [NEW_DIRECTORY]" >&2; exit 2; }
absolute() { case $1 in /*) echo "$1" ;; *) echo "$PWD/$1" ;; esac; }
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
name=iroha_config_base
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-configuration.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

expected() { "$proofs" member "$here/expected.json" "$1"; }

compare() {
    "$proofs" goals "$1" "$name" makoto-linear/4 > "$tmp/goals"
    # The digest covers a JSON array of [identity, class, digest] without spaces.
    ordered=$(tail -n +2 "$tmp/goals" | awk -F '\t' '
        BEGIN { printf "[" }
        { if (NR > 1) printf ","; printf "[\"%s\",\"%s\",\"%s\"]", $1, $2, $3 }
        END { printf "]" }' | shasum -a 256)
    total=$(($(wc -l < "$tmp/goals") - 1))
    if [ "$(head -n 1 "$tmp/goals")" != "$(expected source_tree)" ] || [ "$total" != "$(expected total)" ] ||
        [ "${ordered%% *}" != "$(expected ordered_goals_sha256)" ]; then
        echo "check.sh: other sources or goals than in expected.json" >&2
        exit 1
    fi
    if awk -F '\t' '$4 == "open" { print "  " $1; n++ } END { exit !n }' "$tmp/goals" > "$tmp/open"; then
        echo "check.sh: open goals" >&2
        cat "$tmp/open" >&2
        exit 1
    fi
    echo "All $total goals of $name are replayed, in the order of the study."
}

case ${1:-} in
    compare)
        [ "$#" = 3 ] || usage
        proofs=$(absolute "$2")
        compare "$3"
        ;;
    prove)
        if [ "$#" != 3 ] && [ "$#" != 4 ]; then usage; fi
        tool=$(absolute "$2")
        proofs=$(absolute "$3")
        export=$tmp/packages
        [ "$#" = 3 ] || export=$(absolute "$4")
        . "$here/../prover.sh"
        "${PYTHON:-python3}" -B "$here/../../checkout.py" --export-services "$name" "$export" > "$tmp/exported"
        # The digest of each package after its patch, or as it was pinned
        for package in iroha_config_base norito sha2 simdutf8 toml; do
            digest=$("$proofs" member "$here/revisions.json" "$package" after 2> /dev/null ||
                "$proofs" member "$here/revisions.json" "$package" sha256)
            echo "$package $digest exported"
        done > "$tmp/pinned"
        sort "$tmp/exported" | diff "$tmp/pinned" - >&2 || { echo "check.sh: other packages than in revisions.json" >&2; exit 1; }
        (cd "$export" && isolated "$tool" --package "$name" proof-coverage --report "$export/coverage.json")
        compare "$export/coverage.json"
        sh "$here/../controls.sh" "$tool" "$proofs" "$export/$name" "$export/coverage.json" "$here/controls.tsv"
        # New examples stay out of the pinned goals. This probe has more than two
        # components in all four calls to array().
        copy_packages "$export" "$tmp/work"
        reader=$tmp/work/toml/src/toml_reader.mkt
        { echo; cat "$here/deep_keys.mkt"; } >> "$reader"
        deep=toml_reader::shared_deep_prefixes
        prove "$tmp/work/$name" "$deep" "$tmp/deep"
        "$proofs" outcome --rows "$tmp/deep" "$deep" "$status" "$tmp/deep" - -
        [ "$(grep -c '"kind":"obligation"' "$tmp/deep")" = 4 ] || { echo "check.sh: other goals in the probe" >&2; exit 1; }
        cp "$reader" "$tmp/original"
        "$proofs" edit "$tmp/original" shared_deep_prefixes 'assert duplicate == None;' 'assert duplicate != None;' > "$reader"
        prove "$tmp/work/$name" "$deep" "$tmp/changed"
        "$proofs" outcome --rows "$tmp/deep" "$deep" "$status" "$tmp/changed" - s11.assert.1
        echo "All four deep inline key assertions passed. The false duplicate claim was refused."
        ;;
    *) usage ;;
esac
