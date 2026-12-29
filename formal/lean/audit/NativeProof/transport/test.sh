#!/usr/bin/env bash
# Check the exact packed byte order and the three independent payload lifts.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
history=
if (( $# )); then
    if (( $# != 2 )) || [[ $1 != --history ]]; then
        echo "usage: $0 [--history DIR]" >&2
        exit 2
    fi
    history=$(CDPATH='' cd "$2" && pwd -P)
fi
tmp=$(mktemp -d "${TMPDIR:-/tmp}/transport-test.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' INT TERM HUP
if [[ -z ${OBSERVER_LOGS:-} ]]; then
    cp -R "$here/transport/Kamotsu.toml" "$here/transport/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    export OBSERVER_LOGS="$tmp/target/debug/observer_logs"
fi

sample() {
    mkdir "$tmp/$1"
    cd "$tmp/$1"
    for layout in System Reuse Fresh; do
        for key in arenaLog searchLog replyLog sharedBytes lookupBytes lines submissions; do
            printf 'A\r\n\000\377\rB\n\000' > "$layout.$key"
        done
    done
    printf 4096 > Reuse.base
}

reject() {
    if bash "$here/transport.sh" "$@" > trace 2> diagnostic; then
        echo "Unexpectedly accepted changed fixture in $PWD" >&2
        exit 1
    fi
    grep -Fq 'missing or invalid process snapshot' diagnostic
}

sample valid
bash "$here/transport.sh" > modules
[[ $(sort -u modules | wc -l) -eq 25 ]] || exit 1
for layout in System Reuse Fresh; do
    for key in arenaLog searchLog replyLog sharedBytes lookupBytes; do
        case $key in
            sharedBytes|lookupBytes) module=Wire ;;
            *) module=Streams ;;
        esac
        grep -F -A4 "def $key : List Nat := [" "$layout$module.evidence" > actual
        printf 'def %s : List Nat := [\n    0x10a0d41,\n    0x10dff00,\n    0x10a42,\n    0x100]\n' "$key" > wanted
        cmp wanted actual
    done
    if [[ "$layout" = Reuse ]]; then
        operations=13046 address='some 4096'
    else
        operations=13045 address=none
    fi
    grep -Fq "callsRead.length = $operations " "${layout}Submissions.evidence"
    grep -Fxq "def arenaBase : Option Nat := $address" "${layout}Streams.evidence"
done
sample unaligned
printf 4097 > Reuse.base
reject
sample missing
mv System.sharedBytes withheld
reject
sample empty
: > Fresh.submissions
reject
echo 'Checked 25 module names, all 15 packed logs and three refused inputs.'

if [[ -n $history ]]; then
    mkdir "$tmp/owners"
    cd "$tmp/owners"
    cp "$history/table_cases.json" "$history/payload_owners.json" .
    bash "$here/transport.sh" --payload > modules
    # These digests were measured from the original independent generator.
    shasum -a 256 -c - <<'HASH'
19f56414c929699e66ae828401550fb89beb0bacdd5f13b918fef791abd0a54b  PayloadFixture.evidence
5738ae05e9b74394c108a1729686378e19025ffd51fe88df270f05e8fd6bd8e9  PayloadReplay.evidence
0f28b4aa4ebd2a31aba19de70234cf09f170d9fbd90308c646f88db26d4d8602  PayloadLedger.evidence
HASH
    for module in PayloadFixture PayloadReplay PayloadLedger; do
        if [[ -f $history/$module.lean ]]; then
            {
                printf 'import Makoto.V2\nimport Makoto.Proof.Seq\nimport audit.NativeProof.AxiomCheck\n\n'
                cat "$module.evidence"
            } > generated.lean
            cmp "$history/$module.lean" generated.lean
        fi
    done
    for change in '.calls[0].key = 0' '.calls[1].error = 1' '.calls[0].storage += [0]' \
                  '.calls[2].buckets[0][0] += [2]' '.cleanup |= .[:-1]' '.payload_cleanup |= .[:-1]'; do
        cd "$(mktemp -d "$tmp/edit.XXXXXXXX")"
        cp "$history/table_cases.json" .
        jq "$change" "$history/payload_owners.json" > payload_owners.json
        reject --payload
    done
    cd "$(mktemp -d "$tmp/edit.XXXXXXXX")"
    cp "$history/payload_owners.json" .
    jq '.[0].key = [256]' "$history/table_cases.json" > table_cases.json
    reject --payload
    echo 'Refused seven malformed payload captures.'
fi
