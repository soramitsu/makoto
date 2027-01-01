#!/bin/sh
# Check `kamotsu compat` against stored answers.
#   dr_compat_check.sh [COMPILER [CASE-PREFIX ...]]   (default target/toolchain/makoto-seed)
# PROGRAMS may name a directory that toolchain/driver/build.sh made. JOBS
# cases run at once (default 2), each for at most LIMIT seconds (default 600).
#
# dr_compat_cases.tar.gz has the versions of each package below cases/pairs
# and cases/pin, programs that use them below cases/clients, and in cases/answers the exit status, the output and the
# errors of the Rust program of revision 48cecfbf. cases/commands has a line
# for each: the name, `search` or `none` for KAMOTSU_COMPAT_NO_SEARCH, and
# the arguments. The digests of a certificate, of a baseline and of a proof
# depend on the build of the toolchain, so this script writes X for them. It
# checks that the name of each new certificate is the digest of its bytes.
# cases/records has the certificates, and one digest of what all their proofs
# say. After `invalid native evidence` the Rust program adds the words of its
# JSON library; the stored answers end before them. The certificates of cases/forged are made
# here from new ones, with one change each. cases/unit has the Core of small
# programs and in `values` what dr_compat_unit_values.mkt asks of them. These
# programs and the expected values are those of the Rust tests.
set -eu
export LC_ALL=C
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
cd "$root"
compiler=target/toolchain/makoto-seed
if [ "$#" -gt 0 ]; then compiler=$1; shift; fi
here=$root/toolchain/driver
tmp=$(mktemp -d "${TMPDIR:-/tmp}/compat-check.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'chmod -R u+w "$tmp"; rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "dr_compat_check.sh: $*" >&2; exit 1; }
sha() { if command -v sha256sum > /dev/null 2>&1; then sha256sum; else shasum -a 256; fi | cut -c1-64; }

programs=${PROGRAMS:-}
if [ -z "$programs" ]; then
    programs=$tmp/programs
    # kamotsu refuses to work when one of the programs that it starts is missing.
    sh toolchain/driver/build.sh "$compiler" "$programs" proof-stage core-emit-c core-emit-metal core-run core-tests makoto-lint compat-stage learn-minimize kamotsu
fi
kamotsu=$(CDPATH='' cd "$programs/bin" && pwd -P)/kamotsu
[ -x "$kamotsu" ] || fail "no program in $programs"

gzip -dc "$here/dr_compat_cases.tar.gz" | (cd "$tmp" && tar xf -)
cases=$tmp/cases
mkdir "$tmp/cache" "$cases/x" "$cases/x/my" "$cases/forge"
export XDG_CACHE_HOME="$tmp/cache" KAMOTSU_EVIDENCE_CACHE=off
unset KAMOTSU_COMPAT_NO_SEARCH

# What does not depend on the build and on this directory.
plain() {
    sed -e "s#$cases/#C/#g" \
        -e 's/"certificate":"sha256:[0-9a-f]*"/"certificate":"X"/g' -e 's/"baseline":"sha256:[0-9a-f]*"/"baseline":"X"/g' \
        -e 's/^\(certified [a-z]*\) sha256:[0-9a-f]\{64\}$/\1 X/' \
        -e 's#\(/forge/[a-z0-9-]*/[0-9a-f]*/[0-9a-f]*\)/[0-9a-f]\{64\}#\1/ID#g' -e 's#/evidence/[0-9a-f]\{64\}#/evidence/ID#g' \
        -e 's#\(digest certs/[0-9a-f]*/[0-9a-f]*\)/[0-9a-f]\{64\}#\1/ID#g' "$1"
}
# record FILE: the certificate and the digest of its proofs. The baseline, the
# bases and the names of the proofs depend on the build.
record() {
    sed -e 's/"build":"sha256:[0-9a-f]*"/"build":X/g' -e 's/"baseline":"sha256:[0-9a-f]*"/"baseline":X/' -e 's/,"sha256:[0-9a-f]*"\]/,X]/g' \
        -e ':base' -e 's/\("bases":{[^}]*\)"sha256:[0-9a-f]*"/\1X/' -e 'tbase' "$1" | tr -d '\n'
    echo
    echo "proofs $(find "${1%/record.json}/evidence" -type f -exec awk '{ sub(/"base":"sha256:[0-9a-f]*"/, "\"base\":X"); print }' {} + | sort | sha)"
}

identity() { { printf 'makoto.source.v1\000["makoto.compat-certificate.v1",'; cat "$1"; printf ']'; } | sha; }

# answer NAME SEARCH ARGUMENT ...
answer() {
    name=$1 search=$2
    shift 2
    dir=$cases/x/my/$name
    mkdir "$dir" "$dir/w" "$dir/w/empty"
    # What is there before the command.
    case $name in
        package-absent) ;;
        package-* | default-*) cp -R "$cases/pairs/st00/old" "$dir/w/ctrl" ;;
        dir-file) : > "$dir/w/certs" ;;
        dir-readonly) mkdir -m 555 "$dir/w/certs" ;;
        held-*) held "$name" "$dir/w/certs" ;;
    esac
    status=0
    (
        cd "$dir/w"
        if [ "$search" = none ]; then export KAMOTSU_COMPAT_NO_SEARCH=1; fi
        exec perl -e 'alarm shift; exec @ARGV' "${LIMIT:-600}" "$kamotsu" "$@"
    ) > "$dir/raw.out" 2> "$dir/raw.err" || status=$?
    echo "$status" > "$dir/status"
    plain "$dir/raw.out" > "$dir/out"
    plain "$dir/raw.err" > "$dir/err"
    # The help after a wrong call is not a part of this command.
    if [ "$status" = 2 ]; then sed 1q "$dir/err" > "$dir/first"; mv "$dir/first" "$dir/err"; fi
    same=1
    for file in status out err; do
        cmp -s "$cases/answers/$name/$file" "$dir/$file" && continue
        same=0
        echo "$name: another $file"
        diff "$cases/answers/$name/$file" "$dir/$file" | cut -c1-600 || true
    done
    if [ -f "$cases/records/$name" ]; then
        found=$(find "$dir/w/certs" -name record.json)
        if [ -f "$found" ]; then record "$found" > "$dir/record"; else echo "no certificate" > "$dir/record"; fi
        if ! cmp -s "$cases/records/$name" "$dir/record"; then
            same=0
            echo "$name: another certificate"
            diff "$cases/records/$name" "$dir/record" | cut -c1-600 || true
        fi
    fi
    found=$(find "$dir/w/certs" -name record.json 2> /dev/null || true)
    case $name in held-*) found= ;; esac
    if [ -f "$found" ]; then
        named=${found%/record.json}
        named=${named##*/}
        if [ "$(identity "$found")" != "$named" ] || ! grep -q "sha256:$named" "$dir/raw.out"; then
            same=0
            echo "$name: the certificate has another name"
        fi
    fi
    if [ "$same" = 0 ]; then
        echo "$name" >> "$tmp/other"
        return 0
    fi
    echo "$name" >> "$tmp/equal"
    # Later parts need the status and the certificate, and the labels two of
    # the changed certificates.
    rm -rf "$dir"/raw.* "$dir/out" "$dir/err" "$dir/record" "$dir/w/empty" "$dir/w/ctrl"
    case $name in
        forge-aux-narrowed-3 | forge-floor) ;;
        forge-*) rm -rf "$cases/forge/${name#forge-}" ;;
    esac
}
: > "$tmp/equal"
: > "$tmp/other"
wanted() {
    [ -n "$prefixes" ] || return 0
    for prefix in $prefixes; do case $1 in "$prefix"*) return 0 ;; esac; done
    return 1
}
prefixes=$*
# run FILE: the cases of a list, one after the other in each of JOBS lanes.
run() {
    lane=0
    pids=
    while [ "$lane" -lt "${JOBS:-2}" ]; do
        (
            count=0
            while read -r line; do
                # shellcheck disable=SC2086
                set -- $line
                wanted "$1" || continue
                count=$((count + 1))
                [ $((count % ${JOBS:-2})) = "$lane" ] || continue
                answer "$@" < /dev/null
            done < "$1"
        ) &
        pids="$pids $!"
        lane=$((lane + 1))
    done
    for pid in $pids; do wait "$pid"; done
}
if [ "$(id -u)" = 0 ]; then
    echo "dir-readonly: not run, because root may write there"
    sed -i.all '/^dir-readonly /d' "$cases/commands"
fi
run "$cases/commands"
# Every certificate replays.
if wanted replay; then
    for path in "$cases"/records/compat-*; do
        name=${path##*/compat-}
        [ -d "$cases/x/my/compat-$name" ] || continue
        found=$(find "$cases/x/my/compat-$name/w/certs" -name record.json 2> /dev/null || true)
        [ -f "$found" ] || continue
        echo "replay-$name search --message-format json compat --from ../../../../pairs/$name/old --to ../../../../pairs/$name/new --replay ../../../../${found#"$cases/"}"
    done > "$tmp/replays"
    all=$prefixes prefixes=
    run "$tmp/replays"
    prefixes=$all
fi

# A certificate of pinned packages, with the versions of a dependency.
if wanted pinreplay; then
    found=$(find "$cases/x/my/pinb-b1/w/certs" -name record.json 2> /dev/null || true)
    [ -f "$found" ] || fail "no certificate of pinb-b1"
    while read -r name to; do
        echo "pinreplay-$name search --message-format json compat --from ../../../../pin/b0 --to ../../../../pin/$to --replay ../../../../${found#"$cases/"}"
    done > "$tmp/pinned" << END
same b1
moved b2
tree btree/util
back b0
END
    all=$prefixes prefixes=
    run "$tmp/pinned"
    prefixes=$all
fi

# A certificate with its two versions in the other order, and one whose NEW
# has lost a type.
if wanted turned; then
    found=$(find "$cases/x/my/compat-rt0/w/certs" -name record.json 2> /dev/null || true)
    [ -f "$found" ] || fail "no certificate of rt0"
    while read -r name from to; do
        echo "turned-$name search --message-format json compat --from ../../../../pairs/$from --to ../../../../pairs/$to --replay ../../../../${found#"$cases/"}"
    done > "$tmp/turned" << END
back rt0/new rt0/old
removed rt0/old rt1/new
END
    all=$prefixes prefixes=
    run "$tmp/turned"
    prefixes=$all
fi

# ---- Certificates with one change ----
# cases/changes has more of them: the name, the case and what sed does.
# certificate CASE: the directory of the certificate that this case wrote.
certificate() {
    path=$(find "$cases/x/my/compat-$1/w/certs" -name record.json 2> /dev/null || true)
    [ -f "$path" ] || fail "no certificate of $1"
    echo "${path%/record.json}"
}
# held NAME DIRECTORY: a certificate of the same pair is there already, and some have a change.
held() {
    from=$(certificate "${1##*-}")
    new=${from%/*}
    old=${new%/*}
    made=$2/${old##*/}/${new##*/}/${from##*/}
    mkdir -p "${made%/*}"
    cp -R "$from" "$made"
    case $1 in
        held-record-*) printf ' ' >> "$made/record.json" ;;
        held-more-*) : > "$made/zz" ;;
        held-less-*) rm "$made/evidence/$(first)" ;;
    esac
}
# first: the proof of one goal of pickgreen.
first() { sed 's/.*\["new","api::@example2#d.example.1","[^"]*","sha256:\([0-9a-f]*\)"\].*/\1/' "$made/record.json"; }
if wanted held; then
    for name in same-pickgreen record-pickgreen more-pickgreen less-pickgreen same-st00 record-st00 more-st00; do
        echo "held-$name search --message-format json compat --from ../../../../pairs/${name#*-}/old --to ../../../../pairs/${name#*-}/new --cert-dir certs"
    done > "$tmp/held"
    all=$prefixes prefixes=
    run "$tmp/held"
    prefixes=$all
fi
# copy NAME CASE: a new copy, in $made.
copy() {
    from=$(certificate "$2")
    new=${from%/*}
    old=${new%/*}
    made=$cases/forge/$1/${old##*/}/${new##*/}/${from##*/}
    mkdir -p "${made%/*}"
    cp -R "$from" "$made"
}
# changed NAME CASE SED: change the record and give the directory its new name.
changed() {
    copy "$1" "$2"
    sed "$3" "$made/record.json" | tr -d '\n' > "$made/new"
    if cmp -s "$made/new" "$made/record.json"; then fail "$1 changes nothing"; fi
    mv "$made/new" "$made/record.json"
    named=${made%/*}/$(identity "$made/record.json")
    mv "$made" "$named"
    made=$named
}
# Leave no evidence that the record does not name.
pruned() {
    for object in "$made"/evidence/*; do
        [ -f "$object" ] || continue
        grep -q "sha256:${object##*/}" "$made/record.json" || rm "$object"
    done
}
# told NAME CASE [PATH]: replay it and compare the answer.
told() {
    path=${3:-$made/record.json}
    echo "forge-$1 search --message-format json compat --from ../../../../pairs/$2/old --to ../../../../pairs/$2/new --replay ../../../../${path#"$cases/"}" >> "$tmp/forged"
}
zero=sha256:0000000000000000000000000000000000000000000000000000000000000000
: > "$tmp/forged"
if wanted forge; then
    one='\[[^]]*\]'
    while read -r name case expression; do
        changed "$name" "$case" "$expression"
        told "$name" "$case"
    done << END
drop-first pickgreen s/"goals":\[$one,/"goals":[/
drop-last pickgreen s/,$one\],"narrowed"/],"narrowed"/
duplicate pickgreen s/"goals":\[\($one\),/"goals":[\1,\1,/
swap-two pickgreen s/"goals":\[\($one\),\($one\),/"goals":[\2,\1,/
other-phase pickgreen s/"goals":\[\["old"/"goals":[["other"/
flip-pickgreen pickgreen s/"verdict":"compatible"/"verdict":"incompatible"/
flip-pickred pickred s/"verdict":"incompatible"/"verdict":"compatible"/
flip-st00 st00 s/"verdict":"incompatible"/"verdict":"compatible"/
checker pickgreen s,kamotsu-r15/1,kamotsu-r15/2,
schema pickgreen s/compat-certificate.v1/compat-certificate.v2/
from pickgreen s/"from":{.*},"goals"/"from":"$zero","goals"/
to pickgreen s/"to":{.*},"toolchain"/"to":"$zero","toolchain"/
baseline pickgreen s/"baseline":"sha256:[0-9a-f]*"/"baseline":"$zero"/
build pickgreen s/"build":"sha256:[0-9a-f]*"/"build":"$zero"/
makoto pickgreen s/"makoto":"[^"]*"/"makoto":"9.9.9"/
added pickgreen s/"added_modules":\[\]/"added_modules":["extra"]/
narrowed-gone pickgreen s/"narrowed":\[[^]]*\]/"narrowed":[]/
narrowed-more pickgreen s/"narrowed":\["\([^"]*\)"\]/"narrowed":["\1","sample\/api::zz"]/
narrowed-twice pickgreen s/"narrowed":\["\([^"]*\)"\]/"narrowed":["\1","\1"]/
verdict-word pickgreen s/"verdict":"compatible"/"verdict":"maybe"/
less-verdict pickgreen s/,"verdict":"compatible"//
type-verdict pickgreen s/"verdict":"compatible"/"verdict":3/
null-verdict pickgreen s/"verdict":"compatible"/"verdict":null/
less-goals pickgreen s/"goals":\[.*\]\],//
type-goals pickgreen s/"goals":\[.*\]\],/"goals":3,/
more-field pickgreen s/}\$/,"zz":1}/
bases pickgreen s/"bases":{"comparison":"sha256:[0-9a-f]*"/"bases":{"comparison":"$zero"/
swap-object-old pickgreen s/"goals":\[\(\[[^]]*,\)"sha256:[0-9a-f]*"\],\(\[[^]]*,\)\("sha256:[0-9a-f]*"\)\]/"goals":[\1\3],\2\3]/
bad-digest pickgreen s/"baseline":"sha256:[0-9a-f]*"/"baseline":"sha256:AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"/
break-item st00 s/"item":"[^"]*"/"item":"other"/
break-rule st00 s/"rule":"[^"]*"/"rule":"other"/
break-null st00 s/"break":{[^}]*}/"break":null/
break-less st00 s/"new":"[^"]*",//
red-goal pickred s/"goal":"[^"]*"/"goal":"$zero"/
red-item pickred s/"item":"[^"]*"/"item":"other"/
red-null pickred s/"break":{[^}]*}/"break":null/
END
    while read -r name case expression; do
        changed "$name" "$case" "$expression"
        pruned
        told "$name" "$case"
    done < "$cases/changes"
    # The bytes of a record without its new name, and files around it.
    copy space pickgreen
    sed 's/,"baseline"/, "baseline"/' "$made/record.json" | tr -d '\n' > "$made/new" && mv "$made/new" "$made/record.json"; told space pickgreen
    copy newline pickgreen; echo >> "$made/record.json"; told newline pickgreen
    copy empty pickgreen; : > "$made/record.json"; told empty pickgreen
    copy array pickgreen
    { printf '['; cat "$made/record.json"; printf ']'; } > "$made/new" && mv "$made/new" "$made/record.json"; told array pickgreen
    copy twice-key pickgreen
    sed 's/}$/,"verdict":"compatible"}/' "$made/record.json" | tr -d '\n' > "$made/new" && mv "$made/new" "$made/record.json"; told twice-key pickgreen
    copy order pickgreen
    sed 's/^{\(.*\),\("verdict":"[a-z]*"\)}$/{\2,\1}/' "$made/record.json" | tr -d '\n' > "$made/new" && mv "$made/new" "$made/record.json"; told order pickgreen
    copy big-record pickgreen; dd if=/dev/zero bs=8388609 count=1 2> /dev/null | tr '\000' ' ' > "$made/record.json"; told big-record pickgreen
    # OLD and NEW in the other order.
    copy turned pickgreen
    new=${made%/*}
    old=${new%/*}
    mkdir -p "${old%/*}/${new##*/}/${old##*/}"
    mv "$made" "${old%/*}/${new##*/}/${old##*/}/${made##*/}"
    told turned pickgreen "${old%/*}/${new##*/}/${old##*/}/${made##*/}/record.json"
    copy list-empty pickgreen; printf '[]' > "$made/record.json"; told list-empty pickgreen
    copy changed-id-kept pickgreen
    sed 's/"added_modules":\[\]/"added_modules":["extra"]/' "$made/record.json" | tr -d '\n' > "$made/new" && mv "$made/new" "$made/record.json"; told changed-id-kept pickgreen
    copy missing-object pickgreen; rm "$made/evidence/$(first)"; told missing-object pickgreen
    copy extra-object pickgreen; printf '{}' > "$made/evidence/${zero#sha256:}"; told extra-object pickgreen
    copy extra-object-good pickgreen; printf '{}' > "$made/evidence/$(printf 'makoto.evidence.v1\000{}' | sha)"; told extra-object-good pickgreen
    copy changed-object pickgreen; printf ' ' >> "$made/evidence/$(first)"; told changed-object pickgreen
    copy extra-entry pickgreen; : > "$made/other"; told extra-entry pickgreen
    copy no-evidence pickgreen; rm -r "$made/evidence"; told no-evidence pickgreen
    copy link-object pickgreen; object=$made/evidence/$(first); mv "$object" "$tmp/linked"; ln -s "$tmp/linked" "$object"; told link-object pickgreen
    copy link-record pickgreen; mv "$made/record.json" "$tmp/linked-record"; ln -s "$tmp/linked-record" "$made/record.json"; told link-record pickgreen
    copy big-object pickgreen; dd if=/dev/zero bs=1048577 count=1 2> /dev/null | tr '\000' ' ' > "$made/evidence/$(first)"; told big-object pickgreen
    copy directory pickgreen; told directory pickgreen "$made"
    copy absent pickgreen; told absent pickgreen "$made/absent/record.json"
    copy other-name pickgreen; cp "$made/record.json" "$made/other.json"; told other-name pickgreen "$made/other.json"
    copy other-pair pickred; told other-pair pickgreen
    # A changed proof under its own digest, named by the record.
    proof() { # NAME SED
        copy "$1" pickgreen
        was=$(sed 's/.*"goals":\[\["[^"]*","[^"]*","[^"]*","sha256:\([0-9a-f]*\)"\].*/\1/' "$made/record.json")
        sed "$2" "$made/evidence/$was" | tr -d '\n' > "$tmp/proof"
        if cmp -s "$tmp/proof" "$made/evidence/$was"; then fail "$1 changes nothing"; fi
        now=$({ printf 'makoto.evidence.v1\000'; cat "$tmp/proof"; } | sha)
        # Another goal may use the old object too.
        sed "s/\(\"goals\":\[\[\"[^\"]*\",\"[^\"]*\",\"[^\"]*\",\"sha256:\)[0-9a-f]*/\1$now/" "$made/record.json" | tr -d '\n' > "$made/new"
        if ! grep -q "$was" "$made/new"; then rm "$made/evidence/$was"; fi
        mv "$tmp/proof" "$made/evidence/$now"
        mv "$made/new" "$made/record.json"
        named=${made%/*}/$(identity "$made/record.json")
        mv "$made" "$named"
        made=$named
        told "$1" pickgreen
    }
    proof object-base-old "s/\"base\":\"sha256:[0-9a-f]*\"/\"base\":\"$zero\"/"
    proof object-goal-old "s/\"goal\":\"sha256:[0-9a-f]*\"/\"goal\":\"$zero\"/"
    proof object-more-old 's/}$/,"zz":1}/'
    proof object-empty-table 's/.*/{}/'
    # OLD's goals in one certificate and NEW's goals in another, for versions
    # whose new function has fewer examples than OLD asks of its own.
    copy floor lb4
    other=$(certificate lb3)
    half='{ i = index($0, ",[\"new\""); if (side == "old") print substr($0, 1, i - 1); else print substr($0, i) }'
    base=$(sed 's/.*"bases":{[^}]*"new":"\([^"]*\)".*/\1/' "$other/record.json")
    {
        awk -v side=old "$half" "$made/record.json" | sed "s/\(\"bases\":{[^}]*\"new\":\"\)[^\"]*/\1$base/"
        awk -v side=new "$half" "$other/record.json"
    } | tr -d '\n' > "$made/new"
    mv "$made/new" "$made/record.json"
    cp "$other"/evidence/* "$made/evidence/"
    pruned
    new=${other%/*}
    old=${made%/*/*}
    named=$old/${new##*/}/$(identity "$made/record.json")
    mkdir -p "${named%/*}"
    mv "$made" "$named"
    made=$named
    told floor lb1
    all=$prefixes prefixes=
    run "$tmp/forged"
    prefixes=$all
fi

# ---- The label of a pair ----
# `update --preview` shows it. A small program asks for it; it carries the
# inventory of kamotsu, so the certificates above are its own.
# labelled NAME CASE DIRECTORY ANSWER
labelled() {
    got=$("$programs/bin/compat-label" "$cases/pairs/$2/${5:-old}" "$cases/pairs/$2/${6:-new}" "$3" 2>&1) || got="$got, status $?"
    mkdir "$cases/x/my/label-$1"
    echo label > "$cases/x/my/label-$1/status"
    if [ "$got" = "$4" ]; then echo "label-$1" >> "$tmp/equal"; else echo "label-$1" >> "$tmp/other"; echo "label-$1: $got, and not $4"; fi
}
# placed DIRECTORY CERTIFICATE: a copy below another directory.
placed() {
    new=${2%/*}
    old=${new%/*}
    pair=$1/${old##*/}/${new##*/}
    mkdir -p "$pair"
    cp -R "$2" "$pair"
}
numbers() { awk -v from="$1" -v to="$2" -v form="$3" 'BEGIN { for (i = from; i <= to; i++) printf form "\n", i }'; }
if wanted label; then
    if [ ! -x "$programs/bin/compat-label" ]; then
        # The last command of that script builds the program.
        # shellcheck disable=SC2016
        sh -c "$(sed '$s#toolchain/commands/main.mkt#toolchain/driver/dr_compat_label_test.mkt#' toolchain/commands/build.sh)" \
            "$root/toolchain/commands/build.sh" "$compiler" "$programs/bin/compat-label" "$programs/libexec/makoto"
    fi
    one=$(certificate lb0)
    dir=$tmp/label
    mkdir "$dir"
    labelled missing lb0 "$dir" 'unchecked - no certificate'
    placed "$dir" "$one"
    mv "$pair/${one##*/}" "$tmp/kept"
    mkdir "$pair/${zero#sha256:}"
    printf '{}' > "$pair/${zero#sha256:}/record.json"
    labelled rejected lb0 "$dir" 'unchecked - no valid certificate'
    cp -R "$tmp/kept" "$pair/${one##*/}"
    : > "$pair/.DS_Store"
    numbers 0 39 'F%063x' | (cd "$pair" && xargs touch)
    labelled beside-others lb0 "$dir" "certified_compatible sha256:${one##*/} -"
    labelled backwards lb0 "$dir" 'unchecked - no certificate' new old
    numbers 1 14 '%064x' | (cd "$pair" && xargs mkdir)
    labelled sixteen lb0 "$dir" "certified_compatible sha256:${one##*/} -"
    mkdir "$pair/$(numbers 15 15 '%064x')"
    labelled seventeen lb0 "$dir" 'unchecked - too many certificates'
    rm -rf "$pair"
    mkdir "$pair"
    numbers 0 4095 '%d' | (cd "$pair" && xargs touch)
    labelled full lb0 "$dir" 'unchecked - no certificate'
    : > "$pair/.DS_Store"
    labelled overfull lb0 "$dir" 'unchecked - too many directory entries'
    # Two certificates that hold for one pair.
    one=$(certificate auxiliary)
    two=$(dirname "$(find "$cases/forge/aux-narrowed-3" -name record.json)")
    placed "$dir" "$one"
    placed "$dir" "$two"
    least=$(printf '%s\n' "${one##*/}" "${two##*/}" | sort | sed 1q)
    most=$(printf '%s\n' "${one##*/}" "${two##*/}" | sort | sed 1d)
    labelled least auxiliary "$dir" "certified_compatible sha256:$least -"
    rm -r "$pair/$least"
    labelled the-other auxiliary "$dir" "certified_compatible sha256:$most -"
    one=$(certificate rate1)
    placed "$dir" "$one"
    labelled broken rate1 "$dir" "certified_incompatible sha256:${one##*/} -"
    placed "$dir" "$(dirname "$(find "$cases/forge/floor" -name record.json)")"
    labelled floor lb1 "$dir" 'unchecked - no valid certificate'
fi

# ---- Cases that no pair of packages reaches ----
# A stop at a limit of the arithmetic checker, a refined sequence, a goal with
# a quantifier, two valid certificates with different verdicts, the kinds of
# rules, and goals that are closed over given values.
if wanted unit; then
    if [ ! -x "$programs/bin/compat-unit" ]; then
        # The last command of that script builds the program.
        # shellcheck disable=SC2016
        sh -c "$(sed 's/^add driver dr_ .*/& compat_cert compat_unit_values/; $s#dr_compat_stage.mkt#dr_compat_unit_test.mkt#' toolchain/driver/dr_compat_build.sh)" \
            "$root/toolchain/driver/dr_compat_build.sh" "$compiler" "$programs/bin/compat-unit"
    fi
    "$programs/bin/compat-unit" "$programs/libexec/makoto/kernel.core.json" "$cases/unit" > "$tmp/unit" 2>&1 || true
    for name in stop sequence closing conflict rules $(awk -F '\t' '$1 == "case" { print $2 }' "$cases/unit/values"); do
        mkdir "$cases/x/my/unit-$name"
        echo unit > "$cases/x/my/unit-$name/status"
        if grep -qx "$name ok" "$tmp/unit"; then echo "unit-$name" >> "$tmp/equal"
        else echo "unit-$name" >> "$tmp/other"; echo "unit-$name: $(grep "^$name:" "$tmp/unit" | cut -c1-600 || true) $(tail -n 1 "$tmp/unit" | cut -c1-200)"; fi
    done
fi

equal=$(($(wc -l < "$tmp/equal")))
if [ -s "$tmp/other" ]; then fail "$equal cases are equal, and $(($(wc -l < "$tmp/other"))) differ: $(tr '\n' ' ' < "$tmp/other")"; fi
[ "$equal" -gt 0 ] || fail "no case has this name"
count() { cat $(sed "s#.*#$cases/x/my/&/status#" "$tmp/equal") | grep -c "^$1\$" || true; }
echo "compat: $equal cases equal: $(count 0) compatible, $(count 1) breaks and refusals, $(count 2) wrong calls, $(count 3) unknown, $(count label) labels, $(count unit) unit cases"
