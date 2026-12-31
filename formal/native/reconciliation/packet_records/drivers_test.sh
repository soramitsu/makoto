#!/bin/sh
# drivers_test.sh [READERS]: run both packet drivers in a modeled checkout
# whose checks are stubs. calls.txt and output.txt come from the retired
# Python drivers on the same model. READERS holds executables of packets,
# packet_records, sail_archive and effect_index. Otherwise build them.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
from=$(dirname "$here")
work=$(mktemp -d "${TMPDIR:-/tmp}/packet-drivers.XXXXXXXX")
work=$(CDPATH='' cd -- "$work" && pwd -P)
# macOS /bin/sh ends with status 0 after an unset variable when an EXIT trap
# is set. Only a run that reached its end counts as success.
finished=
trap 'status=$?; rm -rf "$work"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$work/readers" "$work/tmp"
for name in packets packet_records sail_archive effect_index; do
    if [ "$#" = 0 ]; then
        mkdir -p "$work/build/$name"
        cp -R "$from/$name/src" "$from/$name/Kamotsu.toml" "$work/build/$name/"
        "${KAMOTSU:-kamotsu}" --package "$work/build/$name" build >&2
        mv "$work/build/$name/target/debug/$name" "$work/readers/"
    else
        cp "$1/$name" "$work/readers/"
    fi
done
# The drivers build their readers with this stand-in, also in the restored
# tree of the parent packet, which receives a clean environment.
cat >"$work/kamotsu" <<END
#!/bin/sh
[ "\$1" = --package ] && [ "\$3" = build ] || exit 2
mkdir -p "\$2/target/debug"
cp "$work/readers/\${2##*/}" "\$2/target/debug/"
END
chmod +x "$work/kamotsu"
unset PACKETS PACKET_RECORDS SAIL_ARCHIVE EFFECT_INDEX
export KAMOTSU="$work/kamotsu" TMPDIR="$work/tmp"

model=$work/model
native=$model/repo/formal/native/reconciliation
log=$model/repo/calls/log
sh "$here/model.sh" "$model" "$work/readers/packets" "$work/readers/effect_index" py
export PYTHON="$model/repo/calls/python"
# Temporary folders and the model get fixed names. Tools lose the extension.
names() {
    sed -E "s,$work/tmp/[^/	]+(/evidence|/area/parent|/parent|/area)?([/	]|\$),TMP\\2,g; s,$model/,MODEL/,g
        s/^([a-z0-9_]+)\\.(py|sh)/\\1/; s/( checked [a-z0-9_]+)\\.(py|sh)\$/\\1/"
}
drive() { # TITLE DRIVER ARGUMENTS
    title=$1
    driver=$2
    shift 2
    : >"$log"
    sh "$native/$driver" "$@" >"$work/out"
    { echo "== $title"; names <"$log"; } >>"$work/calls.txt"
    { echo "== $title"; names <"$work/out"; } >>"$work/output.txt"
    [ -z "$(ls -A "$TMPDIR")" ] || { echo "$title left temporary files" >&2; exit 1; }
}
refuse() { # STATUS TEXT DRIVER ARGUMENTS: the same refusal in sh and in bash
    status=$1
    text=$2
    driver=$3
    shift 3
    for shell in sh bash; do
        code=0
        "$shell" "$native/$driver" "$@" >"$work/out" 2>"$work/err" || code=$?
        if [ "$code" != "$status" ] || ! grep -qF -- "$text" "$work/err"; then
            echo "expected status $status and \"$text\" from $shell $driver $*, found $code and" >&2
            cat "$work/err" >&2
            exit 1
        fi
    done
    refused=$((refused + 1))
}
refused=0
# silent READER REQUEST TEXT DRIVER ARGUMENTS: the reader ends with status 0
# and prints nothing for this request, or for every one if REQUEST is empty.
silent() {
    reader=$1
    request=$2
    text=$3
    shift 3
    mv "$work/readers/$reader" "$work/speaking"
    cat >"$work/readers/$reader" <<END
#!/bin/sh
case \$1 in ${request:-*}) exit 0 ;; esac
exec "$work/speaking" "\$@"
END
    chmod +x "$work/readers/$reader"
    refuse 1 "$text" "$@"
    mv "$work/speaking" "$work/readers/$reader"
    replaced=$((replaced + 1))
}
replaced=0
at() { printf '%s\n' "$model/packets/qualification-$1-20261222"; }
for stage in retry operands inner; do drive $stage semantics_packet.sh --stage $stage "$(at $stage)"; done
drive effects semantics_packet.sh --stage=effects "$model/packets/own/qualification-effects-20261222"
mkdir "$model/records"
drive integrated semantics_packet.sh --stage integrated --records "$model/records" "$(at integrated)"
drive semantics semantics_packet.sh "$(at semantics)" --jobs 1

# More workers make the same calls in another order.
sed -n '/^== inner$/,/^== effects$/p' "$work/calls.txt" | sed '1d;$d' | LC_ALL=C sort >"$work/one"
: >"$log"
bash "$native/semantics_packet.sh" --stage inner --jobs 2 "$(at inner)" >"$work/out"
names <"$log" | LC_ALL=C sort | cmp - "$work/one"

semantics=semantics_packet.sh
assurance=assurance_packet.sh
packet=$(at retry)
refuse 2 'retry requires 1 to 2 jobs' $semantics --stage retry --jobs 3 "$packet"
refuse 2 'retry requires 1 to 2 jobs' $semantics --stage retry --jobs 0 "$packet"
refuse 2 'unknown stage dispatch' $semantics --stage dispatch "$packet"
refuse 2 '--records requires --stage integrated' $semantics --stage retry --records "$model" "$packet"
refuse 2 'expected one packet folder' $semantics --stage retry
refuse 2 'unknown option --job' $semantics --job 1 "$packet"
refuse 2 'expected --jobs 1 to 4' $assurance --jobs 5 "$packet"
hold() { cp -p "$1" "$work/held"; }
back() { cp -p "$work/held" "$1"; }
reseal() { # FOLDER: record the digests again after a change of the packet
    (
        cd "$1"
        cut -c67- SHA256SUMS >"$work/list"
        while read -r file; do
            if command -v sha256sum >/dev/null 2>&1; then sha256sum "$file"; else shasum -a 256 "$file"; fi
        done <"$work/list" >SHA256SUMS
    )
}
cp "$packet/SHA256SUMS" "$work/sums"
hold "$packet/dispatch.zip"
printf x >>"$packet/dispatch.zip"
refuse 1 'invalid Sail archive or source binding' $semantics --stage retry "$packet"
reseal "$packet"
refuse 1 'wrong parent archive' $semantics --stage retry "$packet"
back "$packet/dispatch.zip"
cp "$work/sums" "$packet/SHA256SUMS"
hold "$model/repo/src/x3"
echo other >"$model/repo/src/x3"
refuse 1 'invalid Sail archive or source binding' $semantics --stage retry "$packet"
back "$model/repo/src/x3"
tool=$native/terminal_boot.sh
[ -f "$tool" ] || tool=$native/terminal_boot.py
hold "$tool"
printf '#!/bin/sh\necho started\necho broken >&2\nexit 3\n' >"$tool"
refuse 1 broken $semantics --stage retry "$packet"
[ "$(tail -n 3 "$work/err")" = "${tool##*/}
started
broken" ]
printf '#!/bin/sh\n' >"$tool"
refuse 1 "${tool##*/} printed nothing" $semantics --stage retry "$packet"
# On macOS this check ends with status 0.
printf '#!/bin/sh\nset -eu\ntrap : EXIT\necho started\necho "$missing"\n' >"$tool"
refuse 1 'missing: ' $semantics --stage retry "$packet"
rm "$tool"
refuse 1 'expected a local audit' $semantics --stage retry "$packet"
back "$tool"
# Nor may a driver or a worker without a required variable succeed.
unset_variable() { # NAME LINE: leave out the lines of the host that set NAME
    hold "$native/packet_host.sh"
    sed "$2" "$work/held" >"$native/packet_host.sh"
    if cmp -s "$work/held" "$native/packet_host.sh"; then echo "no line sets $1" >&2; exit 1; fi
    for shell in sh bash; do
        if "$shell" "$native/$semantics" --stage retry "$packet" >"$work/out" 2>"$work/err" ||
            ! grep -q "$1: " "$work/err"; then
            echo "accepted a run without $1" >&2
            exit 1
        fi
    done
    back "$native/packet_host.sh"
    refused=$((refused + 1))
}
unset_variable s1 '/^s1=/d'
unset_variable packet_group '/^    packet_group=0$/d'
own=$(at integrated)
cp "$own/SHA256SUMS" "$work/sums"
hold "$own/targets.csv"
echo more >>"$own/targets.csv"
reseal "$own"
refuse 1 'changed integrated coverage' $semantics --stage integrated "$own"
back "$own/targets.csv"
cp "$work/sums" "$own/SHA256SUMS"
[ -z "$(ls -A "$TMPDIR")" ] || { echo 'a refusal left temporary files' >&2; exit 1; }

# No reader may be silent.
packet=$(at retry)
own=$model/packets/own/qualification-effects-20261222
for request in parents sources schedule; do
    silent packets $request "no answer from packets $request" $semantics --stage retry "$packet"
done
silent sail_archive files 'no answer from sail_archive files' $semantics --stage retry "$packet"
silent effect_index '' 'missing effect inventory' $semantics --stage effects "$own"
silent packet_records folder 'no answer from packet_records folder' $semantics --stage effects "$own"
silent packets inventory 'no answer from packets inventory' $semantics --stage integrated "$(at integrated)"
for request in file inputs release; do
    silent packet_records $request "no answer from packet_records $request" $semantics "$(at semantics)"
done

# A jq that ends with status 0 and prints nothing must not make a check
# disappear. Silence the first call of each kind, one per run. A kind that
# an earlier driver showed is not repeated.
mkdir "$work/quiet"
: >"$work/quiet/sh"
: >"$work/quiet/bash"
cat >"$work/quiet/jq" <<END
#!/bin/sh
key=
for arg do
    case \$arg in /*|[0-9]*) ;; *) key="\$key \$arg" ;; esac
done
printf '%s' "\$key" | cksum >>"$work/quiet/calls"
[ "\$(wc -l <"$work/quiet/calls")" -ne "\$(cat "$work/quiet/silent")" ] || exit 0
exec "$(command -v jq)" "\$@"
END
chmod +x "$work/quiet/jq"
quieted=0
silent_jq() { # DRIVER ARGUMENTS
    driver=$1
    shift
    for shell in sh bash; do
        : >"$work/quiet/calls"
        echo 0 >"$work/quiet/silent"
        PATH="$work/quiet:$PATH" "$shell" "$native/$driver" "$@" >/dev/null
        [ -s "$work/quiet/calls" ] || { echo "no call of jq in $driver $*" >&2; exit 1; }
        awk -v known="$work/quiet/$shell" 'BEGIN { while ((getline line <known) > 0) seen[line] = 1 }
            !seen[$0]++ { print NR }' "$work/quiet/calls" >"$work/kinds"
        cat "$work/quiet/calls" >>"$work/quiet/$shell"
        while read -r call; do
            : >"$work/quiet/calls"
            echo "$call" >"$work/quiet/silent"
            if PATH="$work/quiet:$PATH" "$shell" "$native/$driver" "$@" >"$work/out" 2>"$work/err" </dev/null; then
                echo "accepted a run of $shell $driver $* without the answer $call of jq" >&2
                exit 1
            fi
            [ "$(wc -l <"$work/quiet/calls")" -ge "$call" ] || { echo "no call $call of jq in $driver $*" >&2; exit 1; }
            quieted=$((quieted + 1))
        done <"$work/kinds"
    done
}
silent_jq $semantics --stage retry "$(at retry)" --jobs 1
silent_jq $semantics --stage effects "$own"
silent_jq $semantics "$(at semantics)" --jobs 1

packet=$model/packets/qualification-assurance-20261224
refuse 1 'invalid Sail archive or source binding' $assurance "$packet"
# The packets above need the first version of this file.
cp "$model/x5" "$model/repo/src/x5"
drive assurance $assurance "$packet" --jobs 1
silent sail_archive files 'no answer from sail_archive files' $assurance "$packet"
silent packets parents 'no answer from packets parents' $assurance "$packet"
for request in current reports assurance real restored; do
    silent packet_records $request "no answer from packet_records $request" $assurance "$packet"
done
cp "$packet/SHA256SUMS" "$work/sums"
hold "$packet/superseded/src/x5"
echo y >"$packet/superseded/src/x5"
reseal "$packet"
refuse 1 'changed source src/x5' $assurance "$packet"
back "$packet/superseded/src/x5"
cp "$work/sums" "$packet/SHA256SUMS"

silent_jq $assurance "$packet" --jobs 1
[ -z "$(ls -A "$TMPDIR")" ] || { echo 'a silent jq left temporary files' >&2; exit 1; }
diff "$here/calls.txt" "$work/calls.txt" >&2
diff "$here/output.txt" "$work/output.txt" >&2
echo "Replayed eight modeled packets with $(grep -vc '^==' "$work/calls.txt") calls and refused $refused requests or changes, $replaced of them with a silent reader. Refused $quieted runs with a silent jq."
finished=yes
