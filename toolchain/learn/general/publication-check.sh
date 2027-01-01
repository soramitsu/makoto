#!/bin/sh
# Exercise the public learner and the final no-replacement operation with
# a disposable package. Both arguments name directories built by the caller.
set -eu
[ "$#" -eq 2 ] || exit 2
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
MAKOTO_TOOLS=$(CDPATH='' cd "$1" && pwd -P)
LEARN_PARTS=$(CDPATH='' cd "$2" && pwd -P)
export MAKOTO_TOOLS LEARN_PARTS
publish=$LEARN_PARTS/learn-publish
[ -x "$publish" ] && [ -x "$LEARN_PARTS/general-messages" ] || exit 2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-publication.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
TMPDIR=$tmp
export TMPDIR
cd "$tmp"
saved=$tmp/reference
package=$tmp/input
mkdir -p "$saved/src"
cp "$root/examples/learn/src/tone.mkt" "$root/examples/learn/src/tone.spec.mkt" "$saved/src/"
cat > "$saved/Kamotsu.toml" <<'TOML'
[package]
name = "learned"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.1.0"
proof_profile = "makoto-linear/3"

[library]
modules = ["tone"]
TOML
cp -R "$saved" "$package"
# A refusal must come from a valid input, with both functions sealed.
"$MAKOTO_TOOLS/makoto-package" source "$package" > source
"$MAKOTO_TOOLS/makoto-checked" < source > original.c
[ -s original.c ]

absent() { [ ! -e "$1" ] && [ ! -L "$1" ]; }
learn() {
    sh "$here/learn.sh" "$package" --item tone::exact --selection static --message-format json "$@"
}
refuse() {
    expected=$1 code=$2
    shift 2
    status=0
    learn "$@" > events 2> err || status=$?
    if [ "$status" -ne "$expected" ] || ! jq -es --arg code "$code" '
        length == 1 and .[0].kind == "diagnostic" and .[0].severity == "error"
        and .[0].code == $code and (.[0].message | length > 0)' events >/dev/null; then
        cat events err >&2
        echo "unexpected learn status $status or diagnostic for $*" >&2
        exit 1
    fi
    diff -r "$saved" "$package"
}

# Keep the missing keys case separate from the valid table. A scalar tone
# function does not implement the sealed membership contract of a lookup.
out=$tmp/refused
for target in tone::exact other::preview; do
    refuse 1 K0603 --as "$target" --max-error 1 --out "$out"
    absent "$out"
done
refuse 2 K0001 --as tone::preview --keys unused.json --out "$out"
grep -Fq unused.json events
absent "$out"
printf '[0,10,20,20,40,50]\n' > keys.json
refuse 1 K0603 --as tone::preview --keys keys.json --out "$out"
grep -Fq 'matching public searches' events
absent "$out"

deny() {
    status=0
    "$publish" "$@" > stdout 2> reason || status=$?
    if [ "$status" -ne 1 ] || [ -s stdout ] || [ "$(wc -l < reason)" -ne 1 ] || ! grep -q '[^[:space:]]' reason; then
        cat stdout reason >&2
        echo "unexpected publication status $status or diagnostic for $*" >&2
        exit 1
    fi
}
blocked() {
    deny check "$package" "$1"
    refuse 2 K0001 --as tone::preview --max-error 1 --out "$1"
}

# An absent input is protected even before a parent directory exists.
blocked "$package/proofs/new"
mkdir "$package/proofs" "$saved/proofs"
for name in src/hidden proofs/new Kamotsu.lock Kamotsu.sources.lock kotowari.TOML Kamotsu.toml; do
    blocked "$package/$name"
done
ln -s "$package/src" into-source
ln -s "$package" into-package
blocked "$tmp/into-source/hidden"
blocked "$tmp/into-package/proofs/new"
[ "$(readlink into-source)" = "$package/src" ]
[ "$(readlink into-package)" = "$package" ]

# A new sibling of src is allowed. Once occupied it must stay untouched.
candidate=$package/candidate
"$publish" check "$package" "$candidate"
absent "$candidate"
deny commit "$package" "$candidate" "$package/src"
absent "$candidate"
diff -r "$saved" "$package"
printf keep > "$candidate"
printf keep > "$saved/candidate"
blocked "$candidate"
mv "$candidate" existing-file
mv "$saved/candidate" expected-file
cmp existing-file expected-file
ln -s existing-file existing-link
blocked "$tmp/existing-link"
[ "$(readlink existing-link)" = existing-file ]
cmp existing-file expected-file

# Reproduce a destination appearing after check, without racing a clock.
# An empty directory could otherwise be replaced or receive the stage as
# a child. A dangling link must remain a link with its target still absent.
stage=$(mktemp -d "$tmp/.makoto-learn.XXXXXXXX")
printf 'checked\n' > "$stage/marker"
mkdir empty
for entry in directory dangling; do
    late=$tmp/$entry
    "$publish" check "$package" "$late"
    absent "$late"
    if [ "$entry" = directory ]; then mkdir "$late"; else ln -s missing "$late"; fi
    deny commit "$package" "$late" "$stage"
    blocked "$late"
    [ "$(cat "$stage/marker")" = checked ]
    if [ "$entry" = directory ]; then
        diff -r empty "$late"
    else
        [ "$(readlink "$late")" = missing ]
        absent missing
    fi
done

# The very same stage can be committed once its destination is vacant.
"$publish" commit "$package" "$tmp/ready" "$stage"
absent "$stage"
[ "$(cat ready/marker)" = checked ]

learn --as tone::preview --max-error 1 --out "$candidate" > events
jq -es --arg out "$candidate" --slurpfile saved "$candidate/learn.json" '
    length == 1 and .[0].kind == "learn" and .[0].output == $out and
    ($saved | length == 1) and .[0].report == $saved[0] and
    ($saved[0] | .teacher == "tone::exact" and .as == "tone::preview"
        and .check.inputs == 65536 and .check.contract == true)' events >/dev/null
cmp "$saved/Kamotsu.toml" "$candidate/Kamotsu.toml"
cmp "$saved/src/tone.spec.mkt" "$candidate/src/tone.spec.mkt"
mv "$candidate" published
diff -r "$saved" "$package"
echo 'Checked sealed teacher eligibility, protected package paths and publication without replacement.'
