#!/bin/sh
# Exercise the Core checker on a disposable library. This local rehearsal
# tests receipt binding, with no claim of signed specification approval.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/core-check.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
kamotsu=${KAMOTSU:-kamotsu}
mkdir "$tmp/checker"
cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/checker/"
"$kamotsu" --package "$tmp/checker" build
check=$tmp/checker/target/debug/core_tables
pkg=$tmp/fixture
mkdir -p "$pkg/src"
cat > "$pkg/Kamotsu.toml" <<'MARK'
[package]
name = "norito"
edition = "2027"
version = "0.1.0"
[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"
[library]
modules = ["entry"]
MARK
echo 'pub fn identity(n: u32) -> u32 { n }' > "$pkg/src/entry.mkt"
cat > "$pkg/src/entry.spec.mkt" <<'MARK'
pub fn identity(n: u32) -> u32 ensures result == n;
example identity(17) == 17;
example identity(3) != 17;
MARK
"$kamotsu" --package "$pkg" build --release --native-proofs --unreviewed
core=$pkg/target/release/norito
cert=$core.ofuda
"$kamotsu" --message-format json --package "$pkg" verify "$cert" "$core" --unreviewed > "$tmp/log"
cd "$tmp"
reject() {
    if "$check" "$@" > result 2> reason; then
        echo "unexpected acceptance of $*" >&2
        exit 1
    fi
    test ! -s result
}

"$check" source "$core" "$core" "$cert" log > result
jq -e --slurpfile cert "$cert" --slurpfile log log '
  .obligations == $cert[0].summary and .core == $cert[0].core and
  .artifact == $cert[0].artifact.digest and .exact_canonical_bytes and
  .ofuda == ($log[] | select(.kind == "verify")).ofuda' result >/dev/null
{ cat "$core"; printf '\n'; } > emitted
"$check" source emitted "$core" "$cert" log | jq -e '.exact_emit_core_bytes and (.exact_canonical_bytes | not)' >/dev/null
reject source "$core" emitted "$cert" log
for change in '.summary.proved = 0' '.assumptions = ["external"]' \
              '.obligations[0].status = "open"' '.obligations[0].evidence = null' \
              '.package.kind = "bin"' '.stage = "S1"'; do
    jq -c "$change" "$cert" > bad
    reject source "$core" "$core" bad log
    grep -q 'fully proved' reason
done
for change in '.artifact.size += 1' '.artifact.digest = "changed"' '.core = "changed"'; do
    jq -c "$change" "$cert" > bad
    reject source "$core" "$core" bad log
    grep -q 'signed Core differs' reason
done
for change in '.ofuda = "stale"' '.artifact = "stale"' '.outcome = "rejected"' \
              '.severity = "error"' 'select(.kind != "verify")'; do
    jq -c "$change" log > bad
    reject source "$core" "$core" "$cert" bad
    grep -q 'independent verifier' reason
done
cat log log > bad
reject source "$core" "$core" "$cert" bad
sed 's/"outcome":"accepted"/"outcome":"accepted","outcome":"rejected"/' log > bad
reject source "$core" "$core" "$cert" bad
for event in '{"kind":"\u0076erify","outcome":"rejected"}' '{"kind":"diagnostic","severity":"\u0065rror"}'; do
    { cat log; printf '%s\n' "$event"; } > bad
    reject source "$core" "$core" "$cert" bad
done

# Resolve both call encodings, including nested arguments. Ordinary fields
# named Fn must stay literal even under a function call.
cat > tables <<'MARK'
{"fns":[{"name":{"module":"m","name":"f"}}],"spec_fns":[{"name":{"module":"s","name":"g"}}]}
MARK
cat > fragment <<'MARK'
{"Call":{"args":[{"Call":[0,[]]},{"Fn":0}],"callee":{"Fn":0}},"span":{"file":0,"hi":9,"lo":3}}
MARK
"$check" qualify tables fragment > resolved
jq -e '.Call.callee.Fn == {"module":"m","name":"f"} and
       .Call.args[0].Call[0] == {"module":"s","name":"g"} and
       .Call.args[1].Fn == 0 and .span.lo == 3' resolved >/dev/null
test "$("$check" digest tables fragment)" = "$(shasum -a 256 < resolved | cut -d ' ' -f 1)"
"$check" qualify-no-spans tables fragment | jq -e '.span == "source location"' >/dev/null
for change in '.Call.callee.Fn = 1' '.Call.args[0].Call[0] = true' \
              '.Call.args[0].Call = []' '.span.extra = 42'; do
    jq -cS "$change" fragment > bad
    reject digest-no-spans tables bad
done
jq -cS '.fns += .fns' tables > bad
reject digest bad fragment

# Preserve example multiplicity while allowing renumbering and private constants.
jq -cS '.examples[0].name.name = "@example90" | .examples[0].span.hi += 2 |
    .examples += [.examples[0]] | .consts += [{"name":{"module":"z","name":"N"},"public":false},
                                             {"name":{"module":"a","name":"M"},"public":false}]' "$core" > expanded
"$check" compare "$core" expanded | jq -e '
    .added_examples == 1 and .added_private_constants == ["a::M","z::N"]' >/dev/null
for change in '.consts[0].public = true' '.consts += [.consts[1]]' '.entry += 1' \
              '.examples[1].positive = true' '.examples[0].span.hi = 0' \
              '.examples[0].name.name = "@example"' '.unexpected = true'; do
    jq -cS "$change" expanded > bad
    reject compare "$core" bad
done
jq -cS '.examples[2] = .examples[1]' expanded > bad
reject compare expanded bad
echo 'Core transfer and source replay controls passed'
