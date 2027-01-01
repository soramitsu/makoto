#!/bin/sh
# Check one field or digest library under a consumer with full slice bounds.
#   check.sh KAMOTSU PROOFS NAME PRIOR TRIAL [--sanitize] [--controls]
# NAME is blst, curve25519_dalek or blake2. PRIOR is its catalog export and
# TRIAL an --original host export. Both contain its dependencies. PROOFS is the
# program of ../../proofs.sh. The open goals before and after the trial patch
# must be exactly those below. Then the tests run and the library is compared
# with an independent calculation (NAME/compare.sh, with the tools in BIN).
# BLS and BLAKE2 also become a verified release of their own. --sanitize adds
# AddressSanitizer and ThreadSanitizer to its cases on Apple ARM64. --controls
# makes the edits of NAME/controls.tsv, each of which must reopen exactly its
# goals, and changes a certificate.
set -eu
export LC_ALL=C
usage() { echo "usage: check.sh KAMOTSU PROOFS NAME PRIOR TRIAL [--sanitize] [--controls]" >&2; exit 2; }
[ "$#" -ge 5 ] || usage
absolute() { case $1 in /*) echo "$1" ;; *) echo "$PWD/$1" ;; esac; }
tool=$(absolute "$1")
proofs=$(absolute "$2")
name=$3
prior=$(CDPATH='' cd "$4" && pwd -P)
trial=$(CDPATH='' cd "$5" && pwd -P)
shift 5
mode=--native
controls=
for option; do
    case $option in
        --sanitize) mode=--sanitize ;;
        --controls) controls=1 ;;
        *) usage ;;
    esac
done
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
study=$here/../..
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-fields.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
. "$study/prover.sh"
refuse() { echo "check.sh: $name $1" >&2; exit 1; }

# The goals of the consumer with those of the dependencies. EXPECTED has the
# replayed goals and all goals before and after, the open goals that are
# replayed now and those that are gone. BEFORE and AFTER are the digests of the
# sources in the two reports.
parts=$name
case $name in
    blst)
        directory=blst
        parts='blst sha2'
        expected='838/898 1035/1042 37 16'
        before=sha256:0cabb029d43e24e49c6cfad6219db8869fd5d7c86487fdba22495909e0f5b3b6
        after=sha256:5f8fa45d312e75d998069a4988292e8404fe409df8ffed97aee06ed3db04988b
        cat > "$tmp/open" <<'END'
bls_min_pk::basic_field_arithmetic#s10.assert.1
bls_min_pk::basic_field_arithmetic#s19.assert.1
bls_min_pk::frobenius_squared_cycles_and_conjugates_the_quadratic_extension#s22.assert.1
bls_min_pk::frobenius_squared_cycles_and_conjugates_the_quadratic_extension#s28.assert.1
bls_min_pk::frobenius_squared_cycles_and_conjugates_the_quadratic_extension#s62.assert.1
bls_min_pk::frobenius_squared_cycles_and_conjugates_the_quadratic_extension#s63.assert.1
bls_min_pk::hash_to_curve_consumes_only_the_initialized_prefix#s13.assert.1
END
        ;;
    curve25519_dalek)
        directory=edwards
        expected='222/259 983/987 10 23'
        before=sha256:13e8ce40c7906c70a5fbfcda7cb4e39e0bf455e94c8e727e98c44cb2e081e87d
        after=sha256:a140d53913a7cfe239f2c139f470d8be25dd189daab96a7d9dadc7efd1366cfe
        cat > "$tmp/open" <<'END'
edwards::compressed_basepoint#s5.assert.1
edwards::montgomery_field_encoding_and_zero_inverse#s11.assert.1
edwards::point_group_and_small_order#s46.assert.1
edwards::secret_scalar_operations_on_group_boundaries#s21.assert.1
END
        ;;
    blake2)
        directory=blake2
        expected='462/489 1109/1110 18 8'
        before=sha256:544b906b79867e2062d867c9ff7134b5af6970cfc797077cc3639c675b2f0b1e
        after=sha256:651b13fae4523c2f5174a04978e35aa7019a10502aac34454e5c7e1eaf4c438e
        cat > "$tmp/open" <<'END'
blake2::range_updates_match_byte_pushes_at_every_block_join_and_refuse_atomically#s55.assert.1
END
        ;;
    *) usage ;;
esac

# Copy NAME and its dependencies without their locks and build output.
copy() {
    mkdir "$2"
    for part in $parts; do
        (cd "$1" && tar -cf - --exclude "$part/target" --exclude "$part/Kamotsu.lock" "$part") > "$tmp/package.tar"
        tar -xf "$tmp/package.tar" -C "$2"
    done
}

# An observation of the clock selects the full bound of a machine word. An empty
# program would have a smaller domain.
linked() {
    copy "$1" "$tmp/$2"
    mkdir -p "$tmp/$2/harness/src"
    cat > "$tmp/$2/harness/Kamotsu.toml" <<END
[package]
name = "harness"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"
[dependencies]
$name = {path="../$name"}

[capabilities]
time = true
END
    echo 'fn main() uses time { let now = os_steady_ms(); }' > "$tmp/$2/harness/src/main.mkt"
    (cd "$tmp/$2/harness" && isolated "$tool" proof-coverage --report "$tmp/$2.json") > "$tmp/$2.log" 2>&1 ||
        { cat "$tmp/$2.log" >&2; refuse "has no coverage report"; }
    "$proofs" goals "$tmp/$2.json" harness makoto-linear/4 > "$tmp/$2.goals"
    found=$(head -n 1 "$tmp/$2.goals")
    [ "$found" = "$3" ] || refuse "has other sources in $4, $found"
}
linked "$prior" prior "$before" PRIOR
linked "$trial" trial "$after" TRIAL

awk -F '\t' -v name="$name" -v expected="$expected" '
    FNR == 1 { file++; if (file > 1) next }
    file == 1 { wanted[$1]; next }
    file == 2 { old[$1] = $4; claim[$1] = $2 " " $3; before++; if ($4 == "open") known++; next }
    {
        after++
        if ($4 == "open") { left++; if (!($1 in wanted) || $2 != "assert") bad = bad " " $1 }
        if (!($1 in old)) { new++; if ($4 == "open") bad = bad " " $1; next }
        shared++
        if (claim[$1] != $2 " " $3) changed++
        if (old[$1] == "open") { stayed++; if ($4 != "open") gained++ }
        else if ($4 == "open") bad = bad " " $1
    }
    END {
        for (goal in wanted) needed++
        printf "%d shared IDs, %d changed classes or goal digests, %d new IDs, %d retired IDs\n", shared, changed, new, before - shared
        found = (before - known) "/" before " " (after - left) "/" after " " (gained + 0) " " (known - stayed)
        if (bad != "" || left != needed) { print name ": other open goals" bad > "/dev/stderr"; exit 1 }
        if (found != expected) { print name ": expected " expected ", found " found > "/dev/stderr"; exit 1 }
        printf "%s replayed %d/%d in the wide consumer. All open goals (%d) are test assertions.\n", name, after - left, after, left
    }' "$tmp/open" "$tmp/prior.goals" "$tmp/trial.goals"

library=$tmp/trial/$name
if [ "$name" = blake2 ]; then
    # The trial adds facts to four tests and changes nothing else in them.
    awk -f "$here/blake2/original.awk" "$library/src/blake2.mkt" > "$tmp/restored"
    tests() { awk '/^#\[test\]$/ { test = 1 } test { print } /^}$/ { test = 0 }' "$1"; }
    tests "$tmp/prior/blake2/src/blake2.mkt" > "$tmp/tests.prior"
    tests "$tmp/restored" > "$tmp/tests.trial"
    [ -s "$tmp/tests.prior" ] && cmp -s "$tmp/tests.prior" "$tmp/tests.trial" || refuse "has other tests"
    awk -F '\t' -f "$here/blake2/linked.awk" "$here/blake2/moved.tsv" "$tmp/prior.goals" "$tmp/trial.goals"
fi
sh "$here/$directory/compare.sh" "$library"
if [ -n "$controls" ] && [ "$name" != blst ]; then
    sh "$study/controls.sh" "$tool" "$proofs" "$tmp/trial/harness" "$tmp/trial.json" "$here/$directory/controls.tsv"
fi

case $name in
    blst)
        # Three tests have open assertions. The other four stay, with 16 examples
        # and the 28 cases of SHA-2.
        copy "$trial" "$tmp/isolated"
        library=$tmp/isolated/blst
        sed 's/#.*//;s/.*:://' "$tmp/open" | sort -u > "$tmp/omitted"
        awk 'NR == FNR { omitted[$1]; next }
            /^#\[test\]$/ { held = 1; next }
            held { held = 0; name = $2; sub(/\(.*/, "", name); skip = name in omitted; if (skip) n++; else print "#[test]" }
            !skip { print }
            skip && /^}$/ { skip = 0 }
            END { exit n != 3 }' "$tmp/omitted" "$trial/blst/src/bls_min_pk.mkt" > "$library/src/bls_min_pk.mkt" ||
            refuse "has other tests"
        sh "$study/qualify.sh" "$tool" "$proofs" "$library" 1030 48 --profile makoto-linear/3 "$mode"
        goal=bls_min_pk::multiply_digit#s5.overflow.1
        [ -z "$controls" ] ||
            sh "$study/controls.sh" "$tool" "$proofs" "$library" "$tmp/isolated/coverage.json" "$here/blst/controls.tsv"
        ;;
    blake2)
        if [ -n "$controls" ]; then
            # The contract of an update over several blocks has no digest. The
            # tests must find a block that is one byte short.
            copy "$tmp/trial" "$tmp/short"
            "$proofs" edit "$library/src/blake2.mkt" update 'let take = 128 - offset;' 'let take = 127 - offset;' \
                > "$tmp/short/blake2/src/blake2.mkt"
            test=range_updates_match_byte_pushes_at_every_block_join_and_refuse_atomically
            if sh "$here/blake2/compare.sh" "$tmp/short/blake2" > "$tmp/short.log" 2>&1 ||
                ! grep -qxF "compare.sh: $test failed" "$tmp/short.log"; then
                cat "$tmp/short.log" >&2
                refuse "accepted a short block"
            fi
            echo "Changed block boundary failed in $test"
        fi
        mkdir "$tmp/adapter"
        library=$tmp/adapter/blake2
        sh "$here/blake2/adapter.sh" "$tmp/trial/blake2" "$library"
        sh "$study/qualify.sh" "$tool" "$proofs" "$library" 1168 41 "$mode"
        goal=blake2::update#s66.overflow.1
        ;;
    *) exit 0 ;;
esac
[ -z "$controls" ] || sh "$study/zero.sh" "$tool" "$proofs" "$library" "$goal"
