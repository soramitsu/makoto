#!/bin/sh
# Exercise a fresh typed table through source emission. Optionally replay
# the generated library's contracts with a complete Makoto Kamotsu.
set -eu
root=$(CDPATH='' cd "$(dirname "$0")/../../.." && pwd -P)
seed=${1:-$root/target/toolchain/makoto-seed}
case "$seed" in /*) ;; *) seed=$PWD/$seed ;; esac
driver=${2:-}
case "$driver" in ''|/*) ;; *) driver=$PWD/$driver ;; esac
cd "$root"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-exact-examples.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
OPTIMIZE=${OPTIMIZE:--O0}
export OPTIMIZE
sh toolchain/build-tool.sh "$seed" toolchain/learn/exact/examples_test.mkt "$tmp/fit" \
    --tests "$tmp/tests" --host \
    --std 'binary64 byte_index byte_writer bytes decimal directory file_args file_buffer file_snapshot float_shortest fs hex json json_value json_object json_text json_string little_endian path sha256 unicode utf8' -- \
    toolchain/base/diag toolchain/certify/cert_text toolchain/certify/cert_value toolchain/certify/cert_number \
    toolchain/certify/cert_json toolchain/certify/cert_digest \
    toolchain/learn/big/domain toolchain/learn/big/quotient toolchain/learn/big/index \
    toolchain/learn/evaluate_command/leval_types toolchain/learn/evaluate_command/leval_json \
    toolchain/learn/evaluate_command/leval_cells toolchain/learn/evaluate_command/leval_file \
    toolchain/learn/evaluate_command/leval_rows toolchain/learn/evaluate_command/leval_table \
    toolchain/learn/general/distinct toolchain/learn/exact/sampler toolchain/learn/exact/options \
    toolchain/learn/exact/features toolchain/learn/exact/models toolchain/learn/exact/lex_request \
    toolchain/learn/exact/lex_formula toolchain/learn/exact/lex_division \
    toolchain/learn/exact/lex_result toolchain/learn/exact/lex_render \
    toolchain/learn/exact/ratio toolchain/learn/extrema/heap toolchain/learn/exact/interval toolchain/learn/exact/linear \
    toolchain/learn/exact/minimax toolchain/learn/exact/basis toolchain/learn/exact/compact \
    toolchain/learn/exact/fitting toolchain/learn/exact/cuts toolchain/learn/exact/segments \
    toolchain/learn/exact/planes toolchain/learn/exact/planes_tree toolchain/learn/exact/search \
    toolchain/learn/exact/lex_columns toolchain/learn/exact/lex_columns_tests \
    toolchain/learn/exact/lex_miss toolchain/learn/exact/lex_miss_tests \
    toolchain/learn/exact/lex_partition toolchain/learn/exact/lex_partition_tests \
    toolchain/learn/exact/lex_observed toolchain/learn/exact/lex_observed_tests \
    toolchain/learn/exact/lex_samples toolchain/learn/exact/lex_samples_tests \
    toolchain/learn/exact/lex_examples toolchain/learn/exact/lex_examples_tests \
    toolchain/learn/exact/lex_select toolchain/learn/exact/lex_select_tests \
    toolchain/learn/exact/lex_coverage toolchain/learn/exact/lex_coverage_tests toolchain/learn/exact/lex_probe \
    toolchain/learn/evaluate_command/leval_pure toolchain/learn/evaluate_command/leval_layout \
    toolchain/learn/evaluate_command/leval_execute toolchain/learn/exact/lex_verify \
    toolchain/core/wire toolchain/core/declarations toolchain/core/execution toolchain/core/specs \
    toolchain/image/image toolchain/image/core_ids toolchain/image/core_types \
    toolchain/validate/val_print toolchain/validate/val_diag toolchain/validate/val_types \
    toolchain/validate/val_spec toolchain/validate/val_flow toolchain/validate/val_profile \
    toolchain/validate/val_body toolchain/validate/val_records toolchain/validate/val_graph \
    toolchain/validate/val_items \
    toolchain/interp/int_big toolchain/interp/int_heap toolchain/interp/int_types \
    toolchain/interp/int_code toolchain/interp/int_eval toolchain/interp/int_sched \
    toolchain/interp/int_body toolchain/interp/int_world toolchain/interp/int_state \
    toolchain/interp/int_builtin toolchain/interp/int_exec toolchain/interp/int_run \
    toolchain/interp/int_admit
"$tmp/tests"

# Include an unseen point on each side of the representable range.
mkdir -p "$tmp/library/src" "$tmp/cache"
# Use the original input bytes behind the recorded learn.json.
recorded="$root/toolchain/learn/exact/recorded-array.txt"
sed -n '1p' "$recorded" > "$tmp/rows.json"
"$tmp/fit" --examples "$tmp/rows.json" > "$tmp/draft"
model="$tmp/library/src/model"
sed '/^\/\/ declaration$/,$d' "$tmp/draft" > "$model.mkt"
sed '1,/^\/\/ declaration$/d' "$tmp/draft" > "$model.spec.mkt"
grep -q 'ensures result\[0\]' "$model.spec.mkt"
grep -q 'ensures result\[1\]' "$model.spec.mkt"
# Compare the selected examples with an independent fixture.
test "$(grep -c '^example ' "$model.spec.mkt")" = 16
cat > "$tmp/expected" <<'EOF'

example predict(0, false) admits [0, 1];
example predict(0, true) admits [1, 1];
example predict(0, false) forbids [1, 1];
EOF
while IFS= read -r expected; do
    grep -Fxq "$expected" "$model.spec.mkt"
done < "$tmp/expected"
"$tmp/fit" --wide-rows > "$tmp/large.json"
"$tmp/fit" --examples "$tmp/large.json" > "$tmp/large"
test "$(grep -c '^example ' "$tmp/large")" = 22
cat > "$tmp/main.mkt" <<'EOF'
mod model;
fn main() {
    for i in 0usize..5 {
        let x = i as BigInt;
        let a = model::predict(x,false);
        let b = model::predict(x,true);
        assert (a[0] as int) == 3*x && (b[0] as int) == 3*x+1;
        assert (a[1] as int) == 1-2*x && a[1] == b[1];
    }
    let outside = 1BigInt << 300;
    let low = model::predict(-outside,false);
    let high = model::predict(outside,true);
    assert low[0] == -32768 && low[1] == 32767;
    assert high[0] == 32767 && high[1] == -32768;
}
EOF

# A miss must leave no partial source. Accept only a limit that was
# confirmed by rerunning the search from the original partition.
printf '%s\n' '[[0,0],[1,4],[2,9],[3,0]]' > "$tmp/noisy.json"
set -- --examples "$tmp/noisy.json" --architecture constant
status=0
"$tmp/fit" "$@" > "$tmp/partial" 2> "$tmp/reason" || status=$?
test "$status" = 1
test ! -s "$tmp/partial"
grep -Fq 'rerun with --max-error 5.' "$tmp/reason"
"$tmp/fit" "$@" --max-error 5 > "$tmp/accepted"
grep -Fq 'ensures result == 4;' "$tmp/accepted"
sed '/^\/\/ declaration$/,$d' "$tmp/accepted" > "$tmp/constant.mkt"
cat >> "$tmp/constant.mkt" <<'EOF'
fn main() {
    for i in 0usize..4 {
        assert predict(i as BigInt) == 4;
    }
}
EOF
sh toolchain/build-tool.sh "$seed" "$tmp/constant.mkt" "$tmp/constant"
"$tmp/constant"

# The seed has no [i16; 2] return type. Run the generated array library
# unchanged through the complete compiler and interpreter when provided.
if [ -n "$driver" ]; then
    cat > "$tmp/library/Kamotsu.toml" <<'EOF'
[package]
name = "learned"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[library]
modules = ["model"]
EOF
    export XDG_CACHE_HOME="$tmp/cache"
    probe() {
        "$driver" --package "$tmp/$1" proof-coverage --report "$tmp/$1.json"
        test ! -e "$tmp/$1/Kamotsu.lock"
    }
    probe library
    "$tmp/fit" --pick "$tmp/library.json" --examples "$tmp/rows.json" > "$tmp/selected"
    sed '/^\/\/ declaration$/,$d' "$tmp/selected" | cmp - "$model.mkt"
    sed '1,/^\/\/ declaration$/d; /^\/\/ selection$/,$d' "$tmp/selected" > "$tmp/final.spec"
    sed '/^$/,$d' "$model.spec.mkt" > "$tmp/want-spec"
    cat "$tmp/expected" >> "$tmp/want-spec"
    cmp "$tmp/want-spec" "$tmp/final.spec"
    grep -Fqx '{"examples":{"admits":2,"candidates":16,"derived_from_formula":0,"forbids":1,"kept":3,"not_proved":[],"source":"observations"}}' "$tmp/selected"

    refuse() {
        status=0
        "$tmp/fit" --pick "$@" > "$tmp/partial" 2> "$tmp/reason" || status=$?
        test "$status" = 1
        test ! -s "$tmp/partial"
        grep -Fxq 'proof coverage does not match the generated contract examples' "$tmp/reason"
    }
    # Replay results must match the proposed package and all of its goals.
    refuse "$tmp/library.json" --examples "$tmp/noisy.json" --architecture constant --max-error 5
    for edit in 's/@example2#d.example.1/@example1#d.example.1/' \
                's/"class": "example"/"class": "postcondition"/' \
                's/"profile": "makoto-linear\/4"/"profile": "other"/' \
                's|"evidence_profile": "makoto-linear/4"|"evidence_profile": "makoto-linear/4-other/1"|' \
                '/"id": "model::@example2#d.example.1"/d' \
                's/"open": 0/"open": 1/' \
                's/"package": "learned"/"package": "other"/'; do
        sed "$edit" "$tmp/library.json" > "$tmp/invalid.json"
        refuse "$tmp/invalid.json" --examples "$tmp/rows.json"
    done
    mkdir -p "$tmp/bad/src"
    cp "$tmp/library/Kamotsu.toml" "$tmp/bad/"
    cp "$model.mkt" "$tmp/bad/src/"
    sed 's/admits \[0, 1\]/admits [1, 1]/' "$model.spec.mkt" > "$tmp/bad/src/model.spec.mkt"
    probe bad
    grep -Fq '"open": 1,' "$tmp/bad.json"
    grep -A2 -F '"id": "model::@example1#d.example.2"' "$tmp/bad.json" | grep -q '"replayed": false'
    refuse "$tmp/bad.json" --examples "$tmp/rows.json"

    # Keep the released Core, proofs and lock together. Recheck from
    # the source after the lock has reproduced the entire release.
    release_dir() {
        if [ -d target/release ]; then
            (cd target/release && pwd -P)
        else
            printf '%s/target/releases/%s\n' "$PWD" "$(cat target/release)"
        fi
    }
    verify_release() {
        "$driver" build --release --unreviewed --native-proofs
        out=$(release_dir)
        "$driver" verify --unreviewed "$out/learned.ofuda" "$out/learned"
        "$tmp/fit" --verify-core "$out/learned" --examples "$tmp/$1.json"
        cp -R "$out" "$tmp/$1.first"
        cp Kamotsu.lock "$tmp/$1.lock"
        "$driver" build --release --unreviewed --locked
        test "$(release_dir)" = "$out"
        diff -r "$tmp/$1.first" "$out"
        cmp "$tmp/$1.lock" Kamotsu.lock
        "$driver" verify --unreviewed "$out/learned.ofuda" "$out/learned"
    }

    # Probe eight observations and three derived inputs with large coefficients.
    mkdir -p "$tmp/wide/src"
    cp "$tmp/library/Kamotsu.toml" "$tmp/wide/"
    sed '/^\/\/ declaration$/,$d' "$tmp/large" > "$tmp/wide/src/model.mkt"
    sed '1,/^\/\/ declaration$/d' "$tmp/large" > "$tmp/wide/src/model.spec.mkt"
    probe wide
    status=0
    "$tmp/fit" --pick "$tmp/wide.json" --examples "$tmp/large.json" > "$tmp/kept" 2> "$tmp/reason" || status=$?
    if [ "$status" = 0 ]; then
        sed '/^\/\/ declaration$/,$d' "$tmp/kept" | cmp - "$tmp/wide/src/model.mkt"
        sed '1,/^\/\/ declaration$/d; /^\/\/ selection$/,$d' "$tmp/kept" > "$tmp/wide/src/model.spec.mkt"
        grep -Fq ' admits ' "$tmp/wide/src/model.spec.mkt"
        grep -Fq ' forbids ' "$tmp/wide/src/model.spec.mkt"
        "$driver" --package "$tmp/wide" check
        "$driver" --package "$tmp/wide" prove
        (
            cd "$tmp/wide"
            verify_release large
        )
    else
        test "$status" = 1
        test ! -s "$tmp/kept"
        for phrase in 'contract examples do not prove' 'Open obligations: model::@example' \
                      'of 11 candidates' 'Nothing was written'; do
            grep -Fq "$phrase" "$tmp/reason"
        done
    fi
    # Regenerate all proofs against the smaller specification.
    cp "$tmp/final.spec" "$model.spec.mkt"
    mkdir -p "$tmp/run/src"
    cp "$model.mkt" "$model.spec.mkt" "$tmp/main.mkt" "$tmp/run/src/"
    sed '/^\[library\]$/,$d' "$tmp/library/Kamotsu.toml" > "$tmp/run/Kamotsu.toml"
    "$driver" --package "$tmp/run" run
    "$driver" --package "$tmp/library" prove
    "$driver" --package "$tmp/library" test --native
    (
        cd "$tmp/library"
        # The report fixture must identify this exact generated library.
        pin=$(sed -n 's/^  "review_digest": "\([^"]*\)",$/\1/p' "$recorded")
        tree=$(sed -n 's/^  "output_sources": "\([^"]*\)",$/\1/p' "$recorded")
        test -n "$pin"
        test -n "$tree"
        "$driver" review --expect-review "$pin"
        verify_release rows
        grep -Fq "\"tree\":\"$tree\"" "$out/learned.ofuda"
        # Changing only the second output of a single row must be caught.
        sed 's/\[12,-7\]/[12,-8]/' "$tmp/rows.json" > "$tmp/other.json"
        sed 's/"i16"/"i32"/' "$tmp/rows.json" > "$tmp/width.json"
        verify_refusal() {
            reason=$1
            shift
            status=0
            "$tmp/fit" --verify-core "$out/learned" "$@" > "$tmp/partial" 2> "$tmp/reason" || status=$?
            test "$status" = 1
            test ! -s "$tmp/partial"
            grep -Fxq "$reason" "$tmp/reason"
        }
        verify_refusal 'emitted code disagrees with the fitted model' --examples "$tmp/other.json" --architecture table
        verify_refusal "the edit changed the target's signature" --examples "$tmp/width.json"
        mkdir -p "$tmp/changed/src"
        cp Kamotsu.toml Kamotsu.lock "$tmp/changed/"
        cp src/model.spec.mkt "$tmp/changed/src/"
        sed 's/let value = 3 \* x0/let value = 4 * x0/' src/model.mkt > "$tmp/changed/src/model.mkt"
        if cmp -s src/model.mkt "$tmp/changed/src/model.mkt"; then exit 1; fi
        cd "$tmp/changed"
        status=0
        "$driver" verify --unreviewed "$out/learned.ofuda" "$out/learned" > "$tmp/refusal" 2>&1 || status=$?
        test "$status" = 1
        grep -Fq 'error[O0701]' "$tmp/refusal"
        grep -Fq 'obligations[model::predict_output0#s13.postcondition.1].goal' "$tmp/refusal"
    )
    echo 'Generated array library passed replay, native tests and a locked local release'
fi
echo 'Exact example fits passed'
