#!/bin/sh
# Run the exact command tests, then compile and execute both printed models.
# An optional second argument verifies the same source with Makoto Kamotsu.
set -eu
root=$(CDPATH='' cd "$(dirname "$0")/../../.." && pwd -P)
seed=${1:-$root/target/toolchain/makoto-seed}
case "$seed" in /*) ;; *) seed=$PWD/$seed ;; esac
driver=${2:-}
case "$driver" in ''|/*) ;; *) driver=$PWD/$driver ;; esac
cd "$root"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-exact-command.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
OPTIMIZE=${OPTIMIZE:--O0}
export OPTIMIZE
sh toolchain/build-tool.sh "$seed" toolchain/learn/exact/command_test.mkt "$tmp/emit" \
    --tests "$tmp/tests" --std 'bytes byte_index byte_writer decimal hex little_endian unicode utf8 json json_string' -- \
    toolchain/base/diag toolchain/certify/cert_text \
    toolchain/syntax/syn_ast toolchain/syntax/syn_codes toolchain/syntax/syn_unicode \
    toolchain/syntax/syn_lex toolchain/syntax/syn_check toolchain/syntax/syn_parse toolchain/syntax/syn_utf8 \
    toolchain/learn/big/domain toolchain/learn/big/quotient toolchain/learn/big/index \
    toolchain/learn/general/distinct toolchain/learn/exact/sampler toolchain/learn/exact/options \
    toolchain/learn/exact/features toolchain/learn/exact/models \
    toolchain/learn/exact/lex_request toolchain/learn/exact/lex_request_tests \
    toolchain/learn/exact/lex_decl toolchain/learn/exact/lex_decl_tests \
    toolchain/learn/exact/lex_formula toolchain/learn/exact/lex_formula_tests \
    toolchain/learn/exact/lex_division toolchain/learn/exact/lex_division_tests \
    toolchain/learn/exact/lex_result toolchain/learn/exact/lex_result_tests \
    toolchain/learn/exact/lex_render toolchain/learn/exact/lex_render_tests \
    toolchain/learn/exact/lex_signature toolchain/learn/exact/lex_signature_tests \
    toolchain/learn/exact/ratio toolchain/learn/extrema/heap toolchain/learn/exact/interval toolchain/learn/exact/linear \
    toolchain/learn/exact/minimax toolchain/learn/exact/basis toolchain/learn/exact/compact \
    toolchain/learn/exact/fitting toolchain/learn/exact/cuts toolchain/learn/exact/segments \
    toolchain/learn/exact/planes toolchain/learn/exact/planes_tree toolchain/learn/exact/search
"$tmp/tests"
"$tmp/emit" > "$tmp/model.mkt"
sh toolchain/build-tool.sh "$seed" "$tmp/model.mkt" "$tmp/model"
"$tmp/model"
if [ -n "$driver" ]; then
    mkdir -p "$tmp/package/src" "$tmp/cache"
    cp "$tmp/model.mkt" "$tmp/package/src/main.mkt"
    cat > "$tmp/package/Kamotsu.toml" <<'EOF'
[package]
name = "learn_exact"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"
EOF
    XDG_CACHE_HOME="$tmp/cache" "$driver" --package "$tmp/package" run
fi
echo 'Exact command tests and generated models passed'
