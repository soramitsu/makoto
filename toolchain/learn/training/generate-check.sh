#!/bin/sh
# Test generation of fresh Learn declarations against the checked teacher.
set -eu
[ "$#" -eq 3 ] || { echo 'usage: generate-check.sh SEED MAKOTOC KAMOTSU' >&2; exit 2; }
case $1 in /*) seed=$1 ;; *) seed=$PWD/$1 ;; esac
case $2 in /*) front=$2 ;; *) front=$PWD/$2 ;; esac
case $3 in /*) driver=$3 ;; *) driver=$PWD/$3 ;; esac
cd "$(dirname "$0")/../../.."
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-generate.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
export TMPDIR="$tmp" XDG_CACHE_HOME="$tmp/cache" HOME="$tmp/home"
mkdir "$HOME" "$XDG_CACHE_HOME"
modules=toolchain/base/diag
add() {
    prefix=$1
    shift
    for name do modules="$modules toolchain/$prefix$name"; done
}
add syntax/syn_ ast check codes lex parse unicode format
add certify/cert_ text number value json digest codes files manifest names policy report schema semver sources toml
add sources/src_ git graph lock object strict toml control
add core/ wire declarations execution specs
add image/ image core_ids core_types
add validate/val_ print diag types spec flow profile body records graph items
add interp/int_ big heap types code eval sched body world state builtin exec run report show admit
add prove/ pv_pretty
add learn/ real
add learn/big/ domain
add learn/extrema/ heap
add learn/plane/ report
add learn/geometry/ forms views
add learn/general/ model fit network tree bounded boosted ordered write distinct general_pool parameters general_search
add learn/dynamic/ element layout inputs columns
add src/ tokens lex
add learn/writers/ labels row_layout observe tree_input
add learn/records/ branches panel record_core emit
add learn/package/lpkg_ options snapshot body
add learn/evaluate_command/leval_ types json
add learn/minimize_command/lmin_ json wide shape
add learn/benchmark_command/lbench_ json
add learn/lookup_command/llook_ signature
add learn/structured_command/lstr_ body model
add learn/graph_command/lgra_ text dynamic records
add learn/numeric_command/lnum_ read rows shape dynamic measure heads text exact report fit
add learn/training/ltrain_ generate_values generate numeric
standard="binary64 byte_index byte_writer bytes decimal directory file_args file_buffer file_snapshot float_shortest fs git_tree hex json json_filter
    json_object json_order json_string json_text json_value little_endian makoto_digest path sha256 unicode utf8"
# shellcheck disable=SC2086
OPTIMIZE=${OPTIMIZE:--O0} sh toolchain/build-tool.sh "$seed" toolchain/learn/training/ltrain_generate_test.mkt \
    "$tmp/generate" --host --std "$standard" -- $modules
if [ -n "${MAKOTO_TOOL_SOURCES:-}" ]; then exit 0; fi

# Keep the original general teachers intact. The scale module also checks
# implementation-local examples and a borrowed record with signed leaves.
mkdir -p "$tmp/fixture" "$tmp/out/src"
cp -R examples/learn-general/src "$tmp/fixture/"
sed 's/"calibration"\]/"calibration", "scale"\]/' examples/learn-general/Kamotsu.toml > "$tmp/fixture/Kamotsu.toml"
cd "$tmp"
cat > fixture/src/scale.spec.mkt <<'MKT'
pub fn twice(x: u8) -> u16 ensures result == 2 * x;

#[derive(Copy)]
pub struct Pair {
    pub coords: [i8; 2],
    pub active: bool,
}

pub fn original(p: &Pair) -> Pair
    ensures result.coords[0] == p.coords[1]
    ensures result.coords[1] == p.coords[0]
    ensures result.active == p.active;

example original(Pair { coords: [2, 4], active: true }) admits Pair { coords: [4, 2], active: true };
example original(Pair { coords: [2, 4], active: false }) forbids Pair { coords: [2, 4], active: false };
MKT
cat > fixture/src/scale.mkt <<'MKT'
pub fn twice(x: u8) -> u16 { 2 * (x as u16) }
example twice(42) admits 84;
example twice(3) forbids 7;

pub fn original(p: &Pair) -> Pair {
    Pair { coords: [p.coords[1], p.coords[0]], active: p.active }
}
MKT
cp fixture/Kamotsu.toml out/
cp fixture/src/meter.* fixture/src/exposure.* out/src/
"$front" emit-core "$tmp/fixture" > fixture.core
./generate
"$front" check "$tmp/out"
"$driver" --package "$tmp/out" test --native
echo "Learn target generation checks passed"
