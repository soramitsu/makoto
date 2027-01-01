#!/bin/sh
# Check the source adapter independently of the canonical model writer.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
host=$here/../../..
tools=${1:-$host/../target/toolchain}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/model-reader-test.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
reader=${2:-$tmp/lower}
if [ "$#" -lt 2 ]; then sh "$here/build.sh" "$tools/makoto-seed" "$reader"; fi

# The locked Reading fixture requires the isolated array compiler.
fixture=$here/../../memory/wide/cases
"$tools/makoto-package" lock "$fixture" > "$tmp/lock"
"$tools/makoto-package" locked "$fixture" "$tmp/lock" > "$tmp/reading"
if [ -z "${MEMORY_ARRAY_TOOLS:-}" ]; then
    MEMORY_ARRAY_TOOLS=$tmp/arrays
    sh "$host/maintainer/array-options/build.sh" "$tools/makoto-seed" "$MEMORY_ARRAY_TOOLS" check
fi
"$MEMORY_ARRAY_TOOLS/checked" < "$tmp/reading" > "$tmp/reading.c"
"$reader" tone exact < "$tmp/reading" > "$tmp/exact"
"$reader" tone preview < "$tmp/reading" > "$tmp/preview"
jq -e '.consts == [] and (.fns|length) == 1 and (.types|length) == 2
    and .types[0].Struct.fields == [{name:"level",ty:{Int:"U32"}},{name:"peak",ty:{Int:"U32"}}]
    and .types[1].Struct.fields == [
        {name:"channels",ty:{Array:[{Int:"U8"},24]}},{name:"frame",ty:{Int:"U64"}},
        {name:"active",ty:"Bool"},{name:"history",ty:{Option:{Array:[{Int:"U32"},2]}}},
        {name:"signal",ty:{Struct:0}}]
    and all(.types[]; .Struct.copy and (.Struct.linear == false))
    and .fns[0] == {test:false,partial:false,effects:[],intrinsic:null,params:[{local:0,mode:"Ref"}],
        locals:[{ghost:false,ty:{Struct:1}},{ghost:false,ty:{Int:"U32"}}],ret:{Int:"U32"},
        body:[{kind:{Let:{dst:1,rv:{Load:{local:0,proj:[{Field:4},{Field:0}]}}}}},
              {kind:{Return:{value:{Copy:1}}}}]}' "$tmp/exact" >/dev/null
jq -e --slurpfile e "$tmp/exact" '.types == $e[0].types and (.fns|length) == 2
    and .fns[1] == $e[0].fns[0] and .fns[0] == (.fns[1] | .body[0].kind =
        {Call:{args:[{Shared:{local:0,proj:[]}}],callee:{Fn:1},dst:1,ghost_args:[]}})' \
    "$tmp/preview" >/dev/null

# A shared subrecord is passed through two calls. The unselected
# declaration and similarly named function in another module stay out.
cat > "$tmp/chain" <<'MKT'
mod demo;
mod other;
fn main() {}
#file demo
#[derive(Copy)]
pub struct Pair { left:u8, right:u8, }
#[derive(Copy)]
pub struct Row { name: [u8; 8], first: Pair, next: Pair }
pub fn read(a: &Pair) -> u8 { a.right }
pub fn middle(r: &Row) -> u8 { read(&r.next) }
pub fn outer(head: Row) -> u8 { middle(&head) }
pub fn unused(x: u8) -> u8 { if x == 0 { 4u8 } else { x } }
#file other
pub fn read(b: bool) -> bool { !b }
MKT
"$tools/makoto-checked" < "$tmp/chain" > "$tmp/chain.c"
"$reader" demo outer < "$tmp/chain" > "$tmp/outer"
jq -e '(.fns|length) == 3 and (.types|length) == 2
    and .fns[0].params[0].mode == "Value" and .fns[0].body[0].kind.Call.callee.Fn == 1
    and .fns[1].body[0].kind.Call.callee.Fn == 2
    and .fns[1].body[0].kind.Call.args == [{Shared:{local:0,proj:[{Field:2}]}}]
    and .fns[2].body[0].kind.Let.rv.Load == {local:0,proj:[{Field:1}]}' "$tmp/outer" >/dev/null

reject() {
    expected=$1
    shift
    rc=0
    "$reader" "$@" > "$tmp/out" 2> "$tmp/err" || rc=$?
    if [ "$rc" -ne "$expected" ] || [ -s "$tmp/out" ]; then
        echo "unexpected status or output for $* ($rc)" >&2
        exit 1
    fi
}
reject 2 tone < "$tmp/reading"
reject 2 tone 'bad::entry' < "$tmp/reading"
reject 2 tone exact extra < "$tmp/reading"
reject 1 unknown exact < "$tmp/reading"
reject 1 tone reading < "$tmp/reading"
reject 1 demo unused < "$tmp/chain"
for edit in \
    's/{ r.signal.level }/{ r.signal.level; 4u32 }/' \
    's/{ r.signal.level }/{ if false { 1u32 } else { r.signal.level } }/' \
    's/{ r.signal.level }/{ r.frame }/' \
    's/{ r.signal.level }/{ r.signal.missing }/' \
    's/{ exact(\&r) }/{ exact(\&r.signal) }/' \
    's/{ exact(\&r) }/{ preview(\&r) }/' \
    's/{ exact(\&r) }/{ exact(r) }/' \
    's/{ exact(\&r) }/{ exact(\&r); 4u32 }/' \
    '/^pub fn exact.*{/p' \
    '/^#file tone/p' \
    '/^pub fn exact.*{/s/pub fn/partial fn/' \
    '/^pub fn exact.*{/s/pub fn/#[test] fn/' \
    '/^pub fn exact.*{/s/u32 {/u32 uses io {/' \
    '/^pub fn exact.*u32$/s/u32/u16/' \
    '/^pub fn exact.*u32$/s/pub fn/fn/' \
    '/^pub fn exact.*u32$/s/(r:/(other:/' \
    '/^pub fn exact.*u32$/s/\&Reading/Reading/' \
    '/^    pub peak:/s/peak/level/' \
    '/^#\[derive(Copy)\]/d'
do
    sed "$edit" "$tmp/reading" > "$tmp/bad"
    reject 1 tone preview < "$tmp/bad"
done
echo 'Record reader lowerer matched the direct, forwarding and nested cases and refused unsupported inputs.'
