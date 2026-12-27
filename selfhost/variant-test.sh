#!/bin/sh
# Check envelope decoding only. Mode 0 or 1 selects the expected contextual
# preparation independently. Mode 2 selects the other supported translations.
# Mode 3 checks the separate standard direct envelope.
set -eu
compiler=${1:?supply the path to the Makoto bootstrap compiler}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-variant.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

cat > "$tmp/main.mkt" <<'MKT'
mod variant;
mod files;
mod witness;
use variant::contextual_weights;
use variant::other_weights;
use witness::witness_weights;
use files::argument;
use files::read_file;

fn main() -> u8 uses env, fs, alloc, io {
    let mut base: Vec<u8> = vec_new();
    let mut goal: Vec<u8> = vec_new();
    let mut id: Vec<u8> = vec_new();
    let mut mode: Vec<u8> = vec_new();
    let mut path: Vec<u8> = vec_new();
    let mut s: Vec<u8> = vec_new();
    if !argument(1, &mut base) { return 2; }
    if !argument(2, &mut goal) { return 2; }
    if !argument(3, &mut id) { return 2; }
    if !argument(4, &mut mode) { return 2; }
    if !argument(5, &mut path) { return 2; }
    if mode.len() != 1 || mode[0] < 48 || mode[0] > 51 { return 2; }
    if !read_file(&path, &mut s) { return 2; }
    let mut start: usize = s.len();
    if mode[0] == 51 { start = witness_weights(&s, &base, &goal, &id); }
    else if mode[0] == 50 { start = other_weights(&s, &base, &goal, &id); }
    else { start = contextual_weights(&s, &base, &goal, &id, mode[0] == 49); }
    if start >= s.len() { return 1; }
    print_bytes(&s[start..s.len() - 1]);
    return 0;
}
MKT
cp "$here/tools/variant.mkt" "$here/tools/witness.mkt" "$here/tools/witness.spec.mkt" "$here/tools/files.mkt" "$tmp/"
cp "$here/tools/files.spec.mkt" "$here/tools/variant.spec.mkt" "$tmp/"
"$here/input.sh" "$tmp" variant files witness > "$tmp/test.mkt"
"$compiler" < "$tmp/test.mkt" > "$tmp/test.c"
"${CC:-cc}" -std=c11 -O2 -Werror=return-type "$tmp/test.c" -o "$tmp/reader"

check() {
    printf '%s' "$3" > "$tmp/in"
    status=0
    "$tmp/reader" "${5:-$base}" "${6:-$goal}" "${7:-$id}" "$2" "$tmp/in" > "$tmp/out" || status=$?
    if [ -n "$4" ]; then
        printf '%s' "$4" > "$tmp/expected"
        [ "$status" -eq 0 ] && cmp "$tmp/out" "$tmp/expected" && return 0
    else
        [ "$status" -eq 1 ] && [ ! -s "$tmp/out" ] && return 0
    fi
    echo "Unexpected witness reader result for $1 (status $status)" >&2
    exit 1
}

# Captured from makoto_seed.evidence/0da41683...30bb.
base=sha256:6ae40d30d34f6ec3bb594c07d074fd208012ce1f8878b1ca7392e6bf1f39eda5
goal=sha256:3921064ba0697900f025115a1ba0007432155e574743b5926a0439ab173e73be
id='compiler::@example1#d.example.1'
prefix=$(printf '{"base":"%s","goal":"%s","id":"%s",' "$base" "$goal" "$id")
fields='"profile":"makoto-linear/4","translation":"contextual","weights":'
ordinary="$prefix${fields}[[1]]}"
check ordinary 0 "$ordinary" '[[1]]'
# Only prepared closed-constructor examples of the exact supported shape.
closed='"prepared":true,"profile":"makoto-linear/4-closed-constructor/1","translation":"contextual","weights":'
check constructor 1 "$prefix${closed}[[1]]}" '[[1]]'
check constructor-wrong-mode 0 "$prefix${closed}[[1]]}" ''
check constructor-weight 1 "$prefix${closed}[[2]]}" ''
check constructor-extra 1 "$prefix${closed}[[1]],\"x\":1}" ''
check constructor-unprepared 0 "$prefix${closed#*,}[[1]]}" ''
check wrong-mode 1 "$ordinary" ''
check explicit-false 0 "${prefix}\"prepared\":false,${fields}[[1]]}" ''
check wrong-base 0 "$ordinary" '' "$goal"
check wrong-goal 0 "$ordinary" '' "$base" "$base"
check wrong-id 0 "$ordinary" '' "$base" "$goal" "${id}2"
# Even matching inputs must not introduce invalid unescaped JSON bytes
# or uppercase hex into the identity prefix.
upper=$(printf %s "$base" | sed 's/6ae4/6AE4/')
check uppercase 0 "$(printf %s "$ordinary" | sed 's/6ae4/6AE4/')" '' "$upper"
check embedded-quote 0 "$(printf %s "$ordinary" | sed 's/compiler/comp"iler/')" '' \
    "$base" "$goal" 'comp"iler::@example1#d.example.1'
check unknown-field 0 "${prefix}\"cuts\":[1],${fields}[[1]]}" ''
check wrong-profile 0 "$(printf %s "$ordinary" | sed 's|linear/4|linear/3|')" ''
check wrong-selector 0 "$(printf %s "$ordinary" | sed 's/contextual/direct/')" ''
check truncated 0 "${ordinary%?}" ''
check trailing 0 "$ordinary " ''

# Captured from makoto_seed.evidence/3f0d4ed7...bfbb. The prepared goal
# has three distinct branches whose zero multipliers must be preserved.
base=sha256:ea29ea675b91424f141440cb89f7823450de10415dae0543edfd2960f4a7557a
goal=sha256:2f6aceb4b9a72441ed869954bfdf522d259057f9a847a426039f16b15caf9c97
id='lex::same_token#s12.postcondition.1'
prefix=$(printf '{"base":"%s","goal":"%s","id":"%s","prepared":true,' "$base" "$goal" "$id")
weights='[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1]]'
prepared="$prefix$fields$weights}"
check prepared 1 "$prepared" "$weights"
check unexpected-preparation 0 "$prepared" ''
check duplicate-mode 1 "${prefix}\"prepared\":true,$fields$weights}" ''
check wrong-selector 1 "$(printf %s "$prepared" | sed 's/contextual/focused/')" ''
check wrong-order 1 "$(printf %s "$prepared" | sed 's/"prepared":true,"profile":"makoto-linear\/4"/"profile":"makoto-linear\/4","prepared":true/')" ''
for bad in '[]' '[[]]' '[[0,0]]' '[[01]]' '[[1],[]]' '[[1],]' '[[9223372036854775808]]'
do
    check "$bad" 1 "$prefix$fields$bad}" ''
done

# Real unprepared sparse envelope from makoto_seed.evidence/47e27e0e...a17a.
# This checks the canonical standalone wire shape only.
base=sha256:a6242f36b3e8a8e68ce08a9f9cdda45afc24d74603c09bf532ec8163272ef094
goal=sha256:4e62f107864571685e144288c0c8e7773c6acfe445b54c4fbbe06799504c4574
id='scan::infer#s65.postcondition.1'
prefix=$(printf '{"base":"%s","goal":"%s","id":"%s",' "$base" "$goal" "$id")
fields='"profile":"makoto-linear/4","translation":"sparse","weights":'
check sparse-leaf 2 "$prefix${fields}[[1]]}" '[[1]]'
check sparse-branches 2 "$prefix${fields}[[1,0],[0,2]]}" '[[1,0],[0,2]]'
for weights in '[]' '[[]]' '[[0]]' '[[01]]' '[[1],[]]' '[[1],[0]]' '[[1],[ 1]]' '[[9223372036854775808]]'; do
    check sparse-invalid 2 "$prefix$fields$weights}" ''
done
for extra in '"prepared":true,' '"prepared":false,' '"steps":[],' '"components":[],'; do
    check sparse-extra 2 "$prefix$extra${fields}[[1]]}" ''
done
check sparse-rebound 2 "$prefix${fields}[[1]]}" '' "$base" "$goal" "${id}x"
check sparse-direct 3 "$prefix${fields}[[1]]}" ''
check sparse-contextual 0 "$prefix${fields}[[1]]}" ''

# Actual frames envelope from the const-enabled compiler release.
base=sha256:3899ab2720ce9f96f5b3818ed2e82d4e15758cd07abd3c23a7344e10138f0eb0
goal=sha256:269158b08a21c3ee207eda41c9a79f96f2926c16e4183cf5c3089adf5f7536ec
id='modules::constant_item#s113.postcondition.2'
head=$(printf '{"base":"%s",' "$base")
binding=$(printf '"goal":"%s","id":"%s",' "$goal" "$id")
profile='"profile":"makoto-linear/4","translation":'
prefix="$head$binding$profile"
check frames 2 "${prefix}\"frames\",\"weights\":[[1]]}" '[[1]]'
for rule in bounds congruence affine integer_relations
do
    start="${prefix}\"$rule\",\"weights\":"
    check "$rule" 2 "${start}[[1]]}" '[[1]]'
    check "$rule-row" 2 "${start}[[1,1]]}" ''
    check "$rule-branch" 2 "${start}[[1],[1]]}" ''
done
for rule in focused sliced abstract grounded arithmetic_classes polynomial computed expanded relational integer_cuts
do
    check "$rule" 2 "${prefix}\"$rule\",\"weights\":[[1],[0,1,0]]}" '[[1],[0,1,0]]'
    check "$rule-empty" 2 "${prefix}\"$rule\",\"weights\":[]}" ''
done
for bad in direct contextual pruned tree unknown components cases case_components control
do
    check "$bad" 2 "${prefix}\"$bad\",\"weights\":[[1]]}" ''
done
tail='"focused","weights":[[1]]}'
check prepared-leaf 2 "$head${binding}\"prepared\":true,$profile$tail" '[[1]]'
check explicit-false-leaf 2 "$head${binding}\"prepared\":false,$profile$tail" ''
check invalid-profile 2 "$head${binding}\"profile\":\"makoto-linear/3\",\"translation\":$tail" ''
check extra-field 2 "$head${binding}\"steps\":[],$profile$tail" ''
check extra-byte 2 "$prefix$tail " ''

# The component orderings are from the release. Use short synthetic
# branch arrays to test possible partitions, repeated leaves and limits.
control="${head}\"components\":[\"congruence\"],$binding${profile}\"control\",\"weights\":"
check control 2 "${control}[[1]]}" '[[1]]'
check control-extra-leaf 2 "${control}[[1],[1]]}" ''
check control-missing-leaf 2 "${control}[]}" ''
cases='["bounds","abstract","bounds","abstract","bounds","bounds","bounds","bounds"]'
case_prefix="${head}\"components\":$cases,$binding${profile}\"cases\",\"weights\":"
parts='[[1],[1,0],[0,1],[1],[1,1],[1],[1],[1],[1]]'
check cases 2 "$case_prefix$parts}" "$parts"
# The 150 flattened branches of expr::expr#s761.postcondition.1 span
# eight leaves. Synthetic weights exercise the same selector order.
many=$(awk 'BEGIN {for(i=0;i<72;i++)printf ",[1,1]"}')
long="[[1]$many,[1]$many,[1],[1],[1],[1]]"
check long-cases 2 "$case_prefix$long}" "$long"
check long-trailing 2 "$case_prefix$long} " ''
check long-wrong-open 2 "$case_prefix(${long#?}}" ''
check cases-missing 2 "${case_prefix}[[1],[1],[1]]}" ''
check cases-tail 2 "$case_prefix${parts%?},[1,0]]}" ''
# symbols::result_type emits one direct matrix and a bounds leaf.
split="$head"'"components":["direct","bounds"],'"$binding$profile"'"case_components","weights":'
check split 2 "$split"'[[1,0],[0,1],[1]]}' '[[1,0],[0,1],[1]]'
check split-missing 2 "$split"'[[1]]}' ''
check split-order 2 "$split"'[[1],[1,0]]}' ''
check split-zero 2 "$split"'[[0,0],[1]]}' ''
check split-trailing 2 "$split"'[[1],[1]]} ' ''
components='["bounds","arithmetic_classes"]'
multi="${head}\"components\":$components,$binding${profile}\"components\",\"weights\":"
sparse=$(printf %s "$multi" | sed 's/"bounds"/"sparse"/')
check sparse 2 "${sparse}[[0,1],[2]]}" '[[0,1],[2]]'
check sparse-missing 2 "${sparse}[[0,1]]}" ''
check sparse-empty 2 "${sparse}[[0,0],[2]]}" ''
check components 2 "${multi}[[1],[0,1,2],[1,1]]}" '[[1],[0,1,2],[1,1]]'
limit=$(awk 'BEGIN {for(i=0;i<128;i++)printf ",[1,1]"}')
# Arithmetic-class extraction starts with up to 224 rows and can append
# one row per disequality split (at most three). Neither direct nor
# contextual weights may inherit this limit. As with the rest of this
# script these tests exercise the wire reader, not matrix semantics.
class_leaf="${prefix}\"arithmetic_classes\",\"weights\":"
direct="${prefix}\"direct\",\"weights\":"
focused="${prefix}\"focused\",\"weights\":"
ordinary_multi=$(printf %s "$multi" | sed 's/arithmetic_classes/direct/')
check full-component 2 "${ordinary_multi}[[1]$limit]}" "[[1]$limit]"
check overfull-component 2 "${ordinary_multi}[[1]$limit,[1,1]]}" ''
for n in 128 129 132 158 224 225 226 227 228
do
    row=$(awk -v n="$n" 'BEGIN {for (i=1;i<n;i++)printf "0,";printf "1"}')
    expected=
    if [ "$n" = 128 ]; then expected="[[$row]]"; fi
    check "direct-$n" 3 "${direct}[[$row]]}" "$expected"
    check "focused-$n" 2 "${focused}[[$row]]}" "$expected"
    expected=
    if [ "$n" = 128 ]; then expected="[[1],[$row]]"; fi
    check "component-direct-$n" 2 "${ordinary_multi}[[1],[$row]]}" "$expected"
    expected=
    if [ "$n" != 228 ]; then expected="[[$row],[1],[1],[1]]"; fi
    check "classes-$n" 2 "${class_leaf}[[$row],[1],[1],[1]]}" "$expected"
    expected=
    if [ "$n" != 228 ]; then expected="[[1],[$row],[1],[1],[1]]"; fi
    check "component-classes-$n" 2 "${multi}[[1],[$row],[1],[1],[1]]}" "$expected"
    check "classes-before-singleton-$n" 2 "${multi}[[$row],[1]]}" ''
done
# Flattened leaves may admit more than one partition. A wide branch
# must stay in the arithmetic-class leaf of a valid partition.
mixed='["direct","arithmetic_classes","bounds"]'
mixed_head="${head}\"components\":$mixed,$binding${profile}\"cases\",\"weights\":"
wide=$(awk 'BEGIN{for(i=0;i<157;i++)printf "0,"; printf "1"}')
mixed_weights="[[1],[1],[$wide],[1]]"
check ambiguous 2 "$mixed_head$mixed_weights}" "$mixed_weights"
check wide-first 2 "${mixed_head}[[$wide],[1],[1]]}" ''
check wide-last 2 "${mixed_head}[[1],[1],[$wide]]}" ''
for bad in 0 01 -1 9223372036854775808;do
    check "wide-bad-$bad" 2 "${class_leaf}[[${wide%1}$bad]]}" ''
done
leaf_limit=$(awk 'BEGIN{printf "[1]";for(i=1;i<32;i++)printf ",[1]"}')
check class-branches 2 "${class_leaf}[$leaf_limit]}" "[$leaf_limit]"
check too-many-class-branches 2 "${class_leaf}[$leaf_limit,[1]]}" ''
check many-wide-components 2 "${multi}[[1],$leaf_limit,[1]]}" ''
check first-leaf 2 "${multi}[[1,1],[1]]}" ''
check bad-id 2 "${multi}[[1],[1]]}" '' "$base" "$goal" "${id}2"
check bad-goal 2 "${multi}[[1],[1]]}" '' "$base" "$base"
check bad-base 2 "${multi}[[1],[1]]}" '' "$goal"
check component-order 2 "$head${binding}\"components\":$components,${profile}\"components\",\"weights\":[[1],[1]]}" ''
check mismatched-selector 2 "${head}\"components\":$components,$binding$profile$tail" ''
for bad in '[]' '["components"]' '["cases"]' '["unknown"]' '["bounds",]' '["bounds", "bounds"]'
do
    check "$bad" 2 "${head}\"components\":$bad,$binding${profile}\"cases\",\"weights\":[[1],[1]]}" ''
done
for bad in '[]' '[[0],[1]]' '[[1],[]]' '[[1],[01]]' '[[1],[9223372036854775808]]'
do
    check "$bad" 2 "$multi$bad}" ''
done
for n in 16 17 64 65
do
    leaves=$(awk -v n="$n" 'BEGIN {for(i=0;i<n;i++)printf "%s\"bounds\"", (i?",":"")}')
    parts=$(awk -v n="$n" 'BEGIN {for(i=0;i<n;i++)printf "%s[1]", (i?",":"")}')
    rule=components
    if [ "$n" -le 17 ]; then rule=cases; fi
    expected=
    if [ "$n" = 16 ] || [ "$n" = 64 ]; then expected="[$parts]"; fi
    check "$rule-$n" 2 "${head}\"components\":[$leaves],$binding${profile}\"$rule\",\"weights\":[$parts]}" "$expected"
done

# The released one-leaf tree for expr::expr#s929.postcondition.1.
base=sha256:95523ce1d9bea2b473af1f2b11278fa92b06845ab525f6f579b30bde96450023
goal=sha256:ea2d9831481c016e0b5d70c30682b195ea83c6612a370fb7b0db6256a26382cf
id='expr::expr#s929.postcondition.1'
tree_head=$(printf '{"base":"%s","goal":"%s","id":"%s","profile":"makoto-linear/4",' "$base" "$goal" "$id")
steps='"steps":["intro",{"by":"congruence"}],'
tree_tail='"translation":"tree","weights":[[1]]}'
check tree 2 "$tree_head$steps$tree_tail" '[[1]]'
check missing-steps 2 "$tree_head$tree_tail" ''
check duplicate-steps 2 "$tree_head$steps$steps$tree_tail" ''
check wrong-tree-selector 2 "$tree_head$steps$tail" ''
check extra-tree-branch 2 "${tree_head}${steps}\"translation\":\"tree\",\"weights\":[[1],[1]]}" ''
check extra-tree-row 2 "${tree_head}${steps}\"translation\":\"tree\",\"weights\":[[1,1]]}" ''
for bad in '[]' '["intro"]' '[{"by":"congruence"}]' '["intro",{"by":"tree"}]' '["intro",{"by":"congruence"},0]'
do
    check "$bad" 2 "${tree_head}\"steps\":$bad,$tree_tail" ''
done
# A preorder tree with a u16 premise selector and three leaves.
split='"steps":["intro",{"premise":67},{"by":"bounds"},{"by":"arithmetic_classes"},{"by":"arithmetic_classes"}],"translation":"tree","weights":'
check premise 2 "$tree_head${split}[[1],[0,2],[1,1]]}" '[[1],[0,2],[1,1]]'
check wide-tree 2 "$tree_head${split}[[1],[$wide],[1]]}" "[[1],[$wide],[1]]"
check wide-tree-singleton 2 "$tree_head${split}[[$wide],[1],[1]]}" ''
check premise-incomplete 2 "$tree_head${split}[[1],[2]]}" ''
check premise-first-leaf 2 "$tree_head${split}[[1,2],[1],[1]]}" ''
for bad in -1 067 65536 true
do
    changed=$(printf '%s' "$split" | sed "s/67/$bad/")
    check premise-index 2 "$tree_head${changed}[[1],[1],[1]]}" ''
done
# The native tree selector permits a thin leaf. Only its ordinary
# matrix shape is checked. Every other sibling remains mandatory.
thin_tree='"steps":["intro",{"premise":981},{"by":"abstract"},{"by":"thin"},{"by":"bounds"}],"translation":"tree","weights":'
check thin-tree 2 "$tree_head${thin_tree}[[1,2],[2,1,0],[1]]}" '[[1,2],[2,1,0],[1]]'
check thin-short 2 "$tree_head${thin_tree}[[1,2],[1]]}" ''
check thin-wide 2 "$tree_head${thin_tree}[[1,2],[$wide],[1]]}" ''
check thin-zero 2 "$tree_head${thin_tree}[[1,2],[0,0],[1]]}" ''
check thin-last 2 "$tree_head${thin_tree}[[1,2],[2,1,0],[1,1]]}" ''
check thin-bad 2 "$tree_head$(printf '%s' "$thin_tree" | sed 's/"thin"/"Thin"/')[[1,2],[1],[1]]}" ''
check thin-outside-tree 2 "${tree_head}\"translation\":\"thin\",\"weights\":[[1]]}" ''
# Nested binary premise trees carry leaves in preorder. Rebind both
# selector indices and branch arrays to exercise the wire reader.
nested='"steps":[{"premise":1},{"by":"bounds"},{"premise":65535},{"by":"frames"},{"by":"congruence"}],"translation":"tree","weights":'
check nested 2 "$tree_head${nested}[[1],[0,2],[1]]}" '[[1],[0,2],[1]]'
check missing-child 2 "$tree_head${nested}[[1],[0,2]]}" ''
check nested-singleton 2 "$tree_head${nested}[[1],[0,2],[1,1]]}" ''
check bad-leaf 2 "$(printf %s "$tree_head$nested" | sed 's/frames/unknown/')[[1],[0,2],[1]]}" ''
for depth in 12 13; do
    nodes=$(awk -v d="$depth" 'BEGIN{for(i=0;i<d;i++)printf "{\"premise\":0},";for(i=0;i<d;i++)printf "{\"by\":\"bounds\"},";printf "{\"by\":\"bounds\"}"}')
    parts=$(awk -v d="$depth" 'BEGIN{printf "[[1]";for(i=0;i<d;i++)printf ",[1]";printf "]"}')
    expected=$parts
    if [ "$depth" = 13 ]; then expected=''; fi
    check "tree-depth-$depth" 2 "$tree_head\"steps\":[$nodes],\"translation\":\"tree\",\"weights\":$parts}" "$expected"
done
head=$(printf '{"base":"%s",' "$base")
binding=$(printf '"goal":"%s","id":"%s",' "$goal" "$id")
guard="$head$binding"'"prepared":true,"profile":"makoto-linear/4-guarded-push/1","translation":"sliced","weights":'
check push 2 "${guard}[[1]]}" '[[1]]'
check push-zero 2 "${guard}[[0]]}" ''
check push-changed 2 "${guard}[[2]]}" ''
check push-not-prepared 2 "$(printf %s "$guard"|sed 's/"prepared":true,//')[[1]]}" ''
lift="$head"'"components":["lifted_products"],'"$binding"'"prepared":true,"profile":"makoto-linear/4-big-integers/1","translation":"control","weights":'
wide=$(awk 'BEGIN{printf "1";for(i=1;i<224;i++)printf ",0"}')
check lifted-control 2 "${lift}[[$wide]]}" "[[$wide]]"
check lifted-wide 2 "${lift}[[$wide,1]]}" ''
check lifted-zero 2 "${lift}[[0]]}" ''
check lifted-profile 2 "$(printf %s "$lift" | sed 's|-big-integers/1||')[[1]]}" ''
check lifted-mixed 2 "$(printf %s "$lift"|sed 's/"lifted_products"/"lifted_products","bounds"/')[[1],[1]]}" ''
by_bounds='{"by":"bounds"}'
binary='"steps":["intro",'"$by_bounds"',{"premise":77},'"$by_bounds"','"$by_bounds"'],"translation":"tree","weights":'
check intro-second-split 2 "$tree_head${binary}[[1],[1],[1]]}" '[[1],[1],[1]]'
check intro-missing-leaf 2 "$tree_head${binary}[[1],[1]]}" ''
check intro-extra-leaf 2 "$tree_head${binary}[[1],[1],[1],[1]]}" ''
encoded="$head"'"components":["concrete_encodings","bounds"],'"$binding$profile"'"control","weights":'
check encoded-control 2 "${encoded}[[1,2],[1]]}" '[[1,2],[1]]'
check encoded-control-short 2 "${encoded}[[1,2]]}" ''
product="$head$binding"'"prepared":true,"profile":"makoto-linear/4-big-integers/1","translation":"lifted_products","weights":'
check product-wide 2 "${product}[[$wide]]}" "[[$wide]]"
check product-overwidth 2 "${product}[[$wide,1]]}" ''
check product-requires-preparation 2 "$(printf %s "$product"|sed 's/"prepared":true,//')[[1]]}" ''
check product-profile 2 "$(printf %s "$product"|sed 's|-big-integers/1||')[[1]]}" ''
pruned='"pruned","weights":'
for cuts in '2' '2,3'
do
    selected="$head\"cuts\":[$cuts],$binding$profile$pruned"
    check pruned 2 "${selected}[[1],[0,1]]}" '[[1],[0,1]]'
done
check pruned-root 2 "$head\"cuts\":[1],$binding$profile${pruned}[[1]]}" '[[1]]'
check pruned-prepared 2 "$head\"cuts\":[1],${binding}\"prepared\":true,$profile${pruned}[[1]]}" '[[1]]'
for bad in '' 0 01 -1 4 256 4294967296 '1,2' '2,2' '3,2' '1,2,3' '2,'
do
    check pruned-cuts 2 "$head\"cuts\":[$bad],$binding$profile${pruned}[[1],[1]]}" ''
done
check pruned-root-extra 2 "$head\"cuts\":[1],$binding$profile${pruned}[[1],[1]]}" ''
check pruned-other 2 "$head\"cuts\":[2],$binding$profile\"sliced\",\"weights\":[[1],[1]]}" ''
echo 'Contextual and other witness reader checks passed'
