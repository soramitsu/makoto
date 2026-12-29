#!/bin/sh
# Recheck an eight-leaf unprepared cases proof and every signed matrix
# cell without taking a matrix or an observer as input.
set -eu
seed=${1:?expected bootstrap compiler}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
fixtures=$here/maintainer/boolean-cases
kernel=$here/../crates/kamotsu/src/native_proof/kernel.mkt
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-boolean-cases.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C

sha() {
    if command -v sha256sum >/dev/null 2>&1; then
        result=$(sha256sum < "$1")
    else
        result=$(shasum -a 256 < "$1")
    fi
    printf '%s' "${result%% *}"
}
statement=$fixtures/statement
cert=$fixtures/certificate
[ "$(sha "$statement")" = 15adaf4f1e09650106f8963448d78932ed52515719c27c96ea16575c2a5e28a0 ]
[ "$(sha "$cert")" = 39fd3389cfbf6e208d9bc92c610697b95351f0125068209d0dfb47ca64869b9c ]

# Expose the private entry points in this disposable test module only.
set -- receipts intro focused observed projection selection countdown focus component ranges lower branches binding claim logic reduce statement variant witness bundle digest files
for name do
    cp "$here/tools/$name.mkt" "$work/"
    if [ -f "$here/tools/$name.spec.mkt" ]; then cp "$here/tools/$name.spec.mkt" "$work/"; fi
done
sed 's/^fn receipt_kind(/pub fn receipt_kind(/' "$here/tools/receipts.mkt" > "$work/receipts.mkt"
[ "$(tail -n 1 "$kernel")" = 'fn main() {}' ]
for module in branches focus; do sed '$d' "$kernel" >> "$work/$module.mkt"; done
for module do printf 'mod %s;\n' "$module"; done > "$work/main.mkt"
cat >> "$work/main.mkt" <<'MKT'
use receipts::receipt_kind;
use focused::boolean_case_graph;
use claim::matches_statement;
use branches::matrices;
use files::argument;
use files::read_file;
use files::bytes_equal;
fn main() -> u8 uses io, fs, alloc, env {
    let mut path: Vec<u8> = vec_new();
    let mut file: Vec<u8> = vec_new();
    let mut mode: Vec<u8> = vec_new();
    let mut s: Vec<u8> = vec_new();
    let mut evidence: Vec<u8> = vec_new();
    if !argument(1, &mut path) || !argument(2, &mut file) || !argument(3, &mut mode) { return 2; }
    if !read_file(&path, &mut s) || !read_file(&file, &mut evidence) { return 2; }
    if bytes_equal(&mode, b"repeated") || bytes_equal(&mode, b"repeated-old") || bytes_equal(&mode, b"repeated-inner") {
        let released = b"sha256:463fa0f9ca8b80e192ad7c6b87f534afedee157293f0b15a740c9a477723bcdb";
        let expected = b"sha256:853c174da6af3d258e45011510f5af3aebe10c4b5c2eb72220654cbe5c5d0a39";
        let item = b"reduce::@example4#d.example.2";
        if !bytes_equal(&mode, b"repeated-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 45;
        if bytes_equal(&mode, b"repeated-old") { version = 44; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"computed-list") || bytes_equal(&mode, b"computed-list-old") || bytes_equal(&mode, b"computed-list-inner") {
        let released = b"sha256:463fa0f9ca8b80e192ad7c6b87f534afedee157293f0b15a740c9a477723bcdb";
        let expected = b"sha256:2071b9fc9ba00ae21ae8458873530be3b5abd06fce7e8579b9bccbe911ed5c6f";
        let item = b"witness::@example5#d.example.1";
        if !bytes_equal(&mode, b"computed-list-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 45;
        if bytes_equal(&mode, b"computed-list-old") { version = 44; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"class-split") || bytes_equal(&mode, b"class-split-old") || bytes_equal(&mode, b"class-split-inner") {
        let released = b"sha256:28fc152be171655b2830a6a3b646ad10aef31298c6691fc7eea4fd1fb5e6d983";
        let expected = b"sha256:3a7c5495cfff30ef34278d266b039d1261fc83a6467c1a4a2c6cf0d85cb28809";
        let item = b"symbols::type_code_in#s554.postcondition.7";
        if !bytes_equal(&mode, b"class-split-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 44;
        if bytes_equal(&mode, b"class-split-old") { version = 43; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"disjunction") || bytes_equal(&mode, b"disjunction-old") || bytes_equal(&mode, b"disjunction-inner") {
        let released = b"sha256:a211fe3602117618bdb43a84ff108e7ea9c06e61379941dd9446a9160cbc93d6";
        let expected = b"sha256:b3bd676fc697da13351e03988869535bd2c3d16be9588194c9326b511ba24d21";
        let item = b"symbols::result_type_in#s58.postcondition.1";
        if !bytes_equal(&mode, b"disjunction-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 43;
        if bytes_equal(&mode, b"disjunction-old") { version = 42; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"single") || bytes_equal(&mode, b"single-old") || bytes_equal(&mode, b"single-inner") {
        let released = b"sha256:cbf55d018d3932b3201c3b3f5972545e742fe6a8eb6fd773b557ff211f63f9af";
        let expected = b"sha256:7447f4ea096f8ff64992cb237f5797276ce68c7bf93e72dbc3f537619cdde9f5";
        let item = b"model::single#s1.postcondition.1";
        if !bytes_equal(&mode, b"single-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 42;
        if bytes_equal(&mode, b"single-old") { version = 41; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"slice-decimal") || bytes_equal(&mode, b"slice-decimal-old") || bytes_equal(&mode, b"slice-decimal-inner") {
        let released = b"sha256:a211fe3602117618bdb43a84ff108e7ea9c06e61379941dd9446a9160cbc93d6";
        let expected = b"sha256:6cf219e7e05113323cf93d6ad1f9ce000f9c59eedddd68c63655fc5d5afc7bdc";
        let item = b"symbols::type_code_in#s25.postcondition.1";
        if !bytes_equal(&mode, b"slice-decimal-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 43;
        if bytes_equal(&mode, b"slice-decimal-old") { version = 42; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"slice-pair") || bytes_equal(&mode, b"slice-pair-old") || bytes_equal(&mode, b"slice-pair-inner") {
        let released = b"sha256:a211fe3602117618bdb43a84ff108e7ea9c06e61379941dd9446a9160cbc93d6";
        let expected = b"sha256:9adc7ca145aea420e6e02cdc37375b5d8450b84ba55fa00f4890a6fb170d37cd";
        let item = b"expr::release_arguments#s55.overflow.1";
        if !bytes_equal(&mode, b"slice-pair-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 43;
        if bytes_equal(&mode, b"slice-pair-old") { version = 42; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"closed-scalar") || bytes_equal(&mode, b"closed-scalar-old") || bytes_equal(&mode, b"closed-scalar-inner") {
        let released = b"sha256:a211fe3602117618bdb43a84ff108e7ea9c06e61379941dd9446a9160cbc93d6";
        let expected = b"sha256:408c6c779365609398dd18d554503584c3da1a76107d55e0670070c38f895898";
        let item = b"symbols::@example131#d.example.2";
        if !bytes_equal(&mode, b"closed-scalar-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 43;
        if bytes_equal(&mode, b"closed-scalar-old") { version = 42; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"tree") || bytes_equal(&mode, b"tree-old") || bytes_equal(&mode, b"tree-inner") {
        let released = b"sha256:cbf55d018d3932b3201c3b3f5972545e742fe6a8eb6fd773b557ff211f63f9af";
        let expected = b"sha256:086cc477e2fbc424d3128329536725d2ac61bd23f60f64a8e9cff73ab7dcc900";
        let item = b"model::offset#s1.postcondition.1";
        if !bytes_equal(&mode, b"tree-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 42;
        if bytes_equal(&mode, b"tree-old") { version = 41; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"byte") || bytes_equal(&mode, b"legacy") || bytes_equal(&mode, b"byte-inner") {
        let released = b"sha256:cbf55d018d3932b3201c3b3f5972545e742fe6a8eb6fd773b557ff211f63f9af";
        let expected = b"sha256:6f7926c3d141140e3e853f1519f8b8b2e8a021a18155eb9cd2f2b3f118bbdf36";
        let item = b"expr::type_expression#s2097.postcondition.1";
        if !bytes_equal(&mode, b"byte-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 41;
        if bytes_equal(&mode, b"legacy") { version = 40; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    let base = b"sha256:e8defde5e3f823b83bdcb32c48e776f081967d1d6340d393c8c2174fd470c22c";
    let goal = b"sha256:5513c8ef94c82dd5b2ee7ce0b8739a69c88636088aff4070970e7f5570a06d0a";
    let id = b"expr::type_expression#s1044.postcondition.1";
    // Omit only the outer statement hash when testing alternate formulas.
    if !bytes_equal(&mode, b"inner") && !matches_statement(&s, &goal) { return 2; }
    let mut level: usize = 8;
    if bytes_equal(&mode, b"original") { level = 7; }
    let kind = receipt_kind(&s, &evidence, &base, &goal, &id, level);
    if bytes_equal(&mode, b"matrix") {
        if kind != 17 { return 1; }
        let mut graph: Vec<u8> = vec_new();
        if !boolean_case_graph(&s, true, &mut graph) { return 1; }
        if !matrices(&graph) { return 1; }
    } else { print_uint(kind as u64); }
    0
}
MKT
sh "$here/input.sh" "$work" "$@" > "$work/input"
"$seed" < "$work/input" > "$work/probe.c"
"${CC:-cc}" -std=c11 -O2 -Werror=return-type "$work/probe.c" -o "$work/probe"
probe=$work/probe
"$probe" "$statement" "$cert" matrix > "$work/matrix"
[ "$(wc -l < "$work/matrix")" -eq 1 ]
[ "$(sha "$work/matrix")" = 7fba70ade1f3834a2411103172eb341ace98dea6387a8feadd2cb1707a7ffc52 ]
[ "$("$probe" "$statement" "$cert" original)" = 1 ]
[ "$("$probe" "$statement" "$cert" expanded)" = 17 ]

prefix=$(sed 's/\[\[.*$//' "$cert")
grounded=$(sed 's/^.*\[\[//;s/\].*$//' "$cert")
others='[1],[1],[1],[1],[1],[1],[1]'
evidence() {
    printf '%s' "$1" > "$work/changed"
    actual=$("$probe" "$statement" "$work/changed" expanded)
    if [ "$actual" != "$2" ]; then
        echo "Expected result $2 for $3, received $actual" >&2
        exit 1
    fi
}

# Positive rescalings preserve contradiction. Changing any one of
# these twenty coefficients breaks this particular released witness.
twice=$(printf '%s' "$grounded" | tr '1' '2')
evidence "${prefix}[[$twice],$others]}" 17 rescale
i=1
while [ "$i" -le 20 ]; do
    changed=$(printf '%s' "$grounded" | awk -F, -v i="$i" 'BEGIN{OFS=","} {$i=$i+1; print}')
    evidence "${prefix}[[$changed],$others]}" 0 "grounded coefficient $i"
    i=$((i+1))
done
i=1
while [ "$i" -le 7 ]; do
    changed=$(printf '%s' "$others" | awk -F, -v i="$i" 'BEGIN{OFS=","} {$i="[0]"; print}')
    evidence "${prefix}[[$grounded],$changed]}" 0 "singleton $i"
    i=$((i+1))
done
for weights in "[$grounded],[1]" "[1],[$grounded],$others" "[$grounded],$others,[1]" \
    "$others,[$grounded]" "[$grounded,0],$others" "[1],$others" "[-$grounded],$others" \
    "[9223372036854775808,$grounded],$others" "[$grounded],[1,0],[1],[1],[1],[1],[1],[1]"; do
    evidence "${prefix}[$weights]}" 0 'branch count, order or shape'
done
for edit in 's/sha256:e8/sha256:e7/' 's/sha256:55/sha256:56/' 's/s1044/s1045/' \
    's/linear\/4/linear\/3/' 's/"profile"/"prepared":false,"profile"/' \
    's/"congruence"/"unknown"/' 's/}$//'; do
    evidence "$(sed "$edit" "$cert")" 0 "$edit"
done
# Other well-formed shapes stay decoded only.
for edit in 's/"profile"/"prepared":true,"profile"/' 's/"congruence"/"bounds"/' \
    's/"congruence","bounds"/"bounds","congruence"/' 's/"cases"/"case_components"/'; do
    evidence "$(sed "$edit" "$cert")" 1 "$edit"
done

for edit in 's/h24 : t4_2 = false/h24 : t4_2 = true/' \
    's/h14 : (t0_0 = false)/h14 : (t0_0 = true)/' \
    's/h20 : (t1_2 = false)/h20 : (t1_2 = true)/' \
    's/h12 : (t0_0 = false)/h12 : (t0_0 = true)/' \
    's/x0_limit > (Makoto.Seq.len x0_s)/x0_limit ≥ (Makoto.Seq.len x0_s)/'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$work/changed" "$statement"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" inner)" = 1 ]
    rc=0
    "$probe" "$work/changed" "$cert" expanded > "$work/out" || rc=$?
    [ "$rc" = 2 ] && [ ! -s "$work/out" ] || exit 1
done

# The all-singleton variant still needs a proof on each of eight
# branches. Omit only the outer statement hash for these synthetic goals.
single=$(printf '%s' "$prefix" | sed 's/"grounded"/"congruence"/')
printf '%s' "${single}[[1],$others]}" > "$work/single"
miniature() {
    printf '%s' "$1" > "$work/goal"
    actual=$("$probe" "$work/goal" "$work/single" inner)
    if [ "$actual" != "$2" ]; then
        echo "Unexpected result $actual for $1" >&2
        exit 1
    fi
}
binders='∀ (x0_a : Bool) (x0_b : Bool) (x0_c : Bool) (x0_i : Int),'
splits='  (h1 : (x0_a = true) ∨ (x0_a = false)) →
  (h2 : (x0_b = true) ∨ (x0_b = false)) →
  (h3 : (x0_c = true) ∨ (x0_c = false)) →'
premises="$binders
$splits
  "
miniature "$premises(x0_a = true) ∨ (x0_a = false)" 17
miniature "$premises(x0_a = true) ∨ (x0_c = false)" 1
miniature "$premises((x0_a = true) ∧ (x0_b = true)) → (x0_c = false)" 1
miniature "$premises((x0_a = false) ∧ (x0_b = false)) → (x0_c = true)" 1
miniature "${premises}False" 1
# Each of these claims fails on precisely one of the eight leaves.
for a in true false; do
    for b in true false; do
        for c in true false; do
            miniature "$premises((x0_a = $a) ∧ ((x0_b = $b) ∧ (x0_c = $c))) → False" 1
        done
    done
done
guarded="$premises(h4 : (x0_a = true) → (x0_i = (0 : Int))) →
  "
miniature "$guarded(x0_a = true) → (x0_i = (0 : Int))" 17
miniature "${guarded}x0_i = (0 : Int)" 1
# Do not extract splits from a guarded hypothesis or silently skip
# unsupported earlier literal alternatives.
for edit in 's/(h1 : /&(False → True) ∨ /' 's/(h1 : /&False → /' \
    's/x0_a = false/x0_a = true/' 's/x0_a = false/x0_b = false/'; do
    part=$(printf '%s' "$splits" | sed "$edit")
    miniature "$binders
$part
  True" 1
done
miniature "$binders
  (h1 : (x0_i = (1 : Int)) ∨ (x0_i = (2 : Int))) →
  (h2 : (x0_a = true) ∨ (x0_a = false)) →
  (h3 : (x0_b = true) ∨ (x0_b = false)) →
  (h4 : (x0_c = true) ∨ (x0_c = false)) →
  True" 1
echo 'Boolean cases replay passed, including 680 grounded cells, 7 constant rows, 27 weight mutations and false claims.'

# Two leaves retain a selected byte range, two have only scalar premises
# and the remaining four use bounds. The older profile must stay closed
# to the new interpretation even with the original statement and weights.
statement=$fixtures/byte-statement
cert=$fixtures/byte-certificate
[ "$(sha "$statement")" = c045c2d563e4c8b1456b4c36f2198d55b6076e7ef59e5969acd490497f1cb949 ]
[ "$(sha "$cert")" = 29c655494f83fda68361ceff500d7c0a06c78c9ac60d9a5cbf28066726480bcc ]
[ "$("$probe" "$statement" "$cert" legacy)" = 0 ]
[ "$("$probe" "$statement" "$cert" byte)" = 17 ]
for edit in 's/"weights":\[\[0,/"weights":[[1,/' 's/"abstract"/"bounds"/' \
    's/,\[1\]\]}$/]}/' 's/,\[1\]\]}$/,[0]]}/' 's/s2097/s2098/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" byte)" = 0 ]
done
for edit in 's/(255 : Int)/(254 : Int)/' 's/→ (t986_0 = (0 : Int))$/→ False/'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" byte-inner)" = 0 ]
    rc=0
    "$probe" "$work/changed" "$cert" byte > "$work/out" || rc=$?
    [ "$rc" = 2 ] && [ ! -s "$work/out" ] || exit 1
done
echo 'Guarded byte cases passed, including the previous profile, changed statement, selectors and weights.'

# Splitting the added premise forces bar to 2 or 3, impossible since
# foo is nonnegative and bar = 7 + foo. Both goal children need both
# cases. Only the second goal child introduces a left disjunct.
statement=$work/offset
cert=$work/offset-proof
printf '%s' '∀ (x0_foo : Int) (x0_bar : Int),
  (h1 : (0 : Int) ≤ x0_foo) →
  (h2 : x0_bar = ((7 : Int) + x0_foo)) →
  ((x0_bar = (2 : Int)) ∨ (x0_bar = (3 : Int))) → ((x0_foo = (4 : Int)) ∧ ((x0_foo = (9 : Int)) ∨ (x0_foo = (10 : Int))))' > "$statement"
printf '%s' '{"base":"sha256:cbf55d018d3932b3201c3b3f5972545e742fe6a8eb6fd773b557ff211f63f9af","goal":"sha256:086cc477e2fbc424d3128329536725d2ac61bd23f60f64a8e9cff73ab7dcc900","id":"model::offset#s1.postcondition.1","profile":"makoto-linear/4","steps":["intro",{"premise":2},{"by":"grounded"},{"by":"grounded"},"left",{"premise":2},{"by":"grounded"},{"by":"grounded"}],"translation":"tree","weights":[[1],[1],[1],[1]]}' > "$cert"
[ "$("$probe" "$statement" "$cert" tree-old)" = 0 ]
[ "$("$probe" "$statement" "$cert" tree)" = 11 ]
for edit in 's/"premise":2/"premise":1/' 's/"left"/"right"/' 's/"left",/"left","left",/' \
    's/"grounded"/"unknown"/' 's/\[1\]/[0]/' 's/,\[1\]\]}$/]}/' 's/\]\]}/],[1]]}/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" tree)" = 0 ]
done
# With offset 3, foo = 0 and bar = 3 refute the claim. Moving the
# lower bound to bar instead allows foo = -4 and bar = 3.
for edit in 's/(7 : Int)/(3 : Int)/' 's/≤ x0_foo/≤ x0_bar/'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    [ "$("$probe" "$work/changed" "$cert" tree-inner)" = 0 ]
    rc=0
    "$probe" "$work/changed" "$cert" tree > "$work/out" || rc=$?
    [ "$rc" = 2 ] && [ ! -s "$work/out" ] || exit 1
done
echo 'Nested implication branches, two false goals and malformed tree evidence passed.'

# The first conjunct simplifies to true by h2. The remaining disjunction
# must close as a whole by congruence, with a single row of weights.
statement=$work/single-goal
cert=$work/single-proof
printf '%s' '∀ (x0_foo : Int) (x0_bar : Int),
  (h1 : x0_foo = x0_bar) →
  (h2 : x0_foo < (9 : Int)) →
  ((x0_bar = (2 : Int)) ∨ (x0_bar = (3 : Int))) → ((x0_foo < (9 : Int)) ∧ ((x0_foo = (3 : Int)) ∨ (x0_foo = (2 : Int))))' > "$statement"
printf '%s' '{"base":"sha256:cbf55d018d3932b3201c3b3f5972545e742fe6a8eb6fd773b557ff211f63f9af","goal":"sha256:7447f4ea096f8ff64992cb237f5797276ce68c7bf93e72dbc3f537619cdde9f5","id":"model::single#s1.postcondition.1","profile":"makoto-linear/4","steps":["intro",{"by":"congruence"}],"translation":"tree","weights":[[1]]}' > "$cert"
[ "$("$probe" "$statement" "$cert" single-old)" = 0 ]
[ "$("$probe" "$statement" "$cert" single)" = 11 ]
for edit in 's/\[1\]/[0]/' 's/\[1\]/[1],[1]/' 's/"congruence"/"bounds"/' 's/single#/singles#/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" single)" = 0 ]
done
# Changing either disjunct makes foo = bar = 3 or foo = bar = 2 a
# counterexample. A different h2 leaves a conjunction with two children.
for edit in 's/(3 : Int)) ∨/(5 : Int)) ∨/' 's/(2 : Int))))$/(4 : Int))))/' 's/h2 : x0_foo < (9/h2 : x0_foo < (8/'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    [ "$("$probe" "$work/changed" "$cert" single-inner)" = 0 ]
    rc=0
    "$probe" "$work/changed" "$cert" single > "$work/out" || rc=$?
    [ "$rc" = 2 ] && [ ! -s "$work/out" ] || exit 1
done
echo 'Normalized disjunction, false alternatives and single-leaf evidence passed.'

# Level 45 can read a repeated literal without expanding the list.
statement=$fixtures/repeated-statement
cert=$fixtures/repeated-certificate
[ "$(sha "$statement")" = 50ee9c33e8a58845d81cd956cdc15667ab9a2eb86a3a6240663ad8d3d986f92d ]
[ "$(sha "$cert")" = b056b8d394e45ac5306f2c9881b123a0a370c9748fc508e76f1c7fea6fc95856 ]
[ "$("$probe" "$statement" "$cert" repeated-old)" = 1 ]
[ "$("$probe" "$statement" "$cert" repeated)" = 6 ]
for edit in 's/(1 : Int)/(0 : Int)/' 's/65535/0/' 's/(1 : Int)/(0 : Int)/g'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    result=$("$probe" "$work/changed" "$cert" repeated-inner)
    [ "$result" = 0 ] || [ "$result" = 1 ]
done
for edit in 's/\[\[1\]\]/[[0]]/' 's/\[\[1\]\]/[[1],[1]]/' 's/sha256:463/sha256:464/' 's/\.example\./.assertion./'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" repeated)" = 0 ]
done

statement=$fixtures/computed-list-statement
cert=$fixtures/computed-list-certificate
[ "$(sha "$statement")" = f753dd946abadf62aff868f70000c579023d99b5a58ea3ab64a8dc96630bfe77 ]
[ "$(sha "$cert")" = ef8e290305ed08747d2674a0a1cc4432ebac8e59f9ed3f1064bdd71509496b06 ]
[ "$("$probe" "$statement" "$cert" computed-list-old)" = 0 ]
[ "$("$probe" "$statement" "$cert" computed-list)" = 13 ]
for edit in 's/129 : Nat/128 : Nat/' 's/91 : Int/256 : Int/g' 's/129 : Int/128 : Int/g'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    result=$("$probe" "$work/changed" "$cert" computed-list-inner)
    [ "$result" = 0 ] || [ "$result" = 1 ]
done
for edit in 's/\[\[1\]\]/[[0]]/' 's/\[\[1\]\]/[[1],[1]]/' 's/sha256:463/sha256:464/' 's/\.example\./.assertion./'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" computed-list)" = 0 ]
done

echo 'Repeated list reads and bounds checked against two certificates and fourteen changes.'

# The first of eight case selectors consumes eight class matrices.
# Each of the remaining seven consumes one congruence contradiction.
statement=$fixtures/class-split-statement
cert=$fixtures/class-split-certificate
[ "$(sha "$statement")" = af7bec3b98387472ceae8a36c4e94840a1322de69ed7a352843f6d8fa716f176 ]
[ "$(sha "$cert")" = 5bd93eac8374795916dddf8b92a30bf20e9c2a99f76c26522556c47b42765aaf ]
[ "$("$probe" "$statement" "$cert" class-split-old)" = 0 ]
[ "$("$probe" "$statement" "$cert" class-split)" = 17 ]
for edit in 's/\[\[1\],/[[0],/' 's/\[0,1,0,/[0,0,0,/' 's/\[\[1\],/[/' \
    's/\]\]}$/],[1]]}/' 's/,\[1\]\]}$/]}/' 's/arithmetic_classes/congruence/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" class-split)" = 0 ]
done
printf '%s' "$(sed 's/t279_0 = (84 : Int)/t279_0 = t279_0/' "$statement")" > "$work/changed"
if cmp -s "$statement" "$work/changed"; then exit 1; fi
[ "$("$probe" "$work/changed" "$cert" class-split-inner)" = 0 ]
echo 'Class matrices, Boolean selectors and changed arithmetic premise checked.'

# The 96 original premises do not trigger an initial selection.
# Check all 119 branches for the complete disjunctive postcondition.
statement=$fixtures/disjunction-statement
cert=$fixtures/disjunction-certificate
[ "$(sha "$statement")" = 8bfb42e46340c69f4dd278f9b5d4173726c107c070e1235c7a86ae78c13a9ff9 ]
[ "$(sha "$cert")" = 0a8847c1ac78c0592adce792826bdf47ed23385b37dd816c77e2c6c8f7f24085 ]
[ "$("$probe" "$statement" "$cert" disjunction-old)" = 0 ]
[ "$("$probe" "$statement" "$cert" disjunction)" = 12 ]
for edit in 's/\[\[0,0,1,/[[0,0,0,/' 's/,1\]\]}$/,0]]}/' 's/\]\]}$/],[1]]}/' \
    's/,\[[0-9,]*\]\]}$/]}/' 's/result_type_in#/result_type_out#/' 's/"abstract"/"unknown"/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" disjunction)" = 0 ]
done
# An item of 100 now makes the computed code fall outside every
# advertised range. Also require the original statement digest.
for edit in '$s/(671092876777316 : Int)/(1900000099 : Int)/' 's/(1900000000 : Int)/(800000000000000 : Int)/'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    [ "$("$probe" "$work/changed" "$cert" disjunction-inner)" = 0 ]
    rc=0
    "$probe" "$work/changed" "$cert" disjunction > "$work/out" || rc=$?
    [ "$rc" = 2 ] && [ ! -s "$work/out" ] || exit 1
done
echo 'Disjunctive observation replay passed on 119 branches, malformed evidence and changed ranges.'

# symbols::type_code_in#s25.postcondition.1
statement=$fixtures/slice-decimal-statement
cert=$fixtures/slice-decimal-certificate
[ "$(sha "$statement")" = 3a76ff9d5a8da5b6918372dacb57622c08dea1e64b4d5914602ddb4658df80d2 ]
[ "$(sha "$cert")" = 35ff6c1bd44825d61dfbf28806365f1b07fdd3a831224a9789bf5811e69b9306 ]
[ "$("$probe" "$statement" "$cert" slice-decimal-old)" = 0 ]
[ "$("$probe" "$statement" "$cert" slice-decimal)" = 23 ]
for edit in 's/,"weights":.*/,"weights":[[0]]}/' 's/]]}/],[1]]}/' 's/"id":"/"id":"stale_/' 's/,"weights":.*/,"weights":[]}/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" slice-decimal)" = 0 ]
done
# The gap at 4.6e15 satisfies the branch guard in h34.
printf '%s' "$(sed '$s/(6600000000000000 : Int)/(4600000000000000 : Int)/g' "$statement")" > "$work/changed"
[ "$("$probe" "$work/changed" "$cert" slice-decimal-inner)" = 0 ]
rc=0
"$probe" "$work/changed" "$cert" slice-decimal > "$work/out" || rc=$?
[ "$rc" = 2 ] && [ ! -s "$work/out" ] || exit 1

# expr::release_arguments#s55.overflow.1
statement=$fixtures/slice-pair-statement
cert=$fixtures/slice-pair-certificate
[ "$(sha "$statement")" = 664c6ead0f5fc271624a4a9689d3cf4da7bb83c0fa667bf2dab26a7f0526a6ab ]
[ "$(sha "$cert")" = 9ba5d964b673bf17e7542663a4a2c6a5dcd945f2c9dcc38aea3d6834d7581839 ]
[ "$("$probe" "$statement" "$cert" slice-pair-old)" = 0 ]
[ "$("$probe" "$statement" "$cert" slice-pair)" = 23 ]
for edit in 's/,"weights":.*/,"weights":[[0]]}/' 's/]]}/],[1]]}/' 's/"id":"/"id":"stale_/' 's/,"weights":.*/,"weights":[]}/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" slice-pair)" = 0 ]
done

# symbols::@example131#d.example.2
statement=$fixtures/closed-scalar-statement
cert=$fixtures/closed-scalar-certificate
[ "$(sha "$statement")" = 0d6bd6a9ca97a9aad57f27e5cafb565bb45eb26e1c80d45d4f11d588c5a3244f ]
[ "$(sha "$cert")" = 162bdc572b4e2cac1f568fc975d78a82ba0b029699a8333b7f5f947075676c14 ]
[ "$("$probe" "$statement" "$cert" closed-scalar-old)" = 1 ]
[ "$("$probe" "$statement" "$cert" closed-scalar)" = 6 ]
for edit in 's/,"weights":.*/,"weights":[[0]]}/' 's/]]}/],[1]]}/' 's/"id":"/"id":"stale_/' 's/,"weights":.*/,"weights":[]}/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" closed-scalar)" = 0 ]
done
printf '¬(%s)' "$(cat "$statement")" > "$work/changed"
# The envelope is valid, but constant reduction cannot establish
# the negation. Result 1 is decoded only and fails complete replay.
[ "$("$probe" "$work/changed" "$cert" closed-scalar-inner)" = 1 ]
rc=0
"$probe" "$work/changed" "$cert" closed-scalar > "$work/out" || rc=$?
[ "$rc" = 2 ] && [ ! -s "$work/out" ] || exit 1
echo "Sliced, closed and malformed scalar certificates checked."
