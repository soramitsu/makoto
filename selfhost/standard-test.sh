#!/bin/sh
# The package manager resolves all standard modules from its own frozen
# source set. No checkout, cache or working directory is consulted.
set -eu
driver=${1:?package manager}
checked=${2:?checked compiler}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-import.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
dir=$tmp/one
mkdir -p "$dir/src"
cat > "$tmp/manifest" <<'EOF'
[package]
name = "import_test"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
[capabilities]
alloc = true
io = true
EOF
cp "$tmp/manifest" "$dir/Kamotsu.toml"
cat > "$tmp/main" <<'EOF'
// __std_bytes and std::unknown::name are ordinary comment text.
use std /* dependencies */ :: bench :: order;
use std::bytes::find;
fn main() uses alloc {
    let values = order(16);
    assert values.len() == 16;
    assert find(b"ababa", b"ba", 0) == 1;
    assert std::bytes::equal(b"std::unknown::name", b"std::unknown::name");
}
EOF
cp "$tmp/main" "$dir/src/main.mkt"
"$driver" freeze "$dir" "$tmp/pin"
"$driver" locked "$dir" "$tmp/pin" > "$tmp/input"
[ "$(grep -c '^#file ' "$tmp/input")" = 3 ]
[ "$(grep -c '^#spec ' "$tmp/input")" = 3 ]
[ "$(grep -c '^#proof __std_bytes$' "$tmp/input")" = 1 ]
grep -q '^#file __std_mt19937$' "$tmp/input"
grep -q 'b"std::unknown::name"' "$tmp/input"
grep -q '^// __std_bytes and std::unknown' "$tmp/input"
"$driver" build-locked "$dir" "$tmp/pin" > "$tmp/app.c"
mv "$dir" "$tmp/two"
dir=$tmp/two
mkdir "$dir/std"
echo 'fn invalid(' > "$dir/std/bench.mkt"
"$driver" lock "$dir" > "$tmp/again"
cmp "$tmp/pin" "$tmp/again"
"$driver" build-locked "$dir" "$tmp/pin" > "$tmp/again.c"
cmp "$tmp/again.c" "$tmp/app.c"
"$checked" < "$tmp/input" > "$tmp/checked.c"
# bytes (59), bench (9) and mt19937 (34), including seed_words.
examples=$(grep -c '^m_bool admitted=1;' "$tmp/checked.c" || :)
if [ "$examples" != 102 ]; then
    echo "Standard imports emitted $examples of 102 expected examples." >&2
    exit 1
fi
for mode in app checked; do
    for test in 0 1; do
        set --
        if [ "$test" = 1 ]; then set -- -DMAKOTO_TEST -DMAKOTO_REQUIRE_ALL_EXAMPLES; fi
        "${CC:-cc}" -std=c11 -Werror=return-type "$@" "$tmp/$mode.c" -o "$tmp/test"
        "$tmp/test"
    done
done
refuse() {
    status=0
    "$driver" "$@" > "$tmp/out" 2> "$tmp/diagnostic" || status=$?
    [ "$status" = 1 ] && [ ! -s "$tmp/out" ] || exit 1
}
echo '// edited' >> "$dir/src/main.mkt"
refuse locked "$dir" "$tmp/pin"
cp "$tmp/main" "$dir/src/main.mkt"
sed 's/0\.2\.0/0.1.0/' "$tmp/manifest" > "$dir/Kamotsu.toml"
refuse lock "$dir"
sed '/alloc = true/d' "$tmp/manifest" > "$dir/Kamotsu.toml"
refuse lock "$dir"
cp "$tmp/manifest" "$dir/Kamotsu.toml"
for edit in 's/std::bytes::find/std::unknown::find/' 's/std::bytes::find/__std_bytes::find/' 's/std::bytes::find/std::bytes:find/' 's/std::bytes::find/std::Bytes::find/'; do
    sed "$edit" "$tmp/main" > "$dir/src/main.mkt"
    refuse lock "$dir"
done
# A whole-module import requires the caller to qualify find as bytes::find.
sed 's/std::bytes::find/std::bytes/' "$tmp/main" > "$dir/src/main.mkt"
"$driver" lock "$dir" > "$tmp/module.pin"
"$driver" locked "$dir" "$tmp/module.pin" > "$tmp/module"
if "$checked" < "$tmp/module" > "$tmp/bad.c" 2> "$tmp/error"; then exit 1; fi
# Resolving a module conveys no permission to call its private functions.
sed '1a\
use std::bench::select;
' "$tmp/main" > "$dir/src/main.mkt"
"$driver" source "$dir" > "$tmp/private"
if "$checked" < "$tmp/private" > "$tmp/bad.c" 2> "$tmp/error"; then exit 1; fi
# Preserve the task import in the locked source. The checked compiler
# must reject this unannotated detached launch.
sed '/^\[capabilities\]/a\
thread = true
' "$tmp/manifest" > "$dir/Kamotsu.toml"
cat > "$dir/src/main.mkt" <<'EOF'
use std::task;
fn work() {}
fn main() uses thread, alloc {
    let h = task::spawn(move || work());
    match h { Ok(t) => { task_detach(t); }, Err(_) => {} }
}
EOF
"$driver" freeze "$dir" "$tmp/task.pin"
"$driver" locked "$dir" "$tmp/task.pin" > "$tmp/task"
grep -q '^use std::task;$' "$tmp/task"
if "$checked" < "$tmp/task" > "$tmp/task.c" 2> "$tmp/error"; then exit 1; fi
sed 's/std::task/std::unknown/' "$tmp/task" > "$dir/src/main.mkt"
refuse lock "$dir"
echo "Standard imports passed both modes, $examples checked examples, relocation and source controls."
