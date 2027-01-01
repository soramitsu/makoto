#!/bin/sh
# Learn the folds that compare an element with the one before it. They are
# newer than the last command that was recorded, so the references here are
# crates/kamotsu/tests/learn/shapes.rs, test
# ordered_slice_fold_distinguishes_permutations_and_keeps_the_length_guard,
# and the packages, rows and unseen inputs of examples/learn-shapes/ordered.py.
#   ordered_check.sh PROGRAM MAKOTOC CORE_RUN
# PROGRAM is bin/learn-package of package_build.sh. MAKOTOC lowers a package
# with emit-core and CORE_RUN runs its tests. The published function has to
# give the answer of the original on every row, which the program measures,
# and on inputs that it has not seen.
set -eu
if [ "$#" != 3 ]; then echo "usage: ordered_check.sh PROGRAM MAKOTOC CORE_RUN" >&2; exit 2; fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
program=$(CDPATH='' cd "$(dirname "$1")" && pwd -P)/$(basename "$1")
makotoc=$2
runner=$3
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-ordered.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C HOME="$tmp/home" XDG_CACHE_HOME="$tmp/cache"
mkdir "$tmp/home" "$tmp/std"
cp "$root/std/intrinsics.spec.mkt" "$tmp/std/"
# Learn NAME, and run the tests of the published package with those of a file.
run() { # NAME MODULE FUNCTIONS-OPTIONS...
    name=$1 module=$2
    shift 2
    (cd "$tmp/$name" && "$program" "$@" --inputs inputs.json --max-error 0 --selection static --architecture fold --out "$tmp/$name.out") \
        > "$tmp/$name.stdout" 2> "$tmp/$name.stderr" || { tail -3 "$tmp/$name.stderr" >&2; echo "$name was not learned" >&2; exit 1; }
    cmp "$tmp/$name/src/$module.spec.mkt" "$tmp/$name.out/src/$module.spec.mkt"
    cp -R "$tmp/$name.out" "$tmp/$name.seen"
    cat "$tmp/$name.test" >> "$tmp/$name.seen/src/$module.mkt"
    "$makotoc" emit-core --std "$tmp/std" "$tmp/$name.seen" > "$tmp/core" 2> "$tmp/log" || { cat "$tmp/log" >&2; exit 1; }
    "$runner" test "$tmp/core" > "$tmp/log" 2>&1 || { grep -v ' ok$' "$tmp/log" >&2; echo "$name gives other answers" >&2; exit 1; }
    grep -q "$module::unseen .*ok$" "$tmp/log" || { cat "$tmp/log" >&2; exit 1; }
}
report() { # NAME ROWS FEATURES
    jq -e --argjson rows "$2" --argjson active "$3" '.model.architecture == "fold" and .model.family == "affine"
        and .model.encoder == "sequence" and .model.active_features == $active and .validation.exact == $rows
        and .validation.inputs == $rows and .validation.max_error == 0 and .proof.assumptions == 0' "$tmp/$1.out/learn.json" > "$tmp/log" || {
        jq -c '[.model.family, .model.active_features, .validation, .proof]' "$tmp/$1.out/learn.json" >&2
        echo "$1 has another report" >&2
        exit 1
    }
}

# The package of the Rust test, with its four unseen inputs and answers.
mkdir "$tmp/drops"
cp "$root/examples/learn-shapes/Kamotsu.toml" "$tmp/drops/"
cp -R "$root/examples/learn-shapes/src" "$tmp/drops/src"
cp "$here/../dynamic/fixtures/samples.mkt" "$here/../dynamic/fixtures/samples.spec.mkt" "$tmp/drops/src/"
cp "$here/../dynamic/fixtures/inputs.json" "$tmp/drops/"
cat > "$tmp/drops.test" <<'END'

#[test]
fn unseen() {
    let falling = [1u8, 1, 1, 1, 0, 0, 0, 0];
    let falling_count = preview(&falling);
    assert falling_count == 1;
    let waves = [1u8, 0, 1, 0, 1, 0, 1, 0];
    let waves_count = preview(&waves);
    assert waves_count == 4;
    let mut longest = [0u8; 4096];
    let mut i: usize = 0;
    while i < 2048 decreases 2048 - i { longest[2 * i] = 255; i = i + 1; }
    let longest_count = preview(&longest);
    assert longest_count == 2048;
    let mut over = [0u8; 4098];
    i = 0;
    while i < 2049 decreases 2049 - i { over[2 * i] = 255; i = i + 1; }
    let over_count = preview(&over);
    assert over_count == 0;
}
END
run drops samples --item samples::drops --as samples::preview
report drops 32 '["drops"]'

# The tasks of ordered.py.
rows=$(awk 'BEGIN {
    for (n = 0; n <= 5; n++) for (mask = 0; mask < 2^n; mask++) {
        row = ""; left = mask
        for (i = 0; i < n; i++) { bit = int(left/2^(n-1-i)); left -= bit*2^(n-1-i); row = row (i ? "," : "") bit }
        printf "%s[%s]", (n ? "," : ""), row
    }
}')
rows="[$rows,[2,3,0,2],[3,2,2,0],[0,2,0,3],[3,0,2,3]]"
package() { # TASK CONDITION ANSWER RESTART
    dir=$tmp/$1
    mkdir -p "$dir/src"
    printf '%s' "$rows" > "$dir/inputs.json"
    cat > "$dir/Kamotsu.toml" <<'END'
[package]
name = "ordered"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.1.0"
proof_profile = "makoto-linear/3"

[library]
modules = ["signal"]
END
    init='' invariant='' update="if $2 { count = count + 1; }"
    case "$1" in longest_*)
        init='let mut current: u32 = 0;' invariant='invariant current <= i'
        update="if $2 {
            current = current + 1;
        } else { current = $4; }
        if current > count { count = current; }" ;;
    esac
    cat > "$dir/src/signal.mkt" <<END
pub fn measure(data: &[u8]) -> u32 {
    if data.len() > 4096 { return 0; }
    let mut i: usize = 0;
    let mut count: u32 = 0;
    $init
    while i < data.len()
        invariant i <= data.len()
        invariant count <= i
        $invariant
        decreases data.len() - i
    {
        $update
        i = i + 1;
    }
    count
}

pub fn preview(data: &[u8]) -> u32 {
    measure(&data)
}
END
    for function in measure preview; do cat <<END
pub fn $function(data: &[u8]) -> u32
    ensures result <= data.len()
    ensures data.len() > 4096 ==> result == 0;
example $function([]) admits 0;
example $function([1, 0, 1]) admits $3;
example $function([0]) forbids 2;

END
    done > "$dir/src/signal.spec.mkt"
    # Every row of eight bits, and every row of six from 0, 7 and 255.
    cat > "$tmp/$1.test" <<'END'

#[test]
fn unseen() {
    let mut mask: usize = 0;
    while mask < 256 decreases 256 - mask {
        let mut row = [0u8; 8];
        let mut left = mask;
        let mut i: usize = 0;
        while i < 8 decreases 8 - i { row[i] = (left % 2) as u8; left = left / 2; i = i + 1; }
        let wanted = measure(&row);
        let found = preview(&row);
        assert wanted == found;
        mask = mask + 1;
    }
    let levels = [0u8, 7, 255];
    let mut code: usize = 0;
    while code < 729 decreases 729 - code {
        let mut row = [0u8; 6];
        let mut left = code;
        let mut i: usize = 0;
        while i < 6 decreases 6 - i { row[i] = levels[left % 3]; left = left / 3; i = i + 1; }
        let wanted = measure(&row);
        let found = preview(&row);
        assert wanted == found;
        code = code + 1;
    }
}
END
}
task() { # TASK CONDITION ANSWER FEATURES [RESTART]
    package "$1" "$2" "$3" "${5:-}"
    run "$1" signal --item signal::measure --as signal::preview
    report "$1" 67 "$4"
}
task rises 'i > 0 && data[i - 1] < data[i]' 1 '["rises"]'
mv "$tmp/drops.out" "$tmp/first.out"
rm -rf "$tmp/drops" "$tmp/drops.seen"
task drops 'i > 0 && data[i - 1] > data[i]' 1 '["drops"]'
task changes 'i > 0 && data[i - 1] != data[i]' 2 '["changes"]'
task equal_pairs 'i > 0 && data[i - 1] == data[i]' 0 '["equal_pairs"]'
task nondecreasing_pairs 'i > 0 && data[i - 1] <= data[i]' 1 '["nondecreasing_pairs"]'
task nonincreasing_pairs 'i > 0 && data[i - 1] >= data[i]' 1 '["nonincreasing_pairs"]'
task nonzero_runs 'data[i] != 0 && (i == 0 || data[i - 1] == 0)' 2 '["nonzero_runs"]'
task longest_nonzero 'data[i] != 0' 1 '["longest_nonzero"]' 0
task longest_equal 'i > 0 && data[i - 1] == data[i]' 1 '["longest_equal"]' 1
task nonzero 'data[i] != 0' 2 '["nonzero"]'
# No sum of these folds tells where an element stands.
package second_nonzero 'i == 1 && data[i] != 0' 0 ''
if (cd "$tmp/second_nonzero" && "$program" --item signal::measure --as signal::preview --inputs inputs.json --max-error 0 \
    --selection static --architecture fold --out "$tmp/none") > "$tmp/stdout" 2> "$tmp/stderr"; then
    echo "a function outside the folds was learned" >&2
    exit 1
fi
grep -q '^error\[K0603\]: .*--max-error 0 ' "$tmp/stderr" || { tail -3 "$tmp/stderr" >&2; exit 1; }
[ ! -s "$tmp/stdout" ] && [ ! -e "$tmp/none" ]
echo "Ordered folds: 11 packages learned and run on unseen inputs, and one refused"
