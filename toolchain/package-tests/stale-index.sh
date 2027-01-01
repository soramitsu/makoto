# `v[i] = e` checks `i` before it evaluates `e`. If `e` puts a shorter vector
# in the place of `v`, or empties the option that holds it, the front end
# refuses the program before any proof is used.
. "$here/lib.sh"
# The codes of the last step, each with what the test looks at. The place is
# left out. A program has one such error, or one for each use of a payload.
outcome() {
    cat "$log/$step.out" "$log/$step.err" | awk -v uses="${uses:-}" '
        !/^\{.*"kind":"diagnostic"/ { next }
        { code = substr($0, index($0, "\"code\":\"") + 8, 5)
          text = substr($0, index($0, "\"message\":\"") + 11); sub(/","notes":.*/, "", text)
          said = code
          if (code == "K0201") {
              match(text, /` \([a-z_]+\): /)
              said = said " " substr(text, RSTART + 2, RLENGTH - 4) (text ~ /this store keeps/ ? ", this store keeps the invariant" : "")
          } else if (code != "K0208") said = said ": " text
          if (!(said in seen) || !uses) print said
          seen[said] = 1; any = 1 }
        END { if (!any) print "no error" }' > "$log/said"
    : > "$log/$step.err"
    mv "$log/said" "$log/$step.out"
}
manifest() { # DIRECTORY NAME
    language=0.2.0 profile=makoto-linear/4
    package "$1" "$2" -
    language='' profile=
    printf '\n[capabilities]\nalloc = true\n' >> "$1/Kamotsu.toml"
}
replace() { # DIRECTORY VALUE
    rm -rf "${1:?}"
    manifest "$1" stale
    cat > "$1/src/main.mkt" <<END
fn replace(v: &mut Vec<u64>, w: Vec<u64>, at: usize) {
    if at < v.len() && w.len() > 0 {
        v[at] = $2;
    }
}

fn main() uses alloc {
    let mut v: Vec<u64> = vec_new();
    let mut w: Vec<u64> = vec_new();
    let a: bool = vec_try_reserve(&mut v, 512);
    let b: bool = vec_try_reserve(&mut w, 1);
    if a && b {
        let mut i: usize = 0;
        while i < 500 && v.len() < vec_capacity(&v)
            decreases 500 - (i as int)
        {
            vec_push(&mut v, 7);
            i += 1;
        }
        if w.len() < vec_capacity(&w) {
            vec_push(&mut w, 1);
            replace(&mut v, w, 450);
        }
    }
}
END
}
# Every command refuses the package, and none leaves a program.
never() { # PACKAGE COMMAND ...
    package=$1
    shift
    for command do
        # The options have no blanks.
        # shellcheck disable=SC2086
        json --package "$package" $command
        outcome
    done
    if [ -e "$package/target/debug/stale" ] || [ -e "$package/target/release" ]; then note 'a program is there'
    else note 'there is no program'; fi
}
for value in 'if v[at] == 7 { v = w; if v.len() > 0 { v[0] } else { v[at] } } else { 9 }' 'if v[at] == 7 { v = w; 5 } else { 9 }'; do
    note "v[at] = $value"
    replace stale "$value"
    never stale check build 'build --release --native-proofs --unreviewed' 'build --release --lean-proofs --unreviewed' run
done
value='if v[at] == 7 { v[0] = 3; v[0] } else { 9 }'
note "v[at] = $value"
replace same "$value"
json --package same check
outcome

payload() { # DIRECTORY BODY
    note "$2"
    rm -rf "${1:?}"
    manifest "$1" stale
    cat > "$1/src/main.mkt" <<END
struct Low { n: u64 } invariant |w| w.n < 10
struct Cell { v: Vec<u64>, low: Low }

fn act(o: &mut [Option<Cell>; 2], i: usize, j: usize, c: bool) {
    if i < 2 && j < 2 {
        match o[i] {
            Some(x) => { $2 },
            None => {},
        }
    }
}

fn main() {}
END
}
note 'The payload of an option that the right side may empty'
uses=many
for body in 'if 0 < x.v.len() { x.v[0] = if c { o[j] = None; 3 } else { 4 }; }' \
    'x.v = if c { o[j] = None; vec_new() } else { vec_new() };' \
    'x.low.n = if c { o[i] = None; 3 } else { 4 };'; do
    payload emptied "$body"
    never emptied check build 'build --release --native-proofs --unreviewed'
done
uses=
note 'Writes that keep it, one that needs a proof, and one that breaks an invariant'
for body in 'if 0 < x.v.len() { x.v[0] = 3; }' 'x.v = vec_new();' 'if j != i && 0 < x.v.len() { x.v[0] = 4; o[j] = None; }' \
    'o[j] = None; if c { x.v = vec_new(); }' 'x.low.n = 10;'; do
    payload kept "$body"
    json --package kept check
    outcome
done
