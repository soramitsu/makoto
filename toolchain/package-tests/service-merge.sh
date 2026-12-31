# examples/0.2/split::merge in the interpreter, for every valid cut of every
# array of one to four elements out of 0, 1 and the largest u32. The results
# are those of a sort in awk. The interpreter also evaluates the contracts,
# and cannot decide some lemmas over all u32, which it counts.
. "$here/lib-core.sh"
copy "$root/examples/0.2/split" split
chmod -R u+w split
awk -v expected="$work/expected" '
    function sorted(from, to,   i) { for (i = from; i + 1 < to; i++) if (x[i] > x[i+1]) return 0; return 1 }
    BEGIN {
        word[0] = 0; word[1] = 1; word[2] = 4294967295
        print "mod split;\n\nuse split::merge;\n"
        for (n = 1; n <= 4; n++) {
            printf "fn show%d(input: [u32; %d], m: usize) uses io {\n    let mut a = input;\n    merge(&mut a, m);\n", n, n
            print "    for x in &a { print_uint(x as u64); print_str(\" \"); }\n    println();\n}\n"
        }
        print "fn main() -> u8 uses io {"
        for (n = 1; n <= 4; n++) {
            all = 3 ^ n
            for (code = 0; code < all; code++) {
                left = code
                text = ""
                for (i = 0; i < n; i++) { x[i] = y[i] = word[left % 3]; left = int(left / 3); text = text (i ? ", " : "") x[i] }
                for (i = 1; i < n; i++) for (j = i; j > 0 && y[j-1] > y[j]; j--) { t = y[j]; y[j] = y[j-1]; y[j-1] = t }
                for (m = 0; m < n; m++) if (sorted(0, m) && sorted(m, n)) {
                    printf "    show%d([%s], %d);\n", n, text, m
                    for (i = 0; i < n; i++) printf "%d ", y[i] > expected
                    printf "\n" > expected
                }
            }
        }
        print "    0\n}"
    }' > split/src/main.mkt
must test "$(wc -l < expected | tr -d ' ')" = 175
core split split.json
interpret run split.json --message-format json > out 2> err || { cat out err >&2; exit 1; }
must cmp out expected
must grep -q '"exit_status":0,.*"kind":"run"' err
if grep '"kind":"diagnostic"' err; then echo "$0: a contract does not hold" >&2; exit 1; fi
note "175 merges sort their input, and no contract is broken"
