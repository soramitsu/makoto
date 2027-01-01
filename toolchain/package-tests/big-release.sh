# Releases with integers without a limit: a library whose contracts have
# numbers past 4096 bits, and a program with eight tasks.
. "$here/lib.sh"
. "$here/lib-c.sh"
. "$here/lib-objective.sh"

note 'The library'
objective objective
cd objective
policy verifier-policy.toml
release_twice objective
grep -l -F '"profile":"makoto-linear/4-big-integers/1"' target/release/objective.evidence/* > ../found || :
note "$(wc -l < ../found | tr -d ' ') goals have evidence of the profile makoto-linear/4-big-integers/1"
flat target/release/objective.ofuda > ../certificate
note "$(grep -c '^\.obligations\[[0-9]*\]\.id ' ../certificate) goals, $(grep -c '^\.obligations\[[0-9]*\]\.status "proved"$' ../certificate) proved, $(grep -c '^\.obligations\[[0-9]*\]\.axioms \[\]$' ../certificate) without axioms"
cd ..

note 'Tasks that share a vector and a total'
copy "$fixtures/bigint/threads" threads
chmod -R u+w threads
# What one thread computes: every worker changes the 16 numbers in turn.
cat > total.bc <<'END'
scale = 0
ibase = 16
s = 123456789ABCDEF0123456789ABCDEF0123456789ABCDEF0123456789ABCDEF
ibase = A
/* The exclusive or, a bit at a time. */
define x(a, b) {
    auto z, p
    for (p = 1; a + b > 0; p *= 2) {
        if ((a % 2 + b % 2) == 1) z += p
        a /= 2
        b /= 2
    }
    return (z)
}
for (w = 0; w < 8; w++) {
    m = w
    for (i = 0; i < 16; i++) {
        v = x(s * 2^(i * 40), m)
        for (k = 0; k < 40; k++) {
            v = v * 3 + s
            if (v > 2^2000) v /= 2^1900
        }
        m += v
        t += v
    }
}
t
END
bc < total.bc > total
cd threads
json test --native --sanitize
brief
policy verifier-policy.toml io alloc thread
release_twice bigthreads
for _ in 1 2 3 4 5; do prints ../total 'the program' ./target/release/bigthreads; done
note 'One changed byte in the evidence'
object=$(find target/release/bigthreads.evidence/ -type f | LC_ALL=C sort | head -1)
size=$(wc -c < "$object" | tr -d ' ')
chmod u+w "$object"
byte=$(od -An -tu1 -j $((size/2)) -N 1 "$object" | tr -d ' ')
# The format is an octal escape.
# shellcheck disable=SC2059
printf "\\$(printf %03o $((byte%2?byte-1:byte+1)))" | dd of="$object" bs=1 seek=$((size/2)) conv=notrunc 2> "$log/dd"
json verify --unreviewed --policy verifier-policy.toml target/release/bigthreads.ofuda target/release/bigthreads
sed 's/evidence file `[0-9a-f]\{64\}` has digest sha256:[0-9a-f]\{64\}/evidence file (an object) has another digest/' "$log/$step.out" > "$log/named"
mv "$log/named" "$log/$step.out"
brief
