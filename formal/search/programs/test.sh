#!/bin/sh
# Byte comparisons against independently generated CPython 3.12 fixtures.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
exe=${1:-}
if [ -z "$exe" ]; then exe=$(sh "$here/build.sh" "$tmp"); fi
template=$here/templates/data.mkt.in

expect() {
    want=$1
    shift
    case "$1" in data|data-range) set -- "$@" "$template";; esac
    "$exe" "$@" >"$tmp/out"
    hash=$(shasum -a 256 "$tmp/out")
    test "${hash%% *}" = "$want" || { echo "Source mismatch at $*" >&2; exit 1; }
}
reject() {
    if "$exe" "$@" >"$tmp/out" 2>"$tmp/err"; then
        echo "Accepted invalid program request" >&2
        exit 1
    fi
    test ! -s "$tmp/out"
    grep -q '^Invalid program generation request' "$tmp/err"
}

# All 3,000 data seeds in the documented run, each followed by NUL.
expect fe5e4cb01c0799eefe1a1985e2ee77bf956684a151d3ce73f81452e1ef9588cb data-range 0 3000
expect 451fa3508a79ff3976eb6f769988fefaf69743d1d4e020678f873f63ba32d89f data -12345
expect 61e32b8c46b29941c9919fcf2797e2121035d815e0fda416a4ec9ea4f8da3037 data +000
expect 748e0f6456b7dda77f699a772d29aa2e5950ce538de63e9bcae7f8e4232e804e data '  4_294_967_295 '
expect b3d7f91b1971b9cddaf93770912e917ba2b430e574ef07ea9b00da418ecaffe5 data 4294967296
expect e6d7bda8954824e182d00fd6faeac142f9990e0ef6e97f78e7304d5e207edee5 data 18446744073709551615
expect a36d1838e31d73aa7df08fd3acba5c4feb15738acd72ea5e73c91658ce361743 data -170141183460469231731687303715884105728
long=$(printf '%04300d' 0 | tr 0 9)
expect 05e9931d6bfca15e01fb7eea80f131908c664cb6fe2ce78c25455d94deb38aa8 data "$long"
for bad in '' a '01-' _1 1_ 0x3 --9 1__2 ' + 0' "${long}9"; do reject data "$bad" "$template"; done
reject data 0 "$template" extra
reject data 0 "$tmp/absent"
printf '@0@\n' >"$tmp/incomplete"
reject data 0 "$tmp/incomplete"
reject data-range 3 2 "$template"
reject data-range 0 4294967297 "$template"
reject unknown 0 "$template"
"$exe" data 1 "$template" >"$tmp/program"
printf '\n' >>"$tmp/program"
MAKOTO_PROGRAMS="$exe" sh "$here/../data_programs.sh" 1 >"$tmp/printed"
cmp "$tmp/program" "$tmp/printed"
echo "Checked 3,000 guarded data programs, boundary seeds and refusal controls."

# Boundary tables consume the same draws even when only a subset runs.
expect 9a4e42169e35b05f5d6a47c834b775867399506a14073d7460ca418174dbd0af arithmetic-range 0 2000 16 65535
expect 312627a9fa8ed6921e957034c0f0fa42580f0440eff11af6fd139fc8c3dda8c7 arithmetic-range 0 100 4 15
expect f686e7ddc93ac2fa0fd7d787ecedebb64833478a0bacb1c34ade114c84d33a99 arithmetic-range 0 200 16 42005
expect 876cd2b8fe7c98a0a4a051efa20df15dff6525ef0c84464a49e3e438ed9bea6c arithmetic-range 0 100 16 1
expect 6779361b05fb6ad7118873c6c8ee518b3a5e729726f36f75fe63829ac485e344 arithmetic-range 0 50 16 0
expect 399470907f4aad7fa487e77b96460954adafa297faedb21887573147cf003bb9 arithmetic-range 4294967290 4294967296 16 65535
expect ff5381e5747b2e001ba7be441536077df88d95c0bb8824aeedf1ec8979b1b3af arithmetic-range 0 20 0 0
expect c0f9af4fb9f6d882ad24777376ec3d4dc2a897c2df0c6bb625ca06fe4a06fe1f arithmetic-range 0 10 64 18446744073709551615
"$exe" arithmetic -2 4 15 >"$tmp/single"
printf '\000' >>"$tmp/single"
"$exe" arithmetic-range 2 3 4 15 >"$tmp/batch"
cmp "$tmp/single" "$tmp/batch"
reject arithmetic 3 65 15
reject arithmetic 3 4 bad
reject arithmetic 3 4 18446744073709551616
reject arithmetic x 4 0
reject arithmetic 1 8
reject arithmetic-range 2 1 4 0
reject arithmetic-range 0 4294967297 4 15
reject arithmetic-range 0 1 4 15 extra
echo "Checked 2,000 arithmetic programs, 486 additional cases and refusal controls."

# Contracts use the signed decimal spelling in a text seed.
expect 5b99b295b045af46ec8ddf9f233ba84ca1c0a09027ed7eb01c54885973d14904 contracts-range 0 1000 16 65535
expect 1157f7fe47f74a938dfa85cfdd1987191631f4ff17c95c59bc83d900593f1431 contracts-range 0 100 4 15
expect 72e3b9f1da59b7534a084e9fadf02e93db2845cdce99f55c958ff21778921eb3 contracts-range 0 200 16 42005
expect e812e4a3191bceb876bfdbc8ebae60f85c93e9da4222e6ca9d2ad1ab90d6ccac contracts-range 0 100 16 1
expect 6779361b05fb6ad7118873c6c8ee518b3a5e729726f36f75fe63829ac485e344 contracts-range 0 50 16 0
expect 3948d3fc21c2dc569a3e12a00fda3f9f48e0cc65b6628b0132688590347546da contracts-range 4294967290 4294967296 16 65535
expect ff5381e5747b2e001ba7be441536077df88d95c0bb8824aeedf1ec8979b1b3af contracts-range 0 20 0 0
expect 86fc9df186be8976d0eec1cfefa6d052325bdbf2646e6298b79551781b5e6e60 contracts-range 0 10 64 18446744073709551615
"$exe" contracts ' -0_2 ' 4 15 >"$tmp/minus"
"$exe" contracts -2 4 15 >"$tmp/source"
cmp "$tmp/minus" "$tmp/source"
"$exe" contracts 2 4 15 >"$tmp/plus"
if cmp -s "$tmp/minus" "$tmp/plus"; then echo 'Lost seed sign' >&2; exit 1; fi
reject contracts 3 65 15
reject contracts 3 4 -1
reject contracts + 4 1
reject contracts-range 3 2 4 15
reject contracts 3 4 15 extra
echo "Checked 1,000 contract programs, 486 additional cases and refusal controls."

# Include both a whole-function deletion and clause-level edits. Each
# retained function draws two indices after all function bodies are built.
expect 737404b6e4d23ca7094c29e4cd0f5694fc18d8348148c92d3df8b088109b4698 collections-range 0 300 6 -
expect 2a4363e6e95d46e60bf61aabdb14af76a2dbc2c3ed51eb8ec29259a19fc1749b collections-range 0 60 3 -
expect f9f1bfc5e6a4e2c75e161638eb70d1b9a417b9b394816a4f65716606d2b94d1e collections-range 0 300 6 \
    f2,f0:assert:1,f1:assert:3,f0_w:ensures:1,f3_p:ensures:2,f4_u:ensures:1
expect 2d1691ac6a1a984aa4e43bf8df7200ee1a1fa8c56103b1dd6c21d156caaa39cf collections-range 0 6 0 -
expect 1e119ee18989f88ababf2b044a26c0c30109a0a11d447e61f004a3c583017cc4 collections-range 0 3 64 -
expect 5474b6904ab00dcbeee41654d7e217f1a262f925151e43946deb3ae41598a30b collections-range 4294967290 4294967296 6 -
printf '%s' '[
  {"id":"main::f0#s24.assert.1","class":"assert","replayed":false},
  {"id":"main::f1#s2.assert.1","class":"assert","replayed":true},
  {"id":"main::f0#s12.assert.1","class":"assert","replayed":true},
  {"id":"main::f0#s12.assert.2","class":"assert","replayed":true},
  {"id":"main::f3_w#s90.postcondition.2","class":"postcondition","replayed":false},
  {"id":"main::all_f2#s40.bounds.1","class":"bounds","replayed":false}
]' >"$tmp/coverage"
"$exe" blame "$tmp/coverage" >"$tmp/tokens"
printf '%s\n' f0:assert:2 f3_w:ensures:2 f2 >"$tmp/want"
cmp "$tmp/want" "$tmp/tokens"
printf '%s\n' '    assert true;' '    ensures true && x > 0' '    assert truth;' '    ensures x == 1' >"$tmp/clauses"
test "$("$exe" claims "$tmp/clauses")" = 2
for malformed in '[{}]' '[]tail' '[{"id":"main::f0","class":"assert","replayed":false}]' \
    '[{"id":"f0","class":"bounds","replayed":false}]' '[{"id":"main::f0","class":"assert","replayed":1}]'; do
    printf '%s' "$malformed" >"$tmp/invalid"
    reject blame "$tmp/invalid"
done
reject collections 3 65 -
reject collections-range 2 1 6 -
reject claims "$tmp/clauses" extra
echo "Checked 300 collection programs, 375 additional cases and proof coverage filtering."

# Odd seeds use the 0.1 subset. Filtering preserves the function draws
# but consumes boundary-table draws only for the retained functions.
expect 720584867196933c495202988ccf4b58a435a350708dc8fc5901f2ee36bf5aaa compiled-range 0 200 8 255
expect 3c67b37586e41579f27d991bf2a938f4b8f8695c379e4b0881c75518976153a8 compiled-range 0 100 4 15
expect 5e5bc6b4ae89795680af5f6e477f29e5618ee0836f378368e36af72c182e0040 compiled-range 0 200 8 164
expect 1905bb9bb44826bbb8e9b423301f4a0ff15df081281aac9f3723b1def804f27e compiled-range 0 100 8 1
expect e5c232f9724f7eee0b851902f8b9fb1d8e4f39e34c2350744430d437db6b3fc7 compiled-range 0 50 8 0
expect f18f775d48f6662c8691faa247c799ad89f842caa41fc882833e8bb502ba25f5 compiled-range 4294967290 4294967296 8 255
expect dd207e50eed7ed1ec8a8cf3a8529ceab7ba0f4909d39d2240226e13b45e9646c compiled-range 0 20 0 0
expect 0c93cb22362939d92b99385b033a286dc27da7a81bf5f321dab78f8e9db710b3 compiled-range 0 10 64 18446744073709551615
expect 4c37d19dc787fcf7dd12df4861d9813b89805105c73f4e3c904a27144a92160b compiled 18446744073709551617 8 255
expect 68cca466d564f332dd883950fdd5e82f202f0a81334326cf64bf206a4f849219 compiled -340282366920938463463374607431768211470 8 255
expect cdcfead2736522fb7a2ec39e22539f57c2ef4c3a023a3f3b8a8b7d2b5e638f03 compiled -340282366920938463463374607431768211469 8 255
reject compiled 0 65 1
reject compiled 0 1 18446744073709551616
reject compiled-range 2 1 8 255
reject compiled - 8 255
reject compiled 3 8 255 extra
echo "Checked 200 compiled programs, 486 additional cases, wide seeds and refusal controls."
