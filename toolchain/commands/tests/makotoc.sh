# makotoc, the compiler driver beside kamotsu. Long outputs are recorded by
# their digests. The programs for Metal are in toolchain/cgen/check.sh.
. "$tests/lib.sh"
tool=${tool%kamotsu}makotoc
[ -x "$tool" ] || { echo "makotoc.sh: no $tool" >&2; exit 1; }
"$tool" --help > "$work/help" 2> "$work/errors" || note 'The help has another status'
if cmp -s "$work/help" "$tests/makotoc-help.txt" && ! [ -s "$work/errors" ]; then note 'The help is that of tests/makotoc-help.txt'
else note 'The help differs from tests/makotoc-help.txt'; fi
rm "$work/help" "$work/errors"
note 'Usage'
while IFS= read -r line; do
    # The options of a line have no blanks.
    # shellcheck disable=SC2086
    run $line
done <<'END'

what
check a b
check --release
run --release
obligations --pretty
emit-core --release
emit-core --what
emit-c --unroll
emit-c --what --release
--classroom --classroom check
--message-format
--message-format xml check
help check
check -h
emit-c --tune arm64
emit-c --tune
emit-c --release --tune unknown
emit-c --release --tune metal --tune arm64
check --tune portable
emit-c --kernels
emit-c --library-json --kernels
emit-c --release --kernels
emit-c --library-json --library
emit-c --library-json --header
emit-c --item a::b
emit-c --items-per-thread 2
emit-c --record-sink 1x1
emit-c --profile-use file
check --item a::b
emit-metal
emit-metal --release
emit-metal --item
emit-metal --item --release
emit-metal --item a::b
emit-metal --item a::b --item a::b
emit-metal --release --item a::b --items-per-thread 3
emit-metal --release --item a::b --items-per-thread
emit-metal --release --item a::b --items-per-thread 2 --items-per-thread 2
emit-metal --release --item a::b --items-per-thread 2 --device-function
emit-metal --release --item a::b --record-sink
emit-metal --release --item a::b --record-sink 4x4
emit-metal --release --item a::b --record-sink 4x4 --record-sink 4x4
emit-metal --release --item a::b --device-function --record-sink 4
emit-metal --release --item a::b --device-function --record-sink 0x4
emit-metal --release --item a::b --device-function --record-sink 5x13
emit-metal --release --item a::b --device-function --record-sink 4x4x4
emit-metal --release --item a::b --device-function --record-sink 99999999999999999999x1
emit-metal --release --item a::b --schedule-arithmetic
emit-metal --release --item a::b --mixed-rotations
emit-metal --release --item a::b --mixed-rotations --schedule-arithmetic
emit-metal --release --item a::b --profile-generate --profile-use file
emit-metal --release --item a::b --profile-generate --unroll
emit-metal --release --item a::b --profile-use file --items-per-thread 2
emit-metal --release --item a::b --profile-use
emit-metal --release --item a::b --profile-use f --profile-use f
emit-metal --release --item a::b --pretty
check nowhere
emit-core nowhere
--message-format json check nowhere
END
run ''
note 'A source library'
package word word word
file word/src/word.mkt 'pub fn value() -> u8 { 12 }
pub fn add(a: u8, b: u8) -> u8 { a + b }
pub fn first(s: &[u8]) -> u8 { s[0] }'
file word/src/word.spec.mkt 'pub fn value() -> u8 ensures result == 12;
pub fn add(a: u8, b: u8) -> u8 requires a <= 100 && b <= 100 ensures result as int == a as int + b as int;
pub fn first(s: &[u8]) -> u8 requires s.len() > 0 ensures result == s[0];'
run check word
run emit-core word
run emit-c --library word
printf 'example value() admits 12;\nexample value() forbids 13;\nexample add(1, 2) admits 3;\nexample add(1, 2) forbids 4;\nexample first(b"a") admits 97;\nexample first(b"a") forbids 98;\n' >> word/src/word.spec.mkt
run check word
json check word
run --classroom check word
run obligations word
json obligations word
brief emit-core word
brief --message-format json emit-core word
run emit-core --pretty word
run run word
run emit-c word
json emit-c word
run emit-c --header word
brief emit-c --library word
brief emit-c --release --library word
brief emit-c --library --header word
run emit-c --release --header word
for target in portable arm64 metal; do
    brief emit-c --release --library --tune "$target" word
    brief emit-c --release --library-json --tune "$target" word
done
brief emit-c --library-json word
brief --message-format json emit-c --library-json word
brief emit-c --release --library-json --kernels word
note 'A broken contract'
file word/src/word.mkt 'pub fn value() -> u8 { 11 }
pub fn add(a: u8, b: u8) -> u8 { a + b }
pub fn first(s: &[u8]) -> u8 { s[0] }'
run obligations word
run emit-core word
json emit-core word
run emit-c --library-json word
json emit-c --library-json word
run emit-c --release --library word
run run word
note 'A program'
package app app -
file app/src/main.mkt 'fn main() uses io {
    println();
    print_uint(7);
    println();
}'
cd app
run check
printf '\n[capabilities]\nio = true\n' >> Kamotsu.toml
run check
run run
json run
run obligations
json obligations
brief emit-c
json emit-c --header
brief emit-c --release
for target in portable arm64 metal; do brief emit-c --release --tune "$target"; done
run emit-c --library
run emit-c --library-json
cd ..
note 'A program that fails, and one that does not pass the front end'
file app/src/main.mkt 'fn main() uses io { print_uint(7); assert false; }'
run run app
file app/src/main.mkt 'fn main() { other(); }'
run emit-core app
json emit-core app
run obligations app
run run app
note 'A program of language 0.2 with a table for the runtime'
language=0.2.0
package later later -
printf '\n[capabilities]\nalloc = true\nenv = true\nio = true\nfs = true\nthread = true\n\n[runtime]\nworkers = 3\ntask_stack_kib = 512\nmax_handles = 130\n' >> later/Kamotsu.toml
file later/src/main.mkt 'fn main() uses alloc, env, io {
    let mut word = [0u8; 4];
    let n = os_arg(1, &mut word);
    if n > 0 { print_bytes(b"given\n"); }
}'
run check later
brief emit-c later
brief emit-c --release later
run obligations later
