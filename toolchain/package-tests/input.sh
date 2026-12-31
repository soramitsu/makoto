# Bytes from standard input, one at a time, in the interpreter, in generated
# C and in a release, and the proofs about them.
. "$here/lib.sh"
. "$here/lib-c.sh"
flags="$strict -O2"
# A program of language 0.1 with the io capability, from standard input.
bytewise() { # NAME
    package "$1" "$1" -
    printf '\n[capabilities]\nio = true\n' >> "$1/Kamotsu.toml"
    cat > "$1/src/main.mkt"
}
bytewise echo_bytes <<'END'
fn main() uses io {
    let mut remaining: usize = 257;
    while remaining > 0
        invariant remaining <= 257
        decreases remaining
    {
        match read_byte() {
            Some(b) => {
                print_uint(b as u64); print_str(" ");
                print_uint(10000000000000000000u64 +% (b as u64)); print_str(" ");
                print_int(i64::MIN +% (b as i64)); println();
            },
            None => { print_str("end"); println(); return; },
        };
        remaining -= 1;
    }
}
END

awk 'BEGIN { for (b = 0; b < 256; b++) printf "\\%03o %d 10000000000000000%03d -9223372036854775%03d\n", b, b, b, 808 - b }' > answers

# Send a byte, wait for the whole line about it, and only then send the next.
# A program that keeps a line back, or reads ahead to the end of its input,
# stays silent and is ended after LIMIT seconds (default 300).
dialogue() { # WHAT PROGRAM ARGUMENT ...
    what=$1
    shift
    rm -f in out
    mkfifo in out
    perl -e 'alarm shift; exec @ARGV or exit 127' "${LIMIT:-300}" "$@" < in > out 2> "$log/dialogue" &
    child=$!
    exec 3> in 4< out
    answers=0
    # No process starts for a byte. The format is an octal escape.
    # shellcheck disable=SC2059
    while read -r escape wanted; do
        printf "$escape" >&3
        IFS= read -r answer <&4 || answer=
        [ "$answer" = "$wanted" ] || break
        answers=$((answers+1))
    done < answers
    exec 3>&-
    IFS= read -r answer <&4 || answer=
    more=$(cat <&4)
    exec 4<&-
    status=0
    wait $child || status=$?
    note "$what: $answers bytes answered, then $answer, status $status"
    [ "$answers" = 256 ] && [ -z "$more" ] || note "MISMATCH: byte $answers got no answer, or more follows"
}
# A directory cannot be read, unlike an empty file.
unreadable() { # PROGRAM ARGUMENT ...
    status=0
    "$@" < . > "$log/unreadable" 2> "$log/reason" || status=$?
    [ -s "$log/unreadable" ] && note 'MISMATCH: it printed something'
    note "a directory as the input: $(grep -c 'stdin read failed' "$log/reason") messages, status $((status != 0))"
}
note 'The interpreter'
json --package echo_bytes check
brief
(
    # Without a setting it would use the store below this directory.
    XDG_CACHE_HOME=$work/user-cache KAMOTSU_EVIDENCE_CACHE=off
    export XDG_CACHE_HOME KAMOTSU_EVIDENCE_CACHE
    dialogue interpreter "$tool" --package echo_bytes run
    unreadable "$tool" --package echo_bytes run
)
must test ! -e user-cache
note 'The built program'
json --package echo_bytes build
brief
dialogue 'built program' echo_bytes/target/debug/echo_bytes
unreadable echo_bytes/target/debug/echo_bytes
note 'The release'
cd echo_bytes
json build --release --unreviewed --native-proofs
brief
json verify --unreviewed target/release/echo_bytes.ofuda target/release/echo_bytes
brief
cd ..
dialogue release echo_bytes/target/release/echo_bytes
unreadable echo_bytes/target/release/echo_bytes
cd echo_bytes
flat target/release/echo_bytes.ofuda | grep '^\.environment' | record 'the conditions on the environment'
graft target/release/echo_bytes.ofuda 'drop .environment[5]'
json verify --unreviewed target/release/echo_bytes.ofuda target/release/echo_bytes
brief
cd ..

note 'What a program may assume'
one() { echo "$2" | bytewise "$1"; }
one effect 'fn main() { let byte = read_byte(); }'
one argument 'fn main() uses io { let byte = read_byte(0u8); }'
one eof 'fn main() uses io { let byte = read_byte(); match byte { Some(_) => {}, None => { assert false; } }; }'
one alike 'fn main() uses io { let a = read_byte(); let b = read_byte(); assert a == b; }'
for name in effect argument; do run --package $name check; done
for name in eof alike; do run --package $name run; done
cp -R echo_bytes endless
once endless/src/main.mkt 'remaining -= 1;' ''
run --package endless check

note 'The fast form of reading'
reader='fn next_byte() -> u32 uses io {
    match read_byte() { Some(b) => b as u32, None => 256u32 }
}'
bytewise input <<END
$reader
fn main() -> u8 uses io {
    let mut count = 0u32;
    let mut hash = 0u32;
    while count < 200000u32 invariant count <= 200000u32 decreases 200000u32 - count {
        let b = next_byte();
        if b == 256 {
            print_uint(count as u64); println();
            print_uint(hash as u64); println();
            print_uint(next_byte() as u64); println();
            return 37;
        }
        hash = (hash *% 257u32) +% b;
        count += 1;
    }
    1
}
END
code host io env <<END
$reader
fn main() uses io, env {
    let mut name = [0u8; 8];
    let n = os_arg(0, &mut name);
    let b = next_byte();
}
END
language='' profile=''
package reader input code
printf '\n[capabilities]\nio = true\n' >> reader/Kamotsu.toml
echo "$reader" | sed 's/^fn/pub fn/; s/ uses io//' > reader/src/code.mkt
file reader/src/code.spec.mkt 'pub fn next_byte() -> u32 uses io ensures result <= 256;
example next_byte() admits 256;
example next_byte() forbids 257;'
emit host checked
has host checked getc_unlocked 'fgetc(stdin)'
awk 'BEGIN { for (i = 0; i < 131089; i++) printf "\\%03o\n", (i * 151 + int(i / 256)) % 256 }' > octal
# The bytes of all lines, in arguments of a size that every host takes.
command split -l 4096 octal piece.
# The format is octal escapes.
# shellcheck disable=SC2059
for piece in piece.*; do printf "$(tr -d '\n' < "$piece")"; done > data
must test "$(wc -c < data)" -eq 131089
hash=$(awk 'BEGIN { for (i = 0; i < 131089; i++) h = (h * 257 + (i * 151 + int(i / 256)) % 256) % 4294967296; printf "%d", h }')
must "$makotoc" emit-c --header reader > reader.h 2> "$log/header"
for form in checked release; do
    emit input $form
    has input $form getc_unlocked
    alone input $form
    execute "$log/read" ./input.$form < data
    note "input $form: $(tr '\n' ' ' < "$log/read.out")with status $status"
    [ "$(cat "$log/read.out")" = "131089
$hash
256" ] || note 'MISMATCH: another count or hash'
    runs ./input.$form < /dev/null
    emit reader $form
    has reader $form getc_unlocked 'fgetc(stdin)'
    # The variable holds flags.
    # shellcheck disable=SC2086
    must cc $flags -I . reader.$form.c "$fixtures/c/reader.c" -o reader.$form
    runs ./reader.$form < data
done
