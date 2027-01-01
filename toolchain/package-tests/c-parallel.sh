# Generated C for loops whose stores are independent: groups of elements, and
# in release C the runtime of the host, give the results, the partial writes
# and the first fault of the loop as it was written.
. "$here/lib.sh"
. "$here/lib-c.sh"
flags="$strict -O2 -fno-strict-aliasing -fno-builtin"
bulk='&& mk_bulk_'
unroll='^ *MK_UNROLL_LOOP *$'
# How many lines of the C match a regular expression.
lines() { note "$1 $2: $(grep -c -e "$3" "$1.$2.c" || :) lines of $4"; }
# Whether the function transform is always inlined.
inlined() {
    id=$(awk '$2 == "fn_transform" { print $3 }' "$1.names")
    if grep -F "static inline __attribute__((always_inline)) uint8_t $id(" "$1.$2.c" > /dev/null; then note "$1 $2: transform is always inlined"
    else note "$1 $2: transform is not always inlined"; fi
}

code map <<'END'
fn transform(out: &mut [u16], input: &[u16], offset: usize, start: usize, end: usize, scalar: u16) -> usize
    requires false
{
    let mut i = start;
    while i < end
        invariant start <= i <= end
        decreases end - i
    {
        out[i + offset] = input[i] *% scalar;
        i += 1;
    }
    i
}
fn main() {}
END
operation='input[i] *% scalar'

note 'Which bodies are independent'
while IFS='|' read -r kind expression; do
    for bits in 8 16 32 64; do
        variant map each "$operation" "$expression"
        variant each each u16 "u$bits"
        both each
        note "$expression, u$bits"
        for form in checked release; do has each $form "$bulk$kind$bits"; done
    done
done <<'END'
copy|input[i]
fill|scalar
map|input[i] +% scalar
map|input[i] -% scalar
map|input[i] *% scalar
map|scalar ^ input[i]
map|input[i] & scalar
map|!input[i]
map|!(input[i] ^ scalar)
END
# A bar separates the words above.
for bits in 8 16 32 64; do
    variant map each "$operation" 'input[i] | scalar'
    variant each each u16 "u$bits"
    both each
    note "input[i] | scalar, u$bits"
    for form in checked release; do has each $form "${bulk}map$bits"; done
done
dependent() { # NEW_NAME TEXT NEW_TEXT
    variant map "$1" "$2" "$3"
    emit "$1" checked
    has "$1" checked "$bulk"
}
dependent map-stride 'i += 1' 'i += 2'
dependent map-end 'i < end' 'i <= end'
dependent map-overflow "$operation" 'input[i] * scalar'
dependent map-shift "$operation" 'input[i] >> 16'
dependent map-back 'input[i]' 'input[end - i]'
dependent map-same 'out[i + offset]' 'out[offset]'
dependent map-store 'i += 1;' 'out[0] = 5; i += 1;'
dependent map-fault 'i += 1;' 'let extra = end / (end - i - 1); i += 1;'

note 'Subscripts that are known'
code fields <<'END'
struct Buffer { bytes: [u8; 3] }
fn transform(b: &mut Buffer, i: usize) -> u8 requires i < 3 {
    let literal = 2usize;
    let lane = literal;
    b.bytes[lane] = b.bytes[i];
    b.bytes[2]
}
fn main() -> u8 {
    let mut b = Buffer { bytes: [5, 9, 11] };
    transform(&mut b, 1)
}
END
both fields
count fields release '.f0.data[2]' '% UINT64_C(3)'
count fields checked '.f0.data[2]'
lines fields checked 'mk_checked_fault(.*, 101);$' 'a bounds fault'
# The program itself, without a driver.
whole() { # NAME checked|release
    # shellcheck disable=SC2086
    must "$text_cc" $flags "$1.$2.c" -o "$1.$2"
    runs "./$1.$2"
}
whole fields release
whole fields checked

note 'Loops over a few literal numbers'
code checksum <<'END'
fn transform(start: usize, end: usize, seed: u8) -> u8
    requires end <= 10000
{
    let mut acc = seed;
    let mut i = start;
    while i < end decreases end + 2 - i {
        acc = (acc *% 3) +% (i as% u8);
        i += 1;
    }
    acc
}
fn main() -> u8 {
    let first = transform(1025, 1031, 7);
    transform(8, 12, first)
}
END
# The value of the checksum for some ranges.
value() { awk 'BEGIN { acc = 7; for (k = 1; k < ARGC; k += 2) for (i = ARGV[k]; i < ARGV[k + 1]; i++) acc = (acc * 3 + i) % 256; print acc; exit }' "$@"; }
both checksum
for form in release checked; do
    lines checksum $form "$unroll" MK_UNROLL_LOOP
    inlined checksum $form
    whole checksum $form
done
[ "$status" = "$(value 1025 1031 8 12)" ] || note "MISMATCH: the checksum is $(value 1025 1031 8 12)"
last='transform(8, 12, first)'
variant checksum alias "$last" 'let lo = 8usize; let stop = 12usize; let hi = stop; transform(lo, hi, first)'
emit alias release
lines alias release "$unroll" MK_UNROLL_LOOP
inlined alias release
whole alias release
unknown() { # NEW_NAME TEXT NEW_TEXT
    variant checksum "$1" "$2" "$3"
    cat >> "$1/src/main.mkt" <<'END'
fn update(x: &mut usize) requires x < 10001 ensures x == old(x) + 1 { x += 1; }
END
    emit "$1" release
    lines "$1" release "$unroll" MK_UNROLL_LOOP
    inlined "$1" release
}
unknown limit-value "$last" 'let lo = 8usize; let runtime = first as usize; let hi = runtime; transform(lo, hi, first)'
unknown limit-branch "$last" 'let lo = 8usize; let hi = if first < 15 { 12usize } else { 13usize }; transform(lo, hi, first)'
unknown limit-step "$last" 'let lo = 8usize; let mut stop = 12usize; stop += 1; let hi = stop; transform(lo, hi, first)'
unknown limit-call "$last" 'let lo = 8usize; let mut stop = 12usize; update(&mut stop); let hi = stop; transform(lo, hi, first)'
unknown calls-mixed "$last" 'if first > 8 { transform(8, first as usize, first) } else { transform(8, 12, first) }'
unknown calls-long '1025, 1031' '1025, 1090'
unknown loop-stride 'i += 1;' 'i += 2;'
unknown loop-cursor 'i += 1;' 'update(&mut i); i += 1;'
# Three small ranges are together more than the limit.
unknown calls-many 'let first = transform(1025, 1031, 7);' 'let seed = transform(0, 64, 7); let first = transform(0, 64, seed);'
variant checksum open 'fn transform' 'pub fn transform'
file open/src/main.spec.mkt 'pub fn transform(start: usize, end: usize, seed: u8) -> u8 requires end <= 10000 ensures start == end ==> result == seed;
example transform(1, 1, 7) admits 7;
example transform(1, 1, 7) forbids 8;'
once open/src/main.mkt '
    requires end <= 10000' ''
edit open/src/main.mkt 'decreases end + 2 - i' 'invariant i >= start invariant start <= end ==> i <= end invariant i == start ==> acc == seed decreases end + 2 - i'
emit open release
lines open release "$unroll" MK_UNROLL_LOOP
inlined open release

code literal <<'END'
fn transform(seed: u8) -> u8 {
    let mut acc = seed;
    let mut i = 2u8;
    while i < 5 invariant i <= 5 decreases 5 - i {
        acc = (acc *% 3) +% i;
        i += 1;
    }
    acc
}
fn main() -> u8 { transform(7) }
END
variant literal literal-open 'fn transform' 'pub fn transform'
file literal-open/src/main.spec.mkt 'pub fn transform(seed: u8) -> u8 ensures seed == 7 ==> result == 220;
example transform(7) admits 220;
example transform(7) forbids 221;'
edit literal-open/src/main.mkt 'invariant i <= 5' 'invariant 2 <= i <= 5 invariant i == 2 ==> acc == seed
        invariant seed == 7 ==> (i == 3 ==> acc == 23) && (i == 4 ==> acc == 72) && (i == 5 ==> acc == 220)'
for name in literal literal-open; do
    both $name
    for form in release checked; do
        lines $name $form "$unroll" MK_UNROLL_LOOP
        inlined $name $form
        whole $name $form
    done
done
[ "$status" = "$(value 2 5)" ] || note "MISMATCH: the checksum is $(value 2 5)"
variant literal unused 'fn main() -> u8 { transform(7) }' 'fn main() {}'
emit unused release
lines unused release "$unroll" MK_UNROLL_LOOP
adds='acc = (acc *% 3) +% i;'
large() { # NEW_NAME TEXT NEW_TEXT
    variant literal "$1" "$2" "$3"
    emit "$1" release
    lines "$1" release "$unroll" MK_UNROLL_LOOP
}
large literal-long 5 80
large literal-body "$adds" "$adds $adds $adds $adds $adds $adds $adds $adds $adds $adds"
large literal-nested "$adds" 'let mut j = 0u8; while j < 2 invariant j <= 2 decreases 2 - j { acc = acc +% j; j += 1; }'

# The scalar control has one more operation after the increment. It changes
# no result and no place of an earlier fault.
control() { variant "$1" "$1-scalar" 'i += 1;' 'i += 1; let extra = i / 1;'; }
note 'Results, faults and partial writes'
variant map map-not "$operation" '(!input[i] >> 3) ^ !(input[i] & scalar)'
variant map-not map-not-signed u16 i16
for name in map map-not map-not-signed; do
    control $name
    for form in checked release; do
        for one in $name $name-scalar; do
            emit $one $form
            has $one $form "${bulk}map"
            link $one $form map TRANSFORM=fn_transform
        done
        case $form in checked) cases='n e d s o r i z a' ;; *) cases='n e r i z a' ;; esac
        for case in $cases; do alike ./$name.$form ./$name-scalar.$form $case; done
    done
done
variant map map-minus "$operation" '-input[i]'
variant map-minus map-minus u16 i16
variant map map-bool "$operation" '!input[i]'
variant map-bool map-bool u16 bool
for name in map-minus map-bool; do emit $name checked; has $name checked "${bulk}map"; done

note 'Shifts'
variant map shifts 'scalar: u16' 'first: u32, second: u32'
variant shifts shifts "$operation" '((input[i] >> first) <<% second) >> first'
control shifts
for name in shifts shifts-scalar; do
    emit $name checked
    has $name checked "$bulk"
    link $name checked map_shift TRANSFORM=fn_transform
done
note "$(grep -F "${bulk}map16_" shifts.checked.c | head -1 | awk '{ print gsub(/ < 16U/, "") }') comparisons with the width before the groups"
for case in v m a b h o s p z; do alike ./shifts.checked ./shifts-scalar.checked $case; done
while IFS='|' read -r word expression; do
    variant map shift "$operation" "$expression"
    variant shift shift u16 "$word"
    variant shift shift "scalar: $word" 'scalar: u32'
    emit shift checked
    note "$expression, $word"
    has shift checked "${bulk}map32_"
done <<'END'
u32|input[i] >> scalar
u32|input[i] <<% scalar
i32|input[i] <<% scalar
i32|input[i] >> scalar
u32|input[i] << scalar
u32|input[i] >> input[i]
u32|input[i] <<% (input[i] & scalar)
END
for bits in 8 16 32 64; do
    name=signed$bits
    variant map $name "$operation" 'input[i] >> scalar'
    variant $name $name u16 i$bits
    variant $name $name "scalar: i$bits" 'scalar: u32'
    control $name
    for form in checked release; do
        for one in $name $name-scalar; do
            emit $one $form
            has $one $form "${bulk}map"
            link $one $form map_signed SLICE=mk_slice_uint${bits}_t WORD=uint${bits}_t MAX=UINT${bits}_MAX TRANSFORM=fn_transform
        done
        for shift in 0 1 $((bits-1)) $bits $((bits+1)) 4294967295; do alike ./$name.$form ./$name-scalar.$form $shift; done
    done
done

# On macOS a long loop runs on several threads. The driver counts that.
observed="$flags -include $fixtures/c/observe.h"
dispatch='dispatch_apply_f(chunks,'
note 'Long loops'
expression='input[i]'
for _ in 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16; do expression="($expression >> scalar)"; done
variant map long "$operation" "$expression"
variant long long u16 i32
variant long long 'scalar: i32' 'scalar: u32'
emit long release
has long release "$dispatch"
swap long release long "$dispatch" "dispatched++; $dispatch"
flags=$observed
link long release map_dispatch TRANSFORM=fn_transform
runs ./long.release
code place <<'END'
fn transform(out: &mut [u32], start: usize, mask: u32)
    requires false
{
    let mut i = start;
    while i < out.len()
        invariant i <= out.len()
        decreases out.len() - i
    {
        out[i] = out[i] ^ mask;
        i = i + 1;
    }
}
fn main() {}
END
emit place checked
has place checked "${bulk}map32_"
link place checked map_mask TRANSFORM=fn_transform
runs ./place.checked

note 'Several inputs'
code several <<'END'
fn transform(data: &mut [u16], dst: usize, a: usize, b: usize, end: usize)
    requires false
{
    let mut i = 0usize;
    while i < end invariant i <= end decreases end - i {
        let left = data[i + a] ^ 255;
        data[i + dst] = left +% data[i + b];
        i += 1;
    }
}
fn main() {}
END
both several
for form in checked release; do
    has several $form "${bulk}map16_"
    awk '{ print } /^static void mk_bulk_map16_/ && /_chunk\(/ { print "observed_chunk();"; n++ } END { exit n == 0 }' several.$form.c > swapped
    mv swapped several.$form.c
    link several $form map_order TRANSFORM=fn_transform
    runs ./several.$form
    [ $form = checked ] || continue
    runs ./several.checked bounds
    faulted several bounds 'data[i + b]'
    runs ./several.checked oversize
    faulted several bounds 'data[i + b]'
done

note 'A map with many operations, at the limits of its groups'
sed 's/fn mix/fn transform/' "$root/examples/norito/benchmark/map.mkt" | code mix
variant mix mix-three 'seed: u64' 'other: &[u64], seed: u64'
variant mix-three mix-three 'out.len() == input.len()' 'out.len() == input.len() && out.len() == other.len()'
variant mix-three mix-three 'input[i] ^ seed' '((input[i] ^ seed) +% other[i]) ^ out[i]'
narrow() { sed 's/u64/u8/g; s/0xbf58476d1ce4e5b9/0xb9/g; s/0x94d049bb133111eb/0xeb/g; s/>> 30/>> 3/g; s/>> 27/>> 5/g; s/>> 31/>> 2/g' "$1"; }
narrow mix/src/main.mkt | code mix-byte
narrow "$fixtures/c/map_chunks.c" > "$work/narrow.c"
groups='for (; count - i >= 8; i += 8)'
variant map cheap u16 u64
emit cheap checked
has cheap checked "$groups"
for choice in 'mix checked' 'mix-byte checked' 'mix-three checked' 'mix-three release'; do
    name=${choice% *} form=${choice#* }
    emit $name $form
    has $name $form "$dispatch" "$groups"
    swap $name $form $name "$dispatch" "dispatched++; $dispatch"
    # Without the branches for the host, and so on one thread.
    swap $name $form $name-plain '#if defined(__APPLE__)' '#if 0'
    # Only the groups of eight have a branch for the processor.
    case $name in *-byte) ;; *) swap $name-plain $form $name-plain '#if defined(__aarch64__) || defined(__arm64__)' '#if 0' ;; esac
    case $name in *-byte) driver=$work/narrow.c word=uint8_t ;; *) driver=map_chunks word=uint64_t ;; esac
    case $name in *-three) inputs=1 ;; *) inputs=0 ;; esac
    for one in $name $name-plain; do
        case $one in *-plain) schedule=0 ;; *) schedule=1 ;; esac
        link $one $form "$driver" mk_slice_WORD=mk_slice_$word WORD=$word THREE_INPUTS=$inputs SCHEDULE=$schedule TRANSFORM=fn_transform
        runs ./$one.$form
    done
done

note 'Arithmetic that cannot overflow'
for expression in 'input[i] + scalar' 'input[i] - scalar' 'input[i] * scalar' 'input[i] << 2'; do
    for word in u8 i8 u16 i16 u32 i32 u64 i64; do
        variant map total "$operation" "$expression"
        variant total total u16 $word
        both total
        note "$expression, $word"
        has total checked "$bulk"
        has total release "${bulk}map"
    done
done
sed 's/\*%/*/g; s/requires out.len() == input.len()/requires false/' mix/src/main.mkt | code mix-total
both mix-total
has mix-total checked "$dispatch"
has mix-total release "$dispatch"
copy "$fixtures/checked-map" increment
both increment
for form in checked release; do
    has increment $form "${bulk}map16_"
    link increment $form map_checked TRANSFORM=fn_transform
    runs ./increment.$form valid
    runs ./increment.$form fault
done
