# What a called function does is no part of the theorem: with another body the
# theorem is the same text. A reply that no real call gives still counts, and
# so does each field of the state and each mutable parameter.
. "$here/lib-state-pair.sh"
promise='result <= n'
guarded() { # HELPER_BODY LAST_STATEMENT
    pair "fn visit(x:&mut u8, i:u8) -> bool { $1 }" 'n:u8, state:&mut u8' '0, 7 => 7' u8 \
        'let mut i = 0u8; while i < n && { let keep = visit(&mut state, i); keep } invariant i <= n decreases n - i { i += 1; } i' \
        "let mut i = 0u8; while i != n && { let keep = visit(&mut state, i); keep } invariant i <= n decreases n - i { i += 1; } $2 i"
}
guarded 'x = x +% 1; i != 1' ''
same
states report << 'END'
equivalence.mutable_parameters[0] 1
equivalence.lean_loops 1
END
first=$theorem
note 'another body of the helper'
guarded 'x = 0; false' ''
same
must test "$theorem" = "$first"
note 'the theorem is the same'
note 'one more write of the same value'
guarded 'x = 0; false' 'state = state +% 0;'
same
must test "$theorem" != "$first"
note 'the theorem is another one'

promise='n == 0 ==> result == old(count)' admitted=7 forbidden=8
nested() { # LAST_WRITE
    pair '#[derive(Copy)] pub struct Pair { x:u8, y:u8, keep:u8 }
fn visit(x:&mut u8, y:&mut u8, i:u8) -> u8 { x = i; y = 0; x }
fn stop(count:&mut u8, sample:u8) -> bool { count = sample; false }' 'n:u8, state:&mut Pair, count:&mut u8' \
        '0, Pair { x: 1, y: 2, keep: 3 } => Pair { x: 1, y: 2, keep: 3 }, 7 => 7' u8 "$(deep '<' '')" "$(deep '!=' "$1")"
    # The type belongs to the contract.
    sed 1d source/src/step.mkt > body
    { sed -n 1p source/src/step.mkt; cat source/src/step.spec.mkt; } > contract
    cat body > source/src/step.mkt
    cat contract > source/src/step.spec.mkt
}
deep() { # COMPARISON LAST_WRITE
    printf 'let mut i = 0u8;
    while i %s n invariant i <= n invariant n == 0 ==> count == old(count) decreases n - i {
        let mut j = 0u8;
        while j < 2 invariant j <= 2 decreases 2 - j {
            let mut k = 0u8;
            while k < 2 invariant k <= 2 decreases 2 - k {
                let sample = visit(&mut state.x, &mut state.y, i);
                let done = stop(&mut count, sample);
                if done { %s return count; }
                k += 1;
            }
            j += 1;
        }
        i += 1;
    }
    count' "$1" "$2"
}
note 'Three loops and an early return that no real call takes'
nested ''
same
states report << 'END'
equivalence.mutable_parameters[0] 1
equivalence.mutable_parameters[1] 2
equivalence.lean_loops 3
END
must test "$(grep -c '^\.equivalence\.opaque_helpers\[' report)" = 2
note 'a field that only that return changes'
nested 'state.keep = 0;'
different

note 'A state with 4096 bytes in it, a flag and 32 more bytes'
promise='result[0] == old(s).tag[0]' admitted='[5u8;32]' forbidden='[6u8;32]'
pair '#[derive(Copy)] pub struct Page { bytes:[u8;4096], ready:bool }' 's:&mut Frame' \
    'Frame { page: Page { bytes: [0u8;4096], ready: false }, tag: [5u8;32] } => Frame { page: Page { bytes: [0u8;4096], ready: true }, tag: [5u8;32] }' '[u8;32]' \
    'refresh(&mut s); s.page.bytes[4095] = s.page.bytes[4095] ^ 1; s.tag' 'refresh(&mut s); s.page.bytes[4095] = s.page.bytes[4095] ^ 1; s.tag'
{ sed -n 1p source/src/step.mkt; echo '#[derive(Copy)] pub struct Frame { page:Page, tag:[u8;32] }'; grep -E '^(pub fn|example) ' source/src/step.spec.mkt; } > contract
{ echo 'fn refresh(s:&mut Frame) ensures s.tag[0] == old(s).tag[0] { s.page.ready = true; }'; sed 1d source/src/step.mkt; } > body
cat contract > source/src/step.spec.mkt
cat body > source/src/step.mkt
same
must grep -qxF '.equivalence.input_coordinates 4129' report
