# Loops that make the same calls in other steps: two rounds in one, one round
# before the loop, and an inner loop against its two calls. Then calls that
# differ in order, a last write that differs, and calls whose results nobody
# uses, which still have to come in the same order.
. "$here/lib-state-pair.sh"
helpers='fn visit(x:&mut u8, i:u8) { x = x +% i; }
fn observe(i:u8) -> bool { false }'
one='visit(&mut x,i); i += 1;'
inner='let mut j = 0u8; while j < 2 invariant j <= 2 decreases 2 - j { visit(&mut x,j); j += 1; }'
two='visit(&mut x,0); visit(&mut x,1);'
rows() { printf 'while i < n invariant i <= n decreases n - i { %s }' "$1"; }
steps() { # NOTE LEFT RIGHT
    note "$1"
    pair "$helpers" 'n:u8, x:&mut u8' '0, 7 => 7' u8 "let mut i = 0u8; $2 0" "let mut i = 0u8; $3 0"
}
# The state after the calls, where the example has no round.
ends() { # NAME STATE
    sed "/^example $1/s/7 => 7/7 => $2/" source/src/step.spec.mkt > changed
    if cmp -s changed source/src/step.spec.mkt; then echo "$0: no example of $1" >&2; exit 1; fi
    cat changed > source/src/step.spec.mkt
}
steps 'two rounds in one, on the left' "$(rows "$one if i < n { $one }")" "$(rows "$one")"
same
must grep -qxF '.equivalence.alignment.proof[0].steps[0] 1' report
must grep -qxF '.equivalence.alignment.proof[0].steps[1] 2' report
steps 'and on the right' "$(rows "$one")" "$(rows "$one if i < n { $one }")"
same
steps 'one round before the loop' "if i < n { $one } $(rows "$one")" "$(rows "$one")"
same
steps 'an inner loop' "$(rows "$inner i += 1;")" "$(rows "$two i += 1;")"
same
states report << 'END'
equivalence.alignment.left_loops 2
equivalence.alignment.right_loops 1
equivalence.alignment.proof[0].steps 3
END
steps 'a loop against two calls' "$inner" "$two"
ends exact 8
ends preview 8
same
steps 'another last write' "$inner" "$two x = 0;"
ends exact 8
ends preview 0
different
steps 'the calls in another order' "$inner" 'visit(&mut x,1); visit(&mut x,0);'
ends exact 8
ends preview 8
different
steps 'calls whose results nobody uses' 'while i < 2 invariant i <= 2 decreases 2 - i { let a = observe(i); i += 1; }' 'let a = observe(1); let b = observe(0);'
different
