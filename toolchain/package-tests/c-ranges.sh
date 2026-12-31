# Generated C for loops over a range: one comparison before the loop replaces
# the checks of the subscripts in it. The other half keeps the loop as it was
# written, and gives the same results, output and first fault.
. "$here/lib.sh"
. "$here/lib-c.sh"
bounds=', 101);'
# A program from standard input whose function fold a driver calls.
fold() { # NAME [CAPABILITY ...]
    open_domain | code "$@"
}
# The first comparison of the C that matches a regular expression.
guard() { # NAME checked|release EXPRESSION
    guard=$(sed 's/^ *//; s/ {$//' "$1.$2.c" | grep -e "$3" | head -1)
    note "$1 $2: ${guard:-no comparison before the loop}"
}
# Compile a program as it is, and once more with the comparison switched off.
halves() { # NAME checked|release GUARD DRIVER [WORD=TEXT ...]
    named=$1 form=$2
    swap "$1" "$2" "$1-ordered" "$3" 'if (0)'
    shift 3
    link "$named" "$form" "$@"
    link "$named-ordered" "$form" "$@"
}
# The C after a text, up to another text.
part() { # NAME checked|release FROM TO
    FROM=$3 TO=$4 awk 'BEGIN { RS = "\001"; from = ENVIRON["FROM"]; to = ENVIRON["TO"] }
        { at = index($0, from); if (at == 0) exit 1; $0 = substr($0, at + length(from))
          at = index($0, to); if (at == 0) exit 1; printf "%s", substr($0, 1, at - 1) }' "$1.$2.c" > part ||
        { echo "$0: no $3 or no $4 in $1" >&2; exit 1; }
}

note 'A sum over a part of a slice'
fold sum <<'END'
fn fold(data: &[u8], at: usize, end: usize, start: usize) -> u64 {
    let mut acc: u64 = 0;
    let mut i = start;
    while i < end
        invariant i <= end
        decreases end - i
    {
        acc = (acc *% 3) +% (data[at + i] as u64);
        i += 1;
    }
    acc
}
fn main() {}
END
whole='if ((v1 <= v0->len && v2 <= v0->len - v1))'
both sum
for form in checked release; do
    has sum $form "$whole"
    halves sum $form "$whole" range_fold CALL=fn_fold
    for case in v z b o; do alike ./sum.$form ./sum-ordered.$form $case; done
done
other_text() { # NAME NEW_NAME LOOK_FOR TEXT NEW_TEXT
    variant "$1" "$2" "$4" "$5"
    emit "$2" checked
    has "$2" checked "$3"
}
other_text sum sum-end "$whole" 'acc = (acc' 'i = end; acc = (acc'
variant sum sum-saved 'acc = (acc' 'let mut j = at + i; j = end; acc = (acc'
other_text sum-saved sum-saved "$whole" 'data[at + i]' 'data[j]'
other_text sum sum-stride "$whole" 'i += 1' 'i += 2'

note 'The length of a slice as the limit'
fold dot io <<'END'
fn fold(x: &[u32], y: &[u32], start: usize) -> u32 uses io {
    let mut sum = 0u32;
    let mut i = start;
    while i < x.len() invariant i <= x.len() decreases x.len() - i {
        sum = sum +% x[i] *% y[i];
        print_str(".");
        i += 1;
    }
    sum
}
fn main() {}
END
variant dot dot-limit 'while i < x.len()' 'let n = x.len(); while i < n'
for name in dot dot-limit; do
    for form in release checked; do
        emit $name $form
        guard $name $form '^if (.* <= v1->len)$'
        halves $name $form "$guard" range_dot CALL=fn_fold
        for case in v l s z e b; do alike ./$name.$form ./$name-ordered.$form $case; done
        [ $form = release ] || faulted $name bounds 'y[i]'
    done
done
variant dot alone 'x[i] *% y[i]' 'x[i]'
both alone
for form in release checked; do
    count alone $form 'for (;;) {'
    has alone $form 'v0->len <= v0->len' '% (' "$bounds"
done
lengths='v0->len <= v1->len'
moved() { # NEW_NAME TEXT NEW_TEXT
    variant dot "$1" "$2" "$3"
    echo 'fn set(i: &mut usize) requires false { i = 0; }' >> "$1/src/main.mkt"
    emit "$1" checked
    has "$1" checked "$lengths" "$bounds"
}
moved cursor-set 'sum = sum' 'i = y.len(); sum = sum'
moved cursor-lent 'sum = sum' 'set(&mut i); sum = sum'
moved cursor-branch 'sum = sum' 'if i == start { i = y.len(); } sum = sum'
moved limit-reached 'i < x.len()' 'i <= x.len()'

note 'A return before the subscripts'
variant dot early 'sum = sum' 'if i == start { return 0; } sum = sum'
emit early checked
part early checked "if ($lengths)" '
    else {'
note "in the loop without checks: $(grep -c 'return ' part || :) lines return, $(grep -c -F "$bounds" part || :) report a fault"
FROM="if ($lengths)" awk 'on; index($0, ENVIRON["FROM"]) { on = 1 }' early.checked.c | sed '1,/^    else {/d' |
    awk '/return / && !first { first = "the return" } /, 101\);/ && !first { first = "the fault" } END { print "in the other loop " first " stands first" }' > order
note "$(cat order)"

note 'A limit from an outer loop'
fold nested <<'END'
fn fold(x: &[u32], y: &[u32], passes: usize) -> u32 {
    let mut k = 0usize;
    let mut sum = 0u32;
    while k < passes invariant k <= passes decreases passes - k {
        if k < x.len() {
            let bound = k + 1;
            let mut i = 0usize;
            while i < bound invariant i <= bound decreases bound - i {
                sum = sum +% x[i] *% y[i]; i += 1;
            }
        }
        k += 1;
    }
    sum
}
fn main() {}
END
for form in release checked; do
    emit nested $form
    guard nested $form '^if (.* <= v0->len && '
    link nested $form range_nested CALL=fn_fold
    runs ./nested.$form
done

note 'Limits and offsets that change'
fold window <<'END'
fn fold(data: &[u8], start: usize, end: usize) -> u64 {
    let mut pos = start;
    let mut acc = 1u64;
    while end - pos >= 4
        invariant start <= pos <= end
        decreases end - pos
    {
        let first = data[pos];
        let last = data[pos + 3];
        acc = (acc *% 31) +% (first as u64) +% (last as u64);
        if first == 255 { return acc; }
        pos += 4;
    }
    acc
}
fn main() {}
END
variant window window-limit 'while end - pos' 'let n = end; while n - pos'
emit window-limit checked
guard window-limit checked '^if (.* <= v0->len'
variant dot limit-changed 'while i < x.len()' 'let mut n = x.len(); while i < n'
variant limit-changed limit-changed 'sum = sum' 'n = 0; sum = sum'
variant dot limit-less 'while i < x.len()' 'while i < x.len() - start'
variant dot-limit offset-local 'sum = sum' 'let step = i % 2; sum = sum'
variant offset-local offset-local 'y[i]' 'y[i + step]'
for name in limit-changed limit-less offset-local; do
    emit $name checked
    guard $name checked '^if (.* <= v1->len'
done
guard offset-local checked '^if (.* <= v0->len'

note 'Bytes that a comparison selects'
fold scan <<'END'
fn fold(data: &[u8], start: usize, end: usize) -> u64 {
    let mut i = start;
    let mut state = 1u64;
    while i < end invariant start <= i <= end decreases end - i {
        let byte = data[i];
        i += 1;
        if byte >= 128 { state = state *% 31 +% (i as u64); }
    }
    state
}
fn main() {}
END
load='__builtin_memcpy(words,'
while IFS='|' read -r predicate hit miss; do
    variant scan select '>= 128' "$predicate"
    note "$predicate"
    for form in checked release; do
        emit select $form
        has select $form "$load" 'uint64_t words[8];'
        link select $form range_scan CALL=fn_fold HIT=$hit MISS=$miss
        runs ./select.$form
        [ $form = release ] || { runs ./select.$form out-of-range; faulted select bounds 'data[i]'; }
    done
done <<'END'
>= 128|255|127
> 127|128|0
< 128|0|128
<= 127|127|255
!= 21|22|21
END
other_text scan scan-stride "$load" 'i += 1;' 'i += 2;'
other_text scan scan-same "$load" 'data[i]' 'data[start]'
variant scan scan-lent 'start: usize' 'i: &mut usize'
variant scan-lent scan-lent 'let mut i = start;' ''
other_text scan-lent scan-lent "$load" 'start <= i <= end' 'i <= end'
other_text scan scan-more "$load" 'if byte' 'state += 1; if byte'
other_text scan scan-else "$load" '(i as u64); }' '(i as u64); } else { state = 0; }'

note 'Groups of four bytes'
variant window window-far 'data[pos + 3]' 'data[pos + 4]'
for name in window window-far; do
    case $name in window) offset=3 ;; *) offset=4 ;; esac
    for form in checked release; do
        emit $name $form
        guard $name $form '^if (.*<= v0->len'
        halves $name $form "$guard" range_window CALL=fn_fold OFFSET=$offset
        alike ./$name.$form ./$name-ordered.$form
        for case in early zero bounds underflow; do
            case $form$case in releasebounds|releaseunderflow) continue ;; esac
            alike ./$name.$form ./$name-ordered.$form $case
        done
    done
done
other_window() { # NEW_NAME
    emit "$1" checked
    guard "$1" checked '^if (.*<= v0->len'
}
variant window window-stride 'pos += 4' 'pos += 5'
other_window window-stride
variant window window-end 'pos += 4' 'pos = end; pos += 4'
other_window window-end
variant window window-lent 'start: usize' 'pos: &mut usize'
variant window-lent window-lent 'let mut pos = start;' ''
variant window-lent window-lent 'start <= pos <= end' 'pos <= end'
other_window window-lent
variant window window-call 'pos += 4' 'change(&mut pos); pos += 4'
echo 'fn change(x: &mut usize) requires false { x = 0; }' >> window-call/src/main.mkt
other_window window-call

note 'A loop that counts down'
fold down io <<'END'
fn fold(x: &[u32], y: &[u32], start: usize, end: usize) -> u32 uses io {
    let mut sum = 0u32;
    let mut i = end;
    while i > start invariant i <= end decreases i {
        i -= 1;
        sum = sum *% 3 +% x[i] *% y[i];
        print_str(".");
    }
    sum
}
fn main() {}
END
for form in release checked; do
    emit down $form
    guard down $form '^if (.* <= v0->len && .* <= v1->len)$'
    part down $form "$guard" 'else {'
    note "in the loop without checks: $(grep -c -F '% (' part || :) lines have a remainder, $(grep -c mk_checked_fault part || :) report a fault"
    halves down $form "$guard" range_reverse CALL=fn_fold
    for case in v p z e s x y; do
        alike ./down.$form ./down-ordered.$form $case
        case $form$case in checkedx) faulted down bounds 'x[i]' ;; checkedy) faulted down bounds 'y[i]' ;; esac
    done
done
two=' <= v0->len && '
variant down down-spelled 'i -= 1;' 'i = i - 1;'
emit down-spelled release
has down release "$two"
has down-spelled release "$two"
other_text down down-offset '<= v0->len - v2)' 'x[i]' 'x[start + i]'
other_text down down-stride "$two" 'i -= 1;' 'i -= 2;'
other_text down down-reached "$two" 'i > start' 'i >= start'
other_text down down-end "$two" print_str 'i = end; print_str'
other_text down down-branch "$two" print_str 'if i == 2 { i = end; } print_str'
variant down down-late 'i -= 1;' ''
other_text down-late down-late "$two" print_str 'i -= 1; print_str'
variant down down-lent print_str 'reset(&mut i); print_str'
echo 'fn reset(i: &mut usize) requires false { i = 8; }' >> down-lent/src/main.mkt
emit down-lent checked
has down-lent checked "$two"

note 'Subscripts in branches'
fold branched <<'END'
fn fold(a: &[u8], b: &mut [u8], end: usize, offset: usize) -> u64 {
    let mut i = 0usize;
    let mut sum = 0u64;
    while i < end invariant i <= end decreases end - i {
        if a[i] != 0 {
            let v = b[i + offset];
            sum = sum +% (v as u64);
        } else {
            b[i] = 7;
        }
        i += 1;
    }
    sum
}
fn main() {}
END
three='if ((v3 <= v1->len && v2 <= v1->len - v3) && v2 <= v0->len && v2 <= v1->len)'
both branched
for form in checked release; do
    has branched $form "$three"
    halves branched $form "$three" range_branch CALL=fn_fold
    for case in v a p o m z; do
        alike ./branched.$form ./branched-ordered.$form $case
        case $form$case in checkedp) faulted branched bounds 'b[i + offset]' ;; checkedo) faulted branched overflow 'i + offset' ;; esac
    done
done
fold joined <<'END'
fn fold(a: &[u8], end: usize, offset: usize, n: usize, flip: bool) -> u64 {
    let mut i = 0usize;
    let mut sum = 0u64;
    while i < end invariant i <= end decreases end - i {
        let mut j = i + offset;
        if flip { j = n; }
        sum = sum +% (a[i] as u64) +% (a[j] as u64);
        i += 1;
    }
    sum
}
fn main() {}
END
one='if (v1 <= v0->len)'
variant joined joined-match 'if flip { j = n; }' 'match flip { true => { j = n; }, false => {} };'
for name in joined joined-match; do
    emit $name checked
    has $name checked "$one" '<= v0->len - v2'
    note "$name: $(FROM=$one awk 'on; index($0, ENVIRON["FROM"]) { on = 1 }' $name.checked.c | grep -c -F "$bounds") bounds faults after the comparison"
done
variant joined joined-lent 'j = n;' 'reset(&mut i); j = n;'
echo 'fn reset(i: &mut usize) requires false { i = 0; }' >> joined-lent/src/main.mkt
emit joined-lent checked
has joined-lent checked "$one"
other_text joined joined-cursor "$one" 'j = n;' 'i = n;'
other_text joined joined-nested "$one" 'j = n;' 'if flip { j = n; }'
other_text joined joined-loop "$one" 'j = n;' 'while j < n invariant j <= n decreases n - j { j += 1; }'
other_text joined joined-long "$one" 'j = n;' "$(awk 'BEGIN { while (n++ < 82) printf "j = n; " }')"
other_text joined joined-stride "$one" 'i += 1;' 'i += 2;'
