#!/bin/sh
# Write one program for each line of sweep.txt at each scalar type.
#   sh sweep.sh SWEEP_FILE EVEN STRICTER
# Each program goes to the directory EVEN, or to STRICTER if the line lists
# the type as one at which only the Core builder refuses it.
# A function is present only if the body calls it, since the seed refuses
# some of them at some types.
set -eu
table=$1 even=$2 stricter=$3
while IFS='|' read -r name known body; do
    for type in bool u8 u16 u32 u64 usize i8 i16 i32 i64; do
        value=1 suffix=$type out=$even
        case " $known " in *" $type "*) out=$stricter ;; esac
        if [ "$type" = bool ]; then value=true suffix=; fi
        items=
        case $body in *' S {'*) items="$items struct S { f: @T@, n: usize }" ;; esac
        case $body in *'C {'*) items="$items #[derive(Copy)] struct C { f: @T@, n: usize }" ;; esac
        case $body in *'R {'*) items="$items struct R { f: [@T@; 2], n: usize }" ;; esac
        case $body in *'V {'*) items="$items struct V { f: Vec<@T@>, n: usize }" ;; esac
        case $body in *'O {'*) items="$items struct O { f: Option<@T@>, n: usize }" ;; esac
        case $body in *'E::'*) items="$items #[derive(Copy)] enum E { A, B(@T@), C(@T@, u8) }" ;; esac
        case $body in *K*) items="$items const K: @T@ = @V@;" ;; esac
        case $body in *'size('*) items="$items fn size(a: &[@T@]) -> usize { return a.len(); }" ;; esac
        case $body in *'set('*) items="$items fn set(a: &mut [@T@]) { a[0] = @V@; }" ;; esac
        case $body in *'one('*) items="$items fn one(a: &mut @T@) { a = @V@; let b = a; }" ;; esac
        case $body in *'same('*) items="$items fn same(a: C, b: &C) -> bool { return a.f == b.f; }" ;; esac
        case $body in *'more('*) items="$items fn more(s: &mut V) uses alloc { if vec_try_reserve(&mut s.f, 2) { vec_push(&mut s.f, @V@); vec_push(&mut s.f, @V@); } }" ;; esac
        case $body in *'grown('*) items="$items fn grown() -> Vec<@T@> uses alloc { let mut v: Vec<@T@> = vec_new(); @FILL@ return v; }" ;; esac
        case $body in *'maybe('*|*'asks'*) items="$items fn maybe(n: u32) -> Option<@T@> { if n == 0 { return None; } Some(@V@) }" ;; esac
        case $body in *'asks('*) items="$items fn asks(n: u32) -> Option<@T@> { let x = maybe(n)?; return Some(x); }" ;; esac
        case $body in *'asks_more('*) items="$items fn asks_more(n: u32) -> Option<@T@> { let mut x: @T@ = maybe(n)?; x = maybe(n)?; maybe(n)?; return Some(x); }" ;; esac
        case $body in *'known('*) items="$items fn known(a: @T@) -> @T@ requires a == K ensures result == K { return a; }" ;; esac
        fill='if vec_try_reserve(\&mut v, 2) { vec_push(\&mut v, @V@); vec_push(\&mut v, @V@); }'
        printf '%s\nfn main() uses io, alloc { %s }\n' "$items" "$body" |
            sed "s/@FILL@/$fill/g; s/@T@/$type/g; s/@V@/$value/g; s/@S@/$suffix/g" > "$out/$name.$type.mkt"
    done
done < "$table"
