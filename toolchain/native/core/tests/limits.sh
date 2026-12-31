#!/bin/sh
# Write one program for each shape and size around the limits on nesting.
#   sh limits.sh DIRECTORY SIZE...
set -eu
d=$1
shift
rep() { awk -v n="$1" -v s="$2" 'BEGIN { for (i = 0; i < n; i++) printf "%s", s }'; }
list() { awk -v n="$1" -v first="$2" -v form="$3" 'BEGIN { for (i = first; i < n; i++) { s = form; gsub(/#/, i, s); gsub(/%/, i - 1, s); printf "%s", s } }'; }

for n do
    echo "fn f(a: u8) -> u8 { return $(rep "$n" '(')a$(rep "$n" ')'); } fn main() { }" > "$d/paren.$n.mkt"
    echo "fn f(a: u8) -> u8 { a$(rep "$n" ' + a') } fn main() { }" > "$d/sum.$n.mkt"
    echo "fn f(a: bool) -> bool { let b = a$(rep "$n" ' && a'); b } fn main() { }" > "$d/and.$n.mkt"
    echo "fn f(a: i32) -> i32 { a - $(rep "$n" '-')a } fn main() { }" > "$d/neg.$n.mkt"
    echo "fn f(a: u8) { $(rep "$n" '{ ')let b = a;$(rep "$n" ' }') } fn main() { }" > "$d/block.$n.mkt"
    echo "fn f(a: bool) { $(rep "$n" 'if a { ')let b = a;$(rep "$n" ' }') } fn main() { }" > "$d/if.$n.mkt"
    echo "fn f(a: bool) { $(rep "$n" 'while a { ')let b = a;$(rep "$n" ' }') } fn main() { }" > "$d/while.$n.mkt"
    echo "fn f(a: bool) { $(rep "$n" 'if a { } else ') { } } fn main() { }" > "$d/chain.$n.mkt"
    echo "fn f(a: bool) -> bool { $(rep "$n" 'if a { a } else ') { a } } fn main() { }" > "$d/tail.$n.mkt"
    echo "fn f(a: bool) { let b: bool = $(rep "$n" 'if a { a } else ') { a }; } fn main() { }" > "$d/slot.$n.mkt"
    echo "fn f(a: bool) { let mut b = a; b = $(rep "$n" 'if a { a } else ') { a }; } fn main() { }" > "$d/assign.$n.mkt"
    echo "fn f(a: bool) -> bool { return $(rep "$n" 'if a { a } else ') { a }; } fn main() { }" > "$d/ret.$n.mkt"
    echo "fn f(a: bool) -> bool { return a && $(rep "$n" 'if a { a } else ') { a }; } fn main() { }" > "$d/value.$n.mkt"
    echo "fn f(a: bool) -> bool { return a && $(rep "$n" 'if a { ')a$(rep "$n" ' } else { a }'); } fn main() { }" > "$d/deep.$n.mkt"
    echo "fn f(a: u8) -> u8 { $(rep "$n" 'f(')a$(rep "$n" ')') } fn main() { }" > "$d/call.$n.mkt"
    echo "fn f(a: u8) { let b = a; $(rep "$n" 'let b = b; ') } fn main() { }" > "$d/shadow.$n.mkt"
    echo "fn f(a: u8) { while false decreases a$(rep "$n" ' + a') { } } fn main() { }" > "$d/measure.$n.mkt"
    echo "fn f(a: u8) { while false decreases $(rep "$n" '(')a$(rep "$n" ')') { } } fn main() { }" > "$d/mparen.$n.mkt"
    echo "fn f(a: u8) { let b = $(rep "$n" '(')a$(rep "$n" ')'); } fn main() { }" > "$d/infer.$n.mkt"
    echo "fn f(a: u8) { let b = a$(rep "$n" ' + a'); } fn main() { }" > "$d/isum.$n.mkt"
    echo "fn f(a: u8) -> bool { a$(rep "$n" ' + a') == 1 } fn main() { }" > "$d/eqsum.$n.mkt"
    echo "fn f(a: u8) -> u8 { return a + if true { let x0 = a; $(list "$n" 1 'let x# = x%; ')a } else { a }; } fn main() { }" > "$d/lets.$n.mkt"
    echo "fn f($(list "$n" 0 'a#: u8, ')) -> u8 { f($(list "$n" 0 '#, ')) } fn main() { }" > "$d/params.$n.mkt"
    echo "fn f(a: bool) { $(rep "$n" 'if a { let b = 1u8; } ') $(rep "$n" 'let c = a; { } ') } fn main() { }" > "$d/many.$n.mkt"
done
