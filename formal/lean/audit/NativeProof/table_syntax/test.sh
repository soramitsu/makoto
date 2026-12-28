#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/table-syntax.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [[ -z ${TABLE_SYNTAX:-} ]]; then
    cp -R "$here/"{Kamotsu.toml,src} "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    TABLE_SYNTAX=$work/target/debug/table_syntax
fi
reject() {
    local rc=0 reason=$1
    shift
    "$TABLE_SYNTAX" "$@" >"$work/out" 2>"$work/error" || rc=$?
    test "$rc" -eq 1
    test ! -s "$work/out"
    grep -Fxq "$reason" "$work/error"
}

# Exercise both implicit and wrapper reads, a fortified move and a postfix
# update. The normalized forms must preserve the original operand order.
tr -d '\n' >"$work/operands" <<'TREE'
[{"kind":"ImplicitCastExpr","castKind":"LValueToRValue","type":{"qualType":"int"},"inner":[
{"kind":"DeclRefExpr","type":{"qualType":"char"},"referencedDecl":{"kind":"VarDecl","name":"ch"}}]},
{"kind":"CallExpr","type":{"qualType":"uint8_t"},"inner":[
{"kind":"DeclRefExpr","referencedDecl":{"kind":"FunctionDecl","name":"lookup_read"}},
{"kind":"IntegerLiteral","value":"2"},
{"kind":"ParenExpr","inner":[{"kind":"UnaryOperator","opcode":"&","inner":[
{"kind":"DeclRefExpr","type":{"qualType":"const uint8_t"},"referencedDecl":{"kind":"VarDecl","name":"key"}}]}]}]},
{"kind":"CallExpr","inner":[
{"kind":"DeclRefExpr","referencedDecl":{"kind":"FunctionDecl","name":"__builtin___memmove_chk"}},
{"kind":"DeclRefExpr","referencedDecl":{"kind":"VarDecl","name":"dst"}},
{"kind":"DeclRefExpr","referencedDecl":{"kind":"VarDecl","name":"src"}},
{"kind":"IntegerLiteral","value":"4"},
{"kind":"CallExpr","inner":[
{"kind":"DeclRefExpr","referencedDecl":{"kind":"FunctionDecl","name":"__builtin_object_size"}},
{"kind":"DeclRefExpr","referencedDecl":{"kind":"VarDecl","name":"dst"}},
{"kind":"IntegerLiteral","value":"0"}]}]},
{"kind":"UnaryOperator","opcode":"++","isPostfix":true,"inner":[
{"kind":"MemberExpr","isArrow":true,"name":"count","inner":[
{"kind":"DeclRefExpr","referencedDecl":{"kind":"VarDecl","name":"counter"}}]}]}]
TREE
tr -d '\n' >"$work/expected" <<'TREE'
[["load","char","int","ch"],
["load","const uint8_t","uint8_t",["call","lookup_read",2,["&","key"]]],
["call","memmove","dst","src",4],
["post++",[".",["*","counter"],"count"]]]
TREE
"$TABLE_SYNTAX" typed "$work/operands" >"$work/out"
cmp "$work/expected" "$work/out"
bad_tree() {
    sed "$1" "$work/operands" >"$work/bad"
    reject "$2" typed "$work/bad"
}
bad_tree 's/"char"/"volatile char"/' 'observable read in projection'
bad_tree 's/"char"/"_Atomic(char)"/' 'observable read in projection'
bad_tree 's/"\&"/"*"/' 'unexpected lookup operand'
bad_tree 's/"dst"/"src"/2' 'unexpected checked copy bound'
bad_tree 's/"FunctionDecl"/"VarDecl"/' 'indirect call in table fixture'
bad_tree 's/"MemberExpr"/"OpaqueValueExpr"/' 'unreviewed C syntax OpaqueValueExpr'
bad_tree 's/"isArrow":true/"array_filler":[]/' 'unsupported aggregate initializer'
reject 'missing clock declaration' observed "$work/operands"
printf '%s' '[{"kind":"VarDecl","name":"row"},{"kind":"VarDecl","name":"inside"},{"kind":"VarDecl","name":"event_count"},{"kind":"VarDecl","name":"events"}]' >"$work/incomplete"
reject 'changed clock declaration row' plain "$work/incomplete"
echo 'Matched four typed expressions and rejected nine controls.'
