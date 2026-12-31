#!/bin/sh
# Check the executable closure models against recorded answers of Rust.
# usage: check.sh [COMPILER]   (default target/toolchain/makoto-seed)
#
# cases/main.mkt and main.spec.mkt are the package, core.json is its Core.
# The answers are those of the Rust kamotsu of revision 776a4a1c0.
#   digests.txt   KIND NAME DIGEST, confirmed by Rust: a contract digest as a
#                 #[contract_model] pin, a vector digest in a certificate
#   models.txt    LEFT RIGHT MODEL ANSWER for pairs that differ in one thing.
#                 The figures are those of the certificate of `learn
#                 --prove-equivalent all`, and of `all-success` for the
#                 model "successful". "apart" means that Rust refused the
#                 pair, so the models may not be equal. "refused" and "same
#                 for the caller to refuse" are pairs that Rust stops before
#                 it asks for a model. The f_ pairs have two loops against one
#                 and break one condition of cm_fusion each, the r_ pairs do
#                 so for cm_reservations and differ in one reservation.
set -eu
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
cd "$root"
compiler=${1:-target/toolchain/makoto-seed}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/contract-model.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "contract_model/check.sh: $*" >&2; exit 1; }
here=toolchain/contract_model
sh $here/build.sh "$compiler" "$tmp/model"

# The digests of a program, as KIND NAME DIGEST. $2 is empty or "shared-".
digests() {
    for kind in contract vector; do
        case $kind in contract) mode=$2digest ;; vector) mode=$2vector-digest ;; esac
        grep "^$kind " $here/cases/digests.txt | cut -d' ' -f1,2 > "$tmp/names"
        # Names have no spaces.
        # shellcheck disable=SC2046
        "$tmp/model" "$mode" "$1" $(cut -d' ' -f2 "$tmp/names") > "$tmp/values" || return 1
        sed 's/^sha256://' "$tmp/values" | paste -d' ' "$tmp/names" -
    done
}

# Every answer about the pairs of a program that differs from Rust's.
pairs() {
    last=
    while read -r left right model answer; do
        if [ "$left $right" != "$last" ]; then
            "$tmp/model" compare "$1" "main::$left" "main::$right" > "$tmp/pair" || return 1
            last="$left $right"
        fi
        # The number of loops is not in a certificate.
        ours=$(sed -n "s/^$model //p" "$tmp/pair" | sed 's| loops [0-9]*/[0-9]*||')
        case $ours in
            refused:*) kind=refused ;;
            different*) kind=apart ;;
            # Rust gives no answer of these models when they changed nothing.
            functions*" reservations 0/0 sites [[],[]]") kind=plain ;;
            functions*" reservations 0/0 "*) if [ "$model" = failures ]; then kind=plain; else kind=equal; fi
                case $ours in *" symbolic 0 "*) ;; *) kind=open ;; esac ;;
            functions*" symbolic 0 "*) kind=equal ;;
            functions*" symbolic "*) kind=open ;;
            functions*) kind=equal ;;
            *) return 1 ;;
        esac
        case $answer in
            refused) [ $kind = refused ] ;;
            apart) [ $kind != equal ] ;;
            same*) [ $kind = equal ] || [ $kind = plain ] ;;
            *) [ "$ours" = "$answer" ] ;;
        esac || echo "$left $right $model: $ours, Rust: $answer"
    done < $here/cases/models.txt
}

core=$here/cases/core.json
digests "$core" "" > "$tmp/digests" || fail "no digest"
diff $here/cases/digests.txt "$tmp/digests" >&2 || fail "digests differ from Rust's"
# On purpose: t_base takes a struct Meters and t_feet a struct Feet with the
# same field. The closure drops the names of types, so both have one digest and
# equal models, here and in Rust. Whoever compares two functions must compare
# the types of their parameters and results by name first.
for name in t_base t_feet; do grep "^contract main::$name " "$tmp/digests" | cut -d' ' -f3; done > "$tmp/names"
[ "$(wc -l < "$tmp/names" | tr -d ' ') $(sort -u "$tmp/names" | wc -l | tr -d ' ')" = "2 1" ] ||
    fail "the case about names of types is gone"
# Equal types share one cell, as in an image of the front end.
digests "$core" shared- > "$tmp/shared" || fail "no digest of a program with shared types"
cmp "$tmp/digests" "$tmp/shared" || fail "shared types change a digest"
pairs "$core" > "$tmp/pairs" || fail "no comparison"
[ ! -s "$tmp/pairs" ] || { cat "$tmp/pairs" >&2; fail "models differ from Rust's"; }

# First control: one constant in the body of `one`, which only the c_ functions
# and the pair f_call call. Their digests must change and no other.
sed 's/"173"/"172"/' "$core" > "$tmp/changed.json"
if cmp -s "$core" "$tmp/changed.json"; then fail "the control changed nothing"; fi
digests "$tmp/changed.json" "" > "$tmp/other" || fail "no digest of the changed program"
diff "$tmp/digests" "$tmp/other" | sed -n 's/^> //p' | cut -d' ' -f2 > "$tmp/changed"
grep ' main::c_\| main::f_call_' "$tmp/digests" | cut -d' ' -f2 > "$tmp/expected"
[ -s "$tmp/expected" ] || fail "the control has no function"
cmp "$tmp/expected" "$tmp/changed" || fail "a changed constant and the changed digests do not agree"
# Second control: the last constant 15 of s_copy, which is a copy of s_base.
# Every model must tell the two apart now, and no other pair may change.
awk '{
    end = index($0, "\"name\":{\"module\":\"main\",\"name\":\"s_copy\"}")
    want = "\"value\":\"15\""
    at = 0
    while ((step = index(substr($0, at+1, end-at-1), want)) > 0) at += step
    if (end == 0 || at == 0) exit 1
    print substr($0, 1, at-1) "\"value\":\"13\"" substr($0, at+length(want))
}' "$core" > "$tmp/changed.json" || fail "no constant in s_copy"
pairs "$tmp/changed.json" > "$tmp/pairs" || fail "no comparison of the changed program"
cut -d: -f1 "$tmp/pairs" > "$tmp/changed"
printf 's_base s_copy %s\n' state scalar control > "$tmp/expected"
cmp "$tmp/expected" "$tmp/changed" || { cat "$tmp/pairs" >&2; fail "a changed constant is not found"; }
echo "contract model: $(wc -l < "$tmp/digests" | tr -d ' ') digests, $(wc -l < $here/cases/models.txt | tr -d ' ') answers about pairs, 2 controls"
