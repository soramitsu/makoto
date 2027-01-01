# The acceptance packages of kotowari/06-bootstrap.md section 4, under
# examples/. Source it after lib.sh. Their locks are of the Lean profile, so
# a release needs the pinned Lean and the tools of the recipe of this host.
# shellcheck shell=sh
# shellcheck disable=SC2154
with_lean() {
    [ -x "$elan/toolchains/leanprover--lean4---v4.30.0/bin/lean" ] || skip 'because the pinned Lean 4.30.0 is not installed'
    export ELAN_HOME="$elan"
    # The time for one step of the producer. Two minutes are too short on a
    # busy host. It is not part of a proof or of its replay.
    export SANIWA_PRODUCER_SECONDS=1800
}
example() { # NAME [DIRECTORY]
    copy "$root/examples/$1" "${2:-$1}"
    chmod -R u+w "${2:-$1}"
}
# What needs neither Lean nor a C compiler. All of it has to succeed.
portable() { # PACKAGE
    json --package "$1" check
    brief
    run --package "$1" fmt --check
    run --package "$1" lint
    json --package "$1" test
    brief
}
# The obligations of a lock, each with its goal and its proof.
entries() { sed -n '/^\[\[obligation\]\]/,$p' "$1"; }
# The messages of the status records of the last step.
said() { sed -n 's/^{.*"kind":"status".*"message":"\(.*\)".*/\1/p' "$log/$step.out"; }
# The certificate without what differs between hosts.
summary() { # CERTIFICATE
    flat "$1" > certificate
    grep -E '^\.(summary|assumptions|stage|codegen\.reproducible)' certificate | record "${1##*/}"
    note "axioms: $(sed -n 's/^\.obligations\[[0-9]*\]\.axioms\[[0-9]*\] "\(.*\)"$/\1/p' certificate | sort -u | tr '\n' ' ')"
    rm certificate
}
# The modules in Lean that a certificate names are those of this repository
# (kotowari/05 section 6.2).
library_of() { # CERTIFICATE
    for module in Auto Seq SeqSimp Termination Word WordSimp; do
        echo "Makoto/Proof/$module.lean sha256:$(digest_of source "$root/formal/lean/Makoto/Proof/$module.lean")"
    done | awk '{ printf "%s[\"%s\",\"%s\"]", (NR == 1 ? "[" : ","), $1, $2 } END { printf "]" }' > "$log/proofs"
    if flat "$1" | grep -q -x -F ".toolchain.proof_library \"sha256:$(digest_of proof-library "$log/proofs")\""; then note 'the proof library is that of formal/lean'
    else note 'MISMATCH: the proof library is another one'; fi
}
# What two releases of the same sources have in common.
content() { flat "$1" | grep -E '^\.core |^\.obligations\[[0-9]+\]\.(id|goal) '; }
accept() { # NAME
    json verify --unreviewed "target/release/$1.ofuda" "target/release/$1"
    brief
}
# From the check to a second release. It leaves the package in $1.
through() { # NAME
    example "$1"
    note "$1"
    portable "$1"
    cd "$1"
    json test --native
    said | grep 'agree with the interpreter' | record 'what the native tests say'
    brief
    run run
    expected=$step
    json build
    brief
    program "target/debug/$1"
    must cmp "$log/$step.out" "$log/$expected.out"
    json build --release --unreviewed
    # A release says what happened and no more.
    said | tr '[:upper:]' '[:lower:]' > claims
    grep -q 'native code generated (trusted back end, stage s0)' claims || { grep '"code":' "$log/$step.out" >&2; exit 1; }
    if grep -E 'validated|verified' claims >&2; then exit 1; fi
    rm claims
    brief
    must test -d "target/release/$1.evidence"
    program "target/release/$1"
    must cmp "$log/$step.out" "$log/$expected.out"
    summary "target/release/$1.ofuda"
    library_of "target/release/$1.ofuda"
    entries Kamotsu.lock > ../made
    entries "$root/examples/$1/Kamotsu.lock" > ../kept
    if cmp -s ../made ../kept; then note 'The lock has the obligations of the one in the repository'
    else note 'MISMATCH: the lock in the repository is not current'; fi
    awk '/^id = / { id = $3 } /^proof = / && !/"portfolio\// { gsub(/"/, "", id); print id } /^\[\[/ { n++ } /^proof = / { p++ } END { print n " obligations, " p " with a proof" }' ../made |
        record 'the obligations that a script of the package proves'
    accept "$1"
    cp "target/release/$1" ../first
    content "target/release/$1.ofuda" > ../first.content
    note 'Again from the lock'
    json build --release --unreviewed --locked
    brief
    must cmp "target/release/$1" ../first
    content "target/release/$1.ofuda" | must cmp - ../first.content
    accept "$1"
    cd ..
}
# A release of a changed package is refused, and nothing is published. The
# goal of ID is another one than before, and has no proof in the lock.
refuse() { # PACKAGE NAME ID
    ELAN_HOME=$HOME/no-elan
    json --package "$1" check
    brief
    ELAN_HOME=$elan
    json --package "$1" build --release --unreviewed
    brief
    must test ! -e "$1/target/release"
    must test -z "$(ls "$1/target/releases" "$1/target/kamotsu/staging" 2> /dev/null)"
    entry() { entries "$1" | ID="id = \"$2\"" awk '$0 == ENVIRON["ID"] { on = 1 } on && /^$/ { exit } on { print }'; }
    entry "$1/Kamotsu.lock" "$3" > new
    entry "$root/examples/$2/Kamotsu.lock" "$3" > old
    must grep -q '^goal = ' new
    if grep '^proof = ' new >&2 || [ "$(grep '^goal' new)" = "$(grep '^goal' old)" ]; then exit 1; fi
    note "$3 has a new goal, and no proof in the lock"
}
