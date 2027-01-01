# A script for Lean that belongs to no goal. The native profile does not read
# it, and a release still covers its bytes: the certificate is refused when
# the script changes. The profile of Lean refuses the script.
. "$here/lib-proof.sh"
orphan() { # PACKAGE
    copy "$root/examples/transfer" "$1"
    mkdir -p "$1/proofs/bank"
    printf -- '-- @goal bank::transfer#s999.postcondition.1 sha256:%064d\nukehi_auto\n' 0 > "$1/proofs/bank/transfer.proof"
}
bound() { # PACKAGE
    json --package "$1" prove --native-proofs
    brief
    native_release "$1" transfer
    once "$1/proofs/bank/transfer.proof" ukehi_auto ukehi_arith
    verify_release
}
orphan library
cp library/Kamotsu.lock lock
coverage library
json --package library audit
brief
json --package library explain 'bank::transfer#s3.overflow.1'
brief
must cmp library/Kamotsu.lock lock
json --package library prove --lean-proofs
brief
json --package library build --release --unreviewed --lean-proofs
brief
as_library library bank
bound library
note 'The program'
orphan program
bound program
