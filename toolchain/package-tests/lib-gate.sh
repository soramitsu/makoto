# A release of examples/transfer under the Lean profile, which its lock
# selects, with changes that the verifier has to refuse at a stated step
# (kotowari/06-bootstrap.md section 4).
. "$here/lib-lean.sh"
export ELAN_HOME="$elan" KAMOTSU_JOBS=1
copy "$root/examples/transfer" transfer
json --package transfer build --release --unreviewed
brief
cp -R "$(released transfer)" release
# A fresh copy of what was released, to change.
fresh() { # NOTE
    rm -rf presented
    cp -R release presented
    note "$1"
}
verify() { # PACKAGE ARGUMENT ...
    pkg=$1
    shift
    json --package "$pkg" verify --unreviewed presented/transfer.ofuda presented/transfer "$@"
    brief
}
certificate=presented/transfer.ofuda
