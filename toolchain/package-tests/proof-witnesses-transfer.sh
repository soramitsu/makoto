# A second checkout of examples/transfer finds the evidence of the first in
# the store, replays all of it and searches for nothing. A broken entry is
# searched again, and a verifier uses the evidence of the bundle only.
. "$here/lib.sh"
export KAMOTSU_EVIDENCE_CACHE="$work/cache" KAMOTSU_WITNESS_CACHE_BYTES=268435456 KAMOTSU_JOBS=1
copy "$root/examples/transfer" first
copy "$root/examples/transfer" second
# Times of files have no part in it.
touch -t 201707140240 second/src/main.mkt
work_of() { # PACKAGE COMMAND ...
    json --package "$@"
    grep '"kind":"witness-cache"' "$log/$step.out" > "$log/counters" || echo 'no counters' > "$log/counters"
    brief
    record 'the counters' < "$log/counters"
}
work_of first build --release --unreviewed --native-proofs
must test ! -e second/target
work_of second build --release --unreviewed --native-proofs
for made in Kamotsu.lock target/release/transfer target/release/transfer.ofuda; do must cmp first/$made second/$made; done
note 'the lock, the program and the certificate are the same'
verify() { work_of second verify --unreviewed second/target/release/transfer.ofuda second/target/release/transfer; }
verify
note 'An entry of the store that is no evidence'
entry=$(find cache/witnesses/v2 -name evidence -type f | LC_ALL=C sort | head -1)
must test -n "$entry"
chmod u+w "$entry"
printf 'invalid witness' > "$entry"
work_of second build --release --unreviewed --locked
note 'An object of the bundle that is no evidence'
object=$(find second/target/release/transfer.evidence/ -type f | LC_ALL=C sort | head -1)
chmod u+w "$object"
printf 'corrupt bundled witness' > "$object"
verify
# Its name is a digest over the replay base, and so over the build of the tool.
once "$log/$step.out" "$(basename "$object")" 'the changed object'
