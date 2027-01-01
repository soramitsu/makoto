# What a release and its verification claim: the stage, the trusted base and
# whether the program is only partially correct (kotowari/05 section 11.5,
# kotowari/09 section 7). The status lines are compared as they are, and the
# certificate has to agree with them.
. "$here/lib.sh"
# One worker, so that the goals are accepted in one order.
export KAMOTSU_JOBS=1
# What the claims have to be about, from the certificate.
facts() {
    flat "$1" | grep -E '^\.(stage|entry_points|partial|assumptions)|^\.runtime\.components\[[0-9]+\]\.id|^\.intrinsics\[[0-9]+\]\.name' | record "$1"
}
copy "$fixtures/services_gate/gate" gate
cd gate
note 'A partial entry point'
run build --release --unreviewed
release_files gate
json build --release --unreviewed
release_files gate
facts "$release_certificate"
run verify --unreviewed --policy Kotowari.toml "$release_certificate" "$release_artifact"
json verify --unreviewed --policy Kotowari.toml "$release_certificate" "$release_artifact"
note 'A policy without partial functions'
sed 's/^allow_partial = true$/allow_partial = false/' Kotowari.toml > deny.toml
must grep -q '^allow_partial = false$' deny.toml
run verify --unreviewed --policy deny.toml "$release_certificate" "$release_artifact"
json verify --unreviewed --policy deny.toml "$release_certificate" "$release_artifact"
note 'A total entry point under the same policy'
file src/main.mkt 'mod selection;
fn main() -> u8 { if selection::accepts(1u8) { 0 } else { 1 } }'
run build --release --unreviewed
release_files gate
facts "$release_certificate"
run verify --unreviewed --policy Kotowari.toml "$release_certificate" "$release_artifact"
