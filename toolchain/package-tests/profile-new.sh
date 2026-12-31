# A new package has the native profile, and is proved, released and verified
# with no proof flag and no Lean. The certificate, not the lock, says how its
# evidence is checked.
. "$here/lib-profile.sh"
scaffold new
must test "$(grep -c '^proof_profile = "makoto-linear/3"$' Kamotsu.toml)" = 1
json prove
brief every
json build --release --unreviewed
brief
flat target/release/hello.ofuda | grep -E '^\.toolchain\.(kernel\.(name|version)|portfolio|saniwa_profile) ' | record target/release/hello.ofuda
cp "$root/examples/transfer/Kamotsu.lock" Kamotsu.lock
json verify --unreviewed target/release/hello.ofuda target/release/hello
brief
