# The fixture that reads HOME twice from one snapshot of the environment, as a
# verified release: its host operations, and three values of HOME.
. "$here/lib.sh"
grown
name=s2_18b_env_snapshot
copy "$fixtures/services/$name" read
cd read
policy verifier-policy.toml env alloc
json build --release --unreviewed
brief
json verify --unreviewed --policy verifier-policy.toml "target/release/$name.ofuda" "target/release/$name"
brief
must grep -q '"outcome":"accepted"' "$log/$step.out"
flat "target/release/$name.ofuda" | grep -E '^\.(assumptions|intrinsics\[[0-9]*\]\.name)' > trusted
record 'its assumptions and host operations' < trusted
for operation in vec_env_copy env_lookup; do
    must grep -q "\\.name \"$operation\"\$" trusted
done
for home in '' /home/test 'longer than the sixteen byte window'; do
    must env -i "HOME=$home" "target/release/$name"
    note "HOME=$home is read"
done
