# Which profile is used: the command line before the lock, the lock before the
# manifest, and without any of them the checker of the tool itself. Lean is
# not installed for these commands, so choosing it is refused.
. "$here/lib-profile.sh"
scaffold order
note 'A lock of Lean over a native manifest'
cp "$root/examples/transfer/Kamotsu.lock" Kamotsu.lock
json prove
brief
note 'A lock of a profile that there is not falls through to the manifest'
once Kamotsu.lock 'saniwa_profile = "saniwa/0.1"' 'saniwa_profile = "future/2"'
json prove
brief
rm Kamotsu.lock

note 'A manifest of Lean without a lock'
once Kamotsu.toml "$native" "$lean"
json prove
brief
note 'The flag over it'
json prove --native-proofs
brief
note 'The native lock over it'
json prove
brief
rm Kamotsu.lock

note 'Neither'
once Kamotsu.toml "$lean" ''
printf 'fn main() { let x: u64 = 2; assert x < 3; }\n' > src/main.mkt
json prove
brief every
recorded
once src/main.mkt 'x < 3' 'x > 3'
json check
brief
