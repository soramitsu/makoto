# Evaluated tests need makoto-linear/5. Under /4 a partial proof is refused
# because of the lock, and a release because the test stays open, and neither
# changes the lock.
. "$here/lib-profile.sh"
mkdir -p finite/src
cd finite
cat > Kamotsu.toml << 'END'
[package]
name='finite'
version='0.1.0'
edition='2027'
[toolchain]
makoto='0.2.0'
proof_profile='makoto-linear/5'
[library]
modules=['api']
END
cat > src/api.mkt << 'END'
fn sample() -> u8 { 7 }
#[test]
fn check_sample() { let x = sample(); assert x == 7; }
END
json prove
brief every
recorded
cp Kamotsu.lock ../before
once Kamotsu.toml makoto-linear/5 makoto-linear/4
json prove --item api::check_sample
brief
kept ../before
json build --release --unreviewed
brief
kept ../before
once Kamotsu.toml makoto-linear/4 makoto-linear/5
json prove --item api::check_sample
brief
kept ../before
