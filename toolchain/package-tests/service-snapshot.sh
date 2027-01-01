# What one snapshot of the environment proves about two reads of it, and what
# it does not (kotowari/09 section 4, S2-18).
. "$here/lib.sh"
grown
main=src/main.mkt
start() { rm -rf snapshot; copy "$fixtures/services/s2_18b_env_snapshot" snapshot; pkg=snapshot; }
start
accepted $pkg
note 'The length is that of the value, also when only a part fits'
change 'let mut b: [u8; 16] = [0u8; 16];' 'let mut b: [u8; 1] = [0u8; 1];'
accepted $pkg
change 's.get(b"HOME", &mut b)' 's.get(b"PATH", &mut b)'
open_goals $pkg
note 'Only the status is related, and only within one snapshot'
start
change 'assert n1 == n2;' 'assert a == b;'
open_goals $pkg
change 'assert a == b;' '
            match env::snapshot() {
                Ok(other) => {
                    let n3: i64 = other.get(b"HOME", &mut b);
                    assert n1 == n3;
                }
                Err(_) => {}
            }'
open_goals $pkg
note 'A read of the live environment does not give what the snapshot gave'
start
change 's.get(b"HOME", &mut b)' 'os_env_get(b"HOME", &mut b)'
open_goals $pkg
note 'A name that changed in between is another question'
start
change 'let n1: i64 = s.get(b"HOME", &mut a);' 'let mut name: [u8; 1] = [1u8; 1]; let n1: i64 = s.get(&name, &mut a);'
change 'let n2: i64 = s.get(b"HOME", &mut b);' 'name[0] = 2; let n2: i64 = s.get(&name, &mut b);'
open_goals $pkg
note 'What get writes, and what happens without memory'
start
once $pkg/Kamotsu.toml 'env = true' 'env = true
io = true'
file $pkg/$main 'use std::env;
fn main() uses alloc, env, io {
    match env::snapshot() {
        Ok(s) => {
            let mut out: [u8; 2] = [9u8; 2];
            let n: i64 = s.get(b"COLOR", &mut out);
            print_int(n);
            let missing: i64 = s.get(b"ABSENT", &mut out);
            print_int(missing);
            let invalid: i64 = s.get(b"", &mut out);
            print_int(invalid);
            print_bytes(&out);
        }
        Err(_) => { print_str("allocation error"); }
    }
}'
file world.json '{"args":[],"env":{"C":"other","COLOR":"amber"},"random_hex":"","steady_ms":[],"unix_ms":[]}'
prints() { # TEXT ARGUMENT ...
    text=$1
    shift
    json --package $pkg run --world world.json "$@"
    must test "$status" = 0
    must test "$(cat "$log/$step.out")" = "$text"
    must grep -q '"unknown_checks":0' "$log/$step.err"
    brief_err
}
prints 5-2-22am
prints 'allocation error' --alloc-fail-at 1
