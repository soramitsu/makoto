# The contracts of the host operations of language 0.2 give the range of a
# status and never success (kotowari/DECISIONS.md D-206, D-210, D-213 to
# D-215). Each charges its effect, and language 0.1 has none of them.
. "$here/lib.sh"
. "$here/lib-host.sh"
note 'The example that calls the additions'
copy "$root/examples/0.2/host_additions" additions
json --package additions check
brief
# A main with these statements, under the capabilities that it uses.
claim() { # EFFECTS STATEMENTS
    note "uses $1: $2"
    # The effects have no blanks beside those between them.
    # shellcheck disable=SC2086
    printf 'fn main() uses %s { %s }\n' "$(echo "$1" | sed 's/ /, /g')" "$2" | new_host host $1
    json --package host check
    brief
}
old() { # STATEMENTS
    note "language 0.1: $1"
    printf 'fn main() uses io { %s }\n' "$1" | old_host host
    json --package host check
    brief
}
stat='let mut b: [u8; 64] = [0u8; 64]; let r = os_file_stat(3, &mut b);'
claim env 'let r = os_harden_process(); assert r == 0;'
claim fs "$stat assert r == 64;"
claim fs "$stat assert r < 0 || b[0] == 0;"
claim fs 'let r = os_open(b"/etc", 4, 7); assert r >= 1;'
claim 'env fs' 'let r = os_harden_process(); assert r == 0 || (-4095 <= r && r <= -1); let mut b: [u8; 80] = [7u8; 80]; let s = os_file_stat(3, &mut b); assert s == 64 || s < 0; assert b[64] == 7 && b[79] == 7; let o = os_open(b"/etc", 4, 6); assert o >= 1 || o < 0;'
claim fs 'let r = os_harden_process();'
claim env 'let mut b: [u8; 64] = [0u8; 64]; let r = os_file_stat(1, &mut b);'
old 'let r = os_harden_process();'
# What holds, what is not promised, and the effect that is missing.
operation() { # EFFECT OTHER_EFFECT CALL HOLDS CLAIM ...
    effect=$1 denied=$2 call=$3
    claim "$effect" "$call assert $4;"
    shift 4
    for claimed do claim "$effect" "$call assert $claimed;"; done
    claim "$denied" "$call"
    old "$call"
}
negative='(-4095 <= r && r <= -1)'
operation net fs 'let h: i64 = 3; let c: [u8; 1] = [99u8; 1]; let r = os_tls_server_no_client_auth(h, &c[0..1], &c[0..1], &c[0..0], 0);' "r == 0 || $negative" 'r == 0'
operation net fs 'let h: i64 = 3; let r = os_tcp_nodelay(h, 1);' "r == 0 || $negative" 'r == 0'
operation net fs 'let r = os_unix_connect(b"/run/w.sock", 11, 1000);' "r >= 1 || $negative" 'r >= 1'
operation fs net 'let mut b: [u8; 64] = [0u8; 64]; let r = os_path_stat(b"/run/w.sock", 11, &mut b);' "r == 64 || $negative" 'r == 64'
operation env net 'let r = os_signal_wait(1000);' "r == 2 || r == 3 || r == 15 || $negative" 'r == 15' 'r >= 2' 'r < 0'
claim env "let r = os_signal_wait(1000); assert r != 9;"

note 'The interpreter runs none of them'
while IFS='|' read -r effect call; do
    note "$call"
    printf 'fn main() {}\n#[test]\nfn calls() uses %s { %s }\n' "$effect" "$call" | new_host host "$effect"
    json --package host check
    brief
    json --package host test
    brief
done <<'END'
env|let r = os_harden_process();
env|let r = os_signal_wait(0);
net|let r = os_tcp_nodelay(3, 1);
net|let r = os_unix_connect(b"/run/w.sock", 11, 1000);
fs|let mut b: [u8; 64] = [0u8; 64]; let r = os_path_stat(b"/run/w.sock", 11, &mut b);
fs|let mut b: [u8; 64] = [0u8; 64]; let r = os_file_stat(1, &mut b);
fs|let r = os_open(b"/etc", 4, 7);
END
