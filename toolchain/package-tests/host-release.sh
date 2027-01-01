# Releases of language 0.1 with scratch loans and with a wipe. The first has
# a condition about the workspace in its certificate, and a certificate
# without it is refused.
. "$here/lib.sh"
. "$here/lib-host.sh"
released_host() {
    json build --release --unreviewed --native-proofs
    brief
    program target/release/host
    flat target/release/host.ofuda | grep '^\.environment\[' | record 'the conditions of the certificate'
    json verify --unreviewed target/release/host.ofuda target/release/host
    brief
}
old_host scratch <<'END'
fn put(a: &mut [u8], b: &mut [u8], out: &mut [u8]) -> u8
    requires a.len() == 4 && b.len() == 3 && out.len() == 1
    requires a[1] == 0 && b[2] == 0
    ensures out[0] == 7 && result == 9 && b[2] == result
{
    a[1] = 7;
    out[0] = a[1];
    b[2] = 9;
    b[2]
}
fn main() uses io {
    let mut out = [0u8; 1];
    let x = put(&mut scratch_bytes(4), &mut scratch_bytes(3), &mut out);
    assert x == 9 && out[0] == 7;
}
END
cd scratch
released_host
at=$(flat target/release/host.ofuda | sed -n 's/^\.environment\[\([0-9]*\)\] "E-WORKSPACE"$/\1/p')
must test -n "$at"
graft target/release/host.ofuda "drop .environment[$at]"
note 'Without E-WORKSPACE'
json verify --unreviewed target/release/host.ofuda target/release/host
brief
cd ..
note 'A wipe'
old_host wipe <<'END'
fn wipe(buf: &mut [u8]) ensures forall |i in 0..buf.len()| buf[i] == 0 uses io {
    let status = os_wipe(&mut buf);
    assert status == 0;
}
fn main() uses io {
    let mut bytes = [19u8, 23u8];
    wipe(&mut bytes);
    assert bytes[0] == 0 && bytes[1] == 0;
}
END
cd wipe
released_host
