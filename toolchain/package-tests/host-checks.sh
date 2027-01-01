# What the compiler proves and refuses about host operations, before
# anything runs.
. "$here/lib.sh"
. "$here/lib-host.sh"
checked() { json --package host check; brief; }

note 'Scratch loans that are misused'
while IFS= read -r text; do
    note "$text"
    printf '%s\n' "$text" | old_host host
    checked
done <<'END'
fn f(b:&mut[u8]) {} fn main(){f(&mut scratch_bytes(8));}
fn f(b:&mut[u8]) {} fn main() uses io {f(&mut scratch_bytes(0));}
fn f(b:&mut[u8]) {} fn main() uses io {f(&mut scratch_bytes(67108865));}
fn f(b:&mut[u32]) {} fn main() uses io {f(&mut scratch_bytes(8));}
fn f(b:&[u8]) {} fn main() uses io {f(&scratch_bytes(8));}
fn main() uses io {let n=os_read(1,&mut scratch_bytes(8),0,8);}
fn scratch_bytes(n:usize)->u8{0} fn main() {}
END

note 'Fresh scratch bytes are zero, and only their writes are lost'
cat > fresh.mkt <<'END'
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
old_host host < fresh.mkt
checked
run --package host run
edit host/src/main.mkt 'requires a[1] == 0' 'requires a[1] == 1'
checked
note 'In language 0.2 they need alloc'
sed 's/uses io/uses alloc/' fresh.mkt > alloc.mkt
simple() { # CAPABILITY < TEXT
    old_host host
    edit host/Kamotsu.toml 'makoto = "0.1.0"' 'makoto = "0.2.0"'
    edit host/Kamotsu.toml 'io = true' "$1 = true"
}
simple alloc < alloc.mkt
run --package host run
simple io < alloc.mkt
checked
simple io < fresh.mkt
checked

note 'A wipe'
cat > wipe.mkt <<'END'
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
old_host host < wipe.mkt
run --package host run
edit host/src/main.mkt 'buf[i] == 0' 'buf[i] == 1'
checked

note 'The effect, and operations that only a native program has'
echo 'fn main() { let n = os_unix_seconds(); }' | old_host host
checked
echo 'fn main() uses io { let n = os_unix_seconds(); }' | old_host host
for command in check run build 'build --release --unreviewed'; do
    # The options have no blanks.
    # shellcheck disable=SC2086
    json --package host $command
    brief
    brief_err
done
old_host host <<'END'
fn main() uses io {
    let mut out = [0u8;64];
    let obtained = os_file_snapshot(-1, &mut out);
    print_uint(obtained as u64);
}
END
json --package host run
brief_err

note 'A loop that no break leaves'
PARTIAL=1 new_host host io <<'END'
partial fn first_at_least(n: u8) -> u8 {
    let mut i: u8 = 0;
    loop {
        if i >= n { return i; }
        i = i + 1;
    }
}
partial fn serve() uses io {
    loop {
        print_str("x");
    }
}
partial fn main() -> u8 uses io {
    first_at_least(3)
}
END
checked
