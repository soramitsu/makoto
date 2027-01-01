# Programs of language 0.2 that `build` makes: scratch loans of a megabyte
# are zero, apart from each other and gone after the call, loops that only a
# return leaves, a function that clears its registers, and constants that
# extend a vector.
. "$here/lib.sh"
. "$here/lib-host.sh"
built() { # STATUS [release]
    json --package host build
    brief
    program host/target/debug/host
    must test "$status" -eq "$1"
    [ "${2:-}" = release ] || return 0
    json --package host build --release --unreviewed
    brief
    program host/target/release/host
    must test "$status" -eq "$1"
}
note 'Scratch loans'
new_host host alloc <<'END'
fn use_buffers(left: &mut [u8], right: &mut [u8], n: usize) -> u8 {
    if left.len() != 1048576 || right.len() != 1048576 || n >= 1048576 { return 4; }
    if left[n] != 0 || right[n] != 0 { return 1; }
    left[n] = 171;
    if right[n] != 0 { return 2; }
    right[n] = 93;
    if left[n] == 171 && right[n] == 93 { 0 } else { 3 }
}
fn main() -> u8 uses alloc {
    let mut i: usize = 0;
    while i < 16 decreases 16 - i {
        let code = use_buffers(&mut scratch_bytes(1024 * 1024), &mut scratch_bytes(1048576), 1048575);
        if code != 0 { return code; }
        i += 1;
    }
    0
}
END
built 0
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
built 3
note 'A function that clears registers'
PARTIAL=1 new_host host io <<'END'
#[clear_registers]
fn secret(x: u64, depth: u8) -> u64 decreases depth {
    if depth > 0 { return secret(x, depth - 1); }
    let w: u128 = (x as u128) * 3;
    if w < 1000 { return w as u64; }
    0
}
partial fn main() -> u8 { let y: u64 = secret(17, 2); if y == 51 { return 4; } 0 }
END
built 4 release
note 'Constants extend a vector'
new_host host alloc io <<'END'
const H2: [u8; 3] = [2u8, 104, 50];
const NONE: [u8; 0] = [];

fn main() -> u8
    uses alloc, io
{
    let mut v: Vec<u8> = vec_new();
    let first: bool = vec_try_reserve(&mut v, 3);
    if first {
        vec_extend_from_slice(&mut v, &H2);
    }
    let empty: bool = vec_try_reserve(&mut v, 0);
    if empty {
        vec_extend_from_slice(&mut v, &NONE);
    }
    let second: bool = vec_try_reserve(&mut v, 3);
    if second {
        vec_extend_from_slice(&mut v, &H2);
    }
    print_bytes(&v);
    0
}
END
built 0
must test "$(od -An -v -tu1 "$log/$step.out" | tr -s ' \n' ' ')" = ' 2 104 50 2 104 50 '
note 'The program printed the bytes 2 104 50 twice'
