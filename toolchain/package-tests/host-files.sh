# Files through the host operations of a native program: exclusive creation,
# windows of a buffer, positioned reads, links, directories, permissions,
# links that are not followed, stale handles, and the snapshot of a file,
# which has to agree with stat.
. "$here/lib.sh"
. "$here/lib-host.sh"
expectations <<'END' | new_host host env fs rand time
fn main() -> u8 uses env, fs, rand, time {
    let mut name = [0u8; 32];
    let len = os_arg(1, &mut name);
    expect len == 1;
    let temp = [116u8];
    let sub = [115u8];
    let dest = [115u8, 47u8, 120u8];
    let dir = os_mkdir(&sub, 1);
    expect dir == 0;
    let writer = os_open(&name, 1, 3);
    expect writer > 0;
    let denied = os_open(&name, 1, 3);
    expect denied < 0;
    let file = os_open(&temp, 1, 5);
    expect file > 0;
    let bad_write = os_write(file, &name, 31, 2);
    expect bad_write < 0;
    let w = os_write(file, &name, 0, 1);
    expect w == 1;
    let mut window = [0u8; 2];
    let positioned = os_read_at(file, &mut window, 1, 1, 0);
    expect positioned == 1 && window[1] == name[0];
    let beyond = os_read_at(file, &mut window, 0, 1, 1);
    expect beyond == 0;
    let invalid = os_read_at(file, &mut window, 0, 1, usize::MAX);
    expect invalid < 0;
    let short = os_read_at(file, &mut window, 2, 1, 0);
    expect short < 0;
    let untouched = os_read(file, &mut window, 0, 1);
    expect untouched == 0;
    let flush = os_sync(file);
    expect flush == 0;
    let closed = os_close(file);
    expect closed == 0;
    let linked = os_link(&temp, 1, &dest, 3);
    expect linked == 0;
    let again = os_link(&temp, 1, &dest, 3);
    expect again == -17;
    let unlink = os_unlink(&temp, 1);
    expect unlink == 0;
    let d = os_open(&sub, 1, 2);
    let synced = os_sync(d);
    expect synced == 0;
    let entry = os_dir_next(d, &mut name);
    expect entry == 1;
    expect name[0] == 120;
    let done = os_dir_next(d, &mut name);
    expect done == 0;
    let private_file = os_open(&dest, 3, 4);
    expect private_file > 0;
    let done_private = os_close(private_file);
    expect done_private == 0;
    let public_name = b"public";
    let public_file = os_open(&public_name, 6, 4);
    expect public_file < 0;
    let reader = os_open(&dest, 3, 0);
    expect reader > 0;
    let stale = os_read(file, &mut name, 0, 1);
    expect stale < 0;
    let read = os_read(reader, &mut name, 4, 1);
    expect read == 1;
    expect name[4] == 108;
    let eof = os_read(reader, &mut name, 0, 1);
    expect eof == 0;
    let wiped = os_wipe(&mut name);
    expect wiped == 0;
    expect name[4] == 0;
    let nonce = os_random(&mut name, 32);
    expect nonce == 0;
    let overflow = os_random(&mut name, 33);
    expect overflow < 0;
    let now = os_unix_seconds();
    expect now > 0;
    let slept = os_sleep_ms(0);
    expect slept == 0;
    let sym = [121u8];
    let refuse = os_open(&sym, 1, 0);
    expect refuse < 0;
    0
}
END
json --package host build
brief
mkdir files
cd files
ln -s s/x y
printf 'public fixture' > public
chmod 644 public
program ../host/target/debug/host l
must test "$(cat s/x)" = l
cd ..

note 'The snapshot of a file'
new_host snapshot fs io <<'END'
fn main() -> u8 uses fs, io {
    let name = b"file";
    let dir = b".";
    let fd = os_open(&name, name.len(), 0);
    let dh = os_open(&dir, dir.len(), 2);
    let mut data = [17u8; 65];
    let mut short = [19u8; 63];
    let small = os_file_snapshot(fd, &mut short);
    let bad = os_file_snapshot(-1, &mut data);
    let directory = os_file_snapshot(dh, &mut data);
    if fd < 0 || dh < 0 || small >= 0 || bad >= 0 || directory >= 0 { return 1; }
    let mut k: usize = 0;
    while k < 65 decreases 65 - k {
        if data[k] != 17 { return 2; }
        if k < 63 && short[k] != 19 { return 3; }
        k += 1;
    }
    let result_size = os_file_snapshot(fd, &mut data);
    let closed = os_close(fd);
    let closed_dir = os_close(dh);
    if result_size != 64 || data[64] != 17 || closed != 0 || closed_dir != 0 { return 4; }
    let closed_handle = os_file_snapshot(fd, &mut data);
    if closed_handle >= 0 { return 5; }
    k = 0;
    while k < 64 decreases 64 - k {
        print_uint(data[k] as u64); println(); k += 1;
    }
    0
}
END
json --package snapshot build
brief
cd files
printf 'same object through both names' > file
ln file alias
# Device, inode, links, size, and both times in seconds and nanoseconds.
if stat -f %d file > /dev/null 2>&1; then stat -f '%d %i %l %z %Fm %Fc' file
else stat -c '%d %i %h %s %.9Y %.9Z' file; fi | tr ' ' '\n' | awk '/\./ { split($0, half, "."); print half[1]; print half[2] + 0; next } { print }' > expected
status=0
../snapshot/target/debug/host > got || status=$?
must test "$status" -eq 0
must test "$(wc -l < got)" -eq 64
words < got > found
must cmp found expected
note 'The snapshot has the 8 values of stat'
