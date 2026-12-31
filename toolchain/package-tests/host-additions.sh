# examples/0.2/host_additions on real files, links, a FIFO and a socket: modes
# and owners without following a link, the status for each path that is
# refused, listening on a literal address, TCP_NODELAY, and connecting to a
# socket. The expected values are those of stat, id and the system's errno.
. "$here/lib.sh"
. "$here/lib-host.sh"
copy "$root/examples/0.2/host_additions" additions
json --package additions build
brief
json --package additions build --release --unreviewed
brief
program_of=$(pwd -P)/additions/target/debug/host_additions
case "$(uname -s)" in
    Darwin) ELOOP=-62 ENAMETOOLONG=-63 ENOTSOCK=-38 EHOSTUNREACH=-65 sun=104 harden=-45 ;;
    *) ELOOP=-40 ENAMETOOLONG=-36 ENOTSOCK=-88 EHOSTUNREACH=-113 sun=108 harden=0 ;;
esac
ENOTDIR=-20 EINVAL=-22 ENOENT=-2 EBADF=-9
real=$(pwd -P)/fixtures
mkdir "$real"
private() { printf private > "$real/$1"; chmod "$2" "$real/$1"; }
private key-0600 600
private key-0400 400
private key-0640 640
mkdir "$real/vault"
chmod 700 "$real/vault"
printf inner > "$real/vault/inner"
ln -s "$real/key-0600" "$real/final-link"
ln -s "$real/vault" "$real/dir-link"
mkfifo -m 600 "$real/fifo"
# The path of a socket is short, so it has a directory of its own.
short=$(cd /tmp && pwd -P)/mk-host-additions-$$
mkdir "$short"
socket=$short/w.sock
nc -lU "$socket" < /dev/null > "$log/peer" 2>&1 &
peer=$!
trap 'kill $peer 2> /dev/null || :; rm -rf "$short"' EXIT
tries=0
until [ -S "$socket" ]; do
    tries=$((tries + 1))
    [ "$tries" -lt 600 ] || { echo "$0: nc made no socket" >&2; exit 1; }
    sleep 0.1
done
chmod 600 "$socket"

set -- "$real/key-0600" "$real/key-0400" "$real/key-0640" "$real/vault" "$real/final-link" "$real/dir-link/inner" "$real/fifo" \
    "$real/missing" "$real/./key-0600" fixtures/key-0600 "$real/key-0600/x" "$real/dir-link" "$socket"
printf '%s\n' "$@" > paths
status=0
"$program_of" "$@" > said 2> "$log/said" || status=$?
must test "$status" -eq 0
must test ! -s "$log/said"

# What stat says: mode, owner, group, the effective ids, device, inode, links.
described() { # PATH
    if stat -f %d / > /dev/null 2>&1; then stat -f '%p %u %g %d %i %l' "$1"
    else stat -c '%f %u %g %d %i %h' "$1"; fi | while read -r mode user group device inode links; do
        if stat -f %d / > /dev/null 2>&1; then mode=0$mode; else mode=0x$mode; fi
        echo "$((mode)) $user $group $(id -u) $(id -g) $device $inode $links"
    done
}
expect() { # WHAT FOUND EXPECTED
    [ "$2" = "$3" ] || { echo "$0: $1: found '$2' and not '$3'" >&2; cat said >&2; exit 1; }
    checks=$((checks + 1))
}
checks=0
# The line of an argument and an open mode: `INDEX MODE HANDLE [STATUS BYTE ...]`.
opened() { awk -v at="$1" -v mode="$2" '$1 == at && $2 == mode { print $3; exit }' said; }
numbers() { tr '\n' ' ' | sed 's/ $//'; }
for index in 1 2 3 4; do
    mode=6 other=7 refusal=$ENOTDIR
    [ $index != 4 ] || { mode=7 other=6 refusal=$EINVAL; }
    must test "$(opened $index $mode)" -ge 1
    line=$(awk -v at=$index -v mode=$mode '$1 == at && $2 == mode { sub(/^[^ ]* [^ ]* [^ ]* /, ""); print; exit }' said)
    expect "status $index" "${line%% *}" 64
    path=$(sed -n "${index}p" paths)
    expect "stat $index" "$(echo "${line#* }" | words | numbers)" "$(described "$path")"
    expect "other mode $index" "$(opened $index $other)" "$refusal"
done
note 'The four that open have the mode, the owner and the identity of stat'
# Argument, open for a file, open for a directory, and the status by path.
while read -r index six seven; do
    expect "file $index" "$(opened "$index" 6)" "$six"
    expect "directory $index" "$(opened "$index" 7)" "$seven"
done <<END
5 $ELOOP $ELOOP
6 $ELOOP $ELOOP
7 $EINVAL $ENOTDIR
8 $ENOENT $ENOENT
9 $EINVAL $EINVAL
10 $EINVAL $EINVAL
11 $ENOTDIR $ENOTDIR
12 $ELOOP $ELOOP
END
note 'The eight others are refused with the expected status'
# A path that a socket address cannot hold is refused before it is looked up.
unix_status() { # INDEX STATUS
    if [ "$(sed -n "$1p" paths | tr -d '\n' | wc -c)" -ge $sun ]; then echo $ENAMETOOLONG; else echo "$2"; fi
}
by_path() { sed -n "s/^$1 $2 //p" said | head -1; }
for index in 1 2 3 4 7 13; do
    line=$(by_path path $index)
    expect "path $index" "${line%% *}" 64
    path=$(sed -n "${index}p" paths)
    expect "path $index" "$(echo "${line#* }" | words | numbers)" "$(described "$path")"
    if [ $index = 13 ]; then must test "$(by_path unix 13)" -ge 1; continue; fi
    reached=$(unix_status $index $ENOTSOCK)
    expect "unix $index" "$(by_path unix $index)" "$reached"
done
note 'A path names a file, a directory, a FIFO or a socket, and only the socket is connected'
while read -r index refusal; do
    expect "path $index" "$(by_path path "$index")" "$refusal"
    expect "unix $index" "$(by_path unix "$index")" "$(unix_status "$index" "$refusal")"
done <<END
5 $ELOOP
6 $ELOOP
8 $ENOENT
9 $EINVAL
10 $EINVAL
11 $ENOTDIR
12 $ELOOP
END
note 'The others are refused by path too'
expect harden "$(sed -n 's/^harden //p' said)" "$harden"
must test "$(grep -c '^listen ' said)" -eq 4
grep '^listen ' said | {
    for host in ::1 '[::1]' :: 127.0.0.1; do
        read -r _ name reached port
        must test "$name" = "$host"
        if [ "$host" = '[::1]' ]; then must test "$reached" = "$EHOSTUNREACH"
        else must test "$reached" -ge 1; must test "$port" -ge 1; must test "$port" -le 65535; fi
    done
}
note 'It listens on three literal addresses, and not on one in brackets'
expect nodelay "$(sed -n 's/^nodelay//p' said)" " 0 0 $EINVAL $EBADF"
note "$checks values are the expected ones"
