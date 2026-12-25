#!/opt/homebrew/bin/python3.12
"""The file checks of kasumi_client_files against files of every kind (loopback only).

    files.py DRIVER PKI_DIR [--appends N]

DRIVER is the built files/conformance/client binary; PKI_DIR holds the throwaway PKI made by
../../tonic/conformance/make_certs.sh. Every case makes a real file, asks the driver, and asks
`rust_read_file` below, which is kasumi-client profile.rs:242-279 (and credentials.rs:47-79)
written with the same system calls. The two must agree on accepted or refused, on the reason
and on the bytes. Then a profile made of real files is loaded, connected to
conformance/server.js, and its bearer file is replaced between calls. Standard library only.
"""
import errno
import hashlib
import json
import os
import queue
import shutil
import stat
import subprocess
import sys
import threading

HERE = os.path.dirname(os.path.abspath(__file__))
NODE = '/opt/homebrew/bin/node'
# FileError.code
NOT_ABSOLUTE, OPEN_FAILED, BYTE_LIMIT, CHANGED, READ_FAILED, NO_MEMORY, PROFILE_REFUSED, TOKEN_MALFORMED, NOT_CONNECTED = range(1, 10)
# FileError.file
PROFILE, CERTIFICATE, PRIVATE_KEY, SERVER_CA, BEARER = range(1, 6)
MAX_PROFILE, MAX_PEM, MAX_CREDENTIAL = 131072, 1 << 20, 65536

results = []


def check(name, cond, seen):
    results.append((name, bool(cond)))
    print('%s %-52s %s' % ('PASS' if cond else 'FAIL', name, seen), flush=True)


def rust_read_file(path, maximum, private):
    """('ok', bytes) or (reason, errno): the Rust's steps in the Rust's order."""
    if not os.path.isabs(path):
        return 'absolute', 0
    try:
        fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK | os.O_CLOEXEC)
    except OSError as e:
        return 'open', e.errno
    try:
        before = os.fstat(fd)
        if not stat.S_ISREG(before.st_mode):
            return 'regular', 0
        if private and not (before.st_mode & 0o077 == 0 and before.st_uid == os.geteuid()):
            return 'owner-only', 0
        if not 0 < before.st_size <= maximum:
            return 'limit', 0
        data = b''
        while len(data) < before.st_size:
            part = os.read(fd, before.st_size - len(data))
            if not part:
                return 'changed', 0
            data += part
        if os.read(fd, 1):
            return 'changed', 0
        after = os.fstat(fd)
        if (before.st_size, before.st_mtime_ns) != (after.st_size, after.st_mtime_ns):
            return 'changed', 0
        return 'ok', data
    finally:
        os.close(fd)


# The driver's (code, errno) for each Rust reason. The host answers for the Rust's `is_file`
# and owner-only checks with -EINVAL and -EACCES.
def expected(reason, value):
    return {'absolute': (NOT_ABSOLUTE, 0), 'open': (OPEN_FAILED, value), 'regular': (OPEN_FAILED, errno.EINVAL),
            'owner-only': (OPEN_FAILED, errno.EACCES), 'limit': (BYTE_LIMIT, 0), 'changed': (CHANGED, 0)}[reason]


def ask(driver, *args):
    r = subprocess.run([driver] + list(args), capture_output=True, text=True, timeout=120)
    return r.stdout.strip()


def compare(driver, name, path, maximum, private, want=None):
    """Driver and reference on one file; `want` is the reason the case is there to show."""
    reason, value = rust_read_file(path, maximum, private)
    got = ask(driver, 'read', path, str(maximum), '1' if private else '0')
    if reason == 'ok':
        line = 'OK %d %s' % (len(value), hashlib.sha256(value).hexdigest())
    else:
        line = 'ERR %d 0 %d' % expected(reason, value)
    check(name, got == line and (want is None or reason == want), 'rust=%s driver=%s' % (reason, got[:40]))


def files(driver, root, appends):
    def make(name, data=b'secret\n', mode=0o600):
        p = os.path.join(root, name)
        with open(p, 'wb') as f:
            f.write(data)
        os.chmod(p, mode)
        return p

    # Permission bits, private and not. The Rust's rule is `mode & 0o077 == 0`, so 0700 passes.
    for mode, want in [(0o600, 'ok'), (0o400, 'ok'), (0o700, 'ok'), (0o500, 'ok'), (0o640, 'owner-only'), (0o604, 'owner-only'),
                       (0o710, 'owner-only'), (0o601, 'owner-only'), (0o620, 'owner-only'), (0o602, 'owner-only'),
                       (0o644, 'owner-only'), (0o666, 'owner-only'), (0o000, 'open'), (0o200, 'open'), (0o040, 'open')]:
        p = make('m%03o' % mode, mode=mode)
        compare(driver, 'private, mode %04o' % mode, p, 1024, True, want)
        compare(driver, 'not private, mode %04o' % mode, p, 1024, False, 'open' if want == 'open' else 'ok')
    # Kinds of object.
    p = make('plain')
    os.symlink(p, os.path.join(root, 'link'))
    os.symlink(os.path.join(root, 'nowhere'), os.path.join(root, 'dangling'))
    os.mkfifo(os.path.join(root, 'fifo'), 0o600)
    os.mkdir(os.path.join(root, 'dir'), 0o700)
    os.symlink(os.path.join(root, 'dir'), os.path.join(root, 'dirlink'))
    make('dir/inner')
    for private in (True, False):
        k = 'private' if private else 'not private'
        compare(driver, k + ', symbolic link', os.path.join(root, 'link'), 1024, private, 'open')
        compare(driver, k + ', dangling link', os.path.join(root, 'dangling'), 1024, private, 'open')
        compare(driver, k + ', FIFO', os.path.join(root, 'fifo'), 1024, private, 'regular')
        compare(driver, k + ', directory', os.path.join(root, 'dir'), 1024, private, 'regular')
        compare(driver, k + ', device /dev/null', '/dev/null', 1024, private, 'regular')
        compare(driver, k + ', absent', os.path.join(root, 'absent'), 1024, private, 'open')
        compare(driver, k + ', a file as a directory', p + '/x', 1024, private, 'open')
        # O_NOFOLLOW is about the last component only: neither side checks the directories.
        compare(driver, k + ', through a linked directory', os.path.join(root, 'dirlink', 'inner'), 1024, private, 'ok')
    os.chmod(os.path.join(root, 'dir'), 0o777)
    compare(driver, 'private, in a directory anyone may write', os.path.join(root, 'dir', 'inner'), 1024, True, 'ok')
    os.chmod(os.path.join(root, 'dir'), 0o700)
    # Another owner: root's /etc/hosts (mode 0644, so the bits refuse it as well).
    compare(driver, "private, root's /private/etc/hosts", '/private/etc/hosts', 1 << 20, True, 'owner-only')
    compare(driver, "not private, root's /private/etc/hosts", '/private/etc/hosts', 1 << 20, False, 'ok')
    # Paths.
    compare(driver, 'relative path', 'plain', 1024, True, 'absolute')
    compare(driver, 'empty path', '', 1024, True, 'absolute')
    compare(driver, 'path over PATH_MAX', '/' + 'a/' * 600 + 'b', 1024, True, 'open')
    # Sizes: 1 to the maximum.
    compare(driver, 'empty file', make('empty', b''), 1024, True, 'limit')
    compare(driver, 'one byte', make('one', b'x'), 1024, True, 'ok')
    for size in (1023, 1024, 1025):
        compare(driver, '%d bytes, limit 1024' % size, make('s%d' % size, os.urandom(size)), 1024, True, 'ok' if size <= 1024 else 'limit')
    for limit in (MAX_CREDENTIAL, MAX_PROFILE, MAX_PEM):
        compare(driver, '%d bytes, that limit' % limit, make('big', os.urandom(limit)), limit, True, 'ok')
        compare(driver, '%d bytes, one over' % (limit + 1), make('big', os.urandom(limit + 1)), limit, True, 'limit')
    # A file that grows while it is read: never bytes that were not the whole file.
    grow = make('grow', b'a' * (1 << 19))
    stop = threading.Event()

    def writer():
        with open(grow, 'ab', buffering=0) as f:
            while not stop.is_set() and f.tell() < MAX_PEM - 4096:
                f.write(b'a')
    t = threading.Thread(target=writer)
    t.start()
    seen = {}
    for _ in range(appends):
        got = ask(driver, 'read', grow, str(MAX_PEM), '1')
        kind = 'CHANGED' if got == 'ERR %d 0 0' % CHANGED else 'OK' if got.startswith('OK ') else got
        if kind == 'OK':
            n = int(got.split()[1])
            kind = 'OK' if got.split()[2] == hashlib.sha256(b'a' * n).hexdigest() else 'WRONG BYTES'
        seen[kind] = seen.get(kind, 0) + 1
    still = t.is_alive()
    stop.set()
    t.join()
    check('a growing file is refused as changed', seen.get('CHANGED', 0) > 0 and set(seen) <= {'OK', 'CHANGED'},
          '%s, writer still running at the end: %s' % (seen, still))


class Proc:
    def __init__(self, argv):
        self.p = subprocess.Popen(argv, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1)
        self.q = queue.Queue()
        threading.Thread(target=lambda: [self.q.put(x.rstrip('\n')) for x in self.p.stdout], daemon=True).start()

    def send(self, text):
        self.p.stdin.write(text + '\n')
        self.p.stdin.flush()

    def line(self, timeout=60):
        return self.q.get(timeout=timeout)


def profile_cases(driver, root, pki):
    d = os.path.join(root, 'profile')
    os.mkdir(d, 0o700)

    def put(name, data, mode=0o600):
        # Published as the installers do: a new file renamed over the old one.
        tmp = os.path.join(d, '.' + name)
        with open(tmp, 'wb') as f:
            f.write(data)
        os.chmod(tmp, mode)
        os.rename(tmp, os.path.join(d, name))
        return os.path.join(d, name)

    def pem(name):
        with open(os.path.join(pki, name), 'rb') as f:
            return f.read()

    srv = Proc([NODE, os.path.join(HERE, 'server.js'), pki])
    port = srv.line().split()[1]
    cert, key, ca = put('client.pem', pem('client.pem'), 0o644), put('client.key', pem('client.key')), put('ca.pem', pem('ca.pem'), 0o644)
    token = put('token', b'conformance-token\n')
    base = {
        'format': 2, 'family_id': '00000000-0000-0000-0000-000000000001', 'tenant': 't', 'principal': 'p',
        'resource': {'kind': 'database', 'incarnation': '00000000-0000-0000-0000-000000000002'},
        'native_endpoint': 'https://127.0.0.1:' + port,
        'administrative_members': {'1': {'endpoint': 'https://localhost:9445', 'certificate_pins': ['ab' * 32]}},
        'mcp_endpoint': 'https://localhost:9443/mcp', 'identity': {'certificate': cert, 'private_key': key},
        'server_ca': ca, 'native_certificate_pin': pem('pin-server.bin').hex(), 'bearer_file': token,
    }

    def install(mode=0o600, raw=None, **change):
        data = raw if raw is not None else json.dumps(dict(base, **change)).encode()
        return put('profile.json', data, mode), hashlib.sha256(data).hexdigest()

    try:
        path, digest = install()
        got = ask(driver, 'profile', path)
        texts = ' %s %s' % (base['native_endpoint'], base['mcp_endpoint'])
        check('profile loads, digest of the exact bytes', got == 'OK 1 ' + digest + texts, got)
        for native, mcp in [('https://LOCALHOST:443', 'HTTPS://Localhost:443/mcp'), ('https://127.0.0.1:19130', 'https://127.0.0.1:19132/mcp'),
                            ('https://127.0.0.1:19130/', 'https://127.0.0.1:19132/mcp/')]:
            for slash in ('/', '\\/'):  # a JSON escape is decoded, as in the Rust `String`
                raw = json.dumps(dict(base, native_endpoint=native, mcp_endpoint=mcp)).replace('/', slash).encode()
                path, digest = install(raw=raw)
                got = ask(driver, 'profile', path)
                check('endpoint texts exactly as given: %s, slash as %s' % (native, slash), got == 'OK 1 %s %s %s' % (digest, native, mcp), got)
        for mode in (0o640, 0o604, 0o644):
            got = ask(driver, 'profile', install(mode)[0])
            check('profile of mode %04o refused' % mode, got == 'ERR %d %d %d' % (OPEN_FAILED, PROFILE, errno.EACCES), got)
        os.symlink(install()[0], os.path.join(d, 'profile-link'))
        got = ask(driver, 'profile', os.path.join(d, 'profile-link'))
        check('profile through a symbolic link refused', got == 'ERR %d %d %d' % (OPEN_FAILED, PROFILE, errno.ELOOP), got)
        for name, raw in [('retired format', json.dumps(dict(base, format=1)).encode()), ('not JSON', b'{'),
                          ('unknown field', json.dumps(dict(base, extra=1)).encode()),
                          ('relative key path', json.dumps(dict(base, identity={'certificate': cert, 'private_key': 'k'})).encode())]:
            got = ask(driver, 'profile', install(raw=raw)[0])
            check('profile refused: ' + name, got == 'ERR %d %d 0' % (PROFILE_REFUSED, PROFILE), got)
        got = ask(driver, 'profile', install(raw=b' ' * (MAX_PROFILE + 1))[0])
        check('profile over 128 KiB refused', got == 'ERR %d %d 0' % (BYTE_LIMIT, PROFILE), got)
        path, _ = install()

        # The bearer file: credentials.rs `token`.
        def bearer(data, mode=0o600):
            put('token', data, mode)
            return ask(driver, 'bearer', path)
        ok = lambda t: 'OK %d %s' % (len(t), hashlib.sha256(t).hexdigest())
        bad = 'ERR %d %d 0' % (TOKEN_MALFORMED, BEARER)
        for name, data, want in [
                ('plain', b'first', ok(b'first')), ('one newline', b'first\n', ok(b'first')), ('CR LF', b'second\r\n', ok(b'second')),
                ('two newlines', b'x\n\n', bad), ('a lone CR', b'x\r', bad), ('newline inside', b'broken\nheader', bad), ('space', b'a b', bad),
                ('only a newline', b'\n', bad), ('only CR LF', b'\r\n', bad), ('NUL', b'a\0', bad), ('DEL', b'a\x7f', bad),
                ('not UTF-8', b'\xff', bad), ('UTF-8 letter', 'é'.encode(), bad), ('16384 bytes', b'a' * 16384 + b'\n', ok(b'a' * 16384)),
                ('16385 bytes', b'a' * 16385, bad), ('over 64 KiB', b'a' * 65537, 'ERR %d %d 0' % (BYTE_LIMIT, BEARER)),
                ('empty file', b'', 'ERR %d %d 0' % (BYTE_LIMIT, BEARER))]:
            got = bearer(data)
            check('bearer file: ' + name, got == want, got[:40])
        got = bearer(b'third', 0o644)
        check('bearer file of mode 0644 refused', got == 'ERR %d %d %d' % (OPEN_FAILED, BEARER, errno.EACCES), got)
        put('token', b'conformance-token\n')

        # connect: each file refused by name, in the Rust's order (certificate, key, CA, bearer).
        def start(**change):
            p, _ = install(**change)
            c = Proc([driver, 'serve', p])
            line = c.line()
            if line == 'READY':
                c.send('X')
            c.p.wait(timeout=60)
            return line
        got = start()
        check('connect from the files of a profile', got == 'READY', got)
        loose = put('loose.key', pem('client.key'), 0o640)
        none = os.path.join(d, 'absent')
        empty = put('empty.pem', b'')
        for name, change, want in [
                ('private key of mode 0640', {'identity': {'certificate': cert, 'private_key': loose}}, (OPEN_FAILED, PRIVATE_KEY, errno.EACCES)),
                ('certificate absent', {'identity': {'certificate': none, 'private_key': loose}}, (OPEN_FAILED, CERTIFICATE, errno.ENOENT)),
                ('server CA absent', {'server_ca': none}, (OPEN_FAILED, SERVER_CA, errno.ENOENT)),
                ('server CA file empty', {'server_ca': empty}, (BYTE_LIMIT, SERVER_CA, 0)),
                ('bearer file absent', {'bearer_file': none}, (OPEN_FAILED, BEARER, errno.ENOENT))]:
            got = start(**change)
            check('connect refused: ' + name, got == 'ERR %d %d %d' % want, got)

        # One running client: the bearer file is read again for each operation.
        path, _ = install()
        c = Proc([driver, 'serve', path])
        check('client starts', c.line() == 'READY', 'READY')

        def ask_point():
            c.send('P doc')
            return c.line()
        good = 'A 0 0 0 1 5 1'
        got = ask_point()
        check('point read with the installed bearer', got == good, got)
        srv.send('token rotated-token')
        srv.line()
        got = ask_point()
        check('the server changed its bearer: refused', got.startswith('A 1 16 '), got)
        put('token', b'rotated-token\r\n')
        got = ask_point()
        check('the bearer file was replaced: accepted', got == good, got)
        put('token', b'rotated-token', 0o644)
        got = ask_point()
        check('a bearer file others can read: refused, not sent', got == 'ERR %d %d %d' % (OPEN_FAILED, BEARER, errno.EACCES), got)
        os.remove(os.path.join(d, 'token'))
        got = ask_point()
        check('the bearer file is gone: the old token is not used', got == 'ERR %d %d %d' % (OPEN_FAILED, BEARER, errno.ENOENT), got)
        put('token', b'rotated-token')
        got = ask_point()
        check('the bearer file is back', got == good, got)
        c.send('X')
        check('client closes', c.line() == 'BYE', 'BYE')
        c.p.wait(timeout=60)
        # A wrong pin in the profile: the start succeeds (the Rust refuses there), the first
        # call fails in the handshake with nothing sent.
        c = Proc([driver, 'serve', install(native_certificate_pin='cd' * 32)[0]])
        first = c.line()
        got = ask_point()
        c.send('X')
        c.p.wait(timeout=60)
        f = got.split()
        check('wrong pin: first call fails, nothing sent', first == 'READY' and f[0] == 'A' and f[1] != '0' and f[4] == '0', got)
    finally:
        srv.send('quit')
        srv.p.wait(timeout=30)


def main():
    driver, pki = sys.argv[1], sys.argv[2]
    appends = int(sys.argv[sys.argv.index('--appends') + 1]) if '--appends' in sys.argv else 20
    root = os.path.realpath(os.path.join(pki, 'files'))
    os.makedirs(root, mode=0o700)
    try:
        files(driver, root, appends)
        profile_cases(driver, root, pki)
    finally:
        shutil.rmtree(root)
    failed = [n for n, ok in results if not ok]
    print('%d passed, %d failed' % (len(results) - len(failed), len(failed)))
    if failed:
        print('failed: ' + ', '.join(failed))
    sys.exit(1 if failed else 0)


if __name__ == '__main__':
    main()
