"""Native conformance run for iroha_fs (checked native build of the driver in this folder).

Everything happens in a fresh private directory under $TMPDIR, removed at the end:

1. round trips through write_new / read_private / read_private_path at several sizes,
   checking the published mode (0600), link count (1) and that no staging name remains;
2. refusals: a symbolic link as the final component and as an ancestor, group- and
   other-accessible files, a second hard link, a FIFO, a pre-existing destination and
   staging name, oversize reads, non-portable names and inexact directory spellings;
3. the writer lock: a second holder is refused until the first releases;
4. torn-journal recovery: the journal file truncated at every byte offset of its last
   record (and of its header), the last record corrupted at every byte, zero-filled
   tails, and a continuation segment that binds its predecessor;
5. crash injection: journal writers and publication loops killed with SIGKILL at random
   points, while an independent reader polls the published names; every outcome must be
   the old state or the new state, never a mix.

Run: python3.12 -B compare.py --kamotsu PATH [--trials N] [--seed S]
"""
import argparse
import errno
import os
import random
import shutil
import signal
import stat
import struct
import subprocess
import sys
import tempfile
import threading
import time
import zlib
from pathlib import Path

HERE = Path(__file__).resolve().parent
BINARY = HERE / "target/debug/iroha_fs_driver"

E_INVALID, E_UNSAFE, E_CHANGED, E_TOO_LARGE, E_SHORT, E_VISIBLE, E_TORN = range(-5001, -5008, -1)
MAGIC = b"IROHAFSJ"
CHECKS = {}


def check(name, ok, detail=""):
    CHECKS[name] = CHECKS.get(name, 0) + 1
    if not ok:
        raise SystemExit(f"FAILED: {name} {detail}")


def records(out):
    got, at = [], 0
    while at + 16 <= len(out):
        status, n = struct.unpack(">qQ", out[at:at + 16])
        got.append((status, out[at + 16:at + 16 + n]))
        at += 16 + n
    if at != len(out):
        raise SystemExit(f"driver output has {len(out) - at} trailing bytes")
    return got


def drive(*args, data=b""):
    r = subprocess.run([str(BINARY), *map(str, args)], input=data, capture_output=True, timeout=600)
    return records(r.stdout)


def status(*args, data=b""):
    return drive(*args, data=data)[0][0]


def content(v, size):
    seed = (v % 251) * 31
    return bytes((seed + (j % 256) * 7) % 256 for j in range(size))


def payload(i, size):
    b = bytearray(content(i, size))
    if size >= 8:
        b[0:8] = struct.pack(">Q", i)
    return bytes(b)


def reference_recover(data):
    """Independent reading of the journal format: header, then records until the first torn one."""
    if len(data) < 32 or data[:8] != MAGIC or struct.unpack("<I", data[8:12])[0] != 1:
        return None
    if zlib.crc32(data[:28]) != struct.unpack("<I", data[28:32])[0]:
        return None
    seq = struct.unpack("<I", data[12:16])[0]
    if seq == 0:
        return None
    prev_end = struct.unpack("<Q", data[16:24])[0]
    prev_crc = struct.unpack("<I", data[24:28])[0]
    at, recs = 32, []
    while at + 8 <= len(data):
        n, crc = struct.unpack("<II", data[at:at + 8])
        if n > 16777216 or at + 8 + n > len(data):
            break
        if zlib.crc32(data[at + 8:at + 8 + n], zlib.crc32(data[at:at + 4])) != crc:
            break
        recs.append(data[at + 8:at + 8 + n])
        at += 8 + n
    return seq, prev_end, prev_crc, recs, at


def jrecover(d, name):
    got = drive("jrecover", d, name)
    if got[0][0] != 0 or len(got) < 2:
        return got[0][0], None, None
    f = struct.unpack(">8Q", got[0][1])
    fields = dict(valid=f[0], sequence=f[1], previous_end=f[2], previous_crc=f[3], records=f[4],
                  valid_end=f[5], crc=f[6], size=f[7])
    return 0, fields, got[1][1]


def write_private(path, data, mode=0o600):
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, mode)
    try:
        os.write(fd, data)
        os.fchmod(fd, mode)
    finally:
        os.close(fd)


def round_trips(d):
    for size in (0, 1, 7, 4095, 4096, 65537, 1048579):
        data = random.randbytes(size)
        name = f"rt-{size}.bin"
        check("round trip: write_new succeeds", status("write", d, f".stage-{size}", name, data=data) == 0)
        st = os.lstat(os.path.join(d, name))
        check("round trip: published file is a regular 0600 file", stat.S_ISREG(st.st_mode) and stat.S_IMODE(st.st_mode) == 0o600,
              oct(st.st_mode))
        check("round trip: published file has one link", st.st_nlink == 1)
        check("round trip: staging name removed", not os.path.lexists(os.path.join(d, f".stage-{size}")))
        got = drive("read", d, name, size)
        check("round trip: read_private returns the bytes", got[0] == (size, data), f"{got[0][0]} for size {size}")
        got = drive("readpath", os.path.join(d, name), size + 10)
        check("round trip: read_private_path returns the bytes", got[0] == (size, data))
        got = drive("read", d, name, max(size - 1, 0))
        if size > 0:
            check("refusal: read above the byte bound", got[0][0] == E_TOO_LARGE, str(got[0][0]))


def refusals(d):
    target = os.path.join(d, "target.bin")
    write_private(target, b"secret")
    os.symlink(target, os.path.join(d, "link.bin"))
    check("refusal: symlink as final component (read)", status("read", d, "link.bin", 100) == -errno.ELOOP)
    check("refusal: symlink as final component (remove)", status("remove", d, "link.bin") == -errno.ELOOP)
    check("refusal: symlink as staging name is never followed", status("write", d, "link.bin", "out.bin", data=b"x") == -errno.EEXIST)
    check("refusal: symlink target untouched", open(target, "rb").read() == b"secret")
    sub = os.path.join(d, "realdir")
    os.mkdir(sub, 0o700)
    write_private(os.path.join(sub, "inner.bin"), b"inner")
    os.symlink(sub, os.path.join(d, "dirlink"))
    # O_DIRECTORY|O_NOFOLLOW on a symbolic link fails with ENOTDIR on macOS, ELOOP on Linux.
    link_codes = (-errno.ELOOP, -errno.ENOTDIR)
    got = status("opendir", os.path.join(d, "dirlink"))
    check("refusal: symlink as final directory component", got in link_codes, str(got))
    got = status("readpath", os.path.join(d, "dirlink", "inner.bin"), 100)
    check("refusal: symlink as an ancestor directory", got in link_codes, str(got))
    check("acceptance: the real path reads", drive("readpath", os.path.join(sub, "inner.bin"), 100)[0] == (5, b"inner"))
    for mode in (0o640, 0o604, 0o602, 0o620, 0o610, 0o601):
        p = os.path.join(d, f"mode-{mode:o}.bin")
        write_private(p, b"abc", mode)
        check("refusal: group or other permission bits", status("read", d, f"mode-{mode:o}.bin", 100) == -errno.EACCES, oct(mode))
    for mode in (0o400, 0o600, 0o700):
        p = os.path.join(d, f"ok-{mode:o}.bin")
        write_private(p, b"abc", mode)
        # Rust iroha_fs admits exactly 0400 and 0600; host mode 4 admits any mode without
        # group or other bits, so 0700 is admitted here (NOTES.md gap G5).
        check("acceptance: owner-only modes read", drive("read", d, f"ok-{mode:o}.bin", 100)[0] == (3, b"abc"), oct(mode))
    a = os.path.join(d, "linked-a.bin")
    write_private(a, b"two names")
    os.link(a, os.path.join(d, "linked-b.bin"))
    check("refusal: second hard link (read)", status("read", d, "linked-a.bin", 100) == E_UNSAFE)
    check("refusal: second hard link (remove)", status("remove", d, "linked-a.bin") == E_UNSAFE)
    os.mkfifo(os.path.join(d, "fifo"), 0o600)
    check("refusal: FIFO is not a regular file", status("read", d, "fifo", 100) == -errno.EINVAL)
    check("refusal: directory is not a regular file", status("read", d, "realdir", 100) == -errno.EINVAL)
    write_private(os.path.join(d, "taken.bin"), b"old")
    check("refusal: pre-existing destination", status("write", d, ".stage-taken", "taken.bin", data=b"new") == -errno.EEXIST)
    check("refusal: destination keeps old bytes", open(os.path.join(d, "taken.bin"), "rb").read() == b"old")
    check("refusal: refused publication leaves no staging name", not os.path.lexists(os.path.join(d, ".stage-taken")))
    write_private(os.path.join(d, ".stage-busy"), b"other")
    check("refusal: pre-existing staging name", status("write", d, ".stage-busy", "fresh.bin", data=b"new") == -errno.EEXIST)
    check("refusal: foreign staging file untouched", open(os.path.join(d, ".stage-busy"), "rb").read() == b"other")
    check("refusal: nothing published", not os.path.lexists(os.path.join(d, "fresh.bin")))
    for bad in ("a/b", "..", ".", "", "CON", "lpt1.txt", "x.", "x ", "a:b", "a*b", "a\\b", "caf\u00e9"):
        check("refusal: non-portable name", status("write", d, ".s", bad, data=b"x") == E_INVALID, repr(bad))
        check("refusal: non-portable name (read)", status("read", d, bad, 10) == E_INVALID, repr(bad))
    for bad in ("relative/path", d + "/", d + "//x", d + "/./x", d + "/../x", ""):
        check("refusal: inexact directory spelling", status("opendir", bad) == E_INVALID, bad)
    check("refusal: missing name", status("read", d, "absent.bin", 10) == -errno.ENOENT)
    # Gaps of the host runtime (NOTES.md G1): a group-writable directory still opens.
    loose = os.path.join(d, "loose")
    os.mkdir(loose)
    os.chmod(loose, 0o775)
    CHECKS["known gap G1: a 0775 directory opens (host cannot observe directory mode)"] = int(status("opendir", loose) == 0)
    check("mkdir: create_dir creates a 0700 child", status("mkdir", d, "child") == 0 and stat.S_IMODE(os.lstat(os.path.join(d, "child")).st_mode) == 0o700)
    check("mkdir: refuses an existing name", status("mkdir", d, "child") == -errno.EEXIST)
    listed = drive("list", d)[0]
    names = set(listed[1].decode().split("\n")) - {""}
    check("list: next_entry returns every portable name", {"target.bin", "realdir", "taken.bin", "child"} <= names, str(sorted(names)))


def reconciliation(d):
    stage, name = os.path.join(d, ".rc-stage"), os.path.join(d, "rc.bin")
    check("reconcile: nothing staged", status("reconcile", d, ".rc-stage", "rc.bin") == 0)
    write_private(stage, b"payload")
    check("reconcile: staged only (unpublished)", status("reconcile", d, ".rc-stage", "rc.bin") == 1)
    os.link(stage, name)
    check("reconcile: crash between link and unlink is completed", status("reconcile", d, ".rc-stage", "rc.bin") == 2)
    check("reconcile: staging name removed", not os.path.lexists(stage) and os.lstat(name).st_nlink == 1)
    write_private(stage, b"different")
    check("reconcile: two different objects are refused", status("reconcile", d, ".rc-stage", "rc.bin") == E_UNSAFE)
    check("remove: remove_private removes a single-link file", status("remove", d, ".rc-stage") == 0 and not os.path.lexists(stage))


def locks(d):
    a = subprocess.Popen([str(BINARY), "lock", d, "writer.lock"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    first = a.stderr.read(8)
    check("lock: first holder acquires", first == struct.pack(">Q", 0))
    check("lock: second holder refused while held", status("lock", d, "writer.lock") in (-errno.EWOULDBLOCK, -errno.EAGAIN))
    a.stdin.close()
    out = a.stdout.read()
    a.wait(timeout=60)
    check("lock: first holder releases", records(out)[0][0] == 0)
    b = subprocess.Popen([str(BINARY), "lock", d, "writer.lock"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    check("lock: acquirable after release", b.stderr.read(8) == struct.pack(">Q", 0))
    b.stdin.close()
    b.wait(timeout=60)
    st = os.lstat(os.path.join(d, "writer.lock"))
    check("lock: lock file is a private regular file", stat.S_ISREG(st.st_mode) and stat.S_IMODE(st.st_mode) == 0o600)


def torn_journal(d):
    size = 37
    check("journal: writer appends five records", status("jwrite", d, "seg-1", 5, size) == 0)
    full = open(os.path.join(d, "seg-1"), "rb").read()
    ref = reference_recover(full)
    check("journal: reference reads five records", ref is not None and len(ref[3]) == 5 and ref[4] == len(full))
    for i, rec in enumerate(ref[3]):
        check("journal: record payloads", rec == payload(i, size))
    rc, f, prefix = jrecover(d, "seg-1")
    check("journal: Makoto recovers five records", rc == 0 and f["records"] == 5 and f["valid_end"] == len(full)
          and f["crc"] == zlib.crc32(full) and prefix == full)
    last_start = len(full) - (8 + size)
    count = 0
    for t in range(0, len(full)):
        name = f"torn-{t}"
        write_private(os.path.join(d, name), full[:t])
        rc, f, prefix = jrecover(d, name)
        want = reference_recover(full[:t])
        if want is None:
            check("torn header: no header, no records", rc == 0 and f["valid"] == 0 and f["records"] == 0 and f["valid_end"] == 0, f"t={t}")
        else:
            check("torn journal: matches the reference reader", rc == 0 and f["records"] == len(want[3]) and f["valid_end"] == want[4]
                  and prefix == full[:want[4]], f"t={t} {f}")
            if t >= last_start:
                check("torn last record: four records survive", f["records"] == 4 and f["valid_end"] == last_start, f"t={t}")
        os.unlink(os.path.join(d, name))
        count += 1
    CHECKS["torn journal: truncation offsets tried"] = count
    for k in range(last_start, len(full)):
        bad = bytearray(full)
        bad[k] ^= 0x01
        write_private(os.path.join(d, "flip"), bytes(bad))
        rc, f, _ = jrecover(d, "flip")
        check("corrupt last record: stops before it", rc == 0 and f["records"] == 4 and f["valid_end"] == last_start, f"k={k}")
        os.unlink(os.path.join(d, "flip"))
    for zeros in (1, 7, 8, 9, 4096):
        write_private(os.path.join(d, "zeros"), full + bytes(zeros))
        rc, f, _ = jrecover(d, "zeros")
        check("zero-filled tail: ignored", rc == 0 and f["records"] == 5 and f["valid_end"] == len(full) and f["size"] == len(full) + zeros)
        os.unlink(os.path.join(d, "zeros"))
    # Continuation after a torn tail: the successor binds the valid prefix of its predecessor.
    write_private(os.path.join(d, "seg-a"), full[:last_start + 11])
    check("journal: continuation segment written", status("jcont", d, "seg-a", "seg-b", 3, size) == 0)
    rc, f, prefix = jrecover(d, "seg-b")
    check("journal: continuation binds predecessor", rc == 0 and f["sequence"] == 2 and f["previous_end"] == last_start
          and f["previous_crc"] == zlib.crc32(full[:last_start]) and f["records"] == 3, str(f))
    nxt = reference_recover(prefix)
    check("journal: continuation records carry on the numbering", [r for r in nxt[3]] == [payload(i, size) for i in (4, 5, 6)])
    check("journal: existing segment name refused", status("jwrite", d, "seg-b", 1, size) == -errno.EEXIST)


def kill_after(proc, delay):
    time.sleep(delay)
    try:
        proc.send_signal(signal.SIGKILL)
    except ProcessLookupError:
        pass


def crash_journal(d, trials, rng):
    size = 64
    for t in range(trials):
        name = f"crash-j-{t}"
        p = subprocess.Popen([str(BINARY), "jwrite", d, name, "1000000", str(size)], stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
        threading.Thread(target=kill_after, args=(p, rng.uniform(0.0, 0.4)), daemon=True).start()
        acks = p.stderr.read()
        p.wait()
        acked = len(acks) // 8
        check("crash journal: acknowledgements are consecutive", all(struct.unpack(">Q", acks[8 * i:8 * i + 8])[0] == i for i in range(acked)))
        path = os.path.join(d, name)
        if not os.path.exists(path):
            check("crash journal: no file only before the first acknowledgement", acked == 0)
            continue
        rc, f, prefix = jrecover(d, name)
        check("crash journal: recovery succeeds", rc == 0, str(rc))
        if f["valid"] == 0:
            check("crash journal: torn header only before any record", acked == 0)
            continue
        check("crash journal: every acknowledged record survives", f["records"] >= acked, f"{f['records']} < {acked}")
        check("crash journal: at most one unacknowledged record", f["records"] <= acked + 1, f"{f['records']} > {acked}+1")
        ref = reference_recover(prefix)
        check("crash journal: recovered records are exactly the written ones", ref[3] == [payload(i, size) for i in range(f["records"])])
        CHECKS.setdefault("crash journal: records recovered in total", 0)
        CHECKS["crash journal: records recovered in total"] += f["records"]


def crash_publish(d, trials, rng):
    for t in range(trials):
        sub = os.path.join(d, f"pub-{t}")
        os.mkdir(sub, 0o700)
        size = rng.choice((0, 1, 513, 70000))
        stop = threading.Event()
        seen = {"complete": 0, "absent": 0, "two-links": 0}
        mixed = []

        def reader():
            while not stop.is_set():
                v = rng.randrange(0, 400)
                p = os.path.join(sub, f"f{v}")
                try:
                    fd = os.open(p, os.O_RDONLY | os.O_NOFOLLOW)
                except FileNotFoundError:
                    seen["absent"] += 1
                    continue
                try:
                    st = os.fstat(fd)
                    data = b""
                    while True:
                        chunk = os.read(fd, 1 << 20)
                        if not chunk:
                            break
                        data += chunk
                finally:
                    os.close(fd)
                if st.st_nlink != 1:
                    seen["two-links"] += 1  # between link and unlink: single-link readers refuse it
                    continue
                if data != content(v, size):
                    mixed.append(f"f{v}: {len(data)} bytes")
                    continue
                seen["complete"] += 1

        th = threading.Thread(target=reader, daemon=True)
        th.start()
        p = subprocess.Popen([str(BINARY), "writeloop", sub, "400", str(size)], stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
        threading.Thread(target=kill_after, args=(p, rng.uniform(0.0, 0.5)), daemon=True).start()
        acks = p.stderr.read()
        p.wait()
        stop.set()
        th.join()
        check("crash publish: the concurrent reader never saw a partial file", not mixed, str(mixed[:3]))
        acked = len(acks) // 8
        names = set(os.listdir(sub))
        published = sorted(int(n[1:]) for n in names if n.startswith("f"))
        staged = sorted(int(n[1:]) for n in names if n.startswith("s"))
        check("crash publish: every acknowledged version is published", all(f"f{v}" in names for v in range(acked)))
        check("crash publish: nothing beyond the in-flight version", all(v <= acked for v in published + staged), f"{published[-3:]} {staged} acked={acked}")
        check("crash publish: at most one staging name remains", len(staged) <= 1, str(staged))
        if staged:
            v = staged[0]
            r = status("reconcile", sub, f"s{v}", f"f{v}")
            check("crash publish: reconcile resolves the in-flight version", r in (1, 2), str(r))
            if r == 1:
                check("crash publish: unpublished staging removable", status("remove", sub, f"s{v}") == 0)
        for v in sorted(int(n[1:]) for n in os.listdir(sub) if n.startswith("f")):
            got = drive("read", sub, f"f{v}", size)
            check("crash publish: every published name reads the complete new bytes", got[0] == (size, content(v, size)), f"f{v} {got[0][0]}")
        for k, n in seen.items():
            key = f"crash publish: concurrent reader observations ({k})"
            CHECKS[key] = CHECKS.get(key, 0) + n


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--kamotsu", required=True, type=Path)
    ap.add_argument("--trials", type=int, default=40)
    ap.add_argument("--seed", type=int, default=20261218)
    ap.add_argument("--no-build", action="store_true")
    args = ap.parse_args()
    random.seed(args.seed)
    rng = random.Random(args.seed + 1)
    if not args.no_build:
        b = subprocess.run([str(args.kamotsu), "build"], cwd=HERE, capture_output=True, text=True)
        if b.returncode != 0:
            print(b.stdout[-4000:], b.stderr[-4000:])
            raise SystemExit("driver build failed")
    old_umask = os.umask(0o077)
    root = os.path.realpath(tempfile.mkdtemp(prefix="iroha-fs-conformance-"))
    try:
        os.chmod(root, 0o700)
        for step in (round_trips, refusals, reconciliation, locks, torn_journal):
            sub = os.path.join(root, step.__name__)
            os.mkdir(sub, 0o700)
            step(sub)
            print(f"{step.__name__}: ok", flush=True)
        crash = os.path.join(root, "crash")
        os.mkdir(crash, 0o700)
        crash_journal(crash, args.trials, rng)
        print("crash_journal: ok", flush=True)
        crash_publish(crash, args.trials, rng)
        print("crash_publish: ok", flush=True)
    finally:
        shutil.rmtree(root, ignore_errors=True)
        os.umask(old_umask)
    for k in sorted(CHECKS):
        print(f"  {CHECKS[k]:7d}  {k}")
    counters = ("observations", "in total", "offsets tried")
    asserted = sum(v for k, v in CHECKS.items() if not k.startswith("known gap") and not any(c in k for c in counters))
    print(f"all {asserted} checks passed (counters and known gaps excluded)")


if __name__ == "__main__":
    main()
