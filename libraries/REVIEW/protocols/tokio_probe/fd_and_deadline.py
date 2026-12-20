#!/opt/homebrew/bin/python3.12
"""Descriptor accounting and deadline adherence of libraries/tokio (socket.mkt over
host_net.c), driven through target/debug/tokio_review_probe.

  python3.12 fd_and_deadline.py [N] [PARTS]  # N = 10000; PARTS from connects,accepts,tlsfail,deadlines
  (each failed TLS handshake costs ~0.3 s on the loaded Mac: run tlsfail with N <= 1500 per
  invocation to stay under the 10-minute limit for background jobs)

Leak part: the probe prints "ready", sleeps 3 s, loops N times, prints "done ...",
sleeps 5 s. Descriptors of the probe process are counted with lsof at "ready" and at
"done"; a growth of more than 2 is a leak.

Deadline part: one call with a 2,000 ms deadline against a peer that never completes
it; elapsed time over 2,000 + SLACK ms is an overrun.
"""
import os
import signal
import socket
import subprocess
import sys
import threading
import time

HERE = os.path.dirname(os.path.abspath(__file__))
PROBE = os.path.join(HERE, "target", "debug", "tokio_review_probe")
N = int(sys.argv[1]) if len(sys.argv) > 1 else 10000
DEADLINE = 2000
SLACK = 1500  # the Mac is saturated; scheduler delay alone can be ~1 s


def fds_stopped(pid):
    """Count with the process stopped (SIGSTOP), so its pause cannot run out while lsof,
    which takes seconds on the loaded Mac, is still reading."""
    os.kill(pid, signal.SIGSTOP)
    try:
        return fds(pid)
    finally:
        os.kill(pid, signal.SIGCONT)


def fds(pid):
    for _ in range(3):
        out = subprocess.run(["lsof", "-n", "-P", "-p", str(pid)], capture_output=True, text=True).stdout
        rows = [l for l in out.splitlines()[1:] if len(l.split()) > 3 and l.split()[3][:1].isdigit()]
        if rows:
            return len(rows), [l for l in rows if "TCP" in l or "IPv" in l]
        time.sleep(0.5)
    return -1, []


def closed_port():
    s = socket.socket()
    s.bind(("127.0.0.1", 0))
    p = s.getsockname()[1]
    s.close()
    return p


def leak_run(args, label):
    proc = subprocess.Popen([PROBE] + args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    line = proc.stdout.readline().decode().strip()
    if line != "ready":
        print(f"{label}: unexpected first line {line!r}")
        proc.kill()
        return False
    before, _ = fds_stopped(proc.pid)
    t0 = time.time()
    done = proc.stdout.readline().decode().strip()
    after, socks = fds_stopped(proc.pid)
    rest = proc.communicate(timeout=60)[0].decode()
    grew = after - before
    verdict = "LEAK" if grew > 2 else "ok"
    if before < 0 or after < 0:
        verdict, grew = "NOLSOF", 0
    print(f"{verdict:5} {label}: {done!r} in {time.time() - t0:.1f}s; descriptors {before} -> {after}"
          f" (exit {proc.returncode})")
    if grew > 2:
        for s in socks[:5]:
            print("      ", s)
    return grew <= 2


class GarbageServer:
    """Accepts and answers every connection with a plaintext line, then closes."""

    def __init__(self):
        self.l = socket.socket()
        self.l.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        self.l.bind(("127.0.0.1", 0))
        self.l.listen(512)
        self.port = self.l.getsockname()[1]
        self.stop = False
        threading.Thread(target=self.run, daemon=True).start()

    def run(self):
        while not self.stop:
            try:
                c, _ = self.l.accept()
            except OSError:
                return
            try:
                c.sendall(b"HTTP/1.1 400 Bad Request\r\n\r\n")
            except OSError:
                pass
            c.close()


def leaks(parts):
    ok = True
    if "connects" in parts:
        ok &= leak_run(["connects", str(N), str(closed_port())], f"{N} refused connects")
    if "accepts" in parts:
        ok &= leak_run(["accepts", str(N)], f"{N} accepts with an expired deadline")
    if "tlsfail" in parts:
        g = GarbageServer()
        ok &= leak_run(["tlsfail", str(N), str(g.port)], f"{N} failed TLS client handshakes")
        g.stop = True
        g.l.close()
    return ok


def timed(kind, port, label, max_ms=DEADLINE + SLACK):
    t0 = time.time()
    try:
        out = subprocess.run([PROBE, "timing", kind, str(port), str(DEADLINE)], capture_output=True,
                             timeout=120).stdout.decode().strip()
    except subprocess.TimeoutExpired:
        print(f"OVERRUN {label}: probe still running after 120 s")
        return False
    wall = (time.time() - t0) * 1000
    try:
        ms = int(out.split("elapsed_ms ")[1].split()[0])
    except (IndexError, ValueError):
        ms = -1
    verdict = "ok" if 0 <= ms <= max_ms else "OVERRUN"
    print(f"{verdict:7} {label}: {out!r} (process wall {wall:.0f} ms, deadline {DEADLINE} ms)")
    return verdict == "ok"


def listener(backlog=16):
    l = socket.socket()
    l.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
    l.bind(("127.0.0.1", 0))
    l.listen(backlog)
    return l


def accept_and(l, fn):
    def run():
        try:
            c, _ = l.accept()
        except OSError:
            return
        try:
            fn(c)
        except OSError:
            pass
        finally:
            try:
                c.close()
            except OSError:
                pass
    t = threading.Thread(target=run, daemon=True)
    t.start()
    return t


def drip(data, gap):
    def fn(c):
        for b in data:
            c.sendall(bytes([b]))
            time.sleep(gap)
    return fn


def deadlines():
    ok = True
    # connect: listener with a full accept queue drops SYNs, so connect hangs.
    l = listener(1)
    fill = []
    for _ in range(8):
        s = socket.socket()
        s.setblocking(False)
        try:
            s.connect(("127.0.0.1", l.getsockname()[1]))
        except BlockingIOError:
            pass
        fill.append(s)
    time.sleep(0.5)
    ok &= timed("connect", l.getsockname()[1], "connect to a listener with a full accept queue")
    for s in fill:
        s.close()
    l.close()

    l = listener()
    accept_and(l, lambda c: time.sleep(8))
    ok &= timed("read", l.getsockname()[1], "read from a silent peer")
    l.close()

    l = listener()
    accept_and(l, drip(b"x" * 64, 0.25))
    ok &= timed("readexact", l.getsockname()[1], "read_exact(4096) from a peer dripping 1 byte / 250 ms")
    l.close()

    l = listener()
    accept_and(l, lambda c: time.sleep(10))
    ok &= timed("write", l.getsockname()[1], "write_all(16 MiB) to a peer that never reads")
    l.close()

    l = listener()
    accept_and(l, lambda c: time.sleep(8))
    ok &= timed("tls", l.getsockname()[1], "TLS client handshake with a silent server")
    l.close()

    # A TLS record header announcing 16 KiB, then one byte every 250 ms.
    l = listener()
    accept_and(l, drip(bytes([0x16, 0x03, 0x03, 0x40, 0x00]) + b"\x02" * 64, 0.25))
    ok &= timed("tls", l.getsockname()[1], "TLS client handshake with a server dripping 1 byte / 250 ms")
    l.close()
    return ok


def main():
    if not os.path.exists(PROBE):
        print("build first: XDG_CACHE_HOME=target/xdg-cache $K --package . build")
        return 2
    parts = sys.argv[2].split(",") if len(sys.argv) > 2 else ["connects", "accepts", "tlsfail", "deadlines"]
    a = leaks(parts)
    b = deadlines() if "deadlines" in parts else True
    print("leaks:", "none" if a else "FOUND", "| deadlines:", "kept" if b else "OVERRUN")
    return 0 if a and b else 1


if __name__ == "__main__":
    sys.exit(main())
