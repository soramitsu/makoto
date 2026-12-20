#!/opt/homebrew/bin/python3.12
"""Descriptor accounting of the tokio TLS server path (tcp.tls_server over host_net.c)
under failed handshakes, using the library's prebuilt conformance binary in server mode.

  python3.12 fd_server.py PKI_DIR [N] [BINARY]

The server accepts N + 3 connections one after another. N connections send plaintext
garbage (handshake fails at once), 2 connect and stay silent until the server's 10 s
handshake deadline, and the last one is a valid mutual-TLS client so the server exits.
Open descriptors of the server process (lsof) are compared before and after.
"""

import os
import socket
import subprocess
import sys
import time

PKI = sys.argv[1]
N = int(sys.argv[2]) if len(sys.argv) > 2 else 10000
BIN = sys.argv[3] if len(sys.argv) > 3 else (
    "/Users/takemiyamakoto/soramitsudev/makoto/libraries/tokio/conformance/tls/target/debug/"
    "tokio_tls_conformance")


def fds(pid):
    out = subprocess.run(["lsof", "-n", "-P", "-p", str(pid)], capture_output=True, text=True).stdout
    rows = [l for l in out.splitlines()[1:] if l.split()[3][:1].isdigit()]
    return len(rows), [l for l in rows if "TCP" in l or "IPv" in l]


def main():
    j = lambda n: os.path.join(PKI, n)
    proc = subprocess.Popen([BIN, "server", "0", j("good.pem"), j("good.key"), j("ca.pem"), "none",
                             str(N + 3 - 0)], stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    port = int(proc.stdout.readline().split()[1])
    time.sleep(0.5)
    before, socks0 = fds(proc.pid)
    print(f"server pid {proc.pid} port {port}: {before} descriptors before")
    t0 = time.time()
    resets = 0
    i = 0
    while i < N:
        try:
            c = socket.create_connection(("127.0.0.1", port))
        except OSError as e:
            resets += 1
            if proc.poll() is not None:
                print(f"server exited with {proc.returncode} at iteration {i}")
                print(proc.stdout.read().decode("latin-1")[-2000:])
                return 2
            time.sleep(0.05)
            continue
        i += 1
        try:
            c.sendall(b"GET / HTTP/1.1\r\nHost: x\r\n\r\n")
            c.settimeout(10)
            c.recv(100)
        except OSError:
            resets += 1
        c.close()
        if i % 2000 == 0:
            n_now, _ = fds(proc.pid)
            print(f"  after {i}: {n_now} descriptors", flush=True)
    print(f"{N} garbage handshakes in {time.time() - t0:.1f}s ({resets} connects refused or reset, retried as failures)")
    silent = [socket.create_connection(("127.0.0.1", port)) for _ in range(2)]
    time.sleep(22)  # two 10 s handshake deadlines, served one after another
    mid, socks1 = fds(proc.pid)
    print(f"after garbage and 2 timed-out handshakes: {mid} descriptors")
    for s in silent:
        s.close()
    ok = subprocess.run(["/opt/homebrew/bin/openssl", "s_client", "-connect", f"127.0.0.1:{port}",
                         "-tls1_3", "-CAfile", j("ca.pem"), "-cert", j("client.pem"), "-key",
                         j("client.key"), "-servername", "localhost", "-quiet"],
                        input=b"hello\n", capture_output=True, timeout=60)
    out, _ = proc.communicate(timeout=120)
    tail = out.decode("latin-1").strip().splitlines()[-1:]
    print("server:", tail)
    leaked = mid - before
    for l in socks1:
        if l not in socks0:
            print("  extra:", l)
    print(f"descriptor delta {leaked}")
    return 1 if leaked > 0 else 0


if __name__ == "__main__":
    sys.exit(main())
