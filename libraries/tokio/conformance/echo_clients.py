#!/opt/homebrew/bin/python3.12
"""Drive the echo conformance binary with 64 concurrent loopback clients.

usage: echo_clients.py PATH_TO_ECHO_BINARY [WAVES]

Each wave starts 64 clients at once (a barrier). Every client sends a
random payload (1 byte to 256 KiB, random chunking, sent from a separate
thread while it reads), checks that the echoed bytes are identical, half-
closes and expects end of stream. The server serves exactly 64 * WAVES
connections and then reports the bytes it echoed, which must equal the
total sent.
"""
import os
import random
import socket
import subprocess
import sys
import threading

CLIENTS = 64


def client(port, seed, barrier, results, index):
    rng = random.Random(seed)
    size = rng.choice([1, 2, 7, 100, 4096, 16384, 65536, 262144, rng.randint(1, 262144)])
    payload = rng.randbytes(size)
    barrier.wait()
    try:
        s = socket.create_connection(("127.0.0.1", port), timeout=30)
        s.settimeout(30)
        def writer():
            at = 0
            while at < len(payload):
                step = rng.randint(1, 20000)
                s.sendall(payload[at:at + step])
                at += step
            s.shutdown(socket.SHUT_WR)
        t = threading.Thread(target=writer)
        t.start()
        got = bytearray()
        while True:
            chunk = s.recv(65536)
            if not chunk:
                break
            got += chunk
        t.join()
        s.close()
        results[index] = (len(payload), bytes(got) == payload, len(got))
    except Exception as e:  # recorded as a failure
        results[index] = (len(payload), False, repr(e))


def main():
    binary = sys.argv[1]
    waves = int(sys.argv[2]) if len(sys.argv) > 2 else 3
    proc = subprocess.Popen([binary, str(CLIENTS * waves), "0"], stdout=subprocess.PIPE, text=True)
    line = proc.stdout.readline().strip()
    assert line.startswith("port "), line
    port = int(line.split()[1])
    total = 0
    bad = 0
    for wave in range(waves):
        barrier = threading.Barrier(CLIENTS)
        results = [None] * CLIENTS
        threads = [threading.Thread(target=client, args=(port, wave * 1000 + i, barrier, results, i))
                   for i in range(CLIENTS)]
        for t in threads:
            t.start()
        for t in threads:
            t.join()
        for r in results:
            total += r[0]
            if not r[1]:
                bad += 1
                print("client failure", r)
        print(f"wave {wave}: {CLIENTS} concurrent clients, {sum(r[0] for r in results)} bytes, "
              f"{sum(1 for r in results if r[1])} identical echoes")
    out, _ = proc.communicate(timeout=120)
    print("server:", out.strip())
    print("server exit status", proc.returncode)
    fields = out.split()
    served = int(fields[fields.index("served") + 1])
    echoed = int(fields[fields.index("bytes") + 1])
    failures = int(fields[fields.index("failures") + 1])
    ok = (bad == 0 and proc.returncode == 0 and served == CLIENTS * waves
          and echoed == total and failures == 0)
    print(f"clients sent {total} bytes; server echoed {echoed}; client failures {bad}")
    print("PASS" if ok else "FAIL")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
