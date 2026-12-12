"""Test a released Echo server with finite connection limits on loopback."""

from contextlib import contextmanager
import os
from pathlib import Path
import socket
import subprocess
import time


@contextmanager
def server(binary, limit, env):
    with socket.socket() as reservation:
        reservation.bind(("127.0.0.1", 0))
        address = reservation.getsockname()
    process = subprocess.Popen(
        [binary], cwd=binary.parent,
        env={**env, "ECHO_LIMIT": str(limit), "ECHO_PORT": str(address[1])},
        stdin=subprocess.DEVNULL,
    )

    def connect():
        deadline = time.monotonic() + 10
        while True:
            if process.poll() is not None:
                raise RuntimeError(f"server exited before accept ({process.returncode})")
            try:
                return socket.create_connection(address, timeout=10)
            except ConnectionRefusedError:
                if time.monotonic() >= deadline:
                    raise
                time.sleep(0.05)

    try:
        yield connect
        if process.wait(timeout=10) != 0:
            raise RuntimeError(f"server exited with status {process.returncode}")
    finally:
        if process.poll() is None:
            process.kill()
            process.wait()


def expect(stream, expected):
    stream.shutdown(socket.SHUT_WR)
    received = bytearray()
    while chunk := stream.recv(3):
        received.extend(chunk)
        if not expected.startswith(received):
            raise RuntimeError(f"unexpected bytes from server {received!r}")
    if received != expected:
        raise RuntimeError(f"incomplete response {received!r}, expected {expected!r}")


def exercise(binary, env):
    binary = binary.resolve()
    for fragments, expected in [
        ([b"on", b"e\ntwo\nthr"], b"one\ntwo\n"),
        ([b"\n", b"\n"], b"\n\n"),
        ([b"unfinished"], b""),
        ([b"x\n" * 43, b"ab", b"c\ntrailing"], b"x\n" * 43 + b"abc\n"),
    ]:
        with server(binary, 1, env) as connect, connect() as stream:
            for fragment in fragments:
                stream.sendall(fragment)
            expect(stream, expected)
    # Finish the second connection while the first still has an open frame.
    # Early shutdown and serializing accept behind a join both fail this case.
    with server(binary, 2, env) as connect, connect() as first, connect() as second:
        first.sendall(b"fir")
        second.sendall(b"second\n")
        expect(second, b"second\n")
        first.sendall(b"st\n")
        expect(first, b"first\n")
    print("Echo passed four single-client runs and one overlapping two-client run.", flush=True)


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    exercise(parser.parse_args().binary, os.environ)
