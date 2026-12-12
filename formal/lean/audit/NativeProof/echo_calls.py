"""Bind observed socket calls to signed echo C and runtime sources on Apple ARM64.

Only the generated translation unit sees the four observer names. The original
executable and the separately instrumented server both run the same two peers.
"""
import argparse
import os
from pathlib import Path
import socket
import subprocess
import sys
import tempfile

import cross_profile
import echo_host as host
from receipt_identity import tagged


def compile_server(work, c_source, manifest):
    if tagged("generated-c", c_source) != manifest["codegen"]["generated_c"]:
        raise ValueError("generated C differs from the verified release")
    names = {
        "context-switch-arm64/1": ["rt_switch_arm64.S"],
        "host-runtime/2": ["rt_abi.h", "rt_internal.h", "host_io.c", "host_net.c", "host_crypto.c"],
        "scheduler/1": ["rt_sched.c"],
    }
    components = []
    for component, files in names.items():
        text = f"makoto.runtime-component.v1\n{component}\n"
        for name in files:
            raw = (host.SRC / name).read_bytes()
            (work / name).write_bytes(raw)
            text += f"{name} {tagged('tool', raw)}\n"
        components.append({"id": component, "digest": tagged("tool", text.encode())})
    if components != manifest["runtime"]["components"]:
        raise ValueError("expected exactly the verified Apple ARM64 runtime components")
    (work / "echo.c").write_bytes(c_source)
    cc = ["cc", "-std=c11", "-O2", "-pthread", "-I."]
    flags = [f"-Dmk_os_{fn}=observed_{fn}" for fn in ("accept", "net_close", "recv", "send")]
    subprocess.run([*cc, *flags, "-c", "echo.c"], check=True, cwd=work)
    subprocess.run([*cc, "echo.o", Path(__file__).with_suffix(".c").resolve(), "host_net.c",
                    "host_io.c", "rt_sched.c", "rt_switch_arm64.S", "-o", "observed"],
                   check=True, cwd=work)
    return work / "observed"


def peers(binary):
    from echo_clients import server

    def finish(peer):
        peer.shutdown(socket.SHUT_WR)
        return b"".join(iter(lambda: peer.recv(3), b""))

    with server(binary, 2, os.environ) as connect, connect() as one, connect() as two:
        one.sendall(b"a")
        two.sendall(b"\n\0\xff\n!")
        second = finish(two)
        one.sendall(b"\nb\nz")
        first = finish(one)
    return [(b"a\nb\nz", first), (b"\n\0\xff\n!", second)]


def traces(records, streams):
    listener = None
    calls, closed = {}, set()
    for line in records:
        kind, handle, start, n, result, buf = line.split(" ")
        h, start, n, rc = map(int, (handle, start, n, result))
        if h <= 0 or h in closed:
            raise ValueError("operation after close or invalid handle")
        if kind == "A":
            if listener is None:
                listener = h
            if h != listener or rc <= 0 or rc == h or rc in calls:
                raise ValueError("invalid accepted handle")
            calls[rc] = []
        elif kind == "C":
            if rc != 0 or (h != listener and h not in calls):
                raise ValueError("unexpected close")
            closed.add(h)
        elif kind in ("R", "S") and h in calls:
            calls[h].append(host.Call(h, kind == "S", bytes.fromhex(buf), start, n, rc))
        else:
            raise ValueError("unexpected transfer")
    if closed != {listener, *calls} or len(calls) != len(streams):
        raise ValueError("incomplete connection lifetime")
    for (h, events), (data, output) in zip(calls.items(), streams, strict=True):
        if not events or events[-1].sending or events[-1].returned != 0:
            raise ValueError("missing EOF")
        yield h, events[:-1], events[-1], data, output


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("package", "verifier", "ofuda", "policy", "reviews", "generated-c"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    manifest, digest = cross_profile.verified(args.package, args.verifier, args.ofuda,
                                              "makoto-linear", policy=args.policy, reviews=args.reviews)
    print(f"Signed verification accepted {digest}", flush=True)
    sys.path.insert(0, str(host.SRC.parents[2] / "scripts"))
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        instrumented = compile_server(work, args.generated_c.read_bytes(), manifest)
        streams = peers(args.ofuda.resolve().with_suffix(""))
        if streams != peers(instrumented):
            raise ValueError("the released and instrumented servers produced different bytes")
        source = ["import audit.NativeProof.EchoHost", "open NativeProof.EchoTrace",
                  "set_option maxRecDepth 32768", "set_option maxHeartbeats 6000000"]
        records = (work / "calls").read_text().splitlines()
        for trace in traces(records, streams):
            print("Observed transfers:", [(c.sending, c.start, c.requested, c.returned)
                                          for c in [*trace[1], trace[2]]], flush=True)
            source.extend(host.examples(trace))
        script = work / "ObservedCalls.lean"
        script.write_text("\n".join(source) + "\n")
        subprocess.run(["lean", "-s65536", script], check=True)
        print("Two overlapping TCP peers proved through EOF, 18 altered observations refused.")


if __name__ == "__main__":
    main()
