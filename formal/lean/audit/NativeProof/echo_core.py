"""Observe a single validated echo connection over the production C network ABI.

Run from formal/lean after building EchoHost. Optionally compare the peer
output of an independently verified executable from the same package.
Only the Core operations reached by this handler and its callees are
interpreted. The connection is already accepted, its counters are isolated,
and it has exclusive access to the statistics throughout the callback. The
actual scheduler and the emitted binary's internal calls are not modeled.
"""
import argparse
import ctypes as ct
import json
import operator
import os
from pathlib import Path
import socket
import subprocess
import sys
import tempfile

import echo_host as host
import receipt_identity as identity

MAX = (1 << 64) - 1
ROOT = Path(__file__).resolve().parents[4]
OPS = {"Add": operator.add, "Sub": operator.sub, "Eq": operator.eq, "Ne": operator.ne,
       "Lt": operator.lt, "Le": operator.le, "Gt": operator.gt}
HANDLER = ("main", "serve_connection")
CALLBACK = ("main", "serve_connection::{closure#0}")
INIT = ("echo", "empty_stats")
FUNCTIONS = {HANDLER, CALLBACK, INIT, ("echo", "record"), ("main", "send_all"),
             ("main", "shift"), ("lines", "frame")}


def require(ok):
    if not ok:
        raise ValueError("unexpected echo Core instruction, value or host observation")


def tagged(obj):
    (item,) = obj.items()
    return item


def name(fn):
    return fn["name"]["module"], fn["name"]["name"]


class Break(Exception):
    pass


class Return(Exception):
    pass


class Connection:
    def __init__(self, program, rt, handle):
        self.fns = program["fns"]
        self.rt, self.handle = rt, handle
        self.calls = []
        self.closed = False
        self.budget = 50000
        self.served = 0
        self.woken = False
        init, = [f for f in self.fns if name(f) == INIT]
        self.stats = self.run(init, [])

    def transfer(self, sending, handle, buf, start, size, deadline):
        require(not self.closed and handle == self.handle and deadline == MAX)
        require(isinstance(buf, bytearray) and 0 <= start < start + size <= len(buf))
        raw = (ct.c_ubyte * len(buf)).from_buffer(buf)
        before = bytes(buf)
        fn = self.rt.mk_os_send if sending else self.rt.mk_os_recv
        # The peer queues all its bytes and half-closes before execution.
        n = host.checked(fn(handle, raw, len(buf), start, size, deadline))
        require(n <= size)
        if sending:
            require(n > 0 and before == buf)
        else:
            require(before[:start] == buf[:start] and before[start+n:] == buf[start+n:])
        self.calls.append(host.Call(handle, sending, before if sending else bytes(buf), start, size, n))
        return n

    def run(self, fn, args):
        intrinsic = fn["intrinsic"]
        if intrinsic == {"Host": "Recv"} or intrinsic == {"Host": "Send"}:
            return self.transfer(intrinsic["Host"] == "Send", *args)
        if intrinsic == {"Host": "NetClose"}:
            require(args == [self.handle] and not self.closed)
            self.closed = True
            return host.checked(self.rt.mk_os_net_close(self.handle))
        if intrinsic == {"Sync": "AtomicFetchAddWrap"}:
            require(args == ["served", 1] and self.served == 0 and self.closed)
            self.served += 1
            return 0
        if intrinsic == {"Sync": "TaskUnpark"}:
            require(args == [1] and self.served == 1 and not self.woken)
            self.woken = True
            return None
        require(intrinsic is None and name(fn) in FUNCTIONS)
        frame = {p["local"]: a for p, a in zip(fn["params"], args, strict=True)}

        def get(place):
            value = frame[place["local"]]
            for proj in place["proj"]:
                if proj == "Deref":
                    require(value in ("served", "stats"))
                elif "Index" in proj:
                    value = value[frame[proj["Index"]]]
                elif "Field" in proj:
                    value = value[proj["Field"]]
                else:
                    a, b = proj["Range"]
                    require(0 <= frame[a] <= frame[b] <= len(value))
                    value = value[frame[a]:frame[b]]
            return value

        def operand(arg):
            kind, x = tagged(arg)
            if kind == "Copy":
                return frame[x]
            if kind == "Move":
                return frame.pop(x)
            require(kind == "Const")
            if "Bool" in x:
                return x["Bool"]
            return int(x["Int"]["value"])

        def expr(rv):
            kind, x = tagged(rv)
            if kind in ("Use", "Coerce"):
                return operand(x)
            if kind == "Struct":
                return [operand(item) for item in x["fields"]]
            if kind == "Load":
                return get(x)
            if kind == "Len":
                return len(get(x))
            if kind == "Repeat":
                require(x["len"] == 4096)
                return bytearray([operand(x["elem"])]) * x["len"]
            if kind == "Cast":
                require(not x["wrapping"] and x["to"] in ("Usize", "U64"))
                result = operand(x["arg"])
            else:
                require(kind == "Binary")
                result = OPS[x["op"]](operand(x["lhs"]), operand(x["rhs"]))
            require(0 <= result <= MAX)
            return result

        def arg(a):
            mode, x = tagged(a)
            if mode == "Value":
                return operand(x)
            require(mode in ("Mut", "Shared"))
            return get(x)

        def block(stmts):
            for stmt in stmts:
                self.budget -= 1
                require(self.budget > 0)
                kind, x = tagged(stmt["kind"])
                if kind == "Let":
                    frame[x["dst"]] = expr(x["rv"])
                elif kind == "Assign":
                    p, val = x["place"], operand(x["src"])
                    if p["proj"]:
                        proj, = p["proj"]
                        index = proj["Field"] if "Field" in proj else frame[proj["Index"]]
                        frame[p["local"]][index] = val
                    else:
                        frame[p["local"]] = val
                elif kind == "While":
                    while True:
                        block(x["head"])
                        if not operand(x["cond"]):
                            break
                        require(x["body"])
                        try:
                            block(x["body"])
                        except Break:
                            break
                elif kind == "If":
                    block(x["then_block"] if operand(x["cond"]) else x["else_block"])
                elif kind == "Break":
                    require(x["depth"] == 0)
                    raise Break
                elif kind == "Return":
                    raise Return(None if x["value"] is None else operand(x["value"]))
                elif kind == "BoundsCheck":
                    index = operand(x["index"])
                    require(0 <= index < len(get(x["place"])))
                    frame[x["dst"]] = index
                elif kind == "RangeCheck":
                    a, b = operand(x["lo"]), operand(x["hi"])
                    require(0 <= a <= b <= len(get(x["place"])))
                    frame[x["lo_dst"]], frame[x["hi_dst"]] = a, b
                elif kind == "Call":
                    value = self.run(self.fns[x["callee"]["Fn"]], [arg(a) for a in x["args"]])
                    if x["dst"] is not None:
                        frame[x["dst"]] = value
                elif kind == "WithLock":
                    # Only the two scalar counters escape to this private callback.
                    require(x["dst"] is None and get(x["mutex"]) == "stats")
                    callback = self.fns[x["callee"]]
                    require(name(callback) == CALLBACK)
                    got, put = [arg(a) for a in x["args"]]
                    require(type(got) is int and type(put) is int)
                    self.run(callback, [self.stats, got, put])
                elif kind == "Drop":
                    require(get(x["place"]) in ("served", "stats"))
                    del frame[x["place"]["local"]]
                else:
                    raise ValueError(f"unmodeled statement {kind}")

        try:
            block(fn["body"])
        except Return as result:
            return result.args[0]
        raise ValueError("missing return")


def observe(program, rt, data):
    fn, = [f for f in program["fns"] if name(f) == HANDLER]
    listener = host.checked(rt.mk_os_listen(b"127.0.0.1", 9, 9, 0, 1))
    port = host.checked(rt.mk_os_local_port(listener))
    with socket.create_connection(("127.0.0.1", port), timeout=10) as peer:
        h = host.checked(rt.mk_os_accept(listener, rt.mk_rt_now_ms() + 15000))
        host.checked(rt.mk_os_net_close(listener))
        conn = Connection(program, rt, h)
        peer.sendall(data)
        peer.shutdown(socket.SHUT_WR)
        try:
            # The synthetic waiter ID represents the finite server's parent.
            conn.run(fn, [h, "stats", "served", 1])
            require(conn.closed and conn.woken)
        finally:
            if not conn.closed:
                rt.mk_os_net_close(h)
        output = b"".join(iter(lambda: peer.recv(128), b""))
    require(conn.calls and conn.calls[-1].returned == 0)
    require(conn.served == 1 and conn.stats == [len(data), len(output)])
    return h, conn.calls[:-1], conn.calls[-1], data, output


def observer(work):
    records = subprocess.check_output(
        ["cargo", "build", "--locked", "--offline", "--lib", "-p", "kamotsu",
         "--message-format=json"], cwd=ROOT, text=True)
    deps = {}
    for event in map(json.loads, records.splitlines()):
        if event.get("reason") != "compiler-artifact":
            continue
        key = event["target"]["name"]
        if key in {"kamotsu", "serde_json"}:
            deps[key], = [Path(f) for f in event["filenames"] if f.endswith(".rlib")]
    binary = work / "observe-core"
    cmd = ["rustc", "--edition=2021", Path(__file__).with_suffix(".rs"), "-o", binary,
           "-L", "dependency=" + str(deps["serde_json"].parent)]
    for key in ("kamotsu", "serde_json"):
        cmd.extend(["--extern", f"{key}={deps[key]}"])
    subprocess.run(cmd, cwd=ROOT, check=True)
    return binary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--observer", type=Path, help="prebuilt echo_core.rs from the same checkout")
    parser.add_argument("--package", type=Path, required=True)
    parser.add_argument("--executable", type=Path, help="independently verified echo executable")
    parser.add_argument("--ofuda", type=Path, help="matching independently verified release")
    args = parser.parse_args()
    if bool(args.executable) != bool(args.ofuda):
        parser.error("supply --executable and --ofuda together")
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        executable = args.observer.resolve() if args.observer else observer(work)
        program = json.loads(subprocess.check_output([executable, args.package.resolve()]))
        if args.ofuda:
            manifest = json.loads(args.ofuda.read_bytes())
            if identity.tagged("core", identity.canonical(program)) != manifest["core"]:
                raise ValueError("the observed handler is from a different Core program")
            if identity.tagged("artifact", args.executable.read_bytes()) != manifest["artifact"]["digest"]:
                raise ValueError("the executable differs from the independently verified artifact")
        rt = host.runtime(work)
        source = ["import audit.NativeProof.EchoHost", "open NativeProof.EchoTrace",
                  "set_option maxRecDepth 32768", "set_option maxHeartbeats 6000000"]
        if args.executable:
            sys.path.insert(0, str(ROOT / "scripts"))
            from echo_clients import server, expect
        for data in (b"a\nb\nz", b"\n\0\xff\n!"):
            trace = observe(program, rt, data)
            print("Core TCP windows:", [(c.sending, c.start, c.requested, c.returned)
                                        for c in [*trace[1], trace[2]]], flush=True)
            if args.executable:
                with server(args.executable.resolve(), 1, os.environ) as connect, connect() as peer:
                    peer.sendall(data)
                    expect(peer, trace[-1])
                print("The executable returned the same peer bytes through EOF.", flush=True)
            source.extend(host.examples(trace))
        script = work / "ObservedCore.lean"
        script.write_text("\n".join(source) + "\n", encoding="utf-8")
        subprocess.run(["lean", "-s65536", str(script)], check=True)
        print("Echo handler Core over TCP: two traces proved, 18 mutations refused.")


if __name__ == "__main__":
    main()
