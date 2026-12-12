"""Capture real Mk runtime TCP windows, then prove their peer-visible result in Lean.

This audit exercises the production C ABI with a small loopback driver. It
does not assume the entire Makoto echo package has been lowered successfully.
Run from formal/lean with lake env python3 -B audit/NativeProof/echo_host.py.
"""
import ctypes as ct
from dataclasses import dataclass, replace
from pathlib import Path
import platform
import socket
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
SRC = HERE.parents[3] / "crates/makoto-cgen/src"
U64, I64 = ct.c_uint64, ct.c_int64


@dataclass(frozen=True)
class Call:
    handle: int
    sending: bool
    buffer: bytes
    start: int
    requested: int
    returned: int

    def lean(self):
        # Preserve the entire Core buffer, including its unused zero suffix.
        prefix = self.buffer.rstrip(b"\0")
        zeros = len(self.buffer) - len(prefix)
        buf = f"({list(prefix)} ++ List.replicate {zeros} 0)" if zeros else str(list(prefix))
        return (f"⟨{self.handle}, {str(self.sending).lower()}, {buf}, "
                f"{self.start}, {self.requested}, {self.returned}⟩")


def runtime(tmp):
    arch = {"arm64": "arm64", "aarch64": "arm64", "x86_64": "x86_64"}[platform.machine()]
    lib = tmp / "runtime.so"
    subprocess.run(["cc", "-std=c11", "-O1", "-pthread", "-shared", "-fPIC",
                    "host_io.c", "host_net.c", "rt_sched.c", f"rt_switch_{arch}.S", "-o", lib],
                   cwd=SRC, check=True)
    rt = ct.CDLL(str(lib))
    rt.mk_os_init.argtypes = [ct.c_int, ct.c_void_p]
    rt.mk_os_init.restype = None
    rt.mk_os_init(0, None)
    rt.mk_rt_now_ms.restype = U64
    io = [I64, ct.c_void_p, U64, U64, U64, U64]
    for name, args in (("listen", [ct.c_char_p, U64, U64, ct.c_uint16, ct.c_uint32]),
                       ("local_port", [I64]), ("accept", [I64, U64]), ("net_close", [I64]),
                       ("recv", io), ("send", io)):
        f = getattr(rt, "mk_os_" + name)
        f.argtypes, f.restype = args, I64
    return rt


def checked(n):
    if n < 0:
        raise RuntimeError(f"runtime returned {n}")
    return n


def observe(rt, pieces, read_limit, write_limit):
    def deadline():
        return rt.mk_rt_now_ms() + 15_000

    listener = checked(rt.mk_os_listen(b"127.0.0.1", 9, 9, 0, 1))
    calls, pending = [], bytearray()
    port = checked(rt.mk_os_local_port(listener))
    with socket.create_connection(("127.0.0.1", port), timeout=10) as peer:
        h = checked(rt.mk_os_accept(listener, deadline()))
        checked(rt.mk_os_net_close(listener))

        def transfer(sending, request):
            # Nonzero offsets and sentinel bytes detect inclusion of padding
            # and confusion between requested and transferred lengths.
            data = bytes(pending[:request]) if sending else b"?" * request
            before = b"!" + data + b"#"
            buf = ct.create_string_buffer(before, len(before))
            fn = rt.mk_os_send if sending else rt.mk_os_recv
            count = checked(fn(h, buf, len(buf), 1, request, deadline()))
            if count > request:
                raise RuntimeError("runtime transferred more bytes than requested")
            if sending and buf.raw != before:
                raise RuntimeError("send modified the input buffer")
            if not sending and (buf.raw[:1] != before[:1] or buf.raw[1+count:] != before[1+count:]):
                raise RuntimeError("receive modified bytes outside the returned window")
            snapshot = before if sending else buf.raw
            calls.append(Call(h, sending, snapshot, 1, request, count))
            if sending and count == 0:
                raise RuntimeError("write stalled")
            if sending:
                del pending[:count]
            else:
                pending.extend(snapshot[1:1 + count])
            return count

        for part in pieces:
            peer.sendall(part)
            remaining = len(part)
            while remaining:
                n = transfer(False, read_limit)
                if not 0 < n <= remaining:
                    raise RuntimeError("unexpected receive count")
                remaining -= n
                while b"\n" in pending:
                    transfer(True, min(write_limit, pending.index(10) + 1))
        peer.shutdown(socket.SHUT_WR)
        if transfer(False, read_limit) != 0:
            raise RuntimeError("missing EOF")
        checked(rt.mk_os_net_close(h))
        output = b"".join(iter(lambda: peer.recv(128), b""))
    return h, calls[:-1], calls[-1], b"".join(pieces), output


def examples(trace):
    handle, calls, eof, data, output = trace

    def verdict(events=calls, last=eof, seen=output):
        values = ", ".join(c.lean() for c in events)
        return f"Host.accepts {handle} [{values}] {last.lean()} {list(data)} {list(seen)}"

    yield (f"example : ({list(output)} : Bytes) = complete {list(data)} := by\n"
           f"  have ok : {verdict()} = true := by decide\n  exact Host.exact ok")
    idx = next(i for i, c in enumerate(calls) if c.sending)
    first = calls[idx]
    for altered in (replace(first, handle=handle + 1), replace(first, start=first.start ^ 1),
                    replace(first, returned=first.requested + 1), replace(first, returned=-1),
                    replace(first, requested=len(first.buffer) + 1)):
        changed = calls[:idx] + [altered] + calls[idx + 1:]
        yield f"example : {verdict(changed)} = false := by decide"
    for last in (replace(eof, returned=-1), replace(eof, requested=0), replace(eof, sending=True)):
        yield f"example : {verdict(last=last)} = false := by decide"
    yield f"example : {verdict(seen=b'b'+bytes([10])+b'a'+bytes([10]))} = false := by decide"


def main():
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        rt = runtime(tmp)
        tests = ["import audit.NativeProof.EchoHost", "open NativeProof.EchoTrace",
                 "set_option maxRecDepth 8192", "set_option maxHeartbeats 2000000"]
        for pieces, read, write in (([b"a", b"\nb\nz"], 4, 1), ([b"a\nb\nz"], 5, 3)):
            trace = observe(rt, pieces, read, write)
            tests.extend(examples(trace))
        source = tmp / "Observed.lean"
        source.write_text("\n".join(tests) + "\n", encoding="utf-8")
        subprocess.run(["lean", str(source)], check=True)
        print("echo host ABI: 2 loopback traces proved, 18 changed observations rejected")


if __name__ == "__main__":
    main()
