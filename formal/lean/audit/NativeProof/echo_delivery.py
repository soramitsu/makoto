"""Bind the EchoDelivery send loop to validated Core and exercise short I/O.

Pass the echo_core.rs observer built beside kamotsu and its independently
verified Ofuda. --lean additionally kernel-checks selected observed schedules
against Delivery.sendAll from the formal/lean directory. This maintainer check
specializes one lowering. It is independent of native proof production.
"""
import argparse
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import tempfile

from echo_core import Connection, HANDLER, MAX, identity, name, require


def send_loop(program):
    """Match all executable instructions, ignoring only sites, spans and proof annotations."""
    fn, = [f for f in program["fns"] if name(f) == ("main", "send_all")]
    send, = [i for i, f in enumerate(program["fns"]) if f["intrinsic"] == {"Host": "Send"}]
    require(fn["public"] and fn["intrinsic"] is None)
    require(fn["params"] == [dict(local=i, mode=m)
                             for i, m in enumerate(("Value", "Ref", "Value", "RefMut"))])
    size, signed = {"Int": "Usize"}, {"Int": "I64"}
    types = [x["ty"] for x in fn["locals"]]
    progress = program["types"][types[3]["Struct"]]["Struct"]
    require(progress["name"] == {"module": "main", "name": "SendProgress"})
    require(progress["fields"] == [dict(name="attempts", ty=size), dict(name="acknowledged", ty=size),
                                  dict(name="last", ty=signed)])
    require(fn["ret"] == size and types == [
        signed, {"Slice": {"Int": "U8"}}, size, types[3], size, "Bool", size,
        signed, signed, size, size, "Bool", size, size])

    def copy(local):
        return {"Copy": local}

    def literal(value, ty="Usize"):
        return {"Const": {"Int": dict(value=str(value), ty=ty)}}

    def place(local, field=None):
        return dict(local=local, proj=[] if field is None else [{"Field": field}])

    def let(dst, **rv):
        return {"Let": dict(dst=dst, rv=rv)}

    def binary(dst, op, left, rhs):
        return let(dst, Binary=dict(op=op, lhs=copy(left), rhs=rhs))

    def assign(target, local):
        return {"Assign": dict(place=target, src=copy(local))}

    def kinds(block):
        return [s["kind"] for s in block]

    # Locals 4, 6 and 8 are the accumulated offset, remaining bytes and host reply.
    init, loop, done = kinds(fn["body"])
    ret = {"Return": {"value": copy(4)}}
    require(init == let(4, Use=literal(0)) and done == ret)
    step = loop["While"]
    require(kinds(step["head"]) == [binary(5, "Lt", 4, copy(2))] and step["cond"] == copy(5))
    body = kinds(step["body"])
    branch = body[8]["If"]
    require(branch["cond"] == copy(11) and kinds(branch["then_block"]) == [ret]
            and not branch["else_block"])
    args = [{"Value": copy(0)}, {"Shared": place(1)}, {"Value": copy(4)},
            {"Value": copy(6)}, {"Value": literal(MAX, "U64")}]
    require(body == [
        binary(6, "Sub", 2, copy(4)),
        {"Call": dict(dst=7, callee={"Fn": send}, args=args, ghost_args=[])},
        let(8, Use=copy(7)), let(9, Load=place(3, 0)), binary(10, "Add", 9, literal(1)),
        assign(place(3, 0), 10), assign(place(3, 2), 8), binary(11, "Le", 8, literal(0, "I64")),
        {"If": branch}, let(12, Cast=dict(arg=copy(8), to="Usize", wrapping=False)),
        binary(13, "Add", 4, copy(12)), assign(place(4), 13), assign(place(3, 1), 4)])
    return fn


class Script(Connection):
    """A deterministic host. Each expected write window comes from the peer's bytes."""

    def __init__(self, program, reads, replies, pending=b""):
        super().__init__(program, self, 37)
        self.reads, self.replies = list(reads), list(replies)
        self.pending = pending
        self.offset = 0
        self.output = bytearray()
        self.budget = 500000

    def mk_os_net_close(self, handle):
        return 0

    def transfer(self, sending, handle, buf, start, size, deadline):
        require(not self.closed and handle == self.handle and deadline == MAX)
        require(0 <= start < start + size <= len(buf))
        if not sending:
            require(self.offset == 0 and b"\n" not in self.pending)
            require(buf[:start] == self.pending and start + size == 4096)
            packet = self.reads.pop(0)
            if isinstance(packet, int):
                return packet
            require(0 < len(packet) <= size)
            self.pending += packet
            buf[start:start+len(packet)] = packet
            return len(packet)
        frame = self.pending.index(b"\n") + 1
        require(start == self.offset and size == frame - start and buf[:frame] == self.pending[:frame])
        reply = self.replies.pop(0)
        require(-4095 <= reply <= size)
        self.calls.append((handle, bytes(buf), start, size, deadline, reply))
        if reply > 0:
            self.output.extend(buf[start:start+reply])
            self.offset += reply
            if self.offset == frame:
                self.pending = self.pending[frame:]
                self.offset = 0
        return reply


def schedules(left):
    if not left:
        yield []
        return
    for stop in (0, -1, -4095):
        yield [stop]
    for n in range(1, left + 1):
        for tail in schedules(left - n):
            yield [n, *tail]


def send_cases(program, fn):
    for k in range(9):
        frame = b"\x00\xffx\rabc"[:max(0, k - 1)] + (b"\n" if k else b"")
        data = frame + b"!\n"
        for replies in schedules(k):
            conn = Script(program, [], replies, frame)
            progress = [0, 0, 0]
            buf = bytearray(data)
            result = conn.run(fn, [conn.handle, buf, k, progress])
            sent = sum(max(0, n) for n in replies)
            require(buf == data and not conn.replies and len(conn.calls) == len(replies))
            require(result == sent and conn.output == frame[:sent])
            require(progress == [len(replies), sent, replies[-1] if replies else 0])
            yield conn, data, k, replies, sent


def handler_cases(program):
    fn, = [f for f in program["fns"] if name(f) == HANDLER]
    cases = [
        ([0], [], b""),
        ([b"x", b"\n\0\xff\nz", -1], [1, 1, 1, 2], b"x\n\0\xff\n"),
        ([b"\nabc\nignored\n"], [1, 2, 0], b"\nab"),
        ([b"ab\n", b"cd\n"], [3, -4095], b"ab\n"),
        ([b"z" * 4096], [], b""),
        ([b"z" * 4095, b"\n", 0], [4095, 1], b"z" * 4095 + b"\n"),
    ]
    for packets, replies, expected in cases:
        conn = Script(program, packets, replies)
        conn.run(fn, [conn.handle, "stats", "served", 1])
        received = sum(len(p) for p in packets if isinstance(p, bytes))
        require(conn.closed and conn.woken and conn.served == 1)
        require(not conn.reads and not conn.replies and conn.output == expected)
        require(conn.stats == [received, len(expected)])
    return len(cases)


def reject_fabricated_reply(program):
    # Updating every public counter as if the host returned zero can satisfy
    # the scalar contract. Both independent checks must detect a missing call.
    altered = deepcopy(program)
    fn = send_loop(altered)
    body = fn["body"][1]["kind"]["While"]["body"]
    call, = [s for s in body if "Call" in s["kind"]]
    dst = call["kind"]["Call"]["dst"]
    zero = {"Const": {"Int": {"value": "0", "ty": "I64"}}}
    call["kind"] = {"Let": {"dst": dst, "rv": {"Use": zero}}}
    for check in (lambda: send_loop(altered), lambda: list(send_cases(altered, fn))):
        try:
            check()
        except ValueError:
            continue
        raise ValueError("delivery audit accepted a fabricated zero reply")


def lean_example(conn, data, k, replies, sent):
    calls = ", ".join(f"⟨{h}, {list(b)}, {i}, {size}, {deadline}, {n}⟩"
                      for h, b, i, size, deadline, n in conn.calls)
    status = "drained" if sent == k else "stopped"
    return (f"example : sendAll {conn.handle} {list(data)} {k} {replies} = "
            f"some ⟨.{status}, {sent}, [{calls}], []⟩ := by decide")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--package", type=Path, required=True)
    parser.add_argument("--observer", type=Path, required=True)
    parser.add_argument("--ofuda", type=Path, required=True)
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    program = json.loads(subprocess.check_output([args.observer.resolve(), args.package.resolve()]))
    manifest = json.loads(args.ofuda.read_bytes())
    if identity.tagged("core", identity.canonical(program)) != manifest["core"]:
        raise ValueError("observer and verified release have different Core programs")
    fn = send_loop(program)
    examples = ["import audit.NativeProof.EchoDelivery", "open NativeProof.EchoTrace.Delivery"]
    for count, case in enumerate(send_cases(program, fn), 1):
        if args.lean and case[2] <= 3:
            examples.append(lean_example(*case))
    handlers = handler_cases(program)
    reject_fabricated_reply(program)
    if args.lean:
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "ObservedDelivery.lean"
            path.write_text("\n".join(examples) + "\n", encoding="utf-8")
            subprocess.run(["lean", path], check=True)
    print(f"Echo delivery passed {count} send schedules and {handlers} handler cases.")


if __name__ == "__main__":
    main()
