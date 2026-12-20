"""An independent RFC 6455 peer over raw sockets (no third-party modules).

Used by server_peer.py (as a client against the Makoto server) and by
client_peer.py (as a server against the Makoto client). Written from the RFC,
not from the Makoto sources. Loopback only.
"""
import base64
import hashlib
import os
import socket
import struct

GUID = b"258EAFA5-E914-47DA-95CA-C5AB0DC85B11"


def accept_for(key: bytes) -> bytes:
    return base64.b64encode(hashlib.sha1(key + GUID).digest())


def frame(opcode, payload=b"", fin=True, mask=None, rsv=0, length=None, length_form=None):
    """Encode one frame. `mask` is a 4-byte key or None. `length` overrides the
    announced payload length; `length_form` forces 7, 16 or 64-bit encoding."""
    b0 = (0x80 if fin else 0) | (rsv << 4) | opcode
    n = len(payload) if length is None else length
    form = length_form
    if form is None:
        form = 7 if n < 126 else (16 if n < 65536 else 64)
    mbit = 0x80 if mask is not None else 0
    if form == 7:
        head = bytes([b0, mbit | n])
    elif form == 16:
        head = bytes([b0, mbit | 126]) + struct.pack(">H", n)
    else:
        head = bytes([b0, mbit | 127]) + struct.pack(">Q", n)
    if mask is not None:
        head += mask
        payload = bytes(b ^ mask[i % 4] for i, b in enumerate(payload))
    return head + payload


class Conn:
    def __init__(self, sock, client):
        self.s = sock
        self.client = client  # True: we are the client (we mask)
        self.buf = b""

    def send(self, data):
        self.s.sendall(data)

    def send_frame(self, opcode, payload=b"", fin=True, **kw):
        mask = kw.pop("mask", os.urandom(4) if self.client else None)
        self.send(frame(opcode, payload, fin, mask, **kw))

    def _need(self, n):
        while len(self.buf) < n:
            chunk = self.s.recv(65536)
            if not chunk:
                raise EOFError("peer closed with %d of %d bytes" % (len(self.buf), n))
            self.buf += chunk

    def read_frame(self):
        """Returns (fin, rsv, opcode, masked, mask, payload) after unmasking."""
        self._need(2)
        b0, b1 = self.buf[0], self.buf[1]
        n = b1 & 0x7F
        at = 2
        if n == 126:
            self._need(4)
            n = struct.unpack(">H", self.buf[2:4])[0]
            at = 4
        elif n == 127:
            self._need(10)
            n = struct.unpack(">Q", self.buf[2:10])[0]
            at = 10
        masked = bool(b1 & 0x80)
        mask = None
        if masked:
            self._need(at + 4)
            mask = self.buf[at:at + 4]
            at += 4
        self._need(at + n)
        payload = self.buf[at:at + n]
        self.buf = self.buf[at + n:]
        if masked:
            payload = bytes(b ^ mask[i % 4] for i, b in enumerate(payload))
        return (bool(b0 & 0x80), (b0 >> 4) & 7, b0 & 0x0F, masked, mask, payload)

    def read_message(self):
        """Reads frames until a complete data message or a control frame.
        Returns (opcode, payload, frames)."""
        frames = []
        op = None
        data = b""
        while True:
            f = self.read_frame()
            frames.append(f)
            fin, rsv, opcode, masked, mask, payload = f
            if opcode >= 8:
                return (opcode, payload, frames)
            if op is None:
                op = opcode
            data += payload
            if fin:
                return (op, data, frames)

    def at_eof(self, timeout=5.0, allow_reset=False):
        """True when the peer closes the TCP stream with nothing more to read.
        `allow_reset`: a reset also counts (a peer that fails the connection
        and closes with our later frames unread makes its kernel send RST)."""
        self.s.settimeout(timeout)
        try:
            extra = self.s.recv(65536)
        except ConnectionResetError:
            return allow_reset and self.buf == b""
        except socket.timeout:
            return False
        return extra == b"" and self.buf == b""


def parse_head(raw: bytes):
    head, _, rest = raw.partition(b"\r\n\r\n")
    lines = head.split(b"\r\n")
    fields = []
    for line in lines[1:]:
        name, _, value = line.partition(b":")
        fields.append((name.decode(), value.strip().decode()))
    return lines[0].decode(), fields, rest


def read_head(sock, buf=b""):
    while b"\r\n\r\n" not in buf:
        chunk = sock.recv(65536)
        if not chunk:
            break
        buf += chunk
    return buf
