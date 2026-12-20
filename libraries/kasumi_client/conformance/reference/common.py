"""Outcomes, decode limits and the transport-level size checks shared by every
reply check (kasumi-client src/snapshot_decode/resources.rs, transport.rs)."""

from collections import namedtuple

OK = "ok"
DATA_LOSS = "data_loss"                 # InvalidResponse and serde/Json errors
EXHAUSTED = "resource_exhausted"        # resources.rs exhausted()
INVALID_ARGUMENT = "invalid_argument"   # refused before anything is sent
INVALID = "invalid"                     # profile: anyhow error (binary outcome)

OUTCOMES = (OK, DATA_LOSS, EXHAUSTED, INVALID_ARGUMENT, INVALID)

U64_MAX = (1 << 64) - 1
U32_MAX = (1 << 32) - 1

LIMIT_NAMES = (
    "max_request_bytes", "max_wire_bytes", "max_json_bytes", "max_depth",
    "max_nodes", "max_string_bytes", "max_number_bytes", "max_rows",
    "max_decoded_bytes",
)
Limits = namedtuple("Limits", LIMIT_NAMES)

# resources.rs:79-93
DEFAULT_LIMITS = Limits(8 << 20, 16 << 20, 16 << 20, 64, 262144, 1 << 20, 4096, 1000, 256 << 20)


class Refused(Exception):
    """Early exit carrying a closed outcome."""

    def __init__(self, outcome):
        Exception.__init__(self, outcome)
        self.outcome = outcome


def limits_from(values):
    """Nine ints in protocol order. A value a Rust usize/u64 cannot hold is a
    caller-side refusal (the Rust type cannot even be built)."""
    values = tuple(int(v) for v in values)
    if len(values) != 9 or any(v < 0 or v > U64_MAX for v in values):
        raise Refused(INVALID_ARGUMENT)
    return Limits(*values)


def check_limits(limits):
    """ClientDecodeLimits::accounted_bytes (resources.rs:95-120).

    Invalid limits are InvalidResponse before any request is sent
    (invalid_argument); an accounting overflow is exhausted. The reservation
    against ClientResources is not a function of the bytes and is assumed to
    succeed.
    """
    L = limits
    if (L.max_request_bytes == 0 or L.max_wire_bytes == 0 or L.max_wire_bytes > U32_MAX
            or L.max_json_bytes == 0 or L.max_json_bytes > L.max_wire_bytes
            or L.max_depth == 0 or L.max_depth > 120 or L.max_nodes == 0
            or L.max_rows == 0 or L.max_string_bytes == 0 or L.max_number_bytes == 0
            or L.max_decoded_bytes == 0):
        raise Refused(INVALID_ARGUMENT)
    a = L.max_wire_bytes * 4
    b = L.max_request_bytes * 4
    c = L.max_decoded_bytes * 2
    if b > U64_MAX or c > U64_MAX or a + b > U64_MAX or a + b + c > U64_MAX \
            or a + b + c + (256 << 10) > U64_MAX:
        raise Refused(EXHAUSTED)


def varint_len(n):
    size = 1
    while n >= 0x80:
        n >>= 7
        size += 1
    return size


def json_envelope(response_json, limits):
    """The single-field JSON envelope a prost server sends for response_json.

    transport.rs:166-192 refuses a gRPC message longer than max_wire_bytes
    (resource_exhausted); transport.rs:104-133 refuses an envelope longer than
    max_json_bytes (resource_exhausted). prost omits an empty bytes field, so
    an empty response_json arrives as an empty message and the envelope is
    missing (data_loss).
    """
    n = len(response_json)
    if n == 0:
        raise Refused(DATA_LOSS)
    if 1 + varint_len(n) + n > limits.max_wire_bytes:
        raise Refused(EXHAUSTED)
    if n > limits.max_json_bytes:
        raise Refused(EXHAUSTED)


def protobuf_message(message, limits):
    """transport.rs:86-93 and 186-190: a protobuf reply over max_wire_bytes."""
    if len(message) > limits.max_wire_bytes:
        raise Refused(EXHAUSTED)
