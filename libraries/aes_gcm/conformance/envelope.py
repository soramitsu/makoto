"""Independent Python statement of the Niue Pay envelope formats (no third-party modules).

Written from niue-fi-core/kyc-vault/src/crypto.rs (RecordAad::encode, chunk_nonce) and
niue-fi-core/backend/src/totp_crypto.rs (associated_data, labeled_associated_data).
"""
import struct

import reference

RECORD_DOMAIN = b"niue.kyc-vault.envelope"
RECORD_VERSION = b"2"
SCHEME_AESGCM = b"aesgcm"
SCHEME_CHUNKED = b"aesgcm-chunked"
TOTP_SCHEMA = b"niue.fi-core.totp-record.v1"


def part(data):
    return struct.pack(">Q", len(data)) + data


def record_aad(scheme, kind, dataspace, record, field, item, chunk):
    index = b"" if chunk is None else str(chunk).encode()
    return b"".join(part(x) for x in (RECORD_DOMAIN, RECORD_VERSION, scheme, kind, dataspace, record, field, item, index))


def totp_aad(dataspace, user, key_id):
    return TOTP_SCHEMA + b"\0" + dataspace + b"\0" + user + b"\0" + key_id


def labeled_aad(label, context, key_id):
    return b"".join(part(x) for x in [label, *context, key_id])


def chunk_nonce(base, index):
    return base[:8] + bytes(a ^ b for a, b in zip(base[8:], struct.pack(">I", index)))


def seal_record(key, nonce, kind, dataspace, record, field, item, plaintext):
    return reference.seal(key, nonce, record_aad(SCHEME_AESGCM, kind, dataspace, record, field, item, None), plaintext)


def seal_record_chunk(key, base, index, kind, dataspace, record, field, item, plaintext):
    aad = record_aad(SCHEME_CHUNKED, kind, dataspace, record, field, item, index)
    return reference.seal(key, chunk_nonce(base, index), aad, plaintext)


def seal_totp(key, nonce, dataspace, user, key_id, secret):
    return reference.seal(key, nonce, totp_aad(dataspace, user, key_id), secret)
