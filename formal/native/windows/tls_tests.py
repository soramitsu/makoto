"""Compare the compiled Windows TLS admission decision with the Lean model."""

import itertools
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile
import unittest

import refine
import receipt
import tls_retry
import tls_trace


HARNESS = r"""
#include <stdio.h>
#include "tls.h"

int main(void) {
    const enum mk_tls_mode modes[] = {MK_TLS_CONNECT, MK_TLS_VERIFIED, MK_TLS_CLIENT, MK_TLS_SERVER};
    for (unsigned m = 0; m < 4; ++m)
        for (unsigned i = 0; i < 64; ++i)
            putchar('0' + mk_tls_admit(modes[m], i >> 5, (i >> 4) & 1, (i >> 3) & 1,
                                       (i >> 2) & 1, (i >> 1) & 1, i & 1));
    return 0;
}
"""


def retry_object(arch, imports=tls_retry.REQUIRED):
    """An isolated COMDAT with the five retry calls and TLS setup imports."""
    code = bytes(tls_retry.START[arch]) + tls_retry.CODE[arch] + bytes(4)
    relocations = b"".join(struct.pack("<IIH", tls_retry.START[arch] + offset,
                                       i, 4 if arch == "x86_64" else 3)
                           for i, (offset, _) in enumerate(tls_retry.CALLS[arch]))
    symbols = strings = b""
    for name in (*imports, "mk_tls_handshake"):
        symbols += struct.pack("<IIIhHBB", 0, 4 + len(strings), 0,
                               int(name == "mk_tls_handshake"), 0x20, 2, 0)
        strings += name.encode("ascii") + b"\0"
    header = struct.pack("<HHIIIHH", tls_retry.MACHINES[arch], 1, 0,
                         60 + len(code) + len(relocations), len(imports) + 1, 0, 0)
    section = struct.pack("<8sIIIIIIHHI", b".text$mn", 0, 0, len(code), 60,
                          60 + len(code), 0, 5, 0, 0x60501020)
    return header + section + code + relocations + symbols + struct.pack("<I", 4 + len(strings)) + strings


class TlsTests(unittest.TestCase):
    def test_changed_store(self):
        uri = b"org.openssl.winstore:\0"
        self.assertEqual(tls_trace.changed_store(b"prefix" + uri + b"suffix"),
                         b"prefixorg.openssl.winstorX:\0suffix")
        for bad in (b"", uri[:-1], uri + uri):
            with self.assertRaises(ValueError):
                tls_trace.changed_store(bad)

    def test_trust_imports(self):
        for arch in tls_retry.CODE:
            with self.assertRaisesRegex(ValueError, "missing TLS function"):
                tls_retry.check(arch, retry_object(arch, tls_retry.IMPORTS))
            for name in ("_dupenv_s", "__imp_GetEnvironmentVariableW", "SSL_CTX_load_verify_locations",
                         "SSL_CTX_set_default_verify_paths", "SSL_CTX_load_verify_file"):
                obj = retry_object(arch, (*tls_retry.REQUIRED, name))
                with self.subTest(arch=arch, name=name), self.assertRaisesRegex(ValueError, "trust source"):
                    tls_retry.check(arch, obj)

    def test_retry_instructions_and_relocations(self):
        for arch, loop in tls_retry.CODE.items():
            obj = retry_object(arch)
            tls_retry.check(arch, obj)
            start = 60 + tls_retry.START[arch]
            relocs = start + len(loop) + 4
            # Change each instruction byte, then relocation offset, target
            # and kind at each site. Calls with unchanged opcode bytes but
            # swapped external symbols must fail too.
            offsets = list(range(start, start + len(loop)))
            offsets.extend(relocs + 10 * i + j for i in range(5) for j in (0, 4, 8))
            for offset in offsets:
                with self.subTest(arch=arch, offset=offset), self.assertRaises(ValueError):
                    changed = bytearray(obj)
                    changed[offset] ^= 1
                    tls_retry.check(arch, changed)
            for bad in (obj[:59], obj[:-1], obj.replace(b"SSL_connect", b"SSL_accept\0"),
                        obj.replace(b"mk_tls_handshake", b"mk_tls_handshakE")):
                with self.assertRaises(ValueError):
                    tls_retry.check(arch, bad)

    def test_trace_binding(self):
        lock = "makoto.windows-provider.v1\nx86_64-pc-windows-msvc\n"
        for name in ("tls.c", "tls.h"):
            lock += f"{name} {receipt.digest('tool', (tls_trace.WINDOWS / name).read_bytes())}\n"
        obj = receipt.digest("tool", b"object")
        provider = (lock + "lib/tls.obj " + obj + "\n").encode("ascii")
        traces = tls_trace.expected()
        self.assertEqual(len(traces), 47616)
        report = tls_trace.report("x86_64", provider, traces)
        self.assertEqual(report["object"], obj)
        self.assertEqual(report["provider"], receipt.digest("tool", provider))
        for arch, raw, observations in [
            ("x86_64", provider, traces[:-1]), ("x86_64", provider, traces.replace("C", "T", 1)),
            ("x86_64", provider.replace(b"sha256:", b"sha256:0", 1), traces),
            ("x86_64", provider + provider.splitlines(keepends=True)[-1], traces),
            ("aarch64", provider, traces)
        ]:
            with self.assertRaises(ValueError):
                tls_trace.report(arch, raw, observations)
        changed = provider.replace(obj.encode(), receipt.digest("tool", b"other").encode())
        self.assertNotEqual(tls_trace.report("x86_64", changed, traces), report)

    @unittest.skipUnless(shutil.which("lean") and shutil.which("leanchecker"), "requires pinned Lean")
    def test_admission_and_histories(self):
        roles = ("unauthenticated", "verified", "client", "server")
        cases = list(itertools.product(roles, itertools.product(("false", "true"), repeat=6)))
        source = refine.module_path("Tls").read_text(encoding="utf-8")
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            refine.prepare_toolchain(directory)
            header = refine.ROOT / "crates/makoto-cgen/src/recipe/windows"
            binary = directory / "admission"
            subprocess.run(["cc", "-std=c11", "-O2", "-Wall", "-Werror", "-I", header,
                            "-x", "c", "-", "-o", binary], input=HARNESS.encode(), check=True)
            results = subprocess.check_output([binary]).decode("ascii")
            self.assertEqual(len(results), len(cases))
            self.assertEqual(set(results), {"0", "1"})
            self.assertEqual(tls_trace.expected(),
                             "".join((("S" if bit == "1" else "F") + "FCCTT") * 31 for bit in results))
            source += "\nopen Windows.Tls\n"
            for (role, args), bit in zip(cases, results):
                rhs = "true" if bit == "1" else "false"
                source += f"example : admit .{role} ⟨{', '.join(args)}⟩ = {rhs} := rfl\n"
            names = ("active_iff", "ready_prefix", "stop_after_wait", "stop_after_error", "terminal",
                     "require_client_certificate", "require_protocol")
            source += "".join(f"#print axioms Windows.Tls.{name}\n" for name in names)
            log = refine.compile_module(directory, "Tls", source)
            self.assertEqual(log, [
                f"'Windows.Tls.{name}' depends on axioms: " +
                ("[propext, Quot.sound]" if name == "active_iff" else "[propext]")
                for name in names
            ])
            retry = refine.module_path("TlsRetry").read_text(encoding="utf-8")
            retry += "\nopen Windows.Tls.Retry\n"
            for arch, tag in (("x86_64", "x64"), ("aarch64", "arm")):
                code = tls_retry.CODE[arch]
                calls = ", ".join(f'({i}, "{name}")' for i, name in tls_retry.CALLS[arch])
                retry += f"example : encode .{tag} = ({len(code)}, 0x{code.hex()}, [{calls}]) := rfl\n"
            proofs = ("Windows.Tls.Retry.correspondence", "Windows.Tls.Retry.terminal_code")
            retry += "".join(f"#print axioms {proof}\n" for proof in proofs)
            log = refine.compile_module(directory, "TlsRetry", retry)
            self.assertEqual(log, [refine.axioms(proof) for proof in proofs])

            for module in ("Windows", "X86", "Arm64"):
                code = refine.module_path(module).read_text(encoding="utf-8")
                self.assertEqual(refine.compile_module(directory, module, code), [])
            machine = refine.module_path("TlsMachine").read_text(encoding="utf-8")
            names = [f"Windows.Tls.Retry.Machine.{name}"
                     for name in ("checked", "supported", "one", "correspondence")]
            machine += "".join(f"\n#print axioms {name}\n" for name in names)
            log = refine.compile_module(directory, "TlsMachine", machine)
            self.assertEqual(log, [f"'{name}' depends on axioms: [propext, Quot.sound]"
                                   for name in names[:2]] + [refine.axioms(name) for name in names[2:]])
