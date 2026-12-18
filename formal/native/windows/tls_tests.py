"""Compare the compiled Windows TLS admission decision with the Lean model."""

import itertools
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

import refine
import receipt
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


class TlsTests(unittest.TestCase):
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
