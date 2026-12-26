"""Exercise the SDK comparison on hosts without Clang or Windows headers."""

import unittest
from unittest.mock import patch

import sdk_abi


IR = """\
target triple = "aarch64-pc-windows-msvc19.44.0"
@mk_abi_0 = dso_local constant i64 32, align 8
declare dllimport i32 @GetOverlappedResult(ptr noundef, ptr noundef, ptr noundef, i32 noundef) #0
"""


class SdkAbiTests(unittest.TestCase):
    def test_provider_covers_runtime_imports_by_dll(self):
        windows = sdk_abi.WINDOWS
        policy = (windows / "provider-imports.txt").read_text(encoding="ascii").splitlines()
        self.assertEqual(policy, sorted(set(policy)))
        for path in windows.glob("*.def"):
            _, library, _, *symbols = path.read_text(encoding="ascii").split()
            with self.subTest(library=library, path=path):
                self.assertLessEqual({f"{library} {name}" for name in symbols}, set(policy))
        # The static provider still needs the two original resolver imports.
        base = (windows / "ws2_32.def").read_text(encoding="ascii").split()
        for name in ("getaddrinfo", "freeaddrinfo"):
            self.assertNotIn(name, base)
            self.assertIn(f"WS2_32.dll {name}", policy)

    def test_incomplete_probe_or_wrong_target(self):
        for bad in (IR.replace("aarch64", "x86_64"), IR.replace("mk_abi_0", "mk_abi_1"),
                    IR.replace("i64 32", "i64 undef"), IR.replace("GetOverlappedResult", "Other")):
            with self.subTest(ir=bad), self.assertRaises(ValueError):
                sdk_abi.decode(bad, "aarch64", 1, ["GetOverlappedResult"])

    def test_compare_lowered_signatures_and_field_offsets(self):
        sdk = IR.replace("dllimport", "dso_local").replace("i32 noundef", "i32")
        fields = [("local_offset", "sdk_offset")]
        with (patch.object(sdk_abi, "imports", return_value=["GetOverlappedResult"]),
              patch.object(sdk_abi, "observations", return_value=fields),
              patch.object(sdk_abi, "probe") as probe,
              patch("builtins.print")):
            probe.side_effect = [IR, sdk]
            sdk_abi.audit("clang", "aarch64")
            for bad, label in ((IR.replace("i32 noundef", "i64 noundef"), "GetOverlappedResult"),
                               (IR.replace("i64 32", "i64 36"), "sdk_offset")):
                probe.side_effect = [bad, sdk]
                with self.assertRaisesRegex(ValueError, label):
                    sdk_abi.audit("clang", "aarch64")

    def test_source_literals_are_required_and_observed(self):
        sources = {name: (sdk_abi.WINDOWS / name).read_text(encoding="utf-8")
                   for name in ("services.c", "fs.h", "net.h", "scheduler.h")}
        self.assertEqual(len(sdk_abi.imports(sdk_abi.WINDOWS, sources)), 74)
        self.assertEqual(len(list(sdk_abi.observations(sources))), 304)
        sources["fs.h"] = sources["fs.h"].replace("0x1040", "0x40")
        self.assertIn(("0x40", "OBJ_DONT_REPARSE | OBJ_CASE_INSENSITIVE"),
                      list(sdk_abi.observations(sources)))
        sources["fs.h"] = sources["fs.h"].replace("flags |= 0x80000000;", "flags |= 0;")
        self.assertIn(("0", "FILE_FLAG_WRITE_THROUGH"), list(sdk_abi.observations(sources)))
        sources["net.h"] = sources["net.h"].replace("hints.protocol = 6;", "hints.protocol = 17;")
        self.assertIn(("17", "IPPROTO_TCP"), list(sdk_abi.observations(sources)))
        sources["net.h"] = sources["net.h"].replace("hints.protocol = 17;", "/* hints.protocol = 6; */")
        with self.assertRaisesRegex(ValueError, "hints.protocol"):
            list(sdk_abi.observations(sources))
