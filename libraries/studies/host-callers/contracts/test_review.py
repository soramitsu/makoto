"""A review subject must cover the verified interfaces and linked grants."""
from copy import deepcopy
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from contracts.receipt import check_review


class ReviewSubject(unittest.TestCase):
    def test_release_identity_and_transitive_dependencies(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name, child in (("app", "reader"), ("reader", "file"), ("file", None)):
                package = root / name
                package.mkdir()
                dependency = (f'[dependencies]\n{child} = {{path = "../{child}"}}'
                              if child else "[capabilities]\nfs = true")
                (package / "Kamotsu.toml").write_text(
                    f'[toolchain]\nmakoto = "0.2.0"\n[library]\nmodules = ["{name}"]\n{dependency}\n')
            receipt = {
                "package": {"name": "app", "kind": "lib"},
                "edition": "2027", "capabilities": {"granted": ["fs"]},
                "package_policy": {"digest": "policy"},
                "interfaces": [{"module": n, "digest": n + "-digest"} for n in ("app", "file", "reader")],
            }
            lock = {"dependencies": {"reader": "reader-pin", "file": "file-pin"}}
            subject = {
                "schema": "makoto.specification-review.v1", "package": "app", "kind": "lib",
                "edition": "2027", "language": "0.2.0", "policy": "policy", "grants": ["fs"],
                "interfaces": receipt["interfaces"],
                "dependencies": [
                    {"package": "file", "modules": ["file"], "grants": ["fs"]},
                    {"package": "reader", "modules": ["file", "reader"], "grants": []},
                ],
            }
            path = root / "candidate.json"

            def check(data, extra=b""):
                path.write_bytes(json.dumps(data, sort_keys=True, separators=(",", ":")).encode() + extra)
                check_review(root, path, receipt, lock)

            check(subject)
            with self.assertRaises(RuntimeError):
                check(subject, b"\n")
            for key, index, field, value in (("interfaces", 2, "digest", "different"),
                                             ("dependencies", 1, "modules", ["reader"]),
                                             ("dependencies", 0, "grants", [])):
                with self.subTest(field=field), self.assertRaises(RuntimeError):
                    changed = deepcopy(subject)
                    changed[key][index][field] = value
                    check(changed)
            for change in ({"policy": "different"}, {"grants": []}, {"dependencies": []}):
                with self.subTest(change=change), self.assertRaises(RuntimeError):
                    check(subject | change)


if __name__ == "__main__":
    unittest.main()
