"""Exercise proof file handling without any optional solver or emulator."""
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

if __package__:
    from . import path_evidence as paths
else:
    import path_evidence as paths

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
CONTRADICTION = b"p cnf 1 2\n1 0\n-1 0\n"


class PathEvidence(unittest.TestCase):
    def test_archive_replacement_during_replay(self):
        import core_binding
        with TemporaryDirectory() as folder:
            directory = Path(folder)
            data = CONTRADICTION
            evidence = b"3 0 1 2 0\n"
            cnf, cert = directory / "problem.cnf", directory / "refutation.lrat"
            cnf.write_bytes(data)
            cert.write_bytes(evidence)
            original = core_binding.replay

            def replace(problem, proof):
                self.assertNotEqual(problem.parent, directory)
                self.assertNotEqual(proof.parent, directory)
                cnf.write_bytes(b"not the regenerated formula")
                cert.write_bytes(b"not the accepted proof")
                original(problem, proof)

            with patch.object(core_binding, "replay", side_effect=replace):
                self.assertEqual(paths.certify(data, directory, None, 1),
                                 [paths.digest(data), paths.digest(evidence)])

    def test_unsafe_proof_files(self):
        with TemporaryDirectory() as folder:
            directory = Path(folder)
            cnf, cert = directory / "problem.cnf", directory / "refutation.lrat"
            cnf.write_bytes(b"expected")
            for kind in ("link", "fifo", "oversize"):
                if kind == "link":
                    cert.symlink_to(cnf)
                elif kind == "fifo":
                    os.mkfifo(cert)
                else:
                    with cert.open("wb") as stream:
                        stream.truncate(paths.PROOF_LIMIT + 1)
                with self.subTest(kind=kind), self.assertRaisesRegex(ValueError, "invalid proof"):
                    paths.snapshot(directory, b"expected")
                cert.unlink()

    def test_inventory_and_parent_link(self):
        with TemporaryDirectory() as folder:
            directory = Path(folder) / "path"
            directory.mkdir()
            (directory / "problem.cnf").write_bytes(CONTRADICTION)
            (directory / "refutation.lrat").write_bytes(b"3 0 1 2 0\n")
            link = directory.with_name("link")
            link.symlink_to(directory, target_is_directory=True)
            with self.assertRaisesRegex(ValueError, "invalid proof directory"):
                paths.snapshot(link, CONTRADICTION)
            (directory / "extra").touch()
            with self.assertRaisesRegex(ValueError, "unexpected proof data"):
                paths.snapshot(directory, CONTRADICTION)

    def test_solver_success_requires_a_valid_proof(self):
        run = paths.subprocess.run

        def empty_proof(cmd, **kwargs):
            # Only replace the solver. The native reader and its compiler
            # must run normally to reject this empty certificate.
            if cmd[0] != "solver":
                return run(cmd, **kwargs)
            Path(cmd[-1]).write_bytes(b"")
            return paths.subprocess.CompletedProcess(cmd, 20)

        with TemporaryDirectory() as folder:
            dest = Path(folder) / "rejected"
            with patch.object(paths.subprocess, "run", side_effect=empty_proof):
                with self.assertRaisesRegex(ValueError, "no empty clause"):
                    paths.certify(CONTRADICTION, dest, "solver", 1)
            self.assertFalse(dest.exists())


if __name__ == "__main__":
    unittest.main()
