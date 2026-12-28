"""Regression checks for the Echo and scheduler replay inputs."""

import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

import echo_composition as echo
import echo_dispatch
import host_task_owners as owners


class ReplayInputs(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.work = self.root / "work"
        self.work.mkdir()
        self.core = self.work / "echo.json"
        self.core.write_bytes(b"core")
        here = patch.object(echo.real, "HERE", self.root)
        here.start()
        self.addCleanup(here.stop)
        self.controls = {"Root": ["checked"], "Probe": ["ran"]}
        for name in self.controls:
            (self.root / (name + ".lean")).write_text(name, encoding="utf-8")
        self.probes = echo.control_sources(self.controls)
        (self.work / "Root.lean").write_text("Root", encoding="utf-8")

    def test_observer_and_generator_inputs_are_rechecked(self):
        observation = self.root / "echo.json.lean-observation"
        observation.write_bytes(b'{"modeled":true}')
        syntax = self.root / "EchoRowSyntax.lean"
        syntax.write_bytes(b"original")
        (self.root / "echo").mkdir()
        (self.root / "echo" / "core.json").write_bytes(b"core")
        args = SimpleNamespace(inputs=self.root, records=self.work, contracts=self.root,
                               claims=self.root, reviewed=self.root)
        with (
            patch.object(echo.data_subset, "inventory", return_value=(b"core", {}, {}, range(189))),
            patch.object(echo.released, "packet", return_value=(b"core", {})),
            patch.object(echo.released, "bind", return_value=range(233)),
            patch.object(echo.released.package, "sources", return_value={"Makoto.Prelude": ""}),
        ):
            before = echo.inputs(args)
            observation.write_bytes(b'{"modeled":false}')
            self.assertNotEqual(before, echo.inputs(args))
            observation.write_bytes(b'{"modeled":true}')
            self.assertEqual(before, echo.inputs(args))
            syntax.write_bytes(b"changed")
            self.assertNotEqual(before, echo.inputs(args))

    def test_dispatch_requires_the_same_worker_and_setup_core(self):
        args = SimpleNamespace(workers=self.root / "workers", setup=self.root / "setup")
        for parent in (args.workers, args.setup):
            parent.mkdir()
            (parent / "echo.json").write_bytes(b"core")
        echo_dispatch.check_parents(args, b"core")
        for name in ("workers", "setup"):
            core = getattr(args, name) / "echo.json"
            core.write_bytes(b"other")
            with self.assertRaisesRegex(ValueError, f"changed Echo {name} input"):
                echo_dispatch.check_parents(args, b"core")
            core.write_bytes(b"core")

    def run_probes(self, changed=None):
        def execute(tree, command):
            flag, path, core = command
            self.assertEqual((tree, flag, path.parent, core), (self.work, "--run", self.work, self.core))
            self.assertEqual(path.read_text(encoding="utf-8"), self.probes[path.stem])
            if changed and path.stem == "Probe":
                changed.write_text("changed", encoding="utf-8")
            return self.controls[path.stem]

        with patch.object(echo.machine, "execute", side_effect=execute) as run:
            echo.run_controls(self.work, self.core, self.controls, self.probes)
            self.assertEqual(run.call_count, len(self.controls))

    def test_stages_probes_and_reuses_checked_root(self):
        self.run_probes()

    def test_changed_checked_root_is_not_overwritten(self):
        (self.work / "Root.lean").write_bytes(b"different")
        with self.assertRaisesRegex(ValueError, "changed probe Root"):
            self.run_probes()

    def test_changed_checkout_with_matching_output(self):
        with self.assertRaisesRegex(ValueError, "changed Echo probe sources"):
            self.run_probes(self.root / "Probe.lean")

    def test_changed_earlier_probe_with_matching_output(self):
        with self.assertRaisesRegex(ValueError, "changed staged probe Root"):
            self.run_probes(self.work / "Root.lean")

    def test_changed_scheduler_probe_with_matching_output(self):
        args = SimpleNamespace(work=self.root / "owners", calls=self.root, shared=self.root, jobs=1)
        sources = {owners.ROOT: "original", "HostTaskSource": "", "SharedHeapReachable": ""}

        def replay(tree, added, _jobs):
            (tree / (owners.ROOT + ".lean")).write_text(added[owners.ROOT], encoding="utf-8")

        def execute(_tree, command, _audit=None):
            if command == ["--stdin"]:
                return []
            command[1].write_bytes(b"changed")
            return [owners.EXPECTED]

        with (
            patch.object(owners, "inputs", return_value=(b"post", b"gate")),
            patch.object(owners.host_reserve, "sources", return_value=sources),
            patch.object(owners.machine, "load_dependencies"),
            patch.object(owners.machine, "replay", side_effect=replay),
            patch.object(owners.machine, "execute", side_effect=execute),
            self.assertRaisesRegex(ValueError, "changed scheduler sources"),
        ):
            owners.check(args)


if __name__ == "__main__":
    unittest.main()
