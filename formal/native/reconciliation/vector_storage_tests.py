"""Controls for vector_storage. Supply pinned inputs to also mutate real rows in memory."""
import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

if __package__:
    from . import vector_storage as storage
else:
    import vector_storage as storage


class StorageTests(unittest.TestCase):
    def test_changed_input(self):
        with TemporaryDirectory(prefix="sail-storage-") as directory:
            path = Path(directory)/"changed"
            path.write_bytes(b"changed")
            for digests in (storage.LINKS, storage.SUPPORT, (storage.MODEL, storage.SNAPSHOT), (storage.OBJECT,)):
                with self.assertRaisesRegex(ValueError, "wrong input"):
                    storage.pinned(path, 1024, digests, "input")

    def test_c_layout(self):
        self.assertEqual(storage.record([(1, 1), (8, 8), (4, 4)]), (24, 8))
        self.assertEqual(storage.record([(4, 4), (16, 8)]), (24, 8))
        self.assertEqual(storage.record([(8, 8)]*32), (256, 8))

    def test_static_root_ranges(self):
        defs = {"a": (16, 8), "b": (4, 4), "c": (1, 1)}
        values = dict(a=8, b=24, c=31)
        storage.disjoint(defs, values, 8, 24)
        for updates in (dict(a=0), dict(b=8), dict(b=20), dict(b=26), dict(c=32), dict(alias=10)):
            with self.assertRaises(ValueError):
                storage.disjoint(defs, dict(values, **updates), 8, 24)
        with self.assertRaisesRegex(ValueError, "missing"):
            storage.disjoint(defs, dict(a=8, b=24), 8, 24)

    def test_pair(self):
        def target(page, offset, indirect=False):
            return storage.address_target(0x27abc, 0x90000008, 0xf9400108, page, offset, indirect)
        self.assertEqual(target(0xb0000008, 0x91000508), 0x28001)
        self.assertEqual(target(0xf0ffffe8, 0xf9400508, True), 0x26008)
        for mask in (1, 32, 1 << 22, 1 << 31):
            with self.assertRaisesRegex(ValueError, "opcode"):
                target(0xb0000008, 0x91000508 ^ mask)
        with self.assertRaisesRegex(ValueError, "destination"):
            target(0xb0000009, 0x91000508)
        with self.assertRaisesRegex(ValueError, "opcode"):
            target(0xb0000008, 0xf9400508)

    def test_bl(self):
        self.assertEqual(storage.branch_target(0x2000, 0x94000009), 0x2024)
        self.assertEqual(storage.branch_target(0x2000, 0x97ffffff), 0x1ffc)
        with self.assertRaisesRegex(ValueError, "expected BL"):
            storage.branch_target(0x2000, 0x14000009)

    def test_graph(self):
        report = dict(support=[0], support_all=[0, 1], graph=dict(
            ordinary=["0x7000b000b0007"], gated=["0xa0007"], refs=["0xb0007", "0xa"]))
        uses = {(7, 0), (10, 1)}
        calls = {(7, 11), (7, 10)}
        result = storage.graph_coverage(report, uses, calls)
        self.assertEqual(result["gated_edges"], 1)
        with self.assertRaisesRegex(ValueError, "compiled register"):
            storage.graph_coverage(report, uses | {(7, 1)}, calls)
        with self.assertRaisesRegex(ValueError, "compiled direct call"):
            storage.graph_coverage(report, uses, calls | {(10, 7)})
        with self.assertRaisesRegex(ValueError, "outside support"):
            storage.graph_coverage(dict(report, support=[]), uses, calls)



def controls(object_file, link_file, support):
    """Change checked records after the input pins, without writing to the archive."""
    data, _ = storage.pinned(object_file, 80_000_000, (storage.OBJECT,), "model object")
    obj = storage.Mach(data, 1)
    data, digest = storage.pinned(link_file, 53_000_000, storage.LINKS, "linked model")
    link = storage.Mach(data, 2)
    report = json.loads(storage.pinned(support, 2_000_000, storage.SUPPORT, "hidden register report")[0])
    starts, labels = storage.function_ranges(obj)
    sizes = storage.common_layout(obj, {})
    common, addresses, code, bodies = storage.linked_image(link, sizes, labels, starts, obj.sections[1].size)
    checks = []

    def reject(expected, function, *args):
        try:
            function(*args)
        except ValueError as err:
            if expected in str(err):
                checks.append(str(err))
                return
            raise
        raise ValueError("accepted changed "+expected)

    reject("wrong register size", storage.common_layout, obj, {"_zPSTATE": (248, 8)})
    section = link.sections[10]
    alias = dict(common, _zSP_EL0=common["_zPSTATE"])
    reject("overlapping", storage.disjoint, sizes, alias, section.address, section.size)
    reject("misaligned", storage.disjoint, sizes, dict(common, _zR0=common["_zR0"]+1),
           section.address, section.size)
    # The first sites in descending relocation order exercise the actual
    # relocation parser, page calculations, and linked target comparison.
    regs = {"_z"+name.replace("z", "zz") for name in report["registers"]}
    actual = code.cast("I")
    changed = set()
    for pc, info in obj.relocations(obj.sections[1]):
        tag = info >> 24
        name = obj.symbols[info & 0xffffff][0]
        if tag in changed:
            continue
        if tag == 0x2d:
            word, mask, reason = pc//4, 1, "wrong linked branch"
        elif tag == 0x5d and name in regs:
            word, mask, reason = pc//4+1, 1 << 10, "wrong linked static"
        else:
            continue
        actual[word] ^= mask
        reject(reason, storage.relocation_check, obj, link, labels, starts, common, addresses, code, report)
        actual[word] ^= mask
        changed.add(tag)
        if len(changed) == 2:
            break
    storage.check(changed == {0x2d, 0x5d} and len(checks) == 5, "missing controls")
    return dict(link=digest, bodies=bodies, rejected=checks)


if __name__ == "__main__":
    if "--object" in sys.argv:
        parser = argparse.ArgumentParser(description=__doc__)
        parser.add_argument("--object", type=Path, required=True, dest="object_file")
        parser.add_argument("--link", type=Path, required=True, dest="link_file")
        parser.add_argument("--support", type=Path, required=True)
        print(json.dumps(controls(**vars(parser.parse_args())), indent=2))
    else:
        unittest.main()

