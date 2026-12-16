"""Translate both rows from the grouped release, preserving eager checked calls."""
from copy import deepcopy
from pathlib import Path

if __package__:
    from . import room_core as room
else:
    import room_core as room

source, core_row = room.source, room.core_row
require = room.require
CORE = "sha256:8e8d32fe1debda02285c80d7b7793e52813c32838f9771d0da5c0ec86c93096d"


class GroupedTranslation(room.RoomTranslation):
    def run(self, fn, env, block, end=None):
        if fn == self.row and block and "Call" in block[0]["kind"]:
            obj = block[0]["kind"]["Call"]
            require(obj["callee"] == {"Fn": self.add}, "unexpected checked helper")
            # A call can fault (outer none) or return a normal overflow
            # (inner none). Bind the former immediately, match the latter
            # exactly where the Core switch occurs.
            site = block[0]["site"]
            self.visited.add((fn, site))
            (hi, lo), value = (room.operand(env, a["Value"]) for a in obj["args"])
            result = f"checked{site}"
            env[obj["dst"]] = f"(some {result})"
            return (f"((payAdd {hi} {lo} {value}).bind (fun {result} =>\n  "
                    f"{self.run(fn, env, block[1:], end)}))")
        return super().run(fn, env, block, end)


def project(program, previous):
    room.compare(program, previous, grouped=True)
    translation = GroupedTranslation(program)
    parts = translation.translate()
    baseline = room.RoomTranslation(previous).translate()
    for name in ("ADD", "HAS", "ROOM_ADD", "ENTRY", "FAST", "SLOW"):
        require(parts[name] == baseline[name], "changed shared expression " + name)
    for name in ("ADD", "HAS", "ROOM_ADD"):
        del parts[name]
    parts["SLOW"] = parts["SLOW"].replace("coreRecord ", "groupedRecord ")
    parts["FAST"] = parts["FAST"].replace("roomCoreRecord ", "groupedRoomRecord ")
    return parts, translation


def negative_controls(program, previous, parts):
    """Check the independent patterns and a witness distinguishing each changed row."""
    tests, names = [], []
    for fn, key, original, calls in [
        (source.ONE, "ROW", "groupedRecord", (42, 45, 48)),
        (room.ROW, "ROOM_RECORD", "groupedRoomRecord", (38, 41, 44)),
    ]:
        for suffix, site, field, value in [
            ("Borrow", 17, "op", "Lt"), ("Difference", 20, "op", "Add"),
            ("Conservation", 21, "op", "Eq"), ("Schedule", calls[0], "arg", 3),
            ("Collection", calls[1], "arg", 4), ("Waiver", calls[2], "arg", 3),
        ]:
            changed = deepcopy(program)
            op = dict(core_row.sites(changed["fns"][fn]["body"]))[site]
            if field == "arg":
                op["Call"]["args"][1] = {"Value": {"Copy": value}}
            else:
                op["Let"]["rv"]["Binary"][field] = value
            name = original + suffix
            try:
                room.compare(changed, previous, grouped=True)
            except ValueError as e:
                expected = f"reconciliation {room.patterns(grouped=True)[fn][0]} executable Core changed"
                require(str(e) == expected, f"wrong rejection for {name}: {e}")
            else:
                raise ValueError("accepted " + name)
            expr = GroupedTranslation(changed).translate()[key]
            require(expr != parts[key], "projection ignored " + name)
            extra = " (remaining : Word)" if fn == room.ROW else ""
            args = "emptyTotals exampleRow" + (" 1" if extra else "")
            tests.append(f"""
set_option linter.unusedVariables false in
private def {name} (t : Totals) (r : Row){extra} : Option (Totals × Nat) :=
  {expr}
example : observed ({name} {args}) ≠ observed ({original} {args}) := by decide +kernel
""")
            names.append(name)
    return "".join(tests), names


def generate(package: Path, baseline: Path, controls=True):
    program, digest = room.carry_core.read(package)
    previous, pinned = room.carry_core.read(baseline)
    require(digest == CORE, "unexpected grouped Core")
    parts, translation = project(program, previous)
    report = {
        "core": digest, "baseline": pinned,
        "sites": {program["fns"][fn]["name"]["name"]:
                  sum(fid == fn for fid, _ in translation.visited)
                  for fn in room.patterns(grouped=True)},
        "bounds_checks": len(translation.bounds),
        "controls": [],
    }
    parts["CONTROLS"] = ""
    if controls:
        parts["CONTROLS"], report["controls"] = negative_controls(program, previous, parts)
    code = Path(__file__).with_name("GroupedCore.lean.in").read_text(encoding="utf-8")
    for key, value in parts.items():
        token = "@" + key + "@"
        require(code.count(token) == 1, "grouped template token " + token)
        code = code.replace(token, value)
    return code, report
