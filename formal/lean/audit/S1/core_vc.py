"""Check signed CoreVC statements, production examples and source controls."""
import argparse
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

import check
import production
from production import flow_terms

HERE = Path(__file__).resolve().parent
RENDER = HERE / "render"


def goal(g):
    return production.render_terms("core-row", g, projection=False, signed=True, kamotsu=flow_terms.compiler)


def inventory(info):
    return production.render_terms("core-inventory", info, projection=False, signed=True, kamotsu=flow_terms.compiler)


@lru_cache(maxsize=1)
def templates():
    return {p.name.removesuffix(".lean.in"): p.read_text(encoding="utf-8")
            for p in (RENDER / "templates/corevc").glob("*.lean.in")}


class CoreAudit:
    """Supply raw observations to s1_render and replay the resulting Lean modules."""

    def __init__(self, family):
        self.family = family
        config = json.loads((RENDER / "fixtures/corevc.json").read_bytes())
        self.fixture = config[family]
        self.modules = config["common"] + self.fixture["modules"]
        self.scope = self.fixture["namespace"]
        self.source = HERE / {
            "sample": "core_vc/main.mkt", "widths": "core_vc/widths.mkt",
        }.get(family, f"core_vc_{family}/main.mkt")

    def render(self, mode, *, name=None, raw=b"", info=None, controls=True):
        packet = dict(mode=mode, fixture=self.fixture, family=self.family, name=name,
                      info=info, controls=controls)
        if mode not in ("edit", "plan"):
            packet["templates"] = templates()
        tree = production.tree(json.loads(raw)) if mode in ("witness", "module") else ""
        with tempfile.TemporaryDirectory(prefix="s1-core-vc-") as tmp:
            try:
                return production.render_run(Path(tmp), flow_terms.compiler, "--core",
                                             production.canonical(packet), raw, tree)
            except subprocess.CalledProcessError as exc:
                raise ValueError(f"invalid {self.family} {name or ''} {mode}") from exc

    def witness(self, name, raw, info):
        # The separate native receipt audit imports the projection without
        # the statement proofs. Its derivation of validity is independent.
        return self.render("witness", name=name, raw=raw, info=info).decode()

    def observe(self, exe, work, tool, count, controls):
        src = self.source.read_bytes()
        primary = self.fixture["main"]
        prefix = self.fixture["module"]
        cases = [(primary, None)]
        if controls:
            cases.extend((e["name"], e["error"]) for e in self.fixture["controls"])
        records = []
        generated = []
        for name, error in cases:
            candidate = self.render("edit", name=name, raw=src) if error else src
            raw, info = production.observe(exe, work, candidate, b"", flow=True, flow_count=count)
            if tool:
                production.verify_release(tool, raw, info, sources=(candidate, b""),
                                          open_ids=[error] if error else [])
            print(f"{name} observed {len(raw)} Core bytes and {count} goals, {info['core']}", flush=True)
            module = prefix + ("Data" if self.family == "widths" else name if error else "Observed")
            data = self.render("module", name=name, raw=raw, info=info)
            (work / f"{module}.lean").write_bytes(data)
            generated.append(module)
            if self.family == "widths":
                return dict(core=info["core"], bytes=len(raw),
                            obligations=[g["id"] for g in info["goals"]]), generated
            if not error:
                statements = self.render("statements", info=info)
                (work / f"{prefix}Statements.lean").write_bytes(statements)
            if self.family == "sample":
                records.append(dict(module=module, core=info["core"], bytes=len(raw),
                                    obligations=[g["id"] for g in info["goals"]], open=error))
            else:
                records.append(dict(name=name, core=info["core"], bytes=len(raw),
                                    goals=[(g["id"], g["digest"]) for g in info["goals"]], open=error))
        return records, [*generated, prefix + "Statements"]

    def replay(self, work, generated, names, controls, jobs):
        extra = self.fixture["example"].copy()
        check.prepare(work, check.SUPPORT, self.modules, jobs)
        if self.family == "widths":
            check.replay(work, "CoreVCWidthData")
            check.prepare(work, [], extra, jobs)
        else:
            if self.family == "sample" and controls:
                extra.append("CoreVCFaults")
            for name in extra:
                shutil.copyfile(HERE / f"{name}.lean", work / f"{name}.lean")
            check.replay_group(work, [*generated, *extra], jobs)
        checked = [*generated, *extra] if self.family == "sample" else extra
        check.audit(work, ["AxiomCheck", *checked], names)
        return [*check.SUPPORT, *self.modules, *generated, *extra]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--controls", action="store_true", help="include the three sample source edits")
    for name in ("widths", "calls", "rec", "loop"):
        mode.add_argument("--" + name, dest="family", action="store_const", const=name)
    parser.set_defaults(family="sample")
    parser.add_argument("--release", action="store_true")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--kamotsu", type=Path, help="also check native release, lock and refusals")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    flow_terms.compiler = args.kamotsu
    table = args.family in ("calls", "rec", "loop")
    controls = args.controls or table
    if args.jobs < 1 or (table and args.jobs > 5):
        parser.error("jobs must be in 1..5" if table else "jobs must be positive")
    audit = CoreAudit(args.family)
    plan = json.loads(audit.render("plan", controls=controls))
    with tempfile.TemporaryDirectory(prefix="s1-corevc-") as tmp:
        work = Path(tmp)
        tool = args.kamotsu
        digest = None
        if table:
            version = (check.LEAN / "lean-toolchain").read_text().strip().split(":v")[-1]
            lean = subprocess.check_output(["lean", "--version"], text=True).strip()
            if not lean.startswith(f"Lean (version {version},"):
                raise SystemExit(f"expected Lean {version}")
            if tool:
                tool = work / "kamotsu"
                shutil.copyfile(args.kamotsu.resolve(strict=True), tool)
                tool.chmod(0o555)
                digest = sha256(tool.read_bytes()).hexdigest()
                print(f"Frozen kamotsu sha256 {digest}", flush=True)
        exe = production.observer(work, HERE / "production.rs", args.release,
                                  extra_crates=("makoto_core", "serde_json"))
        records, generated = audit.observe(exe, work, tool, plan["count"], controls)
        names = plan["conclusions"]
        replayed = audit.replay(work, generated, names, controls, args.jobs)
        if digest and sha256(tool.read_bytes()).hexdigest() != digest:
            raise ValueError("compiler changed during audit")
        if args.report:
            checks = tool is not None
            pin = plan["statement_digest"]
            if table:
                report = dict(lean=lean, compiler_sha256=digest, native_checks=checks,
                              statement_digest=pin, observations=records, conclusions=names, replayed=replayed)
            elif args.family == "widths":
                report = dict(replayed=replayed, conclusions=names, statement_digest=pin,
                              native_checks=checks, **records)
            else:
                report = dict(statement_digest=pin, conclusions=names, replayed=replayed,
                              native_checks=checks, observations=records)
            args.report.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
