"""Verify the argument domains at each static transfer to the release CRC64-XZ helper."""
import argparse
from dataclasses import replace
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE))
import frame_closed
import frame_read
import frame_write
from core_expr import Terms, boolean
from core_lrat import replay as check_lrat
from flow import signed, words
from frame_kernel import FORMAL, audit_module
from macho import Image, require
from norito import sha, write_json
from prepared_frame import MASK, Stack, lit

HELPER = "_mk_crc64_xz_copy"


class Sites:
    """Record the PC from the same fetch that dispatches the lifted BL."""
    def summarize_block(self, symbol, pc, code):
        self.current_pc = self.image.address(symbol) + 4 * pc
        return super().summarize_block(symbol, pc, code)


class PublicCalls(Sites):
    def call(self, dest):
        if dest == self.ids["crc"]:
            self.observed.add(self.current_pc)
            dst, src, count = (self.reg[i] for i in range(3))
            source_base, source_size = self.source_loan()
            self.add_span(src, count, source_base, source_size)
            if self.copy:
                self.add_span(dst, count, self.out, self.cap)
                src_end = self.op(src, "+", count)
                dst_end = self.op(dst, "+", count)
                self.goals.append(self.op(self.op(src_end, "<=", dst), "||",
                                          self.op(dst_end, "<=", src)).term)
            else:
                require(dst.sample == 0, "unexpected CRC destination")
                self.eq(dst, lit(0))
        super().call(dest)

    def add_span(self, ptr, count, base, size):
        for prop in (
            self.op(ptr, "!=", lit(0)),
            self.op(count, "!=", lit(0)),
            self.op(base, "<=", ptr),
            self.op(ptr, "<=", self.op(lit(MASK), "-", count)),
            self.op(self.op(ptr, "+", count), "<=", self.op(base, "+", size)),
        ):
            require(prop.sample, "CRC span exceeds its source or destination")
            self.goals.append(prop.term)


class Writer(PublicCalls, frame_write.PathProof):
    def source_loan(self):
        return (self.src, self.src_len) if self.copy else (self.out, self.cap)


class Reader(PublicCalls, frame_read.Reader):
    def source_loan(self):
        return self.data, self.cap


class Closed(Sites, frame_closed.Fixture):
    def call(self, dest):
        if self.ids[dest] == "crc":
            ptr = self.get(1)
            count = frame_closed.scalar(self.get(2))
            require(frame_closed.scalar(self.get(0)) == 0 and isinstance(ptr, Stack), "invalid fixture CRC loan")
            self.observed[self.current_pc] = (-self.sp.offset, -ptr.offset, count)
        super().call(dest)


def inventory(image, core):
    target = image.address(HELPER)
    names = {addr: core["fns"][i]["name"] for i, (addr, _) in image.core_entries(core).items()}
    callers = {}
    for start in image.starts:
        ws = words(image._function_bytes(start))
        for i, word in enumerate(ws):
            if word >> 26 not in (5, 37):
                continue
            pc = start + 4*i
            if pc + 4*signed(word % 2**26, 26) != target or start == target and word >> 26 == 5:
                continue
            require(start in names and names[start]["module"] == "frame", "unsupported CRC64 caller")
            callers.setdefault(names[start]["name"], []).append((pc, word))
    require(set(callers) == {"seal_frame", "write_frame", "open_frame", "crc64_xz",
                             "checksum_and_alignment", "rejects_malformed_frames"}, "incomplete caller set")
    return callers


def cases(name):
    if name != "open_frame":
        s = frame_write.Sample()
        return [s, *(replace(s, **change) for change in (
            {"length":40}, {"length":0}, {"length":120}, {"cap":20},
            {"length":125829120, "cap":134217728, "src":134217728}, {"schema":9},
            {"src":3}, {"length":80,"src":100}, {"align":3}, {"align":3,"length":100000000},
        ))]
    sample = frame_read.Sample()
    samples = [replace(sample, **change) for change in ({"used":4}, {"used":200}, {"tag":0}, {"align":3})]
    for align, layout, start in [(8,0,40),(16,2,40),(16,0,48),(32,0,64),(64,0,64)]:
        s = replace(sample, align=align, layout=layout)
        samples.extend(replace(s, used=n) for n in (start-1,start,start+5,start+7))
        samples.extend(replace(s, used=start+n, size=n, crc=crc) for n in (0,5) for crc in (0,65,4321))
        if start > 40:
            samples.append(replace(s, used=start+5, padding=0))
    return samples


def public_goal(image, core, name, sites):
    reader = name == "open_frame"
    fn, ids = (frame_read if reader else frame_write).bind(image, core)
    terms = Terms()
    cover, obligations = boolean(False), boolean(True)
    observed = set()
    paths = set()
    for sample in cases(name):
        state = (Reader if reader else Writer)(image, ids, terms, name, sample)
        state.observed, state.copy = observed, name == "write_frame"
        if reader:
            selected, holds, domain = state.result(fn[name])
        else:
            selected, holds = state.result(fn[name])
            domain = state.conjunction(w.term for w in state.domain)
        paths.add(selected)
        cover = terms.either(cover, selected)
        obligations = terms.both(obligations, terms.either(terms.no(selected), holds))
    require(observed == {pc for pc,_ in sites}, "CRC call missed by public lift")
    claim = terms.either(terms.no(domain), terms.both(cover, obligations))
    tactic = "bv_decide (config := {binaryProofs := false, trimProofs := false, timeout := 600})"
    return terms.theorem("crcLoan", claim, tactic), len(paths)


def lean(out, name, source, *, sat=False, previous=None, paths=()):
    out.mkdir(parents=True, exist_ok=True)
    file = out / (name + ".lean")
    file.write_text(source)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(str(p) for p in (out, *paths)))
    opts = []
    if sat:
        opts = [f"-Dsat.solver={HERE / 'core_lrat.py'}"]
        env["MAKOTO_CORE_LRAT_DIR"] = str(out)
        env.pop("MAKOTO_CORE_REPLAY_DIR", None)
        if previous is not None:
            env["MAKOTO_CORE_REPLAY_DIR"] = str(previous)
        else:
            env["MAKOTO_CORE_CADICAL"] = subprocess.check_output(
                ["lake", "env", "which", "cadical"], cwd=FORMAL, text=True).strip()
    subprocess.run(["lean", *opts, "-DwarningAsError=true", "-R", out, "-o", file.with_suffix(".olean"), file],
                   cwd=FORMAL, env=env, check=True)
    subprocess.run(["leanchecker", name], cwd=FORMAL, env=env, check=True)
    if sat:
        check_lrat(out/"problem.cnf", out/"refutation.lrat")


def run(imagefile, corefile, out, previous=None, *, refutations=None):
    """Rebuild all obligations from this image. Reusable LRAT requires identical regenerated DIMACS."""
    require(not (previous and refutations), "supply a full checksum replay or just its refutations")
    archived = previous or refutations
    image, core = Image(imagefile), json.loads(corefile.read_bytes())
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    transfers = inventory(image, core)
    entries = image.core_entries(core)
    ids = {addr: core["fns"][i]["name"]["name"] for i, (addr, _) in entries.items()
           if core["fns"][i]["name"]["module"] == "frame"}
    ids[image.address(HELPER)] = "crc"
    rows = []
    wrapper = Path(__file__).with_name("CrcSpan.lean")
    lean(out, "CrcSpan", wrapper.read_text())
    source = [Path(__file__).with_name("checksum_domains.lean.inc").read_text(),
              "set_option linter.unusedVariables false"]
    for i, (start, body) in entries.items():
        name = core["fns"][i]["name"]["name"]
        if core["fns"][i]["name"]["module"] != "frame" or name not in transfers:
            continue
        sites = transfers[name]
        shape = sha(body)
        if name in {"seal_frame", "write_frame", "open_frame"}:
            proof, paths = public_goal(image, core, name, sites)
            imports = "import Lean\nimport Std.Tactic.BVDecide\n"
            folder = out/name
            if name == "write_frame":
                audit_module(folder, "SliceDistance")
                imports += "import audit.Norito.SliceDistance\n"
            if name == "open_frame":
                audit_module(folder, "FramePadding")
            opts = "set_option maxRecDepth 65536\nset_option linter.unusedVariables false\nset_option maxHeartbeats 4000000\n"
            audit = (HERE/"core_axioms.lean.inc").read_text() + "\nrun_cmd checkCoreAxioms `crcLoan true\n"
            lean(folder, "CrcLoan", imports + opts + proof + audit, sat=True,
                 previous=archived/name if archived else None)
            for pc, _ in sites:
                rows.append(dict(caller=name, pc=pc, function_sha256=shape, exhaustive_paths=paths,
                                 effect="disjoint copy" if name == "write_frame" else "read only",
                                 cnf_sha256=sha((folder/"problem.cnf").read_bytes()),
                                 lrat_sha256=sha((folder/"refutation.lrat").read_bytes())))
        elif name == "crc64_xz":
            target = image.address(HELPER)
            source += [f"private def wrapper := #{list(words(body))}",
                       f"theorem crcWrapper : decode wrapper {start} = some {target} := by decide +kernel",
                       "theorem crcWrapperLoans (base lo hi size : Nat) (loan : base+size < 2^64)",
                       "    (nonnull : size > 0 → base > 0) (ordered : lo ≤ hi) (bounded : hi ≤ size) :",
                       f"    ∀ dst src count, exec wrapper {start} base lo hi size = some (.tail {target} dst src count) →",
                       "    dst = 0 ∧ Readable base size src count :=",
                       "  wrapperDomain crcWrapper base lo hi size loan nonnull ordered bounded"]
            require(len(sites) == 1 and sites[0][1] >> 26 == 5, "expected one CRC tail")
            rows.append(dict(caller=name, pc=sites[0][0], function_sha256=shape, effect="read only"))
        else:
            state = Closed(image, ids)
            state.observed = {}
            source.append(state.check(f"_mk_fn{i}"))
            for pc, _ in sites:
                row = dict(caller=name, pc=pc, function_sha256=shape)
                if pc in state.observed:
                    depth, displacement, count = state.observed[pc]
                    source += [f"example (sp : Nat) (valid : {depth} < sp ∧ sp < 2^64) :",
                               f"    Readable (sp-{depth}) {depth} (sp-{displacement}) {count} :=",
                               f"  fixtureDomain sp {depth} {displacement} {count} valid (by decide)"]
                    row.update(effect="private stack read", depth=depth, displacement=displacement, count=count)
                else:
                    require((f"_mk_fn{i}", (pc-start)//4) not in state.seen, "unclassified fixture call")
                    row["effect"] = "unreachable on closed path"
                rows.append(row)
    lean(out, "ChecksumDomains", "\n".join(source)+"\n")
    report = dict(image_sha256=sha(image.data), core_sha256=sha(corefile.read_bytes()),
                  helper=HELPER, target=image.address(HELPER), seed_abi="the callee initializes and finalizes CRC64-XZ internally",
                  sites=sorted(rows,key=lambda r:r["pc"]),
                  assumptions=["valid source loans and private Darwin stack", "stable process canary",
                               "certified frame and CRC64 helper semantics"])
    if previous:
        require(json.loads((previous/"domains.json").read_bytes()) == report, "checksum domain replay mismatch")
    write_json(out/"domains.json", report)
    return report


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for option in ("image", "core", "out"):
        p.add_argument("--"+option, required=True, type=Path)
    evidence = p.add_mutually_exclusive_group()
    evidence.add_argument("--replay", type=Path, help="require the full same-image report to match")
    evidence.add_argument("--refutations", type=Path, help="recheck archived LRAT on identical regenerated problems")
    a = p.parse_args()
    result = run(a.image, a.core, a.out, a.replay.resolve() if a.replay else None,
                 refutations=a.refutations.resolve() if a.refutations else None)
    print("Verified CRC64 transfers:", len(result["sites"]))
