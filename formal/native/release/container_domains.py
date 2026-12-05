"""Check the ABI, loan and span domains of calls to the release prefix reader."""

import hashlib
import json
import os
from pathlib import Path
import subprocess

from collection_calls import Ptr
from flow import signed, words
from macho import require
from norito import ROOT, write_json

PREFIX = "payload::get_prefix"
UTF = "simdutf8::valid_utf8"


class TracePC:
    """Expose the actual instruction about to execute without changing the lifted routine."""
    def __init__(self, routine):
        self.routine = routine
        self.base = routine.base
        self.pc = None

    def get(self, pc):
        self.pc = pc
        return self.routine.get(pc)


class Domains:
    def __init__(self, image, core):
        entries = image.core_entries(core)
        self.routines = {core["fns"][i]["name"]["module"]+"::"+core["fns"][i]["name"]["name"]: v
                         for i, v in entries.items()}
        self.names = {v[0]: k for k, v in self.routines.items()}
        self.events = {}
        self.image_hash = hashlib.sha256(image.data).hexdigest()
        self.core_hash = hashlib.sha256(json.dumps(core, sort_keys=True, separators=(",", ":")).encode()).hexdigest()

    def trace(self, caller, state, routine, targets):
        trace = TracePC(routine)
        branch = state.branch_link

        def observe(address, expected):
            self.record(caller, trace.pc, state, address)
            branch(address, expected)

        state.branch_link = observe
        try:
            state.exec(trace, targets)
        finally:
            del state.branch_link  # Do not retain the state via the bound method closure.

    def record(self, caller, pc, state, dest):
        callee = self.names[dest]
        require(callee in {PREFIX, UTF}, "not a reader handoff")
        abi = state.x
        desc = abi[0]
        frame = state.frame
        require(frame > 0 and frame % 16 == 0 and state.read(desc, 16) == state.read(Ptr("desc"), 16),
                "reader call lost the input slice or stack alignment")
        require(desc.area in {"desc", "stack"}, "unrelated descriptor loan")
        desc_offset = desc.off+frame if desc.area == "stack" else None
        hidden_offset = None
        kind = "raw"
        if callee == PREFIX:
            result = abi[8]
            require(result.area == "stack" and abi[3] in (0, 1) and abi[2] == "end",
                    "release prefix requires a private result, canonical bool and input end")
            state.range(result, 24)
            hidden_offset = result.off + frame
            require(hidden_offset % 8 == 0, "unaligned indirect Option<Word> result")
            if desc_offset is not None:
                require(desc_offset+16 <= hidden_offset or hidden_offset+24 <= desc_offset,
                        "prefix result overwrites its descriptor")
            if abi[1] == "firstEnd":
                require(caller == "collections::next_entry" and state.count == 1 and
                        state.prefix_ok[0] and state.bounds[0] <= 0, "unguarded second map prefix")
                kind = "secondField"
            elif abi[1] == "afterTag":
                require(state.first < 0 and state.bound <= 0, "unchecked tag increment")
                kind = "afterTag"
            else:
                require(abi[1] == "pos", "unexpected first cursor provenance")
        else:
            require(caller == "payload::read_string" and (abi[1], abi[2]) == ("fieldStart", "fieldEnd")
                    and state.prefix_ok and state.room_order <= 0 and state.events == ["span"],
                    "unchecked UTF-8 subspan")
            kind = "textExtent"
        observed = (callee, frame, desc_offset, hidden_offset, kind)
        key = caller, pc
        require(self.events.setdefault(key, observed) == observed, "ambiguous native domain at callsite")

    def manifest(self):
        records = []
        missing = []
        for caller, (start, code) in self.routines.items():
            ws = words(code)
            for i, w in enumerate(ws):
                if w >> 26 not in (5, 37):
                    continue
                dest = start + 4*(i+signed(w & 0x3ffffff, 26))
                callee = self.names.get(dest)
                if callee != PREFIX and (caller, callee) != ("payload::read_string", UTF):
                    continue
                pc = i*4
                if caller in {"payload::read_count", "payload::read_length"}:
                    # The 3-word tail wrapper reuses the caller's hidden result and
                    # descriptor and normalizes the layout discriminant in W3.
                    require(i == 2 and len(ws) == 3, "changed tail wrapper")
                    obs = (callee, 0, None, None, "tail")
                else:
                    obs = self.events.get((caller, pc))
                    if obs is None:
                        missing.append((caller, start+pc))
                        continue
                require(obs[0] == callee, "reader witness callee differs from native branch")
                _, frame, desc, hidden, kind = obs
                records.append(dict(caller=caller, address=start+pc, callee=callee, target=dest,
                                    caller_base=start, word_index=i, frame=frame, descriptor_offset=desc,
                                    result_offset=hidden, cursor=kind))
        require(len(records) == 16 and {k for k,_ in missing} == {"collections::empty_and_multi_element_sequences"}
                and len(missing) == 3, "incomplete reader domain inventory")
        return {"image_sha256": self.image_hash, "canonical_json_sha256": self.core_hash, "sites":records,
                "excluded_fixture_sites":[{"caller":k,"address":p} for k,p in missing]}

    def prove(self, out, replay=None):
        out.mkdir(exist_ok=True, parents=True)
        manifest = self.manifest()
        if replay is not None:
            require(json.loads(Path(replay).read_bytes()) == manifest, "stale release reader domain evidence")
        header = (Path(__file__).with_name("container_domains.lean.inc")).read_text()
        lines = [header]
        for n, row in enumerate(manifest["sites"]):
            caller = row["caller"]
            base, code = self.routines[caller]
            ws = words(code)
            idx, frame = row["word_index"], row["frame"]
            slot, desc = row["result_offset"], row["descriptor_offset"]
            op = row["cursor"]
            lines += [f"section site{n}", f"private def code{n} : Array Nat := #{list(ws)}",
                      f"example : targetAt code{n} {base} {idx} {str(op=='tail').lower()} = some {row['target']} := by decide +kernel"]
            if op == "tail":
                check = (0x7100087f, 0x1a9f17e3) if caller.endswith("read_count") else (0x7100007f, 0x1a9f07e3)
                lines += [f"example : code{n}[0]! = {check[0]} ∧ code{n}[1]! = {check[1]} := by decide +kernel"]
            else:
                lines += [f"example : frameSize code{n}[0]! = some {frame} := by decide +kernel"]
                if slot is not None:
                    k = next((j for j in range(idx-1, -1, -1) if ws[j] == 0x910003e8+(slot<<10)), None)
                    require(k is not None, "missing native private result address setup")
                    lines.append(f"example : code{n}[{k}]! = 0x910003e8 + {slot}*1024 := by decide +kernel")
                    lines.append(f"example : resultSlot {frame} {slot} := by decide +kernel")
                if desc is not None:
                    lines.append(f"example : {desc} % 8 = 0 ∧ {desc}+16 ≤ {frame} := by decide +kernel")
                    if slot is not None:
                        lines.append(f"example : {desc}+16 ≤ {slot} ∨ {slot}+24 ≤ {desc} := by decide +kernel")
            if op in {"secondField", "textExtent"}:
                guard = "mapGuard" if op == "secondField" else "textGuard"
                lines.append(f"example : matchesBefore code{n} {idx} {guard} = true := by decide +kernel")
                text = str(op == "textExtent").lower()
                lines += [f"theorem site{n}_bounded (ok : Bool) (pos next count stop size : Nat)",
                          "    (post : ok = true → PrefixPost pos next stop size) :",
                          f"    runGuard code{n} {idx} {text} ok next count stop = some (if ok then handoff next count stop else none) ∧",
                          f"    (∀ final, runGuard code{n} {idx} {text} ok next count stop = some (some final) →",
                          "      next ≤ final ∧ final ≤ stop ∧ final ≤ size ∧ final < 2^64) := by",
                          f"  exact guardDomain code{n} {idx} {text} ok pos next count stop size (by decide +kernel) post"]
            elif op == "afterTag":
                lines.append(f"theorem site{n}_tagged (pos stop size : Nat) (h : pos < stop ∧ stop ≤ size ∧ size < 2^64) :")
                lines.append("    pos+1 ≤ stop ∧ pos+1 < 2^64 := tagDomain pos stop size h")
            lines.append(f"end site{n}")
        file = out/"ReaderDomains.lean"
        file.write_text("\n".join(lines)+"\n")
        env = dict(os.environ, LEAN_PATH=str(out.resolve()))
        formal = ROOT/"formal/lean"
        subprocess.run(["lake","env","lean","-DwarningAsError=true","-R",str(out.resolve()),"-o",
                        str(file.with_suffix(".olean").resolve()),str(file.resolve())], cwd=formal, env=env, check=True)
        subprocess.run(["lake","env","leanchecker","ReaderDomains"],cwd=formal,env=env,check=True)
        write_json(out/"domains.json", manifest)
        return manifest
