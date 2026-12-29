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
from core_expr import Terms, boolean, num
from core_binding import replay as check_lrat, FORMAL, audit_module, encoded, run_checker
from macho import Image, require, words
from norito import sha, write_json
from prepared_frame import MASK, Stack, lit

HELPER = "_mk_crc64_xz_copy"


def crc_packet(mode, *parts):
    options = [HERE/'release'] if mode == 'projections' else []
    return run_checker('release/crc_schedule', [mode], parts, trailing=options)


def read_sources(image, phase, caller=None):
    """Expose the independent scalar trace and original linked words to the Makoto projections."""
    from crc64_edges import read_trace

    helper, code = image.symbol(HELPER)
    table = image.address('_mk_crc64_byte')
    metadata = dict(phase=phase, addresses=[helper, table], caller=caller)

    def observe(data):
        forms = b''
        if phase in ('entry', 'machine'):
            metadata['trace'], forms = read_trace(image, words(data))
        return json.loads(crc_packet('projections', data, encoded(metadata), forms, image.read(table, 2048)))

    observed = observe(code)
    if phase == 'entry':
        for change in observed['detail']['mutations']:
            changed = crc_packet('edit', code, encoded(change))
            try:
                alternate = observe(changed)
            except (ValueError, TypeError, KeyError, IndexError, AssertionError):
                continue
            require(alternate['modules'] != observed['modules']
                    or alternate['detail']['paths'] != observed['detail']['paths'],
                    f'undetected prologue mutation at PC {change[0]}')
    return observed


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


def machine_input(image, entries):
    return encoded(dict(functions=image._functions, entries=[[i, addr] for i, (addr, _) in entries.items()],
                        target=image.address(HELPER)))


def inventory(image, core, *, entries=None):
    """Scan all mapped code, including functions without a retained Core pointer."""
    if entries is None:
        entries = image.core_entries(core)
    names = encoded(dict(fns=[dict(name=fn["name"]) for fn in core["fns"]]))
    sites = run_checker("release/crc_loans", ["inventory"], [image.data, machine_input(image, entries), names])
    return {name: list(map(tuple, visits)) for name, visits in json.loads(sites).items()}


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


# Independent instruction execution supplies the SSA traces and witnesses.
# term_projection checks the linked transfers, coverage and rejection reasons.
class WriterRegisters(Sites, frame_write.PathProof):
    saved_call = None

    def call(self, target):
        if target == self.ids['crc']:
            require(self.saved_call is None, 'second CRC call on one writer path')
            self.saved_call = self.current_pc, None, tuple(self.reg[i].term for i in range(3))
        return super().call(target)


class ReaderRegisters(Sites, frame_read.Reader):
    saved_call = None
    published = False

    def access(self, address, size, value=None):
        # Every prefix scratch access remains in the caller's observed 96-byte frame.
        if isinstance(address, Stack):
            require(-96 <= address.offset and address.offset+size <= 0, 'reader scratch outside caller frame')
        elif value is not None:
            self.published = True
        return super().access(address, size, value)

    def call(self, target):
        if target == self.ids['inspect_header_bounded']:
            require(self.sp == Stack(-96) and self.reg[8] == Stack(-96),
                    'invalid nested header frame or indirect result slot')
        if target == self.ids['crc']:
            require(self.saved_call is None and not self.published, 'unexpected public write or repeated CRC before BL')
            require(isinstance(self.sp, Stack), 'invalid caller SP at CRC')
            self.saved_call = self.current_pc, self.sp.offset, tuple(self.reg[i].term for i in range(3))
        return super().call(target)


def call_projection(image, core, *, reader):
    from release.header_writer import projection

    name = 'open_frame' if reader else 'seal_frame'
    symbols, targets = (frame_read if reader else frame_write).bind(image, core)
    cpu_type = ReaderRegisters if reader else WriterRegisters
    terms = Terms()
    route = boolean(False) if reader else num(0, 2)
    rows, events = {}, []
    pc = None
    for sample in cases(name):
        cpu = cpu_type(image, targets, terms, name, sample)
        guard = cpu.result(symbols[name])[0]
        call = None
        if cpu.saved_call is not None:
            pc, sp, regs = cpu.saved_call
            call = [pc, sp, [v.name for v in regs]]
            rows.setdefault(guard, regs)
        if reader:
            if call is not None:
                events.append([guard.name, [], call])
        else:
            events.append([guard.name, cpu.events, call])
            tag = 2 if call is not None else int(bool(cpu.events))
            route = terms.select(guard, num(tag, 2), route)
    require(pc is not None, 'no CRC call observed')
    if reader:
        values = [num(0, 64)] * 3
        for guard, regs in rows.items():
            route = terms.either(route, guard)
            values = [terms.select(guard, reg, value) for reg, value in zip(regs, values)]
        roots = [[route, *values]]
        template = HERE/'release/term_projection/open_registers.lean.inc'
    else:
        roots = [next(iter(rows.values())), [route]]
        template = HERE/'release/prepared_crc_call.lean.inc'
    packet = projection('crc-reader' if reader else 'crc-writer', terms, roots, events=events,
                        pc=pc, target=targets['crc'], bl=int.from_bytes(image.read(pc, 4), 'little'),
                        template=template.read_text())
    record, source = packet.split('\n', 1)
    return source, json.loads(record)


def call_controls(image, core, *, family, site=None):
    from release.header_writer import render

    if family == 'writer':
        base, code = site-12, image.read(site-12, 16)
    else:
        names, targets = frame_read.bind(image, core)
        symbol = names['open_frame']
        base, code = image.symbol(symbol)
    facts = dict(family=family, base=base, code=words(code))
    errors = []
    for label, pc, replacement in json.loads(render('crc-controls', facts)):
        class Changed:
            def __getattr__(self, key):
                return getattr(image, key)

            def symbol(self, name):
                if family != 'writer':
                    require(name == symbol, 'unexpected mutation symbol')
                start, body = image.symbol(name)
                offset = pc - start
                if 0 <= offset <= len(body) - 4:
                    body = body[:offset] + replacement.to_bytes(4, 'little') + body[offset+4:]
                return start, body

        try:
            if family == 'writer':
                call_projection(Changed(), core, reader=False)
            elif family == 'reader':
                ReaderRegisters(Changed(), targets, Terms(), 'open_frame', frame_read.Sample()).result(symbol)
            else:
                sample = frame_read.Sample(actual=4322) if label == 'positive' else frame_read.Sample(used=40, size=0)
                frame_read.Reader(Changed(), targets, Terms(), 'open_frame', sample).result(symbol)
        except ValueError as error:
            errors.append(str(error))
        else:
            raise ValueError('accepted changed CRC caller: ' + label)
    report = json.loads(render('crc-rejections', dict(facts, errors=errors)))
    if family != 'comparison':
        return report
    return dict(crc_comparisons=report,
                header_padding_and_output=frame_read.mutation_controls(image, symbol, targets, 'open_frame'))


def header_stack(image, entries):
    from release.header_writer import render
    from release.link_slot_memory_header import Bounded, bounded_cases

    limits = set()
    class Header(Bounded):
        def access(self, address, size, value=None):
            if isinstance(address, Stack):
                require(-64 <= address.offset and address.offset + size <= 0,
                        'bounded header accesses memory outside its frame')
            return super().access(address, size, value)

        def call(self, target):
            require(self.sp == Stack(-64), 'bounded header moved SP before read_word')
            limits.add(target)
            return super().call(target)

    fid, _, body = entries['inspect_header_bounded']
    ids = {key: entry[1] for key, entry in entries.items()}
    symbol = f'_mk_fn{fid}'
    seen = set()
    for sample, maximum in bounded_cases():
        cpu = Header(image, ids, Terms(), sample, maximum)
        cpu.result(symbol)
        seen.update(cpu.seen)

    return json.loads(render('open-stack', dict(
        bytes=len(body), symbol=symbol, seen=sorted(seen), targets=sorted(limits),
        read_word=ids['read_word'], code=words(entries['read_word'][2]))))


def open_result(image, core):
    from release.header_writer import projection

    symbols,ids=frame_read.bind(image,core)
    entry=symbols['open_frame']
    address,body=image.symbol(entry)
    terms=Terms()
    outputs=[num(0,64)]*3
    coverage,checks=boolean(False),boolean(True)
    traces,visited={},set()
    for sample in cases('open_frame'):
        run=frame_read.Reader(image,ids,terms,'open_frame',sample)
        guard,claims,_=run.result(entry)
        visited.update(run.seen)
        stores=tuple(run.result_bytes[i].term for i in range(24))
        if guard in traces:
            require(traces[guard]==(claims,stores),'ambiguous native reader branch')
            continue
        traces[guard]=claims,stores
        coverage=terms.either(coverage,guard)
        checks=terms.both(checks,terms.either(terms.no(guard),claims))
        for index in range(3):
            value=num(0,64)
            for j in range(8):
                byte=terms.resize(stores[8*index+j],64)
                value=terms.op(value,'|||',terms.op(byte,'<<<',num(8*j,64)))
            outputs[index]=terms.select(guard,value,outputs[index])

    checked = terms.both(coverage, checks)
    packet = projection('open-result', terms, [[checked, *outputs]], address=address, paths=len(traces),
                        symbol=entry, seen=sorted(visited), bytes=len(body),
                        template=(HERE/'release/term_projection/open_observed.lean.inc').read_text())
    record, source = packet.split('\n', 1)
    return source, json.loads(record)


def checksum_calls(image,core):
    """Read the actual read-only CRC BL on each path, including the empty bypass."""
    from release.header_writer import projection

    symbols,ids=frame_read.bind(image,core)
    terms=Terms()
    routes=boolean(False)
    class Calls(frame_read.Reader):
        invoked=False

        def call(self,target):
            if target==self.ids['crc']:
                require(not self.invoked,'unexpected repeated open_frame CRC')
                self.invoked=True
            super().call(target)
    for sample in cases('open_frame'):
        trace=Calls(image,ids,terms,'open_frame',sample)
        guard,_,_=trace.result(symbols['open_frame'])
        if trace.invoked:
            routes=terms.either(routes,guard)

    return projection('open-calls', terms, [[routes]],
                      template=(HERE/'release/term_projection/open_calls.lean.inc').read_text())


def lean(out, name, source, *, sat=False, previous=None, paths=()):
    out.mkdir(parents=True, exist_ok=True)
    file = out / (name + ".lean")
    file.write_text(source)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(str(p) for p in (out, *paths)))
    opts = []
    if sat:
        opts = [f"-Dsat.solver={HERE / 'core_lrat.sh'}"]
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
    image, raw = Image(imagefile), corefile.read_bytes()
    core = json.loads(raw)
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    entries = image.core_entries(core)
    transfers = inventory(image, core, entries=entries)
    ids = {addr: core["fns"][i]["name"]["name"] for i, (addr, _) in entries.items()
           if core["fns"][i]["name"]["module"] == "frame"}
    ids[image.address(HELPER)] = "crc"
    observed = {}
    lean(out, "CrcSpan", (HERE/"release/CrcSpan.lean").read_text())
    for i, (start, _) in entries.items():
        name = ids.get(start)
        if name not in transfers or name == "crc64_xz":
            continue
        if name in {"seal_frame", "write_frame", "open_frame"}:
            proof, paths = public_goal(image, core, name, transfers[name])
            folder = out/name
            if name == "write_frame":
                audit_module(folder, "SliceDistance")
            if name == "open_frame":
                audit_module(folder, "FramePadding")
            source = run_checker("release/crc_loans", [name],
                                 [proof.encode(), (HERE/"core_axioms.lean.inc").read_bytes()])
            lean(folder, "CrcLoan", source.decode(), sat=True, previous=archived/name if archived else None)
            observed[name] = dict(paths=paths, cnf=sha((folder/"problem.cnf").read_bytes()),
                                  lrat=sha((folder/"refutation.lrat").read_bytes()))
        else:
            state = Closed(image, ids)
            state.observed = {}
            symbol = f"_mk_fn{i}"
            claim = state.check(symbol)
            observed[name] = dict(claim=claim, calls=[[pc, *row] for pc, row in state.observed.items()],
                                  visited=sorted(start+4*p for fn, p in state.seen if fn == symbol))
    packet = run_checker("release/crc_loans", ["domains"], [
        image.data, machine_input(image, entries), raw, encoded(observed),
        (HERE/"release/checksum_domains.lean.inc").read_bytes()
    ])
    record, source = packet.split(b"\n", 1)
    report = json.loads(record)
    lean(out, "ChecksumDomains", source.decode())
    if previous:
        require(json.loads((previous/"domains.json").read_bytes()) == report, "checksum domain replay mismatch")
    write_json(out/"domains.json", report)
    return report



def crc_progress(imagefile, corefile, out, previous=None):
    """Replay the native helper and wrapper proofs, including archived single-module proofs."""
    from concurrent.futures import ThreadPoolExecutor
    import crc64_edges as cpu
    from release.acyclic_progress import compile_module

    image = Image(imagefile)
    symbol = HELPER if corefile is not None else "_mk_crc64_update"
    machine = cpu.check_machine(imagefile, symbol, False)
    address, raw = image.symbol(symbol)
    scan = json.loads(run_checker("release/crc_rank", ["scan"], [raw]))
    trace = cpu.progress_trace(image, address, words(raw), scan["loops"], corefile is None)
    start, caller, core = 0, b"", b""
    if corefile is not None:
        core = corefile.read_bytes()
        program = json.loads(core)
        target = {"module": "frame", "name": "crc64_xz"}
        fn, = [i for i, f in enumerate(program["fns"]) if f["name"] == target]
        start, caller = image.core_entries(program)[fn]
    archived = json.loads(previous.read_bytes()) if previous is not None else None
    legacy = archived is not None and "rank_chunks" not in archived
    mode, model = ("historical", "Legacy") if legacy else ("progress", "RankBase")
    template = ((HERE / "release/crc64_progress.lean.inc").read_bytes()
                + (HERE / "release/crc_rank" / (model + ".lean.inc")).read_bytes())
    inputs = [raw, encoded(dict(address=address, start=start, machine=machine, **trace)),
              template, caller, image.data, core]
    packet = json.loads(run_checker("release/crc_rank", [mode], inputs))
    report = packet["report"]
    out = out.resolve()
    lean(out, "Flow", (HERE / "Flow.lean").read_text())
    lean(out, "CrcSpan", (HERE / "release/CrcSpan.lean").read_text())
    if legacy:
        lean(out, "Crc64Progress", packet["base"])
    else:
        compile_module(out, "RankBase", packet["base"], [out])

        def compile_block(row):
            compile_module(out, f"RankBlock{row[0]}", row[2], [out])

        with ThreadPoolExecutor(max_workers=2) as pool:
            list(pool.map(compile_block, packet["blocks"]))
        compile_module(out, "Crc64Progress", packet["source"], [out])

    def compare(folder):
        def check(name, digest):
            require(sha((folder / (name + ".lean")).read_bytes()) == digest, "stale CRC64 source " + name)
        check("Crc64Progress", report["obligation_sha256"])
        if not legacy:
            chunks = report["rank_chunks"]
            check("RankBase", chunks["base_sha256"])
            for row in chunks["blocks"]:
                check(f"RankBlock{row['first']}", row["source_sha256"])

    compare(out)
    if previous is not None:
        require(archived == report, "stale CRC64 progress replay")
        compare(previous.parent)
    write_json(out / "progress.json", report)
    return report


TEMPLATES = HERE / 'release/crc_bindings'


def prefix_progress(image, core, out, previous=None):
    import crc16

    counts = crc16.run(image, core, release=True)
    entries = image.core_entries(core)
    named = {f['name']['name']: entries[i] for i, f in enumerate(core['fns'])
             if f['name']['module'] == 'literal'}
    addr, code = named['prefix_crc']
    location, wrapper = named['checksum']
    template = (HERE/'release/crc16_progress.lean.inc').read_bytes() + (TEMPLATES/'prefix.lean.inc').read_bytes()
    result = run_checker('release/crc_bindings', ['prefix'], [
        code, encoded([addr, location, counts['prefix_crc']]), template, wrapper
    ])
    record, source = result.split(b'\n', 1)
    report = json.loads(record)
    require(sha(source) == report['obligation_sha256'], 'CRC16 proof digest differs from generated source')
    lean(out.resolve(), 'Crc16Progress', source.decode())
    report.update(image_sha256=sha(image.data), core_identity=sha(json.dumps(core, sort_keys=True).encode()))
    if previous is not None:
        require(json.loads(previous.read_bytes()) == report and
                sha((previous.parent/'Crc16Progress.lean').read_bytes()) == report['obligation_sha256'],
                'stale CRC16 progress evidence')
    write_json(out/'progress.json', report)
    return report


def check_span(image, core, helper, out):
    index = next(i for i, fn in enumerate(core['fns'])
                 if fn['name'] == {'module': 'frame', 'name': 'crc64_xz'})
    spec = next(i for i, fn in enumerate(core['spec_fns'])
                if fn['name'] == {'module': 'frame', 'name': 'checksum'})
    start, code = image.core_entries(core)[index]
    dest, machine = image.symbol('_mk_crc64_xz_copy')
    facts = dict(fn=core['fns'][index], spec=spec, helper=helper, start=start, dest=dest, size=len(machine))
    generated = run_checker('release/crc_bindings', ['span'], [
        code, encoded(facts), (TEMPLATES/'span.lean.inc').read_bytes(), image.data
    ])
    record, source = generated.split(b'\n', 1)
    out = out.resolve()
    out.mkdir()
    lean(out, 'CrcSpan', (HERE/'release/CrcSpan.lean').read_text())
    lean(out, 'Candidate', source.decode())
    return json.loads(record)


if __name__ == "__main__" and sys.argv[1:2] == ["--memory"]:
    from crc64_edges import memory_proof

    parser = argparse.ArgumentParser(prog="crc64_memory.sh", description="Check the linked CRC64 copy and return.")
    parser.add_argument("--copy-only", action="store_true", help="check the vector and scalar store footprint")
    for option in ("image", "direct", "out"):
        parser.add_argument(option, type=Path)
    args = parser.parse_args(sys.argv[2:])
    result = memory_proof(args.image, args.direct, args.out, copy_only=args.copy_only)
    if args.copy_only:
        print(result["vector_stores"], result["scalar_stores"], result["scalar_classes"])
    else:
        print(result["theorem"], result["function_words"], result["scalar_classes"])
    sys.exit(0)


if __name__ == "__main__" and sys.argv[1:2] in (["--prefix"], ["--crc64"]):
    prefix = sys.argv[1] == "--prefix"
    parser = argparse.ArgumentParser(prog="crc16_progress.sh" if prefix else "crc64_progress.sh",
                                     description="Check linked PMULL checksum progress.")
    for option in ("image", "out"):
        parser.add_argument("--" + option, type=Path, required=True)
    if prefix:
        parser.add_argument("--core", type=Path, required=True)
    else:
        mode = parser.add_mutually_exclusive_group(required=True)
        mode.add_argument("--core", type=Path, help="release Core certificate for the public CRC64 span wrapper")
        mode.add_argument("--timed", action="store_true", help="verify the seeded _mk_crc64_update in the timing executable")
    parser.add_argument("--replay", type=Path)
    args = parser.parse_args(sys.argv[2:])
    if prefix:
        result = prefix_progress(Image(args.image), json.loads(args.core.read_bytes()), args.out, args.replay)
        print("Proved CRC16 returns:", list(result["entries"]))
    else:
        result = crc_progress(args.image, args.core, args.out, args.replay)
        print("Proved CRC64 loop and caller progress:", len(result["loop_sites"]))
    sys.exit(0)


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
