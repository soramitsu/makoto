"""Prove that a finite release call trace on admitted canaries never calls a fatal import."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from core_binding import encoded, run_checker
from macho import Image, PIN, annotate, linkage, require, signed, words
from norito import sha, write_json
from release.acyclic_progress import compile_module

# Keep this independent register decoder for the Saniwa observer and
# the cross-check against the Makoto site inventory.
def expected_guarded_entries(names):
    """Identify the guarded source entries in each qualified library revision."""
    expected = {
        "sha2::new", "sha2::update", "sha2::finalize", "sha2::digest", "sha2::digest224",
        "sha2::known_answers_and_padding", "sha2::incremental_across_blocks", "sha2::sha224_known_answer",
        "sha512::new", "sha512::update", "sha512::finalize", "sha512::digest",
        "sha512::widths_and_padding", "sha512::split_message_and_bad_width",
        "simdutf8::utf8_cross_word_and_bounded_tail", "frame::in_place_and_prepared_frames_agree",
        "frame::checksum_and_alignment", "frame::invalid_output_is_atomic",
        "frame::rejects_malformed_frames", "frame::streamed_header_and_checksum",
        "literal::literal_and_standard_checks", "literal::literal_roundtrip_and_capacity",
        "literal::literal_spelling_and_invalid_text", "payload::scalar_payloads",
        "payload::byte_and_string_payloads", "payload::option_result_and_field_boundaries",
        "payload::backpatch_nested_derived_fields", "sha256::schema_hash",
        "sha256::schema_digest_block_boundaries", "text::empty", "text::owns_validated_bytes_and_preserves_failures",
    }
    if "sha512::update_prefix" in names:
        expected.add("sha512::update_prefix")
    if "frame::inspect_header_bounded" in names:
        expected.add("frame::streamed_header_uses_the_protocol_payload_limit")
    return expected


def target(pc, word):
    return pc + 4 * signed(word & 0x3ffffff, 26)


def guard_load(code, pc):
    """Suggest the absolute guard GOT slot and scratch register for Lean's decoder."""
    adrp, ldr, dereference = code
    reg = adrp & 31
    require(adrp & 0x9f000000 == 0x90000000 and 0 <= reg < 31, "expected guard ADRP")
    regpair = reg * 33
    require(ldr & 0xffc003ff == 0xf9400000 | regpair, "expected LDR of the guard GOT slot")
    require(dereference == 0xf9400000 | regpair, "expected LDR of the process guard")
    page = (pc & ~4095) + 4096 * signed((adrp >> 5 & 0x7ffff)*4 + (adrp >> 29 & 3), 21)
    offset = ((ldr >> 10) & 4095) * 8
    return reg, page, offset


def guard_site(image, start, code, depths, terminal, slot):
    calls = [i for i, w in enumerate(code) if w >> 26 == 37 and target(start+4*i, w) == terminal]
    if not calls:
        return None
    require(calls == [len(code)-1], "unexpected Darwin failure call layout")
    failure = calls[0]
    branches = [i for i, w in enumerate(code) if w & 0xff00001f == 0x54000001
                and i + signed(w >> 5 & 0x7ffff, 19) == failure]
    require(len(branches) == 1 and branches[0] >= 5, "missing unique B.NE to Darwin stack failure")
    ep = branches[0]-5
    reversed_loads = code[ep] & 0x9f000000 == 0x90000000
    load_index = ep if reversed_loads else ep+1
    chkreg, ep_page, ep_add = guard_load(code[load_index:load_index+3], start+4*load_index)
    restore = code[ep+3 if reversed_loads else ep]
    savedreg = restore & 31
    require(restore & 0xffe00fe0 == 0xf84003a0 and savedreg != chkreg,
            "expected distinct register for FP-relative saved guard")
    delta = signed(restore >> 12 & 511, 9)
    require(delta < 0 and delta % 8 == 0 and ep_page+ep_add == slot, "wrong guard binding or spill offset")
    saves = [i for i, w in enumerate(code[:ep]) if w & 0xffffffe0 == (restore & 0xffffffe0) - 0x400000
             and i >= 3 and code[i-3] & 0x9f000000 == 0x90000000]
    require(len(saves) == 1, "ambiguous saved guard")
    pro = saves[0]-3
    proreg, pro_page, pro_add = guard_load(code[pro:pro+3], start+4*pro)
    require(proreg == code[pro+3] & 31 and pro_page+pro_add == slot, "saved guard came from another binding")
    setups = [i for i, w in enumerate(code[:pro]) if w & 0xffc003ff == 0x910003fd]
    require(len(setups) == 1, "expected a fixed frame-pointer setup")
    setup = setups[0]
    frame_depth = depths[setup] - (code[setup] >> 10 & 4095)
    require(frame_depth >= 0, "frame pointer above entry SP")
    return dict(start=start, setup=start+4*setup, frameDepth=frame_depth, save=start+4*pro, checkAt=start+4*ep, branch=start+4*(ep+5),
                failure=start+4*failure, fp_offset=delta, symbol=image.function(start)[0],
                proreg=proreg, pro_page=pro_page, pro_add=pro_add, chkreg=chkreg, savedreg=savedreg,
                ep_page=ep_page, ep_add=ep_add, reversed_loads=reversed_loads)


def write_module(out, name, source):
    path = out / (name + '.lean')
    path.write_text('\n'.join(source) + '\n')
    return path


def compile_guard_module(path, out):
    env = dict(os.environ, LEAN_PATH=str(out))
    subprocess.run(['lean','-j1','-DwarningAsError=true','-R',path.parent,
                    '-o',out/(path.stem+'.olean'),path], cwd=PIN, env=env, check=True)
    subprocess.run(['leanchecker',path.stem], cwd=PIN, env=env, check=True)


def semantic_proofs(site, code, index, slot, terminal):
    data = dict(start=site["start"], index=index, slot=slot, terminal=terminal)
    raw = struct.pack(f"<{len(code)}I", *code)
    template = HERE / "guard_goals/GuardSequence.lean.inc"
    return run_checker("release/guard_goals", ["sequence"], [encoded(data), raw],
                       trailing=[template]).decode().splitlines()


def canary_proofs(image, out):
    """Bind every linked instruction to an edge, depth and saved-guard proof."""
    from native_suite import checker_sources

    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    folder = HERE / "guard_goals"
    templates = [folder / name for name in ("GuardSequence.lean.inc", "GuardSite.json.in", "GuardMutations.lean.inc")]
    rule_files = [Path(__file__).resolve(), HERE / "guards.lean.inc", HERE.parent / "Flow.lean",
                  HERE.parent / "flow.sh", HERE.parent / "macho.py", HERE.parent / "core_binding.py",
                  *checker_sources(HERE.parent / "image"), *checker_sources(HERE.parent / "linked_flow"),
                  *checker_sources(folder), *templates]

    def source_hashes():
        return {str(p.relative_to(HERE.parents[2])): sha(p.read_bytes()) for p in rule_files}

    rules = source_hashes()
    imports, probes = linkage(image)
    terminals = [pc for pc, name in imports.items() if name in ("___stack_chk_fail", "_exit")]
    require(len(terminals) == 1 and imports[terminals[0]] == "___stack_chk_fail",
            "release library has an unmodeled nonreturning import")
    terminal = terminals[0]
    slot, = [a for a, name in image.bind_names.items() if name == ("___stack_chk_guard", 1, 0)]
    rows, observed = [], []
    depths = bytearray()
    starts = set(image.starts)
    for start in image.starts:
        raw = image._function_bytes(start)
        code = words(raw)
        table, _ = annotate(start, code, starts, imports, probes)
        require(None not in table, "unreachable instruction needs a separate entry proof")
        depths.extend(struct.pack(f"<{len(table)}I", *table))
        rows.append(dict(start=start, symbol=image.function(start)[0], size=len(raw)))
        site = guard_site(image, start, code, table, terminal, slot)
        if site:
            observed.append(site)
    data = dict(start=image.text.addr, rows=rows, imports=list(imports), probes=sorted(probes), terminal=terminal, slot=slot)
    raw = image.read(image.text.addr, image.text.size)
    instructions, groups, controls, report = json.loads(run_checker(
        "release/guard_goals", ["canaries"], [encoded(data), raw, depths], trailing=templates))
    require(report["sites"] == observed and report["failure_calls"] == len(observed) and observed,
            "guard decoder disagrees with the linked image")
    require(report["routines"] == len(starts) and 4*report["instructions"] == image.text.size,
            "incomplete __text coverage")

    model = write_module(out, "GuardModel", ["import Flow", (HERE / "guards.lean.inc").read_text()])
    compile_guard_module(HERE.parent / "Flow.lean", out)
    compile_guard_module(model, out)
    semantics = out / "GuardSequences.lean"
    semantics.write_text(instructions)
    compile_guard_module(semantics, out)
    batches = []
    for i, text in enumerate(groups):
        path = out / f"GuardEdges{i}.lean"
        path.write_text(text)
        batches.append(path)
    with ThreadPoolExecutor(max_workers=3) as pool:
        list(pool.map(lambda path: compile_guard_module(path, out), batches))
    negative = out / "GuardMutations.lean"
    negative.write_text(controls)
    compile_guard_module(negative, out)
    require(source_hashes() == rules, "guard verifier sources changed during replay")
    report.update(verification_sources=rules, image_sha256=sha(image.data),
                  assumptions=["Darwin imports and page-aligned image slide follow loader bindings",
                               "returning calls obey the Darwin ABI; verified control flow models normal execution",
                               "valid private stack and nonwrapping stack accesses",
                               "the guard remains stable and indirect stores or callees preserve its saved bytes; "
                               "the proof independently checks X29 and all direct FP/SP stores"],
                  proofs={p.name: sha(p.read_bytes()) for p in
                          [model, semantics, *batches, negative, HERE.parent / "Flow.lean"]})
    write_json(out / "guards.json", report)
    return report


def run(image, out, control, guards):
    out, control, guards = (path.resolve() for path in (out, control, guards))
    out.mkdir(parents=True, exist_ok=True)
    reload = guards / "reload"
    path = [out, control, reload]
    imports, probes = linkage(image)
    require(set(imports.values()) == {"___stack_chk_fail", "_memcpy", "_memmove", "_bzero"},
            "unmodeled release import")
    terminal, = (pc for pc, name in imports.items() if name == "___stack_chk_fail")
    slot, = (pc for pc, sym in image.bind_names.items() if sym == ("___stack_chk_guard", 1, 0))
    digest = sha(image.data)
    normal = json.loads((guards / "normal/normal-guards.json").read_bytes())
    restored = json.loads((reload / "reload.json").read_bytes())
    require(normal["image_sha256"] == restored["image_sha256"] == digest, "canary proof image mismatch")
    bound_rules = json.loads((control / "bounds.json").read_bytes())
    require(bound_rules["image_sha256"] == digest and
            (control / "ControlBounds.lean").read_bytes() == (HERE / "ControlBounds.lean.inc").read_bytes()
            and (reload / "GuardModel.lean").read_text() == "import Flow\n" + (HERE / "guards.lean.inc").read_text(),
            "wrong control-flow or guard semantics")
    base = image.text.addr
    raw = image.read(base, image.text.size)
    entries = set(image.starts)
    sites = []
    for pc in image.starts:
        ins = words(image._function_bytes(pc))
        depths, _ = annotate(pc, ins, entries, imports, probes)
        site = guard_site(image, pc, ins, depths, terminal, slot)
        if site:
            sites.append(site)
    observations = []
    for row in normal["entries"]:
        require(row["model"].isidentifier(), "invalid normal branch proof name")
        checksum = sha((guards / "normal" / (row["model"] + ".lean")).read_bytes())
        observations.append(dict(row, source_sha256=checksum))
    data = dict(start=base, entries=sorted(entries), imports=sorted(imports), probes=sorted(probes),
                slot=slot, terminal=terminal, sites=sites, normal=observations)
    templates = [HERE / "guard_inventory" / (name + ".lean.inc")
                 for name in ("FailureModel", "FailureGate", "FailurePart", "FailureExcluded")]
    model, parts, top = json.loads(run_checker("release/guard_inventory", ["flow"], [encoded(data), raw],
                                               trailing=templates))
    require([name for name, _ in parts] == [f"FailurePart{8*i}" for i in range((len(raw)+2047)//2048)],
            "incomplete code proof")
    compile_module(out, "FailureFlow", (HERE / "failure_flow.lean.inc").read_text(), path)
    compile_module(out, "FailureModel", model, path)

    def compile_part(part):
        module, source = part
        compile_module(out, module, source, path)

    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(compile_part, parts))
    theorem = compile_module(out, "FailureExcluded", top, path)
    result = {"image_sha256": digest, "proof_sha256": theorem, "entries":len(entries),
              "words":len(raw)//4, "guarded_entries":len(sites), "failure_stub":terminal,
              "guard_contracts_sha256":sha((guards / "normal/normal-guards.json").read_bytes()),
              "property":"no finite call/return trace from a linked entry calls a nonreturning Darwin import",
              "domain":"normal AArch64 execution, valid return stack and Darwin memory calls, matched process guard and saved spill at every comparison"}
    write_json(out / "failure-flow.json", result)
    return result


def guard_inputs(flow, guards):
    normal = (guards / "normal/normal-guards.json").read_bytes()
    return {
        "flow": json.loads((flow / "failure-flow.json").read_bytes()),
        "proof_sha256": sha((flow / "FailureExcluded.lean").read_bytes()),
        "normal": json.loads(normal),
        "normal_sha256": sha(normal),
        "reload": json.loads((guards / "reload/reload.json").read_bytes()),
    }


def linked_guards(flow, guards, control, out):
    flow, guards, control, out = (p.resolve() for p in (flow, guards, control, out))
    out.mkdir(parents=True, exist_ok=True)
    generated = json.loads(run_checker("release/guard_goals", ["linked"], [encoded(guard_inputs(flow, guards))]))
    path = [out, flow, control, guards / "reload", PIN / ".lake/build/lib/lean"]
    compile_module(out, "GuardFetch", (HERE / "linked_guards.lean.inc").read_text(), path)
    digest = compile_module(out, "ProtectedNoFailure", generated["source"], path)
    report = generated["report"]
    require(digest == report["proof_sha256"], "changed linked guard theorem")
    write_json(out / "linked-guards.json", report)
    return report


def guard_contracts(flow, linked, guards, control, out):
    from release.guard_package import NORMAL_REPORTS

    flow, linked, guards, control, out = (p.resolve() for p in (flow, linked, guards, control, out))
    out.mkdir(parents=True, exist_ok=True)
    data = guard_inputs(flow, guards)
    groups = [guards / kind for kind in NORMAL_REPORTS]
    data.update(linked=json.loads((linked / "linked-guards.json").read_bytes()),
                linked_sha256=sha((linked / "ProtectedNoFailure.lean").read_bytes()),
                sources={p.stem: sha(p.read_bytes()) for p in (guards / "normal").glob("GuardNormal*.lean")},
                groups=[json.loads((guards / kind / file).read_bytes()) for kind, file in NORMAL_REPORTS.items()])
    generated = json.loads(run_checker("release/guard_goals", ["typed"], [encoded(data)]))
    report = generated["report"]

    def check(job):
        i, name, model, source = job
        group = groups[i]
        path = [out, linked, flow, guards / "normal", group, group / "domains", group / "object",
                guards / "reload", guards / "final", control, PIN / ".lake/build/lib/lean"]
        digest = compile_module(out, "Admitted" + model, source, path)
        require(digest == report["entries"][name]["proof_sha256"], "changed guard contract")

    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(check, generated["jobs"]))
    write_json(out / "failure-guard-contracts.json", report)
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", choices=("flow", "linked", "typed", "canaries"), default="flow")
    parser.add_argument("inputs", nargs="+", type=Path)
    args = parser.parse_args()
    if args.mode == "canaries":
        if len(args.inputs) != 2:
            parser.error("canaries requires IMAGE OUT")
        image, out = args.inputs
        report = canary_proofs(Image(image), out)
        print(f'Checked {report["failure_calls"]} failure calls and {report["instructions"]} instructions')
    elif args.mode == "typed":
        if len(args.inputs) != 5:
            parser.error("typed requires FLOW LINKED GUARDS CONTROL OUT")
        print(guard_contracts(*args.inputs)["typed_variants"])
    elif args.mode == "linked":
        if len(args.inputs) != 4:
            parser.error("linked requires FLOW GUARDS CONTROL OUT")
        print(linked_guards(*args.inputs))
    else:
        if len(args.inputs) != 4:
            parser.error("flow requires IMAGE OUT CONTROL GUARDS")
        image, out, control, guards = args.inputs
        print(run(Image(image), out, control, guards))
