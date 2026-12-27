"""Verify all Darwin canary saves, comparisons and failure predecessors in a linked release library."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import PIN, annotate, lean_lookup, linkage, literal, signed, words
from macho import Image, require
from norito import write_json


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


def site_literal(site):
    return (f'(some ⟨{site["setup"]},{site["frameDepth"]},{-site["fp_offset"]},'
            f'{site["save"]},{site["checkAt"]},{site["failure"]}⟩)')


def arguments(name, seq):
    return f'def {name} : List Nat := {seq}'


def semantic_proofs(site, code, index, slot, terminal):
    start, save, guard, branch, failure = (site[k] for k in ('start','save','checkAt','branch','failure'))
    raw_pro = code[(save-start)//4:(save-start)//4+4]
    raw_ep = code[(guard-start)//4:(guard-start)//4+6]
    reg, check, stack = (site[k] for k in ('proreg','chkreg','savedreg'))
    offset = site['fp_offset'] % 2**64
    pro_ops = [f'.adrp {reg} {site["pro_page"]}', f'.load {reg} {reg} {site["pro_add"]}',
               f'.load {reg} {reg} 0', f'.store {reg} 29 {offset}']
    loads = [f'.adrp {check} {site["ep_page"]}', f'.load {check} {check} {site["ep_add"]}',
             f'.load {check} {check} 0']
    restore = f'.load {stack} 29 {offset}'
    ep_ops = [*loads, restore] if site['reversed_loads'] else [restore, *loads]
    ep_ops.extend([f'.compare {check} {stack}', f'.bne {failure}'])
    def op_list(ops):
        return '['+', '.join(ops)+']'

    pro, ep, fail = f'save{index}', f'guard{index}', f'failure{index}'
    result = [arguments(pro,raw_pro), arguments(ep,raw_ep), arguments(fail,[code[-1]])]
    for name, address, ops in [(pro,save,pro_ops),(ep,guard,ep_ops),(fail,failure,[f'.bl {terminal}'])]:
        result.append(f'theorem {name}Decoded : decodeAll {address} {name} = '
                      f'some {op_list(ops)} := by decide +kernel')
    ptr = f'(s.reg 29 + {offset})'
    expected = f'guardValue s.mem (slide+{slot})'
    result.extend([
        f'theorem {pro}Effect (slide : W) (s : State) : observes slide {save} (decodeAll {save} {pro}) s',
        f'    (fun pc last => pc = {save+16} ∧ last.mem = store64 s.mem {ptr} ({expected}) ∧',
        f'        load64 last.mem {ptr} = {expected}) := by',
        f'  refine ⟨_, {pro}Decoded, ?_⟩',
        '  simp [execute, step, put, guardValue, BitVec.add_assoc, load_store_self]',
        f'theorem {ep}Effect (slide : W) (s : State) : observes slide {guard} (decodeAll {guard} {ep}) s',
        f'    (fun pc last => pc = (if {expected} = load64 s.mem {ptr} then {branch+4} else {failure})',
        '      ∧ last.mem = s.mem) := by',
        f'  refine ⟨_, {ep}Decoded, ?_⟩',
        '  simp [execute, step, put, guardValue, BitVec.add_assoc]',
        f'theorem {fail}Effect (slide : W) (s : State) : observes slide {failure} (decodeAll {failure} {fail}) s',
        f'    (fun pc last => pc = {terminal} ∧ last.reg 30 = slide+{failure+4} ∧ last.mem = s.mem) := by',
        f'  refine ⟨_, {fail}Decoded, ?_⟩',
        '  simp [execute, step, put]',
    ])
    result.extend([
        f'theorem {ep}Normal (slide : W) (s t : State)',
        f'    (stable : guardValue s.mem (slide+{slot}) = guardValue t.mem (slide+{slot}))',
        f'    (preserved : load64 t.mem (t.reg 29 + {offset}) = load64',
        f'      (store64 s.mem {ptr} ({expected})) {ptr}) :',
        f'    observes slide {guard} (decodeAll {guard} {ep}) t',
        f'      (fun pc last => pc = {branch+4} ∧ last.mem = t.mem) := by',
        f'  obtain ⟨ops, decoded, nextPc, memory⟩ := {ep}Effect slide t',
        '  refine ⟨ops, decoded, ?_, memory⟩',
        '  simp only [load_store_self] at preserved',
        '  exact nextPc.trans (if_pos (stable.symm.trans preserved.symm))',
    ])
    return result


def depth_table(start, depths, name):
    runs = [(start+4*i, depth) for i, depth in enumerate(depths) if i == 0 or depth != depths[i-1]]
    var = '_' if len(runs) == 1 else 'p'
    return f'def {name} ({var} : Nat) : Nat := {lean_lookup(runs)}'


def is_direct_store(w):
    # Only a suggested count. Lean recomputes each block's count from the bytes.
    if w >> 5 & 31 not in (29,31):
        return False
    if w & 0x3a000000 == 0x28000000:
        return w >> 22 & 1 == 0
    if w & 0x3b000000 in (0x39000000,0x38000000):
        opc = w >> 22 & 3
        return opc == 0 or opc == 2 and bool(w >> 26 & 1)
    return False


def write_module(out, name, source):
    path = out / (name + '.lean')
    path.write_text('\n'.join(source) + '\n')
    return path


def compile_module(path, out):
    env = dict(os.environ, LEAN_PATH=str(out))
    subprocess.run(['lean','-j1','-DwarningAsError=true','-R',path.parent,
                    '-o',out/(path.stem+'.olean'),path], cwd=PIN, env=env, check=True)
    subprocess.run(['leanchecker',path.stem], cwd=PIN, env=env, check=True)


def run(image, out):
    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    rule_files = [Path(__file__).resolve(), HERE/'guards.lean.inc', HERE.parent/'Flow.lean',
                  HERE.parent/'flow.py', HERE.parent / "macho.py", HERE.parent / "core_binding.py",
                   HERE.parent / "image/Kamotsu.toml", *(HERE.parent / "image/src").rglob("*.mkt")]
    def source_hashes():
        return {str(p.relative_to(HERE.parents[2])):hashlib.sha256(p.read_bytes()).hexdigest() for p in rule_files}
    rules = source_hashes()
    imports, probes = linkage(image)
    terminals = [pc for pc, name in imports.items() if name in ('___stack_chk_fail','_exit')]
    require(len(terminals) == 1 and imports[terminals[0]] == '___stack_chk_fail',
            "release library has an unmodeled nonreturning import")
    guards = [a for a, name in image.bind_names.items() if name == ('___stack_chk_guard',1,0)]
    require(len(guards) == 1, "expected one Darwin process canary binding")
    terminal, slot = terminals[0], guards[0]
    ops = ['import GuardModel','open Norito.Release.Guards','open Norito.Native.Flow']
    env = [*ops, f'def releaseEnv : Env := ⟨{literal(image.starts)}, {literal(imports)}, '
                 f'{literal(terminals)}, {literal(sorted(probes))}⟩']
    functions = {}
    sites = []
    starts = set(image.starts)
    for start in image.starts:
        code = words(image._function_bytes(start))
        depths, _ = annotate(start, code, starts, imports, probes)
        require(None not in depths, "unreachable instruction needs a separate entry proof")
        site = guard_site(image, start, code, depths, terminal, slot)
        functions[start] = code, depths, site
        if site:
            ops.extend(semantic_proofs(site, code, len(sites), slot, terminal))
            sites.append(site)
    require(sites, "no canary checks in release image")
    require(sum(len(c)*4 for c, _, _ in functions.values()) == image.text.size
            and image.starts[0] == image.text.addr, 'incomplete __text coverage')
    model = write_module(out,'GuardModel',['import Flow',(HERE/'guards.lean.inc').read_text()])
    compile_module(HERE.parent/'Flow.lean',out)
    compile_module(model,out)
    semantics = write_module(out,'GuardSequences',ops)
    compile_module(semantics,out)
    batches = []
    rows = []
    stores = 0
    for n,(start,(code,depths,site)) in enumerate(functions.items()):
        hi = start+4*len(code)
        data = 'none' if site is None else site_literal(site)
        rows.append(depth_table(start, depths, f'depth{n}'))
        for k in range(0,len(code),32):
            args = ','.join(f'({word},{depth})' for word, depth in zip(code[k:k+32],depths[k:k+32],strict=True))
            rows += [f'theorem edges{n}_{k} : block releaseEnv depth{n} {start} {hi} {start+4*k} {data} '
                     f'[{args}] = true := by decide +kernel']
            if site:
                count = sum(is_direct_store(w) for j,w in enumerate(code[k:k+32],k)
                            if site['save']+16 <= start+4*j <= site['branch'])
                witness = data.removeprefix('(some ').removesuffix(')')
                rows.append(f'theorem stores{n}_{k} : directStores {start+4*k} {witness} '
                            f'[{args}] = {count} := by decide +kernel')
                stores += count
        if len(rows)>=25 or n+1==len(functions):
            batches.append(write_module(out, f'GuardEdges{len(batches)}',[*env,*rows]))
            rows = []
    with ThreadPoolExecutor(max_workers=3) as pool:
        list(pool.map(lambda path: compile_module(path,out),batches))
    negative = write_module(out,'GuardMutations',[*env,*mutation_proofs(functions,sites,terminal)])
    compile_module(negative,out)
    require(source_hashes() == rules, "guard verifier sources changed during replay")
    report = {"verification_sources":rules, "direct_frame_store_instructions":stores, "image_sha256": hashlib.sha256(image.data).hexdigest(), "routines": len(functions),
              "instructions": image.text.size//4, "failure_calls": len(sites), "sites": sites,
              "guard_binding":slot, "failure_stub":terminal, "mutation_checks":9,
              "assumptions":["Darwin imports and page-aligned image slide follow loader bindings",
                             "returning calls obey the Darwin ABI; verified control flow models normal execution",
                             "valid private stack and nonwrapping stack accesses",
                             "the guard remains stable and indirect stores or callees preserve its saved bytes; "
                             "the proof independently checks X29 and all direct FP/SP stores"],
              "proofs": {p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in
                         [model,semantics,*batches,negative,HERE.parent/'Flow.lean']}}
    write_json(out/'guards.json',report)
    return report


def mutation_proofs(functions, sites, terminal):
    site = sites[0]
    start, save, guard, failure = (site[k] for k in ('start','save','checkAt','failure'))
    code, depths, _ = functions[start]
    pro, ep = (save-start)//4, (guard-start)//4
    hi = start+4*len(code)
    layout = site_literal(site)
    def wrong(name, pc, w, ops):
        return (f'theorem {name} : decode {pc} {w} ≠ some ({ops}) := by decide +kernel')
    def wrong_edge(name, source, dst):
        pc = start+4*source
        word = 0x14000000 + ((dst-pc)//4 % 2**26)
        return (f'theorem {name} : edges releaseEnv mutDepth {start} {hi} {pc} {word} '
                f'{depths[source]} {layout} = false := by decide +kernel')
    chk, spill = site['chkreg'], site['savedreg']
    offset = site['fp_offset'] % 2**64
    return [
        depth_table(start,depths,'mutDepth'),
        wrong('differentGuardOffset',save+4,code[pro+1]^0x400,
              f'.load {site["proreg"]} {site["proreg"]} {site["pro_add"]}'),
        wrong('differentSpillWord',save+12,code[pro+3]^0x8000,
              f'.store {site["proreg"]} 29 {offset}'),
        wrong('compareGuardToItself',guard+16,(code[ep+4]&~(31<<16))|(chk<<16),
              f'.compare {chk} {spill}'),
        wrong('branchWhenEqual',guard+20,code[ep+5]^1,f'.bne {failure}'),
        wrong('redirectFailureCall',failure,code[-1]+1,f'.bl {terminal}'),
        f'theorem clobberFramePointer : edges releaseEnv mutDepth {start} {hi} {save+16} {0xaa0003fd} '
        f'{depths[pro+4]} {layout} = false := by decide +kernel',
        f'theorem overwriteGuardInBody : edges releaseEnv mutDepth {start} {hi} {save+16} {code[pro+3]&~31} '
        f'{depths[pro+4]} {layout} = false := by decide +kernel',
        wrong_edge('skipGuardAndInvokeFailure',pro+4,failure),
        wrong_edge('skipGuardAndUseOldFlags',pro+4,guard+20),
    ]


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--object',required=True,type=Path)
    parser.add_argument('--out',required=True,type=Path)
    args=parser.parse_args()
    r=run(Image(args.object),args.out)
    print(f'Checked {r["failure_calls"]} failure calls and {r["instructions"]} instructions')
