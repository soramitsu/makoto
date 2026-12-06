"""Bind the checked frame writer's subtraction, copy loop and final addition to their source sites."""
from faults.remaining import fingerprint, name
from flow import words
from macho import require


def proof(image, core, entries, addresses, stubs):
    funcs = {name(core['fns'][i]): (start,core['fns'][i]) for start,i in entries.items()}
    caller = 'frame::write_frame'
    start, fn = funcs[caller]
    require(fingerprint(core,fn)=='807fc48a1b26e00a406644dca35aa53d639b3f6406be70652c7d12354a734f2a',
            'different checked frame copying Core')
    sites = sorted(addresses[start].items())
    suffixes = ('s36.bounds.1','s26.overflow.1','s46.overflow.1')
    require(sites==[(start+4*(166+10*i),caller+'#'+suffix) for i,suffix in enumerate(suffixes)],
            'different checked frame copy fault sites')
    raw = image._function_bytes(start)
    require(len(raw)==196*4,'different checked frame copy extent')
    targets = (start,funcs['frame::write_header'][0],funcs['frame::write_word'][0],
               image.address('_mk_crc64_xz_copy'),stubs['_memcpy'],stubs['_memmove'])
    params = 'frameCopyBody ⟨'+','.join(map(str,targets))+'⟩'
    lines = [f'def frameCopyBody : Array Nat := #{words(raw[:4*166])}',
             'set_option maxRecDepth 32768 in',
             f'theorem frameCopyCode : FrameCopyFaults.certificate {params} = true := by',
             '  first | decide +kernel | fail "frame copy capacity or cursor guard rejected"',
             'theorem frameCopyGuards (layout align cap sch src n : Word) (fast vector : Bool) (fuel : Nat) :',
             f'    (if FrameCopyFaults.certificate {params} then',
             '      some (FrameCopyFaults.select layout align cap sch src n fast vector fuel) else none) = some none := by',
             '  rw [frameCopyCode]; exact congrArg some (FrameCopyFaults.fromEntry ..)']
    return lines, [dict(caller=caller, diagnostic_pcs=[pc for pc,_ in sites],
                        source_sites=[site for _,site in sites], theorem='frameCopyGuards',
                        domain='Darwin ABI with live slice descriptors and returning calls. All layout words, '
                               'alignments, capacities, schema, source and payload lengths. All copy routes '
                               'and all finite scalar loop traces preserve the three checked bounds.')]

