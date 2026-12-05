"""Bind the fixed-size character and tag writers' checked arithmetic to their caller ABI."""

from flow import words
from macho import require
from faults.remaining import fingerprint, name

FINGERPRINTS = {
    'payload::write_word': '0bb5bcfda85658da4f4ca6cff2aeb1e432778d13025e5ed14a780a21e3487c3d',
    'payload::write_char': '8a92f9d6f9a004f7cb38f4b1c857146157f397d6b51ea47982d28eafc0471806',
    'payload::write_tag': '0fe66ae4a0c1aa9e0dcd57bbd7faaca33743b0b0b3efaa6b7285ea8d2d42dc4e',
    'encoder::write_char': '060fa2d902e51dab8a665004463cc9ceaa29787391a8b7607b8e1b0a73f58205',
    'encoder::write_tag': 'd3c4c8600b20c035077543622a5a1d3ac4ca8efd229ae65abf792ad408f9d2ec',
}
WRITERS = FINGERPRINTS.keys() - {'payload::write_word'}


def proof(image, core, entries, addresses):
    lines, rows = [], []
    functions = {name(core['fns'][i]): (start, core['fns'][i]) for start, i in entries.items()}
    for caller, digest in FINGERPRINTS.items():
        require(fingerprint(core, functions[caller][1]) == digest, 'changed fixed-size write Core ' + caller)
    for caller in sorted(WRITERS):
        entry, _ = functions[caller]
        site = 'payload::write_word#s23.overflow.1'
        ((dest, ident),) = addresses[entry].items()
        raw = image._function_bytes(entry)
        require(ident == site and dest + 40 == entry + len(raw), 'unexpected scalar writer diagnostic')
        # A per-routine graph includes all normal paths and stops on the first diagnostic block.
        term = f'ScalarWindows.check scalarBody{entry} {(dest-entry)//4} {str(caller.startswith("encoder::")).lower()}'
        label = f'scalarAtEntry{entry}'
        lines.extend([
            f'def scalarBody{entry} : Array Nat := #{words(image.read(entry, dest-entry))}',
            f'theorem scalarCode{entry} : {term} = true := by decide +kernel',
            f'theorem {label} (cursor length : Word) '
            f'(t : ScalarWindows.Trace scalarBody{entry} {(dest-entry)//4} 0 row) :',
            f'    ¬ ∃ guards, ScalarWindows.conditions scalarBody{entry} '
            f'(ScalarWindows.initial {str(caller.startswith("encoder::")).lower()}) row = some guards ∧',
            '       ∀ g ∈ guards, ScalarWindows.holds cursor length g :=',
            f'  ScalarWindows.entrySafe scalarCode{entry} cursor length t',
        ])
        rows.append(dict(caller=caller, source_sites=[site], diagnostic_pcs=[dest], theorem=label,
                         domain='All ABI cursors and lengths, layout tags, character values and encoder states, '
                                'with live disjoint writable storage, slice descriptor and ABI stack. '
                                'Ordinary returning calls resume at their call continuation.'))
    return lines, rows
