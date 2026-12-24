"""Build a narrow two-revision writer library with actual checked dependencies."""
import argparse
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
LIBRARIES = HERE.parents[2]
sys.path.insert(0, str(LIBRARIES.parent))
from libraries import checkout
from libraries.studies.qualification import isolated_env

FILES = {
    "payload": ("norito", "fits scalar_width put_le write_word",
                "Layout wrote word_width capacity digits le_value write_word", "append_digit digits_le"),
    "frame": ("norito", "HEADER_SIZE MAX_PAYLOAD crc64_xz write_word payload_start write_header seal_frame",
              "CRC_NIBBLE nibble step checksum offset word magic declared metadata bounded_metadata fits padded valid payload_start seal_frame", ""),
    "biguint": ("num_bigint", "significant_len residue rem_small",
                "width significant_len residual remainder rem_small", "rem_step"),
    "signed_le": ("num_bigint", "with_sign encoded_len write",
                  "low_zero encoded_size magnitude_byte sign_carry encoded_byte encoded_len write", "has_nonzero"),
    "quantity": ("iroha_primitives", "valid put_fields write_bare",
                 "Quantity canonical valid signed_size bare write_bare", "bare_complete"),
    "numeric_frame": ("iroha_primitives", "schema int_word int_word_frame_len seal_integer write_payload write_int_word",
                      "INTEGER_ID DECIMAL_ID QUANTITY_ID schema_id typed_header NumericKind IntWord "
                      "absolute rest word_bytes frame_length int_word int_word_frame_len write_int_word", "signed_edges"),
}


def select(path, names):
    text = path.read_text()
    heads = list(re.finditer(r'(?m)^(?:#\[.*?\]\n)?(?:(?:pub )?(?:spec )?(?:fn|struct|enum|lemma|const) (\w+)|use |example )', text))
    chunks = {}
    for i, h in enumerate(heads):
        if h[1] and h[1] in names.split():
            part = text[h.start():heads[i+1].start() if i+1 < len(heads) else len(text)].rstrip()
            while part.splitlines()[-1].startswith('//'):
                part = part.rsplit('\n', 1)[0].rstrip()
            if h[1] in chunks:
                raise ValueError(f"Duplicate {h[1]} in {path}")
            chunks[h[1]] = part + '\n'
    if chunks.keys() != set(names.split()):
        raise ValueError(f"Missing {set(names.split()) - chunks.keys()} in {path}")
    return '\n'.join(chunks.values())


def extract(trial, old, package):
    deps = package.parent / 'wiredeps'
    for folder, version in ((package, '0.2.0'), (deps, '0.1.0')):
        (folder / 'src').mkdir(parents=True)
        own = [n for n, (repo, *_) in FILES.items() if (repo == "iroha_primitives") == (folder == package)]
        manifest = (f'[package]\nname = "{folder.name}"\nversion = "0.1.0"\nedition = "2027"\n'
                    f'[toolchain]\nmakoto = "{version}"\n[library]\nmodules = {own!r}\n')
        if folder == package:
            manifest += '[dependencies]\nwiredeps = { path = "../wiredeps" }\n'
        (folder / 'Kamotsu.toml').write_text(manifest)
    for mod, (repo, code, spec, proof) in FILES.items():
        src = (package if repo == 'iroha_primitives' else deps) / 'src'
        for suffix, names in [('.mkt', code), ('.spec.mkt', spec), ('.proof.mkt', proof)]:
            if not names:
                continue
            fname = mod + suffix
            part = select(trial / repo / 'src' / fname, names)
            if (mod, suffix) in {('frame', '.spec.mkt'), ('numeric_frame', '.mkt')}:
                part = 'use payload::Layout;\n' + part
            if mod in ('quantity', 'numeric_frame') and suffix != '.proof.mkt':
                method = 'write_bare' if mod == 'quantity' else 'write_int_word'
                before = select(old / 'src' / fname, method)
                if mod == 'quantity' and suffix == '.mkt':
                    # The original writer never increments n. The prover needs
                    # its initial upper bound carried through the scan.
                    marker = '        decreases n\n'
                    if before.count(marker) != 1:
                        raise ValueError('Unexpected prior magnitude scan')
                    before = before.replace(marker, '        invariant n <= 64\n' + marker)
                part += '\n' + before.replace('pub fn ' + method + '(', 'pub fn prior_' + method + '(')
            if suffix == '.spec.mkt':
                if mod == 'quantity':
                    part = part.replace('-> Option<usize>;', '''-> Option<usize>
    ensures !canonical(q) ==> result == None && bytes == old(bytes);''')
                    part += '''
example prior_write_bare(Quantity { magnitude: [0u8; 64], scale: 29 }, [7u8; 75] => [7u8; 75]) == None;
example prior_write_bare(Quantity { magnitude: [0u8; 64], scale: 29 }, [7u8; 75] => [0u8; 75]) != None;
'''
                if mod == 'numeric_frame':
                    part = part.replace('-> Option<usize>;', '''-> Option<usize>
    ensures old(out).len() < 44 ==> result == None && out == old(out);''')
                for example in re.findall(r'(?ms)^example .*?;[ \t]*$', (trial / repo / 'src' / fname).read_text()):
                    item = example.split('(')[0].split()[1]
                    if item in names.split():
                        part += '\n' + example + '\n'
                    if mod == 'numeric_frame' and item == 'write_int_word':
                        part += example.replace('example write_int_word(', 'example prior_write_int_word(') + '\n'
            (src / fname).write_text(part)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--makotoc", type=Path, default=LIBRARIES.parent / "target/release/makotoc")
    args = parser.parse_args()
    pins = checkout.load_export_sources(LIBRARIES)
    patches = checkout.release_patches(LIBRARIES, pins) | checkout.release_patches(HERE.parent, pins)
    with tempfile.TemporaryDirectory(prefix="makoto-writers-") as tmp:
        work = Path(tmp).resolve()
        compiler = work / "makotoc"
        shutil.copy2(args.makotoc, compiler)
        compiler.chmod(0o555)
        trial = work / "trial"
        trial.mkdir()
        for name in ("iroha_primitives", "norito", "num_bigint"):
            checkout.export_package(LIBRARIES, trial, name, pins[name], patches.get(name))
        name = "iroha_primitives"
        checkout.export_package(LIBRARIES, work, name, pins[name], None)
        extract(trial, work / name, work / "wire")
        module = work / "module.json"
        with module.open("wb") as stream:
            subprocess.run([compiler, "emit-c", "--library-json", "wire"], cwd=work,
                           stdout=stream, env=isolated_env(work), check=True)
        subprocess.run([sys.executable, "-B", HERE / "compare.py", module], check=True)


if __name__ == "__main__":
    main()
