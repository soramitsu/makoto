# Windows cryptography assurance

## Reproduce

Use the [Windows release tools](../../../docs/windows-services.md#reproduce-on-each-native-host)
and [Kamotsu built on the host](README.md#build-the-tools-on-windows). Run on each native host with
`x86_64` or `aarch64` as appropriate.

```powershell
$arch = "x86_64"
& ./scripts/windows-crypto/setup.ps1 -Architecture $arch
& ./formal/native/windows/provider_cases/run.ps1 -Architecture $arch
python -B scripts/windows-crypto/check-crypto.py --architecture $arch --kamotsu target\makoto\bin\kamotsu.exe
```

On the Linux audit host, put the [pinned Lean](../../lean/lean-toolchain),
`leanchecker`, `xxd` and a C11 compiler named `cc` on the tool path.
Use Kamotsu built from this checkout.

```sh
KAMOTSU="$PWD/target/makoto/bin/kamotsu" sh formal/native/windows/provider_cases/test.sh
```

The [provider checks](provider_cases/README.md) also support an optional
comparison with the local OpenSSL source archive on the audit host.

## Native checks

The [Windows check](../../../scripts/windows-crypto/check-crypto.py) runs the
verified Makoto release against three known answers and inspects its blst code.
A separate [C client](../../../scripts/windows-crypto/references.c) links the
same staged `crypto.obj` and libraries. It performs 207 checks over
[32 independent reference cases](../../../scripts/windows-crypto/vectors.json)
across all nine operations. It checks the entire output window including
guard bytes, an unused suffix and the extent cleared on rejection.
Counted prefixes have a nonzero trailing byte outside the used length.

| Operations | Cases | Reference and controls |
| --- | ---: | --- |
| X25519 public and shared | 8 | [PyCryptodome](https://www.pycryptodome.org/) keys and secrets, short buffers and a low-order peer |
| ML-KEM-768 public and decapsulation | 2 | [kyber-py](https://pypi.org/project/kyber-py/) seed derivation, valid ciphertext and exact SHAKE256 implicit rejection after a bit flip |
| ML-DSA-65 verification | 2 | [dilithium-py](https://pypi.org/project/dilithium-py/) signatures with 0- and 255-byte contexts, changed message, context and signature, invalid lengths |
| ChaCha20-Poly1305 seal and open | 12 | PyCryptodome stream blocks, ciphertext and tags at block boundaries, changed tag and associated data |
| Argon2id | 4 | [argon2-cffi](https://argon2-cffi.readthedocs.io/en/stable/api.html) version 19 tags with one to four lanes, salt, memory and output limits |
| BLS signing | 4 | [py_ecc](https://py-ecc.readthedocs.io/en/latest/py_ecc.bls.html) compressed G2 signatures with varied augmentation, domain and scalar including order minus one, refusal of zero, order and order plus one |

The [generator](../../../scripts/windows-crypto/generate-vectors.py) uses
deterministic public test inputs only. It is a maintainer tool. Native CI and
the release have no dependencies on these reference packages. To reproduce
the fixture, run in a disposable virtual environment.

```sh
python -m pip install --only-binary=:all: kyber-py==1.2.0 dilithium-py==1.5.1 \
  argon2-cffi==25.1.0 argon2-cffi-bindings==26.2.0 pycryptodome==3.23.0 py-ecc==8.0.0
python -B scripts/windows-crypto/generate-vectors.py
```

The generator compares every byte by default. Use `--write` for a deliberate
fixture revision and review the new inputs and answers before changing the
SHA-256 in the Windows check.

## Proofs and correspondence

[ChaCha.lean](ChaCha.lean) proves the in-place 20-round block computation
for every 16-word state against a row and column formulation of
[RFC 8439 section 2.3](https://www.rfc-editor.org/rfc/rfc8439.html#section-2.3).
Seven theorems cover modular addition, quarter round, schedule, loop,
feed-forward, little-endian byte extraction and admitted AEAD lengths.
The [source check](provider_cases/src/source.mkt) reads the pinned OpenSSL source used by
the Windows `no-asm` build. It checks the portable core digest, reconstructs
the ordered assignments and word indices, checks the loop count, and rejects
a mutation of each. It also pins the host adapter. The [tests](provider_cases/test.sh)
compare Lean to 24 independent stream blocks and to the host length checks
compiled from the adapter over 233 input combinations. The native client
compares those same blocks against `ChaCha20_ctr32` in the linked library.

[BlsScalar.lean](BlsScalar.lean) proves that the two four-limb scalar
predicates return one precisely for a nonzero scalar strictly below the
supplied modulus, and zero otherwise. Six theorems cover the two flag
conventions, their equivalence, the zero and borrow tests, and each return
value. The [PE check](provider_cases/src/scalar.mkt) locates the reviewed relocation-free
`check_mod_256` assembler routine and resolves a direct caller passing the
BLS12-381 group order from read-only data. It permits the code and order
to move. The [tests](provider_cases/test.sh) reject changed or duplicated
code, a missing branch, a changed order and an incorrect data address on
both architectures.

Both proof suites replay with `leanchecker` and check the reported axioms.
The correspondence checks rely on the reviewed C and instruction models,
the compiler, PE loading and the provider build. Locating a direct caller
does not prove reachability on every execution. The remaining cryptographic
algorithms, including Poly1305 and BLS point operations, receive finite
functional checks. Complete C and machine-code refinement, side-channel
resistance and cryptographic security remain outside these proofs.
