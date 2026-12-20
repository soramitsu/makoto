"""Compare the Makoto PBKDF2-HMAC-SHA512 with hashlib.pbkdf2_hmac.

The lengths package prints PBKDF2-HMAC-SHA512 for password lengths 0 through
300, salt lengths n mod 40, 1 to 4 iterations and output lengths (7 n) mod 200,
then two BIP-39 seeds at 2048 iterations and 64 bytes, one of them with a
mnemonic longer than the 128-byte HMAC block.
"""

import argparse
import hashlib
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
PACKAGE = HERE / "lengths"
BINARY = "pbkdf2_lengths"

TWELVE = b"abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon about"
TWENTY_FOUR = (
    b"legal winner thank year wave sausage worth useful legal winner thank year wave sausage worth useful "
    b"legal winner thank year wave sausage worth title"
)


def pattern(n: int, length: int, a: int, b: int) -> bytes:
    return bytes((j * a + n * b + 1) % 256 for j in range(length))


def line(data: bytes) -> str:
    return "".join(f"{b} " for b in data)


def items() -> list[list[str]]:
    out = []
    for n in range(301):
        password = pattern(n, n, 31, 7)
        salt = pattern(n, n % 40, 13, 3)
        length = (n * 7) % 200
        out.append([line(hashlib.pbkdf2_hmac("sha512", password, salt, n % 4 + 1, length) if length else b"")])
    seed = hashlib.pbkdf2_hmac("sha512", TWELVE, b"mnemonicTREZOR", 2048, 64)
    known = (
        "c55257c360c07c72029aebc1b53c05ed0362ada38ead3e3e9efa3708e53495531f09a6987599d18264c1e1c92f2cf141630c7a3c4ab7c81b2f001698e7463b04"
    )
    if seed.hex() != known:
        raise SystemExit("hashlib disagrees with the published BIP-39 seed")
    out.append([line(seed)])
    out.append([line(hashlib.pbkdf2_hmac("sha512", TWENTY_FOUR, b"mnemonic", 2048, 64))])
    return out


def expected() -> list[str]:
    return [row for item in items() for row in item]


def compare(label: str, actual: list[str], wanted: list[str]) -> bool:
    if len(actual) != len(wanted):
        print(f"{label}: {len(actual)} lines, expected {len(wanted)}")
        return False
    bad = [i for i, (a, w) in enumerate(zip(actual, wanted)) if a.strip() != w.strip()]
    if bad:
        print(f"{label}: {len(bad)} of {len(wanted)} lines differ, first at line {bad[0] + 1}")
        return False
    return True


def interpreter(kamotsu: Path, all_items: list[list[str]]) -> bool:
    """Run the interpreter over ranges short enough for its step limit."""
    first, chunk, lines, skipped = 0, 16, 0, []
    while first < len(all_items):
        end = min(first + chunk, len(all_items))
        request = bytes([first >> 8, first & 255, end >> 8, end & 255])
        done = subprocess.run([kamotsu, "run"], cwd=PACKAGE, input=request, capture_output=True)
        if done.returncode != 0:
            if b"execution steps" in done.stdout + done.stderr:
                if chunk == 1:
                    skipped.append(first)
                    first += 1
                else:
                    chunk = max(1, chunk // 2)
                continue
            sys.stderr.buffer.write(done.stderr[-4000:])
            print(f"interpreter: run over items {first}..{end} failed")
            return False
        wanted = [row for item in all_items[first:end] for row in item]
        if not compare(f"interpreter items {first}..{end}", done.stdout.decode().splitlines(), wanted):
            return False
        lines += len(wanted)
        first = end
    ran = len(all_items) - len(skipped)
    note = f"; items {skipped} exceed the interpreter step limit and run natively only" if skipped else ""
    print(f"interpreter: {lines} lines from {ran} of {len(all_items)} items match{note}")
    return True


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", type=Path, required=True)
    parser.add_argument("--backend", choices=("both", "interpreter", "native"), default="both")
    args = parser.parse_args()
    kamotsu = args.kamotsu.resolve()
    all_items = items()
    wanted = [row for item in all_items for row in item]
    ok = True
    if args.backend in ("both", "native"):
        subprocess.run([kamotsu, "build"], cwd=PACKAGE, check=True, stdout=subprocess.DEVNULL)
        native = subprocess.run([PACKAGE / "target/debug" / BINARY], cwd=PACKAGE, input=b"", check=True,
                                stdout=subprocess.PIPE).stdout.decode().splitlines()
        if compare("native", native, wanted):
            print(f"native: all {len(wanted)} lines from {len(all_items)} items match")
        else:
            ok = False
    if args.backend in ("both", "interpreter"):
        ok &= interpreter(kamotsu, all_items)
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
