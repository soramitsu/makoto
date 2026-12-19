"""Create packed map records and independently encoded ARGB reference words."""
from pathlib import Path
from random import Random
import struct
import sys


def generate(folder, count=65539):
    folder.mkdir(exist_ok=True, parents=True)
    rng = Random(2027)
    with (folder / "pixels.bin").open("wb") as src, (folder / "expected.bin").open("wb") as dst:
        for _ in range(count):
            r, g, b = rng.randbytes(3)
            src.write(struct.pack("<III", r, g, b))
            dst.write(bytes((b, g, r, 255)))


if __name__ == "__main__":
    generate(Path(sys.argv[1]))
