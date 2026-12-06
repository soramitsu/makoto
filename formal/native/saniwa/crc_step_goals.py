"""Regenerate the streaming CRC byte-step goal from signed Core and the linked ARM64 table."""
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from saniwa.width_goals import equivalent_entries

NAME = "frame::extend_crc"


def generate(image, core):
    return equivalent_entries(image, core, {NAME})


if __name__ == "__main__":
    print(json.dumps(generate(*(Path(arg) for arg in sys.argv[1:]))))
