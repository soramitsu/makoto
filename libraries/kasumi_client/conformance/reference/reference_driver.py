"""A driver that answers the diff.py line protocol with the reference itself.

    /opt/homebrew/bin/python3.12 diff.py "/opt/homebrew/bin/python3.12 reference_driver.py"

It checks the harness and the protocol: every case must agree. It is also a
template for the port's driver (decode a request line, call, print R ...).
"""

import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import api  # noqa: E402
import diff  # noqa: E402


def decode_request(line):
    fields = line.split(" ")
    func = fields[0]
    kinds = api.FUNCTIONS[func][1]
    args = []
    position = 1
    for kind in kinds:
        if kind == "L":
            args.append([int(x) for x in fields[position:position + 9]])
            position += 9
            continue
        token = fields[position]
        position += 1
        if token == "-":
            args.append(None)
        elif kind in ("i", "io"):
            args.append(int(token))
        elif token == "=":
            args.append(b"")
        else:
            args.append(bytes.fromhex(token))
    if position != len(fields):
        raise ValueError("extra fields")
    return func, args


def main():
    for line in sys.stdin:
        func, args = decode_request(line.rstrip("\n"))
        sys.stdout.write(diff.response_line(api.call(func, args), func) + "\n")
        sys.stdout.flush()
    return 0


if __name__ == "__main__":
    sys.exit(main())
