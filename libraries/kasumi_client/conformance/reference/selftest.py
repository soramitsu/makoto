"""Run the reference against every vector in vectors/*.json.

    /opt/homebrew/bin/python3.12 selftest.py [-q]

Prints PASS or FAIL per vector (with -q only failures and the summary) and
exits non-zero on any failure.
"""

import glob
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import api  # noqa: E402
import query  # noqa: E402
import sjson  # noqa: E402


def decode_arg(arg):
    if "hex" in arg:
        return bytes.fromhex(arg["hex"])
    if "text" in arg:
        return arg["text"].encode("utf-8", "surrogatepass")
    if "int" in arg:
        return arg["int"]
    if "none" in arg:
        return None
    if "limits" in arg:
        return list(arg["limits"])
    raise ValueError(arg)


def decode_expect(value):
    if isinstance(value, dict):
        return bytes.fromhex(value["hex"])
    return value


def load_vectors():
    vectors = []
    for path in sorted(glob.glob(os.path.join(HERE, "vectors", "*.json"))):
        with open(path, encoding="utf-8") as handle:
            vectors.extend(json.load(handle))
    return vectors


def run_vector(vector):
    args = [decode_arg(a) for a in vector["args"]]
    got = api.call(vector["func"], args)
    want = tuple(decode_expect(v) for v in vector["expect"])
    return got, want


def show(value):
    if isinstance(value, bytes):
        return value.hex() if len(value) <= 40 else value[:40].hex() + "..."
    return repr(value)


def internal_checks():
    """Consistency checks of the reference itself (not Rust vectors)."""
    results = []
    path = os.path.join(HERE, "vectors", "query.json")
    with open(path, encoding="utf-8") as handle:
        texts = [v["args"][0]["text"] for v in json.load(handle)
                 if v["func"] == "query_request" and v["expect"] == ["ok"]]
    for text in texts:
        # QueryRequest serialisation must parse back to the same request.
        first = sjson.from_slice(text.encode(), query.t_query_request)
        again = sjson.json_bytes(query.query_tree(first))
        second = sjson.from_slice(again, query.t_query_request)
        results.append(("roundtrip " + text[:60], first == second and
                        sjson.json_bytes(query.query_tree(second)) == again))
    return results


def main():
    quiet = "-q" in sys.argv[1:]
    vectors = load_vectors()
    failures = 0
    for vector in vectors:
        try:
            got, want = run_vector(vector)
            ok = got == want
            detail = "" if ok else " got=(%s) want=(%s)" % (
                ", ".join(show(v) for v in got), ", ".join(show(v) for v in want))
        except Exception as error:  # a crash is a failure, not an abort
            ok = False
            detail = " crashed: %r" % (error,)
        if not ok:
            failures += 1
        if not ok or not quiet:
            print("%s %s %s [%s:%s %s]%s" % ("PASS" if ok else "FAIL", vector["id"], vector["func"],
                                          vector["source"], vector["line"], vector["test"], detail))
    internal = internal_checks()
    for name, ok in internal:
        if not ok:
            failures += 1
        if not ok or not quiet:
            print("%s internal %s" % ("PASS" if ok else "FAIL", name))
    total = len(vectors) + len(internal)
    print("selftest: %d checks (%d vectors, %d internal), %d passed, %d failed"
          % (total, len(vectors), len(internal), total - failures, failures))
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
