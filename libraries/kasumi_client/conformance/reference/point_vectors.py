"""Writes vectors/point.json: seed cases for point_request and point_response.

    python3.12 -I -B point_vectors.py

Two kinds of seeds, each answered by this reference (api.point_request,
api.point_response), so they are derived, not asserted by a Rust test:

* every `read_response` vector of vectors/snapshot.json (taken from
  kasumi-client src/snapshot_decode/tests.rs) whose request is one document with
  no queries and no time bounds, replayed as a point read of that key under
  niue-core's point limits (1 MiB), with the vector's own reply and incarnation;
* hand-written replies for the forms a point reply can take: a document, no
  document (null or the field absent), serde's sequence forms of every struct,
  escaped keys and strings, version at the revision, epochs and the limits.

diff.py then mutates the replies (REPLY_ARG) and runs limit edges of the
point_request limits.
"""

import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import api  # noqa: E402
import selftest  # noqa: E402

INC = "8a5f8c6e-3b0d-4c1e-9f2a-6d7e8b9c0a1b"
MIB = 1 << 20


def text(s):
    return {"text": s}


def reply(documents, revision=5, incarnation=INC, policy=1, schema=2, time=None,
          epochs=None, queries=None):
    return json.dumps({"revision": revision, "incarnation": incarnation, "policy_epoch": policy,
                       "schema_epoch": schema, "trusted_leader_time_ms": time,
                       "collection_epochs": epochs or {}, "documents": documents,
                       "queries": queries or []}, separators=(",", ":"))


def point(collection, id_, version=None, body=None):
    if version is None:
        return {"key": {"collection": collection, "id": id_}, "document": None}
    return {"key": {"collection": collection, "id": id_},
            "document": {"id": id_, "version": version, "body": body if body is not None else {}}}


def main():
    vectors = []

    def add(func, args, note):
        decoded = [selftest.decode_arg(a) for a in args]
        expect = list(api.call(func, decoded))
        vectors.append({"id": "point-%03d" % (len(vectors) + 1), "source": "derived",
                        "test": note, "line": 0, "func": func, "args": args,
                        "expect": expect, "asserted": "derived", "note": note})

    for v in selftest.load_vectors():
        if v["func"] != "read_response" or "text" not in v["args"][0]:
            continue
        request = json.loads(v["args"][0]["text"])
        if len(request["documents"]) != 1 or request["queries"] or request["time_bounds"] is not None:
            continue
        key = request["documents"][0]
        add("point_response", [text(key["collection"]), text(key["id"]), v["args"][1], {"int": MIB},
                               v["args"][3]], "replay of %s (%s)" % (v["id"], v["test"]))

    c, i = "docs", "lease"
    cases = [
        ("present", reply([point(c, i, 3, {"a": [1, "x"]})])),
        ("absent null", reply([point(c, i)])),
        ("absent field", reply([{"key": {"collection": c, "id": i}}])),
        ("version at revision", reply([point(c, i, 5, "evidence")])),
        ("outer sequence form", json.dumps([5, INC, 1, 2, None, {}, [point(c, i, 1, 7)], []])),
        ("point sequence form", reply([[{"collection": c, "id": i}, {"id": i, "version": 2, "body": None}]])),
        ("key and document sequence forms", reply([{"key": [c, i], "document": [i, 4, {"z": True}]}])),
        ("escaped keys and strings", reply([point(c, i, 3, {})]).replace('"revision"', '"\\u0072evision"')
         .replace('"lease"', '"le\\u0061se"')),
        ("long body string", reply([point(c, i, 3, "x" * 4000)])),
        ("deep body", reply([point(c, i, 3, json.loads("[" * 50 + "]" * 50))])),
        ("many nodes", reply([point(c, i, 3, list(range(2000)))])),
        ("number edges", reply([point(c, i, 3, [0, -0, 1.5e300, -1e-300, 18446744073709551615])])),
        ("revision zero absent", reply([point(c, i)], revision=0)),
    ]
    for note, body in cases:
        add("point_response", [text(c), text(i), text(body), {"int": MIB}, text(INC)], note)
    add("point_response", [text(c), text(i), text(cases[0][1]), {"int": 600}, text(INC)],
        "a reply over a small bound")
    add("point_response", [text("a\u00e9\n\""), text("\u2028/b"),
                           text(reply([point("a\u00e9\n\"", "\u2028/b", 1, {})])), {"int": MIB}, text(INC)],
        "names that serde_json escapes")

    limits = list(api.point_limits(MIB))
    for note, cc, ii in [("short names", "docs", "lease"), ("escaped names", "a\"\\\n", "\u0001"),
                         ("long id", "docs", "x" * 16000), ("non-ASCII", "\u00e9\u4e00", "\U0001F600")]:
        add("point_request", [text(cc), text(ii), {"limits": limits}], note)

    with open(os.path.join(HERE, "vectors", "point.json"), "w", encoding="utf-8") as handle:
        json.dump(vectors, handle, indent=1, ensure_ascii=False)
        handle.write("\n")
    outcomes = {}
    for v in vectors:
        outcomes[v["expect"][0]] = outcomes.get(v["expect"][0], 0) + 1
    print("wrote %d point vectors: %s" % (len(vectors), outcomes))


if __name__ == "__main__":
    main()
