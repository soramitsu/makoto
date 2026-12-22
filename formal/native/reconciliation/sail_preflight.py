#!/usr/bin/env python3
"""Check the two pinned Arm C build inputs against local Sail source releases.

Only the Python standard library is needed. Nothing is fetched, extracted
to disk, built or executed from the inputs. The expected missing include
is a finding of the audit. It is not permission to skip it during a build.
"""
import argparse
from collections import Counter
from hashlib import sha256
import io
import json
import os
from pathlib import Path
import re
import stat
import sys
import tarfile

# Arm revision, Makefile digest, digest of the ordered [path, sha256] pairs.
ARM = {
    "old": ("f7e11ae2622b099bfe5211aa7c37e38b9a653afb",
            "28f70f519e57290ee8f4af195854d199c8e4779957f37fba0eb0a4add462facc",
            "f64aeea7fa0b91f53aa31aae28b3ec9496e816a3a5b1159c61dddb54cd445f26"),
    "new": ("329d5009fe33afcf6fa2cda0e52c1c1ed3d8a1d8",
            "4ab40e13ea02ac70bf77d64b826dfe0536b072cd0f5f67b57452c6b9dc325fee",
            "608b5c63ec23966e0a2cdfa6627ecd3b6b174800907563c7627322409203d196"),
}
# Compiler commit and compressed source archive digests from the opam packages.
SAIL = {
    "0.17.1": ("8217b279ef55b3c32e792b9683a75f2ce0cfad29",
               "11463fe0bb4a494dab408598d37e7a065ffab348753e3134e964edb56da896a2"),
    "0.19": ("7ac8131a08d46be253625755d5a985be6920e876",
             "5458e69ac0a5d9f52738d1946509c501897f5487accb9610b1f20c30305d23e0"),
}
TRANSLATION = "concurrency_interface/translation.sail"
OBSERVATIONS = "e363125ebbc8d00dc4c035ea59af7eb546c1833448d442ffc655198365b9b5de"
CLAUSES = "3d67e91120c97ca66d39dae2b8cded0f8a92964bec5f9d172720fe6834fc4c50"


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def read(path, limit, pin=None):
    # A final symlink, FIFO or oversized file is never an accepted input.
    with os.fdopen(os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK), "rb") as f:
        info = os.fstat(f.fileno())
        check(stat.S_ISREG(info.st_mode) and info.st_size <= limit, "bad input "+path.name)
        data = f.read(info.st_size+1)
    check(len(data) == info.st_size, "unstable input "+path.name)
    if pin:
        check(sha256(data).hexdigest() == pin, "different bytes for "+path.name)
    return data


def recipe(makefile):
    """Expand just the assignments used by these two default c/armv9.c targets."""
    values = {"SAIL": "sail"}

    def expand(text):
        result = re.sub(r"\$\((\w+)\)", lambda m: values[m[1]], text)
        check("$" not in result, "unsupported Makefile reference")
        return " ".join(result.split())

    for key in ("DEVICES", "DEVICES_PATH", "VERBOSE_FLAG", "SAIL_SRCS", "SAIL_MAIN",
                "SAIL_FLAGS", "SAIL_C_FLAGS"):
        hits = re.findall(r"^"+key+r"[ \t]*=[ \t]*(.*)$", makefile, re.M)
        if not hits and key == "VERBOSE_FLAG":
            continue
        check(len(hits) == 1, "unexpected definition "+key)
        values[key] = expand(hits[0])
    target = "c/armv9.c: $(SAIL_SRCS) $(SAIL_MAIN)\n"
    check(makefile.count(target) == 1, "unexpected C target")
    raw = makefile.split(target)[1].split("\n\n")[0].replace("\\\n", " ")
    commands = [expand(line) for line in raw.splitlines()]
    sources = (values["SAIL_SRCS"]+" "+values["SAIL_MAIN"]).split()
    check(len(set(sources)) == len(sources) == 22 and
          all(re.fullmatch(r"src/\w+\.sail", x) for x in sources), "unexpected C inputs")
    command = "sail -dprofile -verbose 1 -memo_z3 -c -O -Oconstant_fold "+" ".join(sources)
    check(commands in (["mkdir -p c", command+" > c/armv9.c.temp", "mv c/armv9.c.temp c/armv9.c"],
                       ["mkdir -p c", command+" -o c/armv9"]), "unexpected C recipe")
    return sources, commands


def ordered_digest(rows):
    return sha256(json.dumps(rows, separators=(",", ":")).encode()).hexdigest()


def check_order(version, rows):
    check(ordered_digest(rows) == ARM[version][2], "different ordered "+version+" source bytes")


# Check only these declaration spans. A common body can still call a
# primitive whose implementation or effects differ between revisions.
BASE_HELPERS = (
    "Mem_read", "Mem_read__1", "Mem_read__2", "Mem_set", "Mem_set__1", "Mem_set__2",
    "AArch64_MemSingle_read", "AArch64_MemSingle_set", "AArch64_MemSingle_read__1",
    "AArch64_MemSingle_set__1", "NewAccDesc", "CreateAccDescASIMD",
    "CreateAccDescGPR", "AlignmentEnforced", "TranslationRegime", "AArch64_UnalignedAccessFaults",
    "DecodeRegExtend", "ExtendReg", "IsAligned__1", "AllInAlignedQuantity", "ConditionHolds",
    "AddWithCarry", "X_read", "X_set", "V_read", "Vpart_read", "V_set", "CurrentVL_read",
    "IsSVEEnabled",
)
SPAN_GROUPS = {
    "src/v8_base.sail": BASE_HELPERS,
    "src/builtins.sail": ("Extend",),
    "src/prelude.sail": ("Align_bits", "Align_int", "Slice_int", "Zeros"),
}


def definition(data, name, single=False):
    pattern = rb"^function "+name.encode()+rb"\b"
    pattern += rb".*$" if single else rb"[^\n]*\{[ \t]*\n(?s:.*?)^\}"
    hits = re.findall(pattern, data, re.M)
    check(len(hits) == 1, "expected one helper "+name)
    return hits[0]


def translation(parts):
    """The extra effects bracket FullTranslate in the newer source."""
    body = definition(parts["src/v8_base.sail"], "AArch64_TranslateAddress")
    full = b"AArch64_FullTranslate(va, accdesc, aligned)"
    check(body.count(full) == 1, "unexpected translation call")
    return body, full


def translation_delta(old, new):
    left, _ = translation(old)
    right, full = translation(new)
    start = b"start_translation(tsi);"
    end = b"end_translation(result);"
    check(b"start_translation(" not in left and b"end_translation(" not in left and
          right.count(start) == right.count(end) == 1 and
          right.index(start) < right.index(full) < right.index(end), "different translation boundary")
    return dict(old_sha256=sha256(left).hexdigest(), new_sha256=sha256(right).hexdigest(),
                added_calls=["start_translation", "end_translation"])


def helper_spans(parts):
    result = {}
    for path, names in SPAN_GROUPS.items():
        for name in names:
            result["function "+name] = definition(parts[path], name, path == "src/prelude.sail")
    for name in ("Align", "Slice", "DIV"):
        hits = re.findall(rb"^overload "+name.encode()+rb"\b.*$", parts["src/prelude.sail"], re.M)
        check(len(hits) == 1, "expected one overload "+name)
        result["overload "+name] = hits[0]
    return result


def compare_helpers(left, right):
    check(left.keys() == right.keys() and len(left) == 37, "different helper inventory")
    for label, body in left.items():
        check(body == right[label], "changed "+label)
    return {label: sha256(body).hexdigest() for label, body in left.items()}


def arm(directory, version):
    revision, make_sha, ordered_sha = ARM[version]
    root = directory.parent if directory.name == "src" else directory
    files, commands = recipe(read(root/"Makefile", 1 << 16, make_sha).decode())
    inputs, includes, parts = [], [], {}
    for name in files:
        data = read(root/name, 12 << 20)
        inputs.append((name, sha256(data).hexdigest()))
        for i, line in enumerate(data.splitlines(), 1):
            if b"$include" in line:
                m = re.fullmatch(rb"\$include <([\w/]+\.sail)>", line)
                check(m, "unsupported include in "+name)
                includes.append((name, i, m[1].decode()))
        if name in SPAN_GROUPS:
            parts[name] = data
        if name == "src/instrs64.sail":
            instructions = data
        if name == "src/interface.sail":
            interface = data
    check_order(version, inputs)
    direct = sorted({name for _, _, name in includes})
    check(len(includes) == 17 and len(direct) == 15, "unexpected include inventory")
    if version == "new":
        check(("src/interface.sail", 45, TRANSLATION) in includes and
              not re.search(rb"^\$(?:if|else)", b"\n".join(interface.splitlines()[:44]), re.M) and
              all(b"instantiation sail_translation_"+suffix+b" with" in interface
                  for suffix in (b"start", b"end")), "missing translation interface")
    return dict(revision=revision, makefile_sha256=make_sha, commands=commands,
                ordered_sha256=ordered_sha, inputs=inputs, include_sites=includes,
                direct_includes=direct), instructions, parts


def coverage(library, versions, version):
    missing = {key: sorted(set(row["direct_includes"])-library.keys()) for key, row in versions.items()}
    check(missing == {"old": [], "new": [TRANSLATION] if version == "0.17.1" else []},
          "different direct include coverage")
    return missing


def release(path, version, versions):
    commit, pin = SAIL[version]
    # Check the bytes before the tar reader sees any archive metadata.
    data = read(path, 32 << 20, pin)
    prefix = "sail-"+version+"/lib/"
    names = {prefix+s for v in versions.values() for s in v["direct_includes"]}
    library = {}
    with tarfile.open(fileobj=io.BytesIO(data), mode="r|bz2") as tar:
        for member in tar:
            if member.name not in names:
                continue
            key = member.name.removeprefix(prefix)
            check(member.isfile() and key not in library and 0 < member.size < (2 << 20),
                  "unexpected Sail library entry "+key)
            body = tar.extractfile(member).read()
            check(len(body) == member.size, "truncated library file")
            library[key] = sha256(body).hexdigest()
            if key == TRANSLATION:
                check(all(b"outcome sail_translation_"+suffix+b" :" in body
                          for suffix in (b"start", b"end")), "missing translation outcomes")
    missing = coverage(library, versions, version)
    return dict(commit=commit, archive_sha256=pin, required_files_present=library,
                missing_direct_includes=missing)


def reached(data, obs):
    """Match complete decoder clauses and function bodies, including all guards."""
    clauses = re.findall(rb"^function clause __DecodeA64_\w+ .*?^}$", data, re.M | re.S)
    check(len(clauses) == 1036, "incomplete clause list")
    calls = {}
    for i, clause in enumerate(clauses, 1):
        fn = re.findall(rb"\b(decode_\w+)\(", clause)
        check(len(fn) == 1 and f"SEE < {i}) = {{\n    SEE = {i};".encode() in clause,
              "wrong clause tag or call")
        calls[i] = fn[0].decode()
    check(sha256(b"\n".join(clauses)).hexdigest() == CLAUSES, "changed clause sequence")
    # The names for execution functions come from the authenticated observations.
    # The names for decoder functions come from the reached numbered clauses.
    dec = {int(i): calls[int(i)] for i in obs["first_tags"]}
    names = set(dec.values()) | set(obs["execution"])
    bodies = {}
    for body, name in re.findall(rb"(^function ((?:decode|execute)_\w+)\b.*?^}$)", data, re.M | re.S):
        name = name.decode()
        if name in names:
            check(name not in bodies, "ambiguous body "+name)
            bodies[name] = body
    check(bodies.keys() == names and len(names) == 97, "missing reached body")
    hashes = {name: sha256(body).hexdigest() for name, body in bodies.items()}
    by_hash = {hashes[name]: name for name in obs["execution"]}
    definitions = obs["definitions"]
    exe = {int(i): by_hash.get(v[0]) for i, v in definitions["execution"].items()}
    check(len(exe) == 35 and set(exe.values()) == set(obs["execution"]), "changed execution body")
    check(len(dec) == 62 and {str(k): hashes[v] for k, v in dec.items()} ==
          {k: v[0] for k, v in definitions["decoder"].items()}, "changed decoder body")
    routes = {i: set(x.decode() for x in re.findall(rb"\b(execute_\w+)\(", bodies[n]))
              for i, n in dec.items()}
    sites = obs["requests"]
    check(len(sites) == len({(r[0], r[1]) for r in sites}) == 971 and
          Counter(str(r[2]) for r in sites) == obs["first_tags"] and
          {r[4] for r in sites} == exe.keys(), "incomplete site inventory")
    for _, _, tag, _, handler, _ in sites:
        check(routes[tag] == {exe[handler]}, "wrong reached execution call")
    return clauses, bodies, dict(sites=len(sites), clauses=len(clauses), clauses_sha256=CLAUSES,
                                decoder=dec, execution=exe, sail_sha256=hashes)


def controls(code, observations, clauses, bodies, versions, releases, parts, helpers, old_parts):
    """Change inputs inside the outer file pins and check the specific rejection."""
    rejected = []

    def reject(name, reason, run):
        try:
            run()
        except ValueError as exc:
            check(str(exc) == reason, "wrong rejection for "+name+": "+str(exc))
            rejected.append(name)
        else:
            raise ValueError("accepted "+name)

    inputs = versions["new"]["inputs"][:]
    inputs[0], inputs[1] = inputs[1], inputs[0]
    reject("sourceOrder", "different ordered new source bytes", lambda: check_order("new", inputs))
    changed = code.replace(clauses[660], clauses[660].replace(b"not_bool(", b"not_bool(true | ", 1))
    reject("clauseGuard", "changed clause sequence", lambda: reached(changed, observations))
    for part in ("decoder", "execution"):
        name = "decode_b_cond" if part == "decoder" else "execute"
        body = bodies[name+"_aarch64_instrs_branch_conditional_cond"]
        changed = code.replace(body, body[:-1]+b"    ()\n}")
        reject(part+"Text", "changed "+part+" body", lambda: reached(changed, observations))
    requests = observations["requests"][:]
    requests[0] = requests[0][:4]+[2, requests[0][-1]]
    reject("handler", "wrong reached execution call",
           lambda: reached(code, observations | {"requests": requests}))
    library = releases["0.19"]["required_files_present"].copy()
    library.pop(TRANSLATION)
    reject("missingTranslation", "different direct include coverage",
           lambda: coverage(library, versions, "0.19"))
    reject("mislabelledRelease", "different direct include coverage",
           lambda: coverage(releases["0.19"]["required_files_present"], versions, "0.17.1"))
    for path, label, before, after in (
            ("src/v8_base.sail", "function AArch64_MemSingle_set", b"false", b"true"),
            ("src/builtins.sail", "function Extend", b"ZeroExtend", b"SignExtend"),
            ("src/prelude.sail", "function Align_bits", b", 0,", b", 1,"),
            ("src/prelude.sail", "overload Slice", b"slice, Slice_int", b"Slice_int, slice")):
        body = helpers[label]
        edited = body.replace(before, after, 1)
        check(edited != body, "ineffective helper edit")
        changed = parts | {path: parts[path].replace(body, edited, 1)}
        reject(label, "changed "+label, lambda: compare_helpers(helpers, helper_spans(changed)))
    path = "src/v8_base.sail"
    for label, call in (("startTranslation", b"start_translation(tsi);"),
                        ("endTranslation", b"end_translation(result);")):
        body, _ = translation(parts)
        changed = parts | {path: parts[path].replace(body, body.replace(call, b"()"), 1)}
        reject(label, "different translation boundary", lambda: translation_delta(old_parts, changed))
    return rejected


def audit(old, new, sail_0171, sail_019, bundle):
    obs = json.loads(read(bundle/"arm64"/"observations.json", 1 << 20, OBSERVATIONS))
    versions, code, parts = {}, {}, {}
    for side, path in (("old", old), ("new", new)):
        versions[side], code[side], parts[side] = arm(path, side)
    a, b = [dict(v["inputs"]) for v in versions.values()]
    changed = sorted(k for k in a if a[k] != b[k])
    check(a.keys() == b.keys() and list(a) != list(b) and len(changed) == 10,
          "unexpected revision differences")
    left = reached(code["old"], obs)
    right = reached(code["new"], obs)
    check(left == right, "different clause order or reached bodies")
    releases = {v: release(path, v, versions)
                for v, path in (("0.17.1", sail_0171), ("0.19", sail_019))}
    helpers = helper_spans(parts["old"])
    hashes = compare_helpers(helpers, helper_spans(parts["new"]))
    rejected = controls(code["new"], obs, right[0], right[1], versions, releases,
                        parts["new"], helpers, parts["old"])
    return dict(generated_c=False, observations_sha256=OBSERVATIONS, arm=versions, rejected=rejected,
                changed_inputs=changed, order_changed=True, identical=left[2], sail=releases,
                helper_sha256=hashes, translation=translation_delta(parts["old"], parts["new"]))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("old", "new", "sail-0171", "sail-019", "bundle"):
        p.add_argument("--"+name, type=Path, required=True)
    p.add_argument("--out", type=Path, help="new report path, default stdout")
    args = p.parse_args()
    out = args.out
    report = audit(args.old, args.new, args.sail_0171, args.sail_019, args.bundle)
    raw = (json.dumps(report, sort_keys=True, separators=(",", ":"))+"\n").encode()
    if out:
        with out.open("xb") as f:
            f.write(raw)
    else:
        sys.stdout.buffer.write(raw)


if __name__ == "__main__":
    main()
