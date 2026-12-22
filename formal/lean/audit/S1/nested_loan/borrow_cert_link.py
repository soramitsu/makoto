"""Generate kernel checks of the archived release tags and their manifest bindings."""
import json

import borrow_cert_emit as emit
import borrow_cert_observe as obs
import borrow_chain as chain

NS = emit.NS + ".Link"
END = f"end {NS}\n"

# Untrusted chaining-state hints. All are proved from the framed bytes by the
# Lean kernel. The first three are shared across all six releases.
CORE = (3236453728, 3375889307, 1078433430, 1205259712, 770363333, 3099105251, 53460686, 1856854229)
LONG = {
    12: (797740179, 1083300869, 4137369016, 2626107533, 2691491550, 1702128593, 1029927832, 1234779713),
    13: (2336948021, 172221215, 2728848627, 647629408, 3792833391, 697065342, 2501679010, 3755850298),
}
OFUDA = (
    (2567567289, 4211141850, 2109650903, 321332671, 3266239719, 513140091, 2591989615, 2919575465),
    (1854160421, 2935020936, 1556762787, 1247205509, 3035861426, 3128211085, 1091707336, 1207424331),
    (2842504298, 3722764589, 2600467007, 3093553009, 1480572412, 2282399937, 1576258470, 2895526730),
    (148761947, 3735982258, 3419588419, 735642209, 1619089609, 4181334695, 439809649, 2055732280),
    (3694469679, 1186008859, 2733703980, 1434221533, 2110900364, 2664131310, 1632805671, 522664188),
    (3196291352, 3385629230, 36911549, 3145178369, 3913506907, 2707747417, 3176715276, 760070856),
)


def header(*imports):
    return "".join("import " + n + "\n" for n in imports) + f"""
namespace {NS}
open Makoto.S1.CoreVC.Native.SHA256
open NativeProof EvidenceReplay Windows CoreJson
set_option maxRecDepth 131072
set_option maxHeartbeats 100000000
"""


def quote(value):
    return json.dumps(value, ensure_ascii=False)


def chunks(data):
    return "List.flatten " + str([list(data[i:i+96]) for i in range(0, len(data), 96)])


def state(words):
    return "⟨" + ",".join(map(str, words)) + "⟩"


def goal(doc, statement):
    return obs.canonical(dict(definitions=doc["definitions"], prelude=doc["toolchain"]["prelude"],
                              rules=2, statement=statement))


def prefix(bundle, cases):
    doc = obs.read(bundle / "certificate/observed/Index0/arith.ofuda")
    modules = {}
    audit = []
    for name, kind, data, blocks, mid in [
            ("Core", "core", cases[0]["raw"], 125, CORE),
            *((f"Goal{i}", "goal", goal(doc, cases[0]["rows"][i-1]["goal"]["statement"]), 80, words)
              for i, words in LONG.items())]:
        raw = (f"makoto.{kind}.v1\0".encode() + data)[:blocks*64]
        modules["BorrowCertStart" + name] = header("BorrowCertTagged") + f"""
def first{name} : Octets := {chunks(raw)}
def mid{name} : State := {state(mid)}
theorem front{name} : chain Makoto.S1.CoreVC.Native.SHA256.initial first{name} = mid{name} :=
  by decide +kernel
""" + END
        audit.append("front" + name)
    raw = (chain.HERE / "Definitions.lean.inc").read_bytes()
    prelude = obs.identity.PRELUDE.read_bytes()
    modules["BorrowCertShared"] = header("BorrowCertTagged") + f"""
def preludeData : Octets := {chunks(prelude)}
def definitionsData : Octets := {chunks(raw)}
def preludeId := {quote(doc["toolchain"]["prelude"])}
def definitionsId := {quote(doc["definitions"])}
theorem checkPrelude : Identity.hash "prelude" preludeData = some preludeId := by decide +kernel
theorem checkDefinitions : Identity.hash "definitions" definitionsData = some definitionsId :=
  by decide +kernel
""" + END
    return modules, audit + ["checkPrelude", "checkDefinitions"]


def split(name, kind, key, blocks, shared=None, halfway=None):
    # Supply only the state and the result. Both sides of the cut, the
    # padding, the lengths, and the output spelling are kernel-checked.
    mid = "mid" + (shared or name)
    hint = "" if shared else f"def {mid} : State := {state(halfway)}\n"
    front = (f"""by
  rw [show (pad msg{name}).take (64*{blocks}) = first{shared} from by decide +kernel]
  exact front{shared}""" if shared else "by decide +kernel")
    return f"""
def msg{name} := frame "{kind}" data{name}
{hint}def expected{name} : Octets := {obs.mixed.digest(key)}
theorem begin{name} :
    chain Makoto.S1.CoreVC.Native.SHA256.initial ((pad msg{name}).take (64*{blocks})) = {mid} := {front}
theorem finish{name} :
    output (chain {mid} ((pad msg{name}).drop (64*{blocks}))) = expected{name} := by decide +kernel
theorem hash{name} : Identity.hash "{kind}" data{name} = some {quote(key)} := by
  have reduced : digest msg{name} = some expected{name} :=
    Makoto.S1.CoreVC.Native.SHA256.split (xs := msg{name}) (n := {blocks}) (by decide +kernel)
      (by decide +kernel) begin{name} finish{name}
  change (digest msg{name}).map Identity.spell = _
  rw [reduced]
  decide +kernel
"""


def split_names(name):
    return ["begin" + name, "finish" + name, "hash" + name]


def raw_parts(bundle, cases):
    modules, audit = {}, []
    for k, case in cases.items():
        core = case["raw"]
        name = f"Core{k}"
        modules["BorrowCertHash" + name] = header("BorrowCertStartCore") + f"""
def data{name} : Octets := {chunks(core)}
theorem packed{k} : Identity.pack data{name} = Index{k}.raw := by decide +kernel
""" + split(name, "core", obs.tagged("core", core), 125, shared="Core") + END
        audit += [f"packed{k}", *split_names(name)]
        raw = (bundle / f"certificate/observed/Index{k}/arith.ofuda").read_bytes()
        name = f"Ofuda{k}"
        modules["BorrowCertHash" + name] = header("BorrowCertTagged") + f"""
def data{name} : Octets := {chunks(raw)}
""" + split(name, "ofuda", "sha256:" + obs.OFUDA[k], 64, halfway=OFUDA[k]) + END
        audit += split_names(name)
    return modules, audit


def chars(text):
    return f"({chunks(list(map(ord, text)))}).map Char.ofNat"


def goal_name(k, i):
    return f"Goal{i}_{k}" if i in LONG else f"Goal{i}"


def goal_module(doc, item, k, i, common):
    name = goal_name(k, i)
    text, key = item["statement"], item["digest"]
    raw = goal(doc, text)
    if not raw.endswith(b'"}') or obs.tagged("goal", raw) != key:
        raise ValueError("different rule-2 payload")
    imports = ["BorrowCertLink", "BorrowCertShared"]
    if i in LONG:
        lead = goal(doc, common)[:-2]
        if not raw.startswith(lead) or not text.startswith(common):
            raise ValueError("different rule-2 stem")
        imports += [f"BorrowCertStartGoal{i}", f"BorrowCertStem{i}"]
        msg = f"stem{i} ++ {chars(text[len(common):])}"
        data = f"stemBytes{i} ++ ({chunks(raw[len(lead):])})"
        render = f",escaped_append,← List.append_assoc,stemRender{i}"
        reduce = split(name, "goal", key, 80, shared=f"Goal{i}")
        names = split_names(name)
    else:
        msg, data = chars(text), chunks(raw)
        render = ""
        reduce = f"""
theorem hash{name} : Identity.hash "goal" data{name} = some {quote(key)} := by decide +kernel
"""
        names = ["hash" + name]
    code = header(*imports) + f"""
def text{name} : String := String.ofList ({msg})
def data{name} : Octets := {data}
theorem original{name} : text{name} = {quote(text)} := by core_refl
theorem rendered{name} : Identity.goal goalFields text{name} = data{name} := by
  rw [payload,text{name},String.toList_ofList{render}]
  decide +kernel
{reduce}
theorem checked{name} :
    Identity.hash "goal" (Identity.goal goalFields text{name}) = some {quote(key)} := by
  rw [rendered{name}]
  exact hash{name}
""" + END
    return code, [*names, "original" + name, "rendered" + name, "checked" + name]


def statements(bundle, cases):
    from os.path import commonprefix
    doc = obs.read(bundle / "certificate/observed/Index0/arith.ofuda")
    modules = {"BorrowCertLink": (chain.HERE / "BorrowCertLink.lean").read_text()}
    audit = ["append", "quote", "payload", "escaped_append", "establish", "unique"]
    for i in range(1, 17):
        items = [case["rows"][i-1]["goal"] for case in cases.values()]
        common = commonprefix([g["statement"] for g in items])
        if i in LONG:
            lead = goal(doc, common)[:-2]
            modules[f"BorrowCertStem{i}"] = header("BorrowCertShared", "BorrowCertLink") + f"""
def stem{i} : List Char := {chars(common)}
def stemBytes{i} : Octets := {chunks(lead)}
theorem stemText{i} : String.ofList stem{i} = {quote(common)} := by core_refl
theorem stemRender{i} : utf8 (lead goalFields.definitions goalFields.prelude) ++ escaped stem{i} =
    stemBytes{i} := by decide +kernel
""" + END
            audit += [f"stemText{i}", f"stemRender{i}"]
        else:
            if any((g["id"], g["statement"], g["digest"]) !=
                   (items[0]["id"], common, items[0]["digest"]) for g in items):
                raise ValueError("unexpected statement variation")
            items = items[:1]
        for k, item in enumerate(items):
            body, names = goal_module(doc, item, k, i, common)
            modules["BorrowCertHash" + goal_name(k, i)] = body
            audit.extend(names)
    return modules, audit


def fragment(k, name, fields):
    if isinstance(fields, dict):
        ty, tag, operation = "Encoding.Fields", ".obj ", "(Encoding.member 63)"
        octets = [obs.canonical({key: value})[1:-1] for key, value in fields.items()]
    else:
        ty, tag, operation = "List J", ".arr ", "(CoreBytes.encode 62)"
        octets = list(map(obs.canonical, fields))
    parts = emit.ARR(f"({len(raw)},0x{raw[::-1].hex()})" for raw in octets)
    literal = chain.production.tree(fields)
    if not literal.startswith(tag):
        raise ValueError("unsupported Ofuda fragment")
    return f"""
def frag{name}{k} : {ty} := {literal.removeprefix(tag)}
def octets{name}{k} : List Encoding.Chunk := {parts}
theorem encode{name}{k} : frag{name}{k}.mapM {operation} = some octets{name}{k} :=
  by decide +kernel
"""


def manifest_part(bundle, k):
    doc = obs.read(bundle / f"certificate/observed/Index{k}/arith.ofuda")
    tool, rows = doc["toolchain"], doc["obligations"]
    triples = emit.ARR(f'({quote(r["id"])},{quote(r["goal"])},{quote(r["evidence"])})' for r in rows)
    block = obs.canonical(dict(definitions=doc["definitions"], goals=[[r["id"], r["goal"]] for r in rows],
                               kernel=tool["build"], prelude=tool["prelude"], support=[]))
    pairs = list(doc.items())
    i = list(doc).index("obligations")
    pieces = [("Pre", dict(pairs[:i])), ("Front", rows[:8]), ("Back", rows[8:]), ("Post", dict(pairs[i+1:]))]
    code = header("BorrowCertSerialize", f"BorrowCertHashOfuda{k}")
    code += "".join(fragment(k, name, fields) for name, fields in pieces)
    return code + f"""
def tree{k} : J := Encoding.tree fragPre{k} fragFront{k} fragBack{k} fragPost{k}
def manifest{k} : Identity.Manifest :=
  ⟨{quote(doc["core"])},{quote(doc["definitions"])},{quote(tool["prelude"])},
   {quote(tool["build"])},{quote(doc["base"])},{triples}⟩
theorem ofudaBytes{k} : CoreBytes.encode 64 tree{k} = some (Identity.pack dataOfuda{k}) := by
  unfold tree{k}
  rw [Encoding.assemble encodePre{k} encodeFront{k} encodeBack{k} encodePost{k}]
  decide +kernel
theorem readManifest{k} : decode tree{k} = some manifest{k} := by core_refl
theorem projected{k} :
    CoreBytes.Projected (Identity.pack dataOfuda{k}) decode manifest{k} :=
  ⟨64,tree{k},ofudaBytes{k},readManifest{k}⟩

def dataBase{k} : Octets := {chunks(block)}
theorem orderedBase{k} : Identity.base manifest{k} = dataBase{k} := by decide +kernel
theorem hashBase{k} :
    Identity.hash "base" (Identity.base manifest{k}) = some manifest{k}.base := by
  rw [orderedBase{k}]
  decide +kernel
""" + END


def ledgers(bundle, cases):
    modules = {"BorrowCertSerialize": (chain.HERE / "BorrowCertSerialize.lean").read_text()}
    audit = ["Encoding.assemble"]
    for k in cases:
        audit.extend(f"encode{n}{k}" for n in ("Pre", "Front", "Back", "Post"))
        modules[f"BorrowCertLedger{k}"] = manifest_part(bundle, k)
        audit += [s + str(k) for s in ("ofudaBytes", "readManifest", "projected", "orderedBase", "hashBase")]
    return modules, audit


def binding(k, case):
    gs = [row["goal"] for row in case["rows"]]
    names = [goal_name(k, i) for i in range(1, 17)]
    ids = [quote(g["id"]) for g in gs]
    original = emit.ARR(f'({name},{quote(g["statement"])})' for name, g in zip(ids, gs, strict=True))
    texts = emit.ARR(f'({name},text{n})' for name, n in zip(ids, names, strict=True))
    hashes = emit.ARR(f'({name},Identity.hash "goal" (Identity.goal goalFields text{n}))'
                      for name, n in zip(ids, names, strict=True))
    listed = emit.ARR(f'({name},some {quote(g["digest"])})' for name, g in zip(ids, gs, strict=True))
    rewrites = ",".join("original" + n for n in names)
    reductions = ",".join("checked" + n for n in names)
    return header(f"BorrowCertLedger{k}", f"BorrowCertHashCore{k}",
                  *("BorrowCertHash" + n for n in names)) + f"""
def source{k} : List (String × String) := {original}
def r{k} : Release :=
  ⟨Index{k}.raw,Index{k}.identities,Index{k}.files,Index{k}.actualInventory⟩
def input{k} : Identity.Input :=
  ⟨dataCore{k},definitionsData,preludeData,source{k},Identity.ordered Index{k}.files⟩
def packet{k} : Packet := ⟨dataOfuda{k},"sha256:{obs.OFUDA[k]}",input{k},manifest{k}⟩

theorem sourceText{k} : source{k} = {texts} := by
  simp only [source{k},{rewrites}]
theorem recomputed{k} : Identity.computed input{k} manifest{k} = Identity.listed manifest{k} := by
  change source{k}.map (fun (name,s) => (name,Identity.hash "goal" (Identity.goal manifest{k} s))) = _
  have sameGoal : Identity.goal manifest{k} = Identity.goal goalFields := by
    funext statement
    exact (payload manifest{k} statement).trans (payload goalFields statement).symm
  rw [sourceText{k},sameGoal]
  change {hashes} = _
  calc
    _ = {listed} := by rw [{reductions}]
    _ = Identity.listed manifest{k} := rfl

theorem named{k} : input{k}.evidence.map (Identity.hash "evidence") = Identity.fileKeys manifest{k} := by
  rw [show Identity.fileKeys manifest{k} = Tags.names{k}.map Tags.label from by decide +kernel]
  exact Tags.ordered{k}

theorem checked{k} : Identity.matchesAll input{k} manifest{k} r{k} = true := by
  unfold Identity.matchesAll
  apply decide_eq_true
  refine ⟨packed{k},rfl,hashCore{k},checkPrelude,checkDefinitions,recomputed{k},hashBase{k},
          named{k},?_,?_⟩
  · decide +kernel
  · decide +kernel

theorem bound{k} : Bound {k} r{k} packet{k} :=
  establish (by decide) rfl projected{k} hashOfuda{k} checked{k}
""" + END


def bindings(bundle, cases):
    modules, audit = {}, []
    for k, case in cases.items():
        modules[f"BorrowCertBound{k}"] = binding(k, case)
        audit += [s + str(k) for s in ("sourceText", "recomputed", "named", "checked", "bound")]
    return modules, audit


def family(bundle, cases):
    body = header("BorrowCertPosition", *(f"BorrowCertBound{k}" for k in cases)) + """
def records : Nat → Option Packet
  | 0 => some packet0
  | 1 => some packet1
  | 2 => some packet2
  | 3 => some packet3
  | 4 => some packet4
  | 5 => some packet5
  | _ => none

theorem verified {k : Nat} (small : k < 6) :
    ∃ r p, published k = some r ∧ records k = some p ∧ Bound k r p := by
  have range : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases range with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_,_,rfl,rfl,bound0⟩
  · exact ⟨_,_,rfl,rfl,bound1⟩
  · exact ⟨_,_,rfl,rfl,bound2⟩
  · exact ⟨_,_,rfl,rfl,bound3⟩
  · exact ⟨_,_,rfl,rfl,bound4⟩
  · exact ⟨_,_,rfl,rfl,bound5⟩

theorem allRows {k : Nat} (small : k < 6) :
    ∃ r p, published k = some r ∧ records k = some p ∧ Bound k r p ∧
      ∀ i, i < 16 → AtRow r p i := by
  obtain ⟨r,p,seen,stored,ok⟩ := verified small
  exact ⟨r,p,seen,stored,ok,fun _ valid => position ok valid⟩

theorem exactRange (k : Nat) : (∃ r p, Bound k r p) ↔ k < 6 := by
  constructor
  · rintro ⟨r,p,h⟩
    exact (exactDomain k).mp ⟨r,h.release⟩
  · intro small
    obtain ⟨r,p,_,_,ok⟩ := verified small
    exact ⟨r,p,ok⟩

theorem substitution :
    ¬CoreBytes.Projected (Identity.pack dataOfuda0) decode manifest1 := by
  intro read
  exact (show manifest1.base ≠ manifest0.base from by decide +kernel)
    (congrArg Identity.Manifest.base (read.unique projected0))

theorem wrongCore : Identity.hash "core" dataCore1 ≠ some manifest0.core := by
  rw [hashCore1]
  decide +kernel

theorem wrongLabel : Identity.hash "ofuda" dataOfuda0 ≠ some packet1.label := by
  rw [hashOfuda0]
  decide +kernel

theorem swapped :
    Identity.computed input0 manifest0 ≠ (Identity.listed manifest0).reverse := by
  rw [recomputed0]
  decide +kernel
""" + END
    modules = {"BorrowCertPosition": (chain.HERE / "BorrowCertPosition.lean").read_text(),
               "BorrowCertLinked": body}
    return modules, ["injective", "exactPayloads", "regular", "sliced", "paired", "certificate",
                     "lengths", "position",
                     "verified", "allRows", "exactRange", "substitution", "wrongCore", "wrongLabel", "swapped"]


def stages(bundle, cases):
    modules = {}
    names = []
    for build in (prefix, raw_parts, statements, ledgers, bindings, family):
        sources, conclusions = build(bundle, cases)
        modules[build.__name__] = sources
        names.extend(NS + "." + n for n in conclusions)
    if len(set(names)) != len(names):
        raise ValueError("duplicate identity conclusion")
    modules["audit"] = {"BorrowCertLinkAudit": (
        "import AxiomCheck\nimport BorrowCertLinked\n" +
        "".join(f"run_cmd checkNativeProofAxioms ``{n}\n" for n in names))}
    return modules, names
