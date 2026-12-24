"""Export actual Sail outcome definitions and both levels of C wrappers."""
import json
import re

if __package__:
    from . import sail_preflight as pin, regenerated_census as census
else:
    import sail_preflight as pin
    import regenerated_census as census

check = pin.check
COMMON = "3abd5b1214933b7011623df54bea79f0f04441df384e4d909cd1b81fe0a671f8"
TRANSLATION = "39bb6ac26b99466406dfb26186fcd53d389aebb7fe72b3f702ef6e003e7ff658"
LEX = re.compile(r"\s+|[$']?[a-zA-Z_]\w*|->|[=(){};,:]", re.ASCII)


def tokens(text):
    out = []
    i = 0
    for match in LEX.finditer(text):
        check(i == match.start(), "unhandled token in callback")
        i = match.end()
        if not match[0].isspace():
            out.append(match[0])
    check(i == len(text), "trailing callback tokens")
    return out


def one(text, pattern):
    m, = re.finditer(pattern, text, re.M | re.S)
    return tokens(m[0])


def local(t, prefix):
    m = re.fullmatch(prefix+r"(0|[1-9][0-9]{0,9})", t)
    check(m, "bad local name "+t)
    return int(m[1])


def names(ts):
    check(len(ts) > 20, "short callback")
    return [local(ts[14],"zcbz3"),local(ts[9],"end_function_"),local(ts[11],"end_block_exception_")]


def project(lib, root, model):
    root = root/"src" if root.name != "src" else root
    manifest, _, _ = pin.arm(root, "new")
    interface = pin.read(root/"interface.sail", 1 << 20, dict(manifest["inputs"])["src/interface.sail"])
    library = lib/"concurrency_interface"
    common = pin.read(library/"common.sail", 1 << 20, COMMON).decode()
    outcomes = pin.read(library/"translation.sail", 1 << 20, TRANSLATION).decode()
    rows = {"targets":one(common, r"^\$target_set emulator .+?$")}
    spans = census.index(model)
    for direction in ("start","end"):
        key = "sail_translation_"+direction
        sail = one(outcomes, r"^outcome "+key+r" : .*?^}")
        entry = one(interface.decode(), r"^instantiation "+key+r" with\n.*?^function "+direction+
                    r"_translation\([^\n]+$")
        body = tokens(model[spans["z"+key]].decode())
        caller = tokens(model[spans["z"+direction+"_translation"]].decode())
        rows[direction] = [local(body[5],"zgsz3"),names(body),names(caller),sail,entry,body,caller]
    return rows


def ts(values):
    check(len(values) <= 64 and all(LEX.fullmatch(v) and not v.isspace() for v in values),
          "invalid token")
    return json.dumps(values, separators=(",",":"))


def ns(values):
    check(len(values) == 3 and all(type(n) is int and 0 <= n < 10**10 for n in values), "bad labels")
    return "⟨"+",".join(map(str,values))+"⟩"


def observed(arg, inner, outer, a,b,c,d):
    check(type(arg) is int and 0 <= arg < 10**10, "bad argument")
    return "⟨"+",\n  ".join([str(arg),ns(inner),ns(outer),*map(ts,(a,b,c,d))])+"⟩"


def witness(data):
    return """import EmulatorCallbacks
namespace NiuePay.EmulatorReadback
open EmulatorCallbacks AddressFlow AddressInstances
set_option autoImplicit false

def pair : Callbacks := ⟨
  """+observed(*data["start"])+",\n  "+observed(*data["end"])+",\n  "+ts(data["targets"])+"""⟩

theorem sail : accept pair false = true := by decide +kernel
theorem generated : accept pair true = true := by decide +kernel
theorem swapped :
    accept { pair with first := pair.last } true = false := by decide +kernel
theorem wrongTarget :
    accept { pair with targets := ["$target_set","emulator","ocaml"] } false = false := by decide +kernel

variable {α : Type}

theorem callbacks (f : α → Event → Option α) (s : α) (q : Query) :
    play (invoke pair false f) s current q = play (invoke pair true f) s output q :=
  EmulatorCallbacks.matched sail generated f s q

theorem cross (f : α → Event → Option α)
    (reg : ∀ x, f x .regime = some x) (info : ∀ x, f x .info = some x)
    (s : α) (q : Query) :
    play (invoke pair true f) s output q = play f s snapshot q :=
  historic generated f reg info s q

#print axioms sail
#print axioms generated
#print axioms swapped
#print axioms wrongTarget
#print axioms callbacks
#print axioms cross
end NiuePay.EmulatorReadback
"""
