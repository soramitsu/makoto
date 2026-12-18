"""Project adaptive helpers to executable Lean using the typed Core dataflow."""
from pathlib import Path

if __package__:
    from . import delta_core as delta
else:
    import delta_core as delta

core, source, expect, require = delta.core, delta.source, delta.expect, delta.require
PAY, MAINT, MIXED, RECORD = 18, 19, 20, 21
PARAMS = {PAY: ("valid_payment", [3, 4, 5, 6, 7, 8]),
          MAINT: ("valid_maintenance", [5, 8])}


def predicate(program, fid):
    """Reify the pure && chain. Both sides must be total straight-line
    expressions without calls, loads or checked arithmetic."""
    _, indices = PARAMS[fid]
    fn = program["fns"][fid]
    bindings = dict(enumerate(core.ROW[i-1] for i in indices))

    def block(body, env):
        require(body, "empty predicate block")
        for stmt in body:
            tag, op = core.one(stmt)
            if tag == "Let":
                require(set(op["rv"]) <= {"Use", "Binary", "Unary"}, "unexpected predicate operation")
                value, guard = core.evaluate(env, op["rv"])
                require(guard is None, "potentially partial predicate")
                env[op["dst"]] = value
                dst = op["dst"]
            else:
                require(tag == "If", "predicate must be pure")
                test = core.operand(env, op["cond"])
                local = env.copy()
                dst = block(op["then_block"], local)
                expect("short-circuit false", op["else_block"],
                       [{"Let": {"dst": dst, "rv": {"Use": {"Const": {"Bool": False}}}}}])
                env[dst] = f"({test} ∧ {local[dst]})"
        return dst

    *body, ret = source.executable(fn["body"])
    block(body, bindings)
    return core.operand(bindings, ret["Return"]["value"])


class Rows(core.Translation):
    """Preserve every checked arithmetic condition and every return."""

    def run(self, fn, env, block, end=None):
        require(block and fn in (MIXED, RECORD), "unexpected row fallthrough")
        first, *rest = block
        site = first["site"]
        require(type(site) is int and site >= 0, "invalid row site")
        tag, step = core.one(first["kind"])
        if tag != "Ghost":
            self.visited.add((fn, site))

        def resume():
            return self.run(fn, env, rest)

        if tag == "Return":
            code = core.operand(env, step["value"])
            return f"(some ({core.flatten(env[0])}, {code}))"
        if tag == "Let":
            rv = step["rv"]
            if rv == {"Use": {"Const": {"Bool": False}}}:
                env[step["dst"]] = "False"
                return resume()
            if "Cast" in rv:
                expect("kind cast", rv["Cast"], {"arg": {"Copy": 1}, "to": "U64", "wrapping": False})
                env[step["dst"]] = "(BitVec.ofNat 64 r.k.toNat)"
                return resume()
            op = rv.get("Binary", {})
            if op.get("op") == "Ne" and "Copy" in op["lhs"]:
                locals_ = self.program["fns"][fn]["locals"]
                if locals_[op["lhs"]["Copy"]]["ty"] == "Bool":
                    x, y = (core.operand(env, op[k]) for k in ("lhs", "rhs"))
                    env[step["dst"]] = f"¬({x} ↔ {y})"
                    return resume()
        if tag == "Call":
            fid = step["callee"]["Fn"]
            expect("no ghost arguments", step["ghost_args"], [])
            if fid in PARAMS:
                _, indices = PARAMS[fid]
                expect("predicate arguments", step["args"], [{"Value": {"Copy": i}} for i in indices])
                env[step["dst"]] = "(pay r)" if fid == PAY else "(maint r)"
                return resume()
            require(fid == delta.ADD, "unsupported row call")
            (hi, lo), v = (core.operand(env, arg["Value"]) for arg in step["args"])
            pair = "sum" + str(site)
            env[step["dst"]] = delta.limbs(pair)
            return f"((DeltaRow.addCore {hi} {lo} {v}).bind (fun {pair} =>\n  {resume()}))"
        require(tag in ("Let", "If", "Assign", "Ghost"), "unsupported row construct")
        return super().run(fn, env, block, end)

    def expression(self, fid):
        fn = self.program["fns"][fid]
        body = fn["body"]
        if fid == RECORD:
            # Only a direct tail call can transfer the full mutable accumulator.
            [prefix] = source.executable(body[:1])
            args = [{"Mut": {"local": 0, "proj": []}}] + [{"Value": {"Copy": i}} for i in range(1, 10)]
            expect("mixed tail call", prefix,
                   {"If": {"cond": {"Copy": 10}, "else_block": [], "then_block": [
                       {"Call": {"dst": 11, "args": args, "callee": {"Fn": MIXED}, "ghost_args": []}},
                       {"Return": {"value": {"Copy": 11}}}]}})
            body = body[1:]
        result = self.run(fid, dict(enumerate([core.totals("d"), *core.ROW, "left"])), body)
        expected = {(fid, site) for site, _ in core.sites(body)}
        require(self.visited == expected, "incomplete fast row projection")
        return result


def interface(program, fid, name, args, ret, requires):
    fn = program["fns"][fid]
    expect(name + " identity", [i for i, f in enumerate(program["fns"])
                                if f["name"] == source.qualified(name)], [fid])
    expect(name + " parameters", fn["params"],
           [{"local": i, "mode": mode} for i, (_, _, mode) in enumerate(args)])
    expect(name + " locals", [(v["ty"], v["mutable"], v["ghost"])
                              for v in fn["locals"][:len(args)]],
           [(ty, False, False) for _, ty, _ in args])
    expect(name + " interface",
           [fn[k] for k in ("ret", "public", "test", "intrinsic", "effects", "decreases")]
           + [len(fn["requires"])], [ret, False, False, None, [], [], requires])


def terms(program):
    args = delta.row_pattern().params
    interface(program, MIXED, "record_mixed", args, source.U8, 2)
    interface(program, RECORD, "record_room", args + [("mixed", "Bool", "Value")], source.U8, 2)
    for fid, (name, indices) in PARAMS.items():
        interface(program, fid, name, [args[i] for i in indices], "Bool", 0)
    return {"PAY": predicate(program, PAY), "MAINT": predicate(program, MAINT),
            "MIXED": Rows(program).expression(MIXED), "REGULAR": Rows(program).expression(RECORD)}


def generate(projections):
    """Use the exact shared predicates and preserve each distinct row term."""
    expected = {"residual", "payment-first", "adaptive", "valid-first"}
    require(set(projections) == expected, "missing adaptive row variant")
    for key in ("MAINT", "PAY"):
        require(len({v[key] for v in projections.values()}) == 1, "changed common predicate")
    expect("shared mixed row", projections["adaptive"]["MIXED"], projections["valid-first"]["MIXED"])
    expect("shared payment row", projections["payment-first"]["REGULAR"], projections["residual"]["REGULAR"])
    text = Path(__file__).with_name("AdaptiveBatchRows.lean.in").read_text()
    for name, keys in (("residual", ("REGULAR", "MIXED", "MAINT", "PAY")),
                       ("payment-first", ("MIXED",)), ("valid-first", ("REGULAR", "MIXED")),
                       ("adaptive", ("REGULAR",))):
        for key in keys:
            token = "@" + name + key + "@"
            require(text.count(token) == 1, "ambiguous term " + token)
            text = text.replace(token, projections[name][key])
    # Reuse the proof script for the original regular row. Lean rechecks
    # it against this release's projected expression, including all faults.
    template = Path(__file__).with_name("DeltaRow.lean.in").read_text()
    proof = template[template.index("private theorem fitsOne"):template.index("theorem addEq")]
    proof += template[template.index("private theorem within"):template.index("theorem rowEq")]
    require(text.count("@ORIGINAL_PROOF@") == 1, "missing original row proof")
    return text.replace("@ORIGINAL_PROOF@", proof).encode()
