"""Check the reached show calls independently of the final transcript."""
from linked import require

# Call and failure offsets in _main, expected hit flag, allocation counts
# before and after a successful call. The final guard computes exit status.
SITES = (
    (0xe4, 0x90, 1, 15, 17),
    (0x2a8, 0x4c0, 0, 20, 21),
    (0x44c, None, 1, 26, 28),
)


def check(machine, trace):
    failure = trace["fail_at"]
    image = machine.image
    main, show = image.symbols["_main"], image.symbols["_mk_fn6"]
    ret = show + 0x240
    require(machine.fail_at == failure and image.code[ret] == ("ret", []), "wrong read run or return")
    expected, calls, output = [], [], b""
    for i, (site, stop, want, before, last) in enumerate(SITES):
        if failure is not None and failure <= before:
            break
        pc, guard = main + site, main + site + 4
        require(image.code[pc] == ("bl", [hex(show)]), "wrong show target")
        expected.append(("call", pc, show, 2, want, before, output, i))
        ok = int(failure is None or failure > last)
        after = last if ok else failure
        line = (b"green\n" if want else b"-\n") if ok else b"out of memory\n"
        prefix = output
        output += line
        expected.append(("return", ret, guard, 1, ok, after, output, i + 1))
        if stop is not None:
            instruction = ("tbz", ["w0", "#0x0", hex(main + stop)])
            target, value = (guard + 4 if ok else main + stop), ok
        else:
            instruction = ("eor", ["w19", "w0", "#0x1"])
            target, value = guard + 4, 1 - ok
        require(image.code[guard] == instruction, "changed show result guard")
        expected.append(("guard", guard, target, 1, value, after, output, i + 1))
        calls.append(dict(call_pc=hex(pc), expect_hit=bool(want), allocations_before=before,
                          allocations_after=after, stdout_before=list(prefix), stdout_after=list(output),
                          w0=ok, guard_pc=hex(guard), guard=instruction[0], next_pc=hex(target),
                          **({"w19": value} if stop is None else {"taken": not ok})))
        if not ok or stop is None:
            require(machine.read("w0") == 1 - ok, "show result lost before exit")
            break
    require(machine.read_events == expected, f"show call, reply or guard mismatch for failure {failure}")
    return calls
