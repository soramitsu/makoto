"""Render symbolic terminal proofs for the linked pair diagnostics."""


def terminal_source(arch, frames, links):
    """Require imports ReadExecution and Terminal, open Windows, parsed, live and frameN."""
    arm, cut = {"x86_64": ("false", 3912), "aarch64": ("true", 4032)}[arch]
    if not links or len(frames) != len(links) or len(links[0]) < 3:
        raise ValueError("expected a nonempty diagnostic table")
    size = len(links[0]) - 2
    base = links[0][0]
    # In response order, index zero is failure, one is a stall,
    # and the last accepts all requested bytes.
    endings = {"failure": 0, "stalled": 1, "complete": -1}
    terminals = {}
    for children in links:
        if not children:
            continue
        request = len(children) - 2
        if not 1 <= request <= size:
            raise ValueError("unexpected terminal write size")
        for ending, offset in endings.items():
            index = children[offset]
            case = size - request, request, ending
            if terminals.setdefault(index, case) != case:
                raise ValueError("inconsistent final responses")
    if terminals.keys() != {i for i, children in enumerate(links) if not children}:
        raise ValueError("unexpected terminal frame inventory")
    code = ""
    for ending in endings:
        code += f"""
private theorem exit_{ending} (sent request : Nat) (_lt : sent < {size})
    (_total : sent + request = {size}) (err : List Nat) (value : Nat) :
    diagnosticNext parsed live (patchFrame {cut} value
      (terminalFrame {arm} frame{base} sent request err .{ending})) = some [] := by
  apply terminal_of_exit rfl
  cbv
"""
    for index, (sent, request, ending) in sorted(terminals.items()):
        code += f"""
theorem terminal{index} (value : Nat) :
    diagnosticNext parsed live (patchFrame {cut} value frame{index}) = some [] := by
  have shape : frame{index} = terminalFrame {arm} frame{base} {sent} {request}
      frame{index}.state.err .{ending} := by decide +kernel
  rw [shape]
  exact exit_{ending} {sent} {request} (by decide) (by decide) frame{index}.state.err value
"""
    return code
