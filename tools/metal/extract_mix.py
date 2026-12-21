"""Compose independent selective lowerings on one immutable SSA unit."""
if __package__:
    from . import extract_pressure
else:
    import extract_pressure


def lower(source, choices):
    """choices is a sequence of (distance, policy, period, phase) tuples.

    Every rewrite addresses the original complementary pair. Re-parsing
    after replacing just one member would shift all subsequent indices.
    """
    lines = source.splitlines(keepends=True)
    result = list(lines)
    edited = set()
    for n, policy, period, phase in choices:
        body, count = extract_pressure.lower(source, policy, [n], period=period, phase=phase)
        if not count:
            raise ValueError("empty extract selection")
        for i, (before, after) in enumerate(zip(lines, body.splitlines(keepends=True), strict=True)):
            if before == after:
                continue
            if i in edited:
                raise ValueError("overlapping extract selections")
            result[i] = after
            edited.add(i)
    return "".join(result), len(edited)
