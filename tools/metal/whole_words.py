"""Exact whole-word placement for decoded Metal register lifetimes.

Use only the supplied continuously free words, keeping lower assignments
fixed. A half-width result reserves an entire word too. A solution is an
interval-model witness, with no claim about encoding or hardware allocation.
"""
from collections.abc import Mapping


def _normalize(ranges, words):
    if type(words) is not int or words < 1:
        raise ValueError("expected a positive word budget")
    try:
        ranges = iter(ranges)
    except TypeError as error:
        raise ValueError("expected register intervals") from error
    rows, seen = [], set()
    for item in ranges:
        if not isinstance(item, Mapping):
            raise ValueError("expected a register interval")
        start, end = item.get("definition"), item.get("last_read")
        halves, source = item.get("halves"), item.get("word")
        options = item.get("continuous")
        if (any(type(v) is not int for v in (start, end, halves, source))
                or not 0 <= start < end or start in seen or halves not in (1, 2)
                or source < words or not isinstance(options, (list, tuple, set, frozenset))
                or any(type(w) is not int or not 0 <= w < words for w in options)
                or len(set(options)) != len(options)):
            raise ValueError("invalid or duplicate high-register interval")
        seen.add(start)
        rows.append((start, end, tuple(sorted(options))))
    return sorted(rows)


def _solve(rows):
    """Search in definition order, keeping only currently overlapping assignments."""
    if not rows:
        return {}
    if any(not options for _, _, options in rows):
        return None
    # Words in the same option lists are interchangeable while both are
    # free. Trying only the smaller one avoids enumerating their permutations.
    signatures = {}
    for start, _, options in rows:
        for word in options:
            signatures.setdefault(word, []).append(start)
    signatures = {word: tuple(s) for word, s in signatures.items()}
    seen = set()

    def choices(i, active):
        start, end, options = rows[i]
        # Reads precede writes. A result can reuse an input dying at start.
        live = tuple((until, w) for until, w in active if until > start)
        # The remaining search depends only on these words and release times.
        state = i, live
        if state in seen:
            return
        seen.add(state)
        used = {w for _, w in live}
        tried = set()
        for w in options:
            if w not in used and signatures[w] not in tried:
                tried.add(signatures[w])
                yield w, tuple(sorted((*live, (end, w))))

    # Explicit stack so long programs need no change to Python's recursion limit.
    stack, result = [choices(0, ())], {}
    while stack:
        choice = next(stack[-1], None)
        if choice is None:
            stack.pop()
            continue
        w, active = choice
        result[str(rows[len(stack)-1][0])] = w
        if len(stack) == len(rows):
            return result
        stack.append(choices(len(stack), active))
    return None


def assign(ranges, words=40):
    """Return a deterministic mapping of string definition IDs to lower words.

    Each row describes a distinct high value with definition, last_read,
    word, halves and continuous. Empty input returns {}. Return None only
    if no simultaneous assignment exists. Malformed input raises ValueError.
    """
    return _solve(_normalize(ranges, words))


def diagnose(ranges, words=40):
    """Give individually blocked definitions and one irreducible joint conflict.

    The conflict omits empty domains. Removing any one of its definitions
    makes that subset feasible. It need not be the smallest such subset.
    """
    rows = _normalize(ranges, words)
    blocked = [i for i, _, options in rows if not options]
    remaining = [row for row in rows if row[2]]
    conflict = []
    if _solve(remaining) is None:
        for i in reversed(range(len(remaining))):
            smaller = remaining[:i] + remaining[i+1:]
            if _solve(smaller) is None:
                remaining = smaller
        conflict = [row[0] for row in remaining]
    return dict(fits=not (blocked or conflict), blocked=blocked, conflict=conflict)
