"""Remove a redundant scalar tail test for a caller-guaranteed exact Metal dispatch."""
import re


def specialize(source, entry, grid):
    """Require dispatchThreads(grid,1,1) with zero offset for every use of this entry.

    Recognize the canonical unsigned guard before any reassignment. Only
    declarations of literal uint constants can come between the signature
    and the test. Leave all other entry points intact.
    """
    if type(grid) is not int or not 0 < grid <= 0xffffffff or not re.fullmatch(r"\w+", entry, re.ASCII):
        raise ValueError("invalid grid or kernel name")
    functions = list(re.finditer(r"^kernel void "+re.escape(entry)+r"\s*\(([^{};]*)\)\s*\{\n", source, re.M))
    if len(functions) != 1:
        raise ValueError("expected a unique kernel")
    fn, = functions
    ids = re.findall(r"\buint\s+(\w+)\s*\[\[thread_position_in_grid\]\]",fn[1])
    if len(ids)!=1:
        raise ValueError("need a single scalar grid position")
    prefix = (r"(?:    //[^\n]*\n|    constexpr uint \w+ = (?:[0-9]+u?|[A-Z_][A-Z0-9_]*);\n)*"
              r"(?P<guard>    if \("+re.escape(ids[0])+r" >= "+str(grid)+r"u\) return;\n)")
    match = re.compile(prefix).match(source,fn.end())
    if not match:
        raise ValueError("not an exact scalar tail guard")
    return source[:match.start("guard")] + source[match.end("guard"):]
