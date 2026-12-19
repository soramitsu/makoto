"""Rank Metal map kernels for measurement on the probed device.

The score is a heuristic cost in lane operations per useful item. The model
uses Metal's per-threadgroup limits as a common resource budget for comparing
candidate shapes. Its concurrency and occupancy estimates are proxies. Metal
does not report the resident group count, register pressure, or cache traffic
through these limits. Use measured execution time to select a winner.
"""


def _uint(value, field, minimum=0):
    if type(value) is not int or value < minimum:
        raise ValueError(f"{field} must be an integer >= {minimum}")
    return value


def _ceil_div(n, d):
    return (n + d - 1) // d


def rank(device, pipelines, items, widths=None):
    """Return launch candidates in ascending (score, name, width) order.

    Supply the hardware probe's device dictionary and one pipeline probe per
    name, augmented with ops, input_bytes, output_bytes (all per logical
    item) and items_per_thread. A pipeline's own SIMD width takes precedence
    over the device probe's example width. Only full SIMD groups are searched.
    An explicit width list replaces the default search cap of 512. Impossible
    candidates are omitted. Malformed pipeline data raises ValueError.
    """
    _uint(items, "items", 1)
    if items > 0xffffffff:
        raise ValueError("items must fit the Metal map's uint count")
    max_threads = _uint(device.get("max_threads"), "device max_threads", 1)
    memory = _uint(device.get("threadgroup_bytes"), "device threadgroup_bytes")
    if widths is not None:
        # Materialize iterators once so all variants receive the same choices.
        widths = tuple(widths)
        if any(type(w) is not int for w in widths):
            raise ValueError("threadgroup widths must be integers")
        widths = sorted(set(widths))

    rows = []
    for name, pipeline in pipelines.items():
        if not isinstance(name, str) or not name or not isinstance(pipeline, dict):
            raise ValueError("expected named Metal pipeline records")
        limit = min(max_threads, _uint(pipeline.get("max_threads"), "max_threads", 1))
        simd = _uint(pipeline.get("simd_width"), "simd_width", 1)
        scratch = _uint(pipeline.get("threadgroup_bytes"), "threadgroup_bytes")
        batch = _uint(pipeline.get("items_per_thread"), "items_per_thread")
        if batch not in (1, 2, 4):
            raise ValueError("items_per_thread must be 1, 2 or 4")
        ops = _uint(pipeline.get("ops"), "ops")
        traffic = (_uint(pipeline.get("input_bytes"), "input_bytes")
                   + _uint(pipeline.get("output_bytes"), "output_bytes"))
        if scratch > memory:
            continue

        threads = _ceil_div(items, batch)
        demand = min(max_threads, _ceil_div(threads, simd) * simd)
        choices = widths if widths is not None else range(simd, min(limit, 512) + 1, simd)
        for width in choices:
            if width <= 0 or width > limit or width % simd:
                continue
            groups = _ceil_div(threads, width)
            padded = groups * width
            slots = min(groups, limit // width)
            if scratch:
                slots = min(slots, memory // scratch)
            # For short grids only charge for the parallelism the grid needs.
            occupancy = min(demand, slots * width) / demand
            utilization = items / (padded * batch)

            # Count a 32-bit transfer like one scalar operation. Reserve one
            # index operation per lane, one SIMD operation per group for setup
            # and one lane operation shared over concurrent groups for handoff.
            # Charge the final partial group at full width, conservatively.
            work = (ops + traffic / 4 + (1 + simd / width + 1 / slots) / batch) / utilization
            rows.append(dict(name=name, width=width, score=work / occupancy,
                             threads=threads, groups=groups, items_per_thread=batch,
                             simd_width=simd, concurrent_groups=slots,
                             occupancy=occupancy, utilization=utilization,
                             ops_per_item=ops, bytes_per_item=traffic, work=work))

    return sorted(rows, key=lambda row: (row["score"], row["name"], row["width"]))
