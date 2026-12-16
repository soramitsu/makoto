"""Reconstruct every accepted prefix with unbounded sums. No Rust or C executes."""
from hashlib import sha256
from pathlib import Path

NAMES = "retail balanced payment95 maintenance95 carry mismatch overflow".split()
MASK = (1 << 64) - 1


def stream():
    state = 0x0123456789abcdef
    while True:
        state ^= state >> 12
        state ^= (state << 25) & MASK
        state ^= state >> 27
        yield (state * 0x2545f4914f6cdd1d) & MASK


def independent_prefixes():
    yield "mix,lo,hi,accepted,code,initial_fees,maintenance,scheduled,collected,waived,payments,qualifying,fees"
    for mix in NAMES:
        rng = stream()
        code = {"mismatch": 3, "overflow": 5}.get(mix, 0)
        odds = {"balanced": 2, "payment95": 20, "maintenance95": 20, "carry": 2}.get(mix, 5)
        for lo in range(0, 1_000_000, 65535):
            hi = min(1_000_000, lo + 65535)
            maintenance = scheduled = collected = payments = qualifying = paid = 0
            for i in range(lo, hi):
                first = next(rng) % odds == 0
                upkeep = not first if mix == "maintenance95" else first
                if mix == "carry":
                    amount, draw = next(rng), next(rng)
                    credit, count = draw % (amount + 1), max(1, draw)
                elif upkeep:
                    amount = (100, 200, 300, 500, 1000)[next(rng) % 5]
                    credit = amount if next(rng) % 10 else next(rng) % amount
                else:
                    count = 1 + next(rng) % 3
                    amount = count * 10 if next(rng) % 3 else 0
                # Replacements consume no additional draws. Neither contributes.
                if code and i + 1 == hi:
                    continue
                if upkeep:
                    maintenance += 1
                    scheduled += amount
                    collected += credit
                else:
                    payments += 1
                    qualifying += count
                    paid += amount
            initial = (1 << 128) - 1 - paid if code == 5 else 0
            yield ",".join(map(str, (
                mix, lo, hi, maintenance + payments, code, initial, maintenance, scheduled,
                collected, scheduled - collected, payments, qualifying, initial + paid,
            )))


def independent_bytes():
    return ("\n".join(independent_prefixes()) + "\n").encode()


if __name__ == "__main__":
    print(sha256(independent_bytes()).hexdigest())
