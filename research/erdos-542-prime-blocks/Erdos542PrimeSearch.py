"""Exact small quotient optimization and pinned searches in Erdős 542."""

from array import array
from functools import lru_cache
from math import gcd, isqrt, lcm
from random import Random

from Erdos542PrimeCover import UNIT, eligible


def occupy(n, selected):
    """Check all LCM inequalities by marking each selected number's multiples."""
    occupied = bytearray(n + 1)
    for a in selected:
        assert 1 <= a <= n
        assert not any(occupied[a::a]), a
        occupied[a::a] = b"\x01" * (n // a)
    return occupied


def divisors(n):
    small = [d for d in range(1, isqrt(n) + 1) if n % d == 0]
    return small + [n // d for d in reversed(small) if d * d < n]


def prime(p):
    return p > 1 and all(p % d for d in range(2, isqrt(p) + 1))


def exact_quotient(p):
    """Maximum reciprocal sum in a feasible block containing its cutoff p."""
    candidates = [a for a in range(2, p) if lcm(a, p) > p]
    scale = lcm(*range(1, p + 1))
    weights = [scale // a for a in candidates]
    conflicts = [
        sum(1 << j for j, b in enumerate(candidates) if lcm(a, b) <= p)
        for a in candidates
    ]

    @lru_cache(maxsize=None)
    def best(mask):
        if not mask:
            return 0, 0
        active = [i for i in range(len(candidates)) if mask & (1 << i)]
        i = max(active, key=lambda j: (mask & conflicts[j]).bit_count())
        included, members = best(mask & ~conflicts[i])
        include = (included + weights[i], members | (1 << i))
        if (mask & conflicts[i]).bit_count() == 1:
            return include
        return max(include, best(mask ^ (1 << i)))

    mass, chosen = best((1 << len(candidates)) - 1)
    selected = tuple(a for i, a in enumerate(candidates) if (1 << i) & chosen) + (p,)
    occupy(p, selected)
    assert sum(scale // a for a in selected) == mass + scale // p
    return mass + scale // p, scale, selected


def pinned_search(n, pins, minimum=59, seed=0, parity_first=True):
    """Joint search at a fixed cutoff; hold n and its specified block entries."""
    half = n // 2
    assert n in pins and all(eligible(n, a, minimum) for a in pins)
    occupy(n, pins)
    owner = array("i", [0]) * (n + 1)
    chosen = set()
    fixed = set(pins)
    lower = array("q", [0]) * (n + 1)
    top = array("q", [0]) * (n + 1)
    for a in range(minimum, n + 1):
        if not parity_first or eligible(n, a, minimum):
            lower[a] = UNIT // a
            if a > half:
                top[a] = lower[a]
    gains = array("q", [0]) * (half + 1)
    for a in range(minimum, half + 1):
        start = (half // a + 1) * a
        gains[a] = lower[a] - sum(top[start::a])

    def add(a):
        chosen.add(a)
        owner[a::a] = array("i", [a]) * (n // a)

    def remove(a):
        chosen.remove(a)
        owner[a::a] = array("i", [0]) * (n // a)

    for a in pins:
        add(a)
    entries = [a for a in range(minimum, half + 1) if gains[a] > 0 and not any(owner[a::a])]
    rng = Random(seed)
    entries.sort(key=lambda a: (0.85 + 0.3 * rng.random()) * gains[a] / ((n // a)**1.5),
                 reverse=True)
    for a in entries:
        if not any(owner[a::a]):
            add(a)
    for _ in range(3):
        rng.shuffle(entries)
        for a in entries:
            if a in chosen:
                continue
            blocking = set(owner[a::a]) - {0}
            if blocking & fixed or gains[a] <= sum(gains[b] for b in blocking):
                continue
            for b in blocking:
                remove(b)
            add(a)

    chosen.update(a for a in range(half + 1, n + 1) if top[a] and not owner[a])
    # Each forbidden even has only its half and itself as multiples of
    # its half below n. Halving therefore preserves compatibility.
    for a in tuple(chosen):
        if not eligible(n, a, minimum):
            chosen.remove(a)
            chosen.add(a // 2)
    occupy(n, chosen)
    assert min(chosen) >= minimum and max(chosen) == n
    assert all(eligible(n, a, minimum) for a in chosen)
    assert fixed <= chosen
    violations = []
    for d in divisors(n):
        if not minimum <= d < n:
            continue
        # Any block element divides a multiple of d. Enumerating those divisors
        # avoids scanning the whole selected set for every block.
        hit = {a for k in range(1, n // d + 1) for a in divisors(k * d) if a in chosen}
        # A gap at this precision can be checked with exact fractions.
        rounded = sum(lower[a] for a in hit)
        if d * rounded <= UNIT:
            from fractions import Fraction
            if sum(Fraction(1, a) for a in hit) <= Fraction(1, d):
                violations.append(d)
    mass = sum(lower[a] for a in chosen)
    return mass, mass + len(chosen), min(chosen), len(chosen), violations


def main():
    from argparse import ArgumentParser

    parser = ArgumentParser()
    parser.add_argument("mode", choices=("quotients", "search"))
    parser.add_argument("--parity-after", action="store_true")
    args = parser.parse_args()
    if args.mode == "quotients":
        for p in (p for p in range(3, 74, 2) if prime(p)):
            numerator, scale, witness = exact_quotient(p)
            residue = gcd(numerator, scale)
            print(p, f"{numerator // residue}/{scale // residue}", numerator > scale,
                  witness if p <= 19 else "", flush=True)
        return
    # Semiprime exceptional lifts and prime-square or two-prime profiles with
    # a required nonmultiple of the divisor being replaced.
    q = 100003
    profiles = [
        (5*q, (2*q, 3*q)),
        (11*q, (3*q, 4*q, 5*q, 7*q)),
        (3*331**2, (2*331,)),
        (7*421**2, (3*421,)),
        (13*313**2, (5*313,)),
        (15*191*211, (2*191,)),
        (3*1009**2, (2*1009,)),
        (7*691**2, (3*691,)),
    ]
    assert prime(q)
    if args.parity_after:
        # Include a prime cutoff, where there is no proper divisor block.
        p = next(p for p in range(4_000_001, 4_000_501, 2) if prime(p))
        profiles.append((p, ()))
    for n, anchors in profiles:
        for seed in (542, 543):
            result = pinned_search(n, (n, *anchors), seed=seed,
                                   parity_first=not args.parity_after)
            print(n, anchors, seed, result, flush=True)


if __name__ == "__main__":
    main()
