"""Integer upper certificates after the large-even denominator exchange."""

from argparse import ArgumentParser
from array import array
from math import ceil, lcm
from time import monotonic

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix


UNIT = 10**12


def eligible(n, a, minimum):
    return not (a % 2 == 0 and 3 * a > 2 * n and a // 2 >= minimum)


def cover(n, minimum, time_limit, pins=(), parity=True):
    start = monotonic()
    half = n // 2
    assert all(minimum <= a <= n and eligible(n, a, minimum) for a in pins)
    assert all(lcm(a, b) > n for i, a in enumerate(pins) for b in pins[:i])
    allowed = bytearray(n + 1)
    for a in range(minimum, n + 1):
        allowed[a] = (not parity or eligible(n, a, minimum)) and all(
            lcm(a, b) > n for b in pins
        )
    baseline = array("q", [0]) * (n + 1)
    for a in range(half + 1, n + 1):
        if allowed[a]:
            baseline[a] = (UNIT + a - 1) // a

    columns, offsets, demands = array("i"), array("i", [0]), []
    low = [a for a in range(minimum, half + 1) if allowed[a]]
    for a in low:
        payment = sum(baseline[a::a]) / UNIT
        demands.append(-n * (1 / a - payment))
        columns.extend(range(a - minimum, n + 1 - minimum, a))
        offsets.append(len(columns))
    matrix = csr_matrix(
        (-np.ones(len(columns)), np.asarray(columns), np.asarray(offsets)),
        shape=(len(low), n - minimum + 1),
    )
    result = linprog(
        np.ones(n - minimum + 1),
        A_ub=matrix,
        b_ub=demands,
        bounds=(0, None),
        method="highs-ipm",
        options={"time_limit": time_limit},
    )
    if not result.success:
        print(n, pins, result.message, round(monotonic() - start, 2), flush=True)
        return None

    weights = baseline
    for m, w in enumerate(result.x, minimum):
        weights[m] += max(0, ceil(w * UNIT / n))
    for a in reversed(low):
        weights[a] += max(0, (UNIT + a - 1) // a - sum(weights[a::a]))
    assert all(w >= 0 for w in weights)
    assert all(sum(weights[a::a])*a >= UNIT for a in range(minimum, n + 1) if allowed[a])
    budget = sum(weights) + sum((UNIT + b - 1) // b for b in pins)
    elapsed = round(monotonic() - start, 2)
    if pins or budget > UNIT:
        print(n, pins, "budget", budget, "seconds", elapsed, flush=True)
        return None
    end = n + (UNIT - budget) * (n + 1) // UNIT
    print(n, "budget", budget, "through", end, "seconds", elapsed, flush=True)
    return end


def main():
    parser = ArgumentParser()
    parser.add_argument("n", type=int)
    parser.add_argument("--minimum", type=int, default=59)
    parser.add_argument("--through", type=int)
    parser.add_argument("--unrestricted", action="store_true")
    parser.add_argument("--time-limit", type=float, default=110)
    args = parser.parse_args()
    if args.minimum < 2 or args.n < 2 * args.minimum:
        parser.error("expected n >= 2 * minimum with minimum >= 2")
    n = args.n
    while n <= (args.through if args.through is not None else args.n):
        end = cover(n, args.minimum, args.time_limit, parity=not args.unrestricted)
        if end is None:
            raise SystemExit(1)
        n = end + 1


if __name__ == "__main__":
    main()
