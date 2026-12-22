"""Two constructions for the sharp counting bounds in the paper."""

from itertools import combinations, count
from math import isqrt, prod


def primes():
    for k in count(2):
        if all(k % i for i in range(2, isqrt(k) + 1)):
            yield k


def distinct_volumes(r):
    """Polynomial input length with one distinct volume per labeled graph."""
    if r < 2:
        raise ValueError("use at least two vertices")
    stream = primes()
    ns = [1] * r
    for i, j in combinations(range(r), 2):
        p = next(stream)
        ns[i] *= p
        ns[j] *= p
    private = [next(stream) for _ in ns]
    base = 8 * max(private) ** 3
    sidon = [2 * r * r * i + i * i for i in range(r)]
    offset = 2 * max(sidon) + r + 5
    for i, s in enumerate(sidon):
        target = base ** (offset + s)
        while ns[i] < target:
            ns[i] *= private[i]
    return tuple(ns)


def many_minimal_graphs(bound, t):
    """Use p anchors for each prime up to bound and t core vertices."""
    stream = primes()
    active = []
    for p in stream:
        if p > bound:
            break
        active.append(p)
    full = prod(active)
    if not 0 <= t <= full:
        raise ValueError("more core vertices than available tuples")
    ns = [p * next(stream) for p in active for _ in range(p)]
    ns.extend(full * next(stream) for _ in range(t))
    return active, tuple(ns)


def anchor_residues(active, codes):
    """Distinct codes between 0 and P-1 separate all core vertices."""
    full = prod(active)
    if len(set(codes)) != len(codes) or not all(0 <= c < full for c in codes):
        raise ValueError("invalid core labels")
    return tuple(a for p in active for a in range(p)) + tuple(codes)
