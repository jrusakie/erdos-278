"""Arithmetic evaluations of the covered-volume distribution (Python 3.11+).

Only the small-instance checks evaluate the polynomial at a large integer.
For the full spectrum, both transforms use exact integer arithmetic on masks.
Bit k is the k-th unordered pair whose gcd is greater than one.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm, prod


def moduli(ns):
    ns = tuple(ns)
    if any(type(n) is not int or n <= 0 for n in ns):
        raise ValueError("positive integer moduli required")
    return ns


def pairs(ns):
    return tuple((i, j, gcd(ns[i], ns[j]))
                 for i, j in combinations(range(len(ns)), 2)
                 if gcd(ns[i], ns[j]) > 1)


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def requirements(ns, edges):
    """Combine the signed clique volumes with the same required edges."""
    period = lcm(*ns)
    result = Counter()
    for subset in range(1, 1 << len(ns)):
        mask = sum(1 << k for k, (u, v, _) in enumerate(edges)
                   if subset >> u & 1 and subset >> v & 1)
        magnitude = period // lcm(*(ns[i] for i in bits(subset)))
        result[mask] += magnitude if subset.bit_count() % 2 else -magnitude
    return {mask: w for mask, w in result.items() if w}


def forest_index(r, edges, mask):
    """LCM of all forest products, using gcd and lcm without factoring.

    At each prime-power threshold, s[u][v] records whether u,v are joined
    by a path of edges present at that threshold. Zero on the diagonal
    means 'connected at every threshold'. The new edge raises the index
    exactly at thresholds where it merges two components.
    """
    s = [[int(i != j) for j in range(r)] for i in range(r)]
    index = 1
    for bit in bits(mask):
        u, v, w = edges[bit]
        factor = w // gcd(w, s[u][v])
        if factor == 1:
            continue
        index *= factor
        su, sv = s[u][:], s[v][:]
        for i in range(r):
            for j in range(i):
                value = lcm(s[i][j], gcd(su[i], w, sv[j]), gcd(sv[i], w, su[j]))
                s[i][j] = s[j][i] = value
    return index


def direct_formula(ns, base):
    """The family sum as a rational number, for small inputs only.

    The normalized polynomial counts reduced residue tuples. Multiplying
    by L**r / prod(ns) converts it to the full-word convention in Lean.
    """
    ns = moduli(ns)
    if type(base) is not int or base <= 0:
        raise ValueError("positive integer base required")
    q = Fraction(base)
    edges = pairs(ns)
    data = requirements(ns, edges)
    common = q ** data.pop(0, 0)
    factors = [(mask, q ** w - 1) for mask, w in data.items()]
    total = Fraction()
    for family in range(1 << len(factors)):
        mask, product = 0, common
        for bit in bits(family):
            submask, factor = factors[bit]
            mask |= submask
            product *= factor
        total += product * (prod(ns) // forest_index(len(ns), edges, mask))
    return total


def integer_log(base, value):
    """Exact floor log for the small examples in the tests."""
    if base < 2 or value < 1:
        raise ValueError("base >= 2 and a positive integer required")
    power = 0
    while value >= base:
        value //= base
        power += 1
    return power


def graph_table(ns):
    """Return pairs, exact multiplicities and signed volumes for every mask."""
    ns = moduli(ns)
    edges = pairs(ns)
    size = 1 << len(edges)
    total = prod(ns)
    counts = [total // forest_index(len(ns), edges, mask) for mask in range(size)]
    volumes = [0] * size
    for mask, w in requirements(ns, edges).items():
        volumes[mask] = w
    for k in range(len(edges)):
        bit = 1 << k
        for lower in range(size):
            if not lower & bit:
                counts[lower] -= counts[lower | bit]   # Superset inversion
                volumes[lower | bit] += volumes[lower]  # Subset zeta transform
    if sum(counts) != total or min(counts) < 0:
        raise ArithmeticError("invalid coefficient table")
    return edges, counts, volumes


def distribution(ns):
    """Map covered cardinalities in one period to counts of residue tuples."""
    _, counts, volumes = graph_table(ns)
    result = Counter()
    for amount, volume in zip(counts, volumes):
        if amount:
            result[volume] += amount
    return dict(sorted(result.items()))


def compatibility(edges, a):
    """Return the optional-edge mask of this assignment."""
    return sum(1 << k for k, (u, v, w) in enumerate(edges) if (a[u] - a[v]) % w == 0)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("moduli", type=int, nargs="+")
    parser.add_argument("--direct", action="store_true", help="evaluate the scalar family sum")
    values = parser.parse_args()
    ns = moduli(values.moduli)
    period = lcm(*ns)
    print("Period:", period)
    if values.direct:
        b = prod(ns) + 1
        z = direct_formula(ns, b)
        if z.denominator != 1:
            raise ArithmeticError("expected an integral evaluation")
        print("Radix:", b)
        print("Maximum:", Fraction(integer_log(b, z.numerator), period))
    else:
        histogram = distribution(ns)
        for volume, count in histogram.items():
            print(f"{volume} / {period} : {count} tuples")
        print("Maximum:", Fraction(max(histogram), period))
