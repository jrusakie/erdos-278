#!/usr/bin/env python3
"""Second rule for Erdős 278. Python standard library. Exact arithmetic.
Use on few rows with large moduli. No loop over residues of the period.
Distinct numbers are the public problem. Repetitions keep separate indices.
"""
import argparse
import json
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm, prod


def incident_bound(a, D):
    """Check all simultaneous inequalities with the actual separations."""
    for size in range(1, len(a) + 1):
        for S in combinations(range(len(a)), size):
            # Zero labels can be dropped from a violating set.
            if any(a[i] == 0 for i in S):
                continue
            e = sum(i in S or j in S for i, j in D)
            if prod(a[i] + 1 for i in S) > 1 << e:
                return False
    return True


def score(n, L, apart):
    total = 0
    for size in range(1, len(n) + 1):
        sign = 1 if size % 2 else -1
        for T in combinations(range(len(n)), size):
            if all(e not in apart for e in combinations(T, 2)):
                total += sign * (L // lcm(*(n[i] for i in T)))
    return total


def solve(moduli):
    n = tuple(moduli)
    if any(type(x) is not int or x <= 0 for x in n):
        raise ValueError("expected positive integer moduli")
    L = lcm(*n)
    r = len(n)
    pairs = {(i, j): gcd(n[i], n[j]) for i, j in combinations(range(r), 2)
             if gcd(n[i], n[j]) > 1}
    degree = [sum(i in e for e in pairs) for i in range(r)]
    caps = [gcd(x, lcm(*n[:i], *n[i+1:])) for i, x in enumerate(n)]
    a = [0] * r
    best, labels = -1, None
    tested = retained = 0

    def visit(i, budget):
        nonlocal best, labels, tested, retained
        if i < r:
            # The singleton bound can be applied before knowing the other labels.
            for x in range(min(caps[i], budget, 1 << degree[i])):
                a[i] = x
                visit(i + 1, budget // (x + 1))
            return
        tested += 1
        apart = {(i, j) for (i, j), g in pairs.items() if (a[i] - a[j]) % g}
        if not incident_bound(a, apart):
            return
        retained += 1
        coverage = score(n, L, apart)
        if coverage > best:
            best, labels = coverage, tuple(a)

    visit(0, 1 << len(pairs))
    if labels is None or not 0 <= best <= L:
        raise ArithmeticError("empty search or inconsistent count")
    return dict(period=L, covered=best, holes=L-best, density=str(Fraction(best, L)),
                residues=labels, potential_pairs=len(pairs), tested=tested,
                retained=retained, product=prod(t + 1 for t in labels))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("moduli", type=int, nargs="*")
    print(json.dumps(solve(cli.parse_args().moduli), indent=2))
