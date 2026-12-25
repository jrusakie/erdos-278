#!/usr/bin/env python3
"""Integer formulas on the recognized class and on the one-block threshold.

Run with positive moduli. A rejected input can still be solved by frontier.py.
No call to the general optimization code is made here.
"""
from argparse import ArgumentParser
from itertools import combinations
from math import gcd, lcm, prod
import json


def need(test, message):
    if not test:
        raise ValueError(message)


def parts(moduli):
    n = tuple(moduli)
    need(len(n) >= 2 and all(type(q) is int and q > 0 for q in n), "need two or more positive rows")
    I = range(len(n))
    d = max(gcd(x, y) for x, y in combinations(n, 2))
    e = tuple(gcd(d, x) for x in n)
    r = tuple(x // y for x, y in zip(n, e))
    need(min(r) > 1 and all(gcd(x, y) == 1 for x, y in combinations(r, 2)),
         "the remaining factors are not private")
    L = lcm(*n)
    need(d * prod(r) == L, "inconsistent period")
    return n, I, d, e, r, L


def passes(r, j, users):
    """Compare with the product omitting each single user in turn."""
    P = prod(r[i] for i in users)
    Q = prod(r[i] - 1 for i in users)
    return all((r[j] - 1) * (P // r[i]) < r[j] * (Q // (r[i] - 1)) for i in users)


def output(n, d, a, L, h, kind):
    need(0 < h < L and all(0 <= z < m for z, m in zip(a, n)), "range check")
    return dict(method=kind, period=L, shared=d, residues=a, holes=h, covered=L-h)


def solve(moduli):
    n, I, d, e, r, L = parts(moduli)
    H = [i for i in I if e[i] == d]
    D = sorted(set(e) - {d})
    a = [0] * len(n)
    if not D:
        need(1 < d <= len(n) + 1, "one-block threshold outside its range")
        T = sorted(I, key=r.__getitem__)
        A, B = T[:d-1], T[d-1:]
        need(all(passes(r, j, B) for j in A), "one-block criterion fails")
        for t, j in enumerate(A, 1):
            a[j] = t
        h = sum((r[j]-1) * (prod(r)//r[j]) for j in A)
        h += prod(r[j] for j in A) * prod(r[i]-1 for i in B)
        return output(n, d, a, L, h, "single")
    need(prod(D) == d and min(D) > 1 and all(gcd(x,y)==1 for x,y in combinations(D,2)),
         "support is not one coordinate or the full word")
    total = at_zero = 1
    for q in D:
        T = sorted((i for i in I if e[i]==q), key=r.__getitem__)
        need(len(T) == q, "incomplete group")
        A, weak = T[:-1], T[-1]
        need(all(passes(r, j, [weak, *H]) for j in A), "anchor inequality fails")
        for t, j in enumerate(A, 1):
            a[j] = t
        P = prod(r[i] for i in T)
        total *= q * P - sum(P // r[i] for i in T)
        at_zero *= P - P // r[weak]
    S = prod(r[i] for i in H)
    h = total * S - at_zero * (S - prod(r[i]-1 for i in H))
    return output(n, d, a, L, h, "groups")


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("moduli", type=int, nargs="+")
    try:
        print(json.dumps(solve(cli.parse_args().moduli), indent=2))
    except ValueError as ex:
        cli.error(str(ex))

