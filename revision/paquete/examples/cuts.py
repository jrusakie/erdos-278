#!/usr/bin/env python3
"""A small exact maximum-cut reduction, using the bag evaluator.

Each edge in the argument is listed once with smaller endpoint first.
The Lean theorems count both orientations. Lists of at most six
vertices keep the printed integers in this demonstration small.
"""
import argparse
import json
from fractions import Fraction
from math import ceil, gcd, isqrt, prod

import bags


def seeds(r, E):
    u = max(8, (r*r + 2*r).bit_length())
    primes = []
    for p in range(2**u + 1, 2**(2*u) + 1):
        if len(primes) == r*r:
            break
        if all(p % t for t in range(2, isqrt(p)+1)):
            primes.append(p)
    if len(primes) != r*r:
        raise ArithmeticError("not enough distinct primes")
    b = tuple(2 * prod(primes[r*i+j] for i in range(r) for j in range(i, r)
                       if v in (i, j) and (i == j or (i, j) not in E)) for v in range(r))
    return u, b


def encode(r, E):
    u, b = seeds(r, E)
    d = (r*r+1)*2*u+1
    B = 2**d
    N = 2**(u+d+3) * prod(max(1, x-y) for x in b for y in b)
    n = tuple(N+x for x in b)
    if (len(set(n)) != r or not r*r*(2*B+2*r) < N or
            any(not N <= m <= N+B for m in n) or
            sum(m.bit_length() for m in n) > r*(u+d+3+d*r*r+2)):
        raise ArithmeticError("incorrect model size")
    for i, j in bags.combinations(range(r), 2):
        g = gcd(n[i], n[j])
        if g != gcd(b[i], b[j]) or not (g == 2 if (i, j) in E else g > 2*r):
            raise ArithmeticError("gcd encoding failed")
    return n, N


def solve(r, edges):
    if type(r) is not int or not 0 <= r <= 6:
        raise ValueError("use zero to six vertices in this demonstration")
    if type(edges) not in (tuple, list):
        raise ValueError("use a list of edges")
    E = set()
    for e in edges:
        if (type(e) not in (tuple, list) or len(e) != 2 or
                not all(type(v) is int for v in e) or not 0 <= e[0] < e[1] < r
                or tuple(e) in E):
            raise ValueError("each edge once, with 0 <= i < j < vertex count")
        E.add(tuple(e))
    n, N = encode(r, E)
    report = bags.solve(n, trace=True)
    labels = report["residues"]
    mass = sum((Fraction(1, u) for u in n), Fraction())
    score = N*N*(mass - Fraction(report["score"]))
    total = ceil(score)
    S = [i for i in range(r) if labels[i] % 2 == 0]
    across = sum((i in S) != (j in S) for i, j in E)
    if 2*(len(E)-across) != total:
        raise ArithmeticError("residue cut disagrees with value cut")
    return dict(order=r, edges=sorted(E), side=S, maximum_cut=across,
                uncut_ordered=total, scaled_loss=str(score),
                net=report["net"], width=report["width"], N=N,
                moduli=n, residues=labels, maximum=report["score"])


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("vertices", type=int)
    cli.add_argument("edges", type=json.loads)
    args = cli.parse_args()
    try:
        print(json.dumps(solve(args.vertices, args.edges), indent=2))
    except (ValueError, TypeError) as err:
        cli.error(str(err))
