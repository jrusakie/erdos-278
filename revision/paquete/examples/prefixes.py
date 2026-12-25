#!/usr/bin/env python3
"""Compare two partial placements without enumerating all their completions.

Left replaces right if each right completion can be dominated by a single
left completion for every nonnegative combination of subfamily densities.
Zero-based unordered pairs. Default split 1 gives the unrestricted case.
"""
import argparse
from fractions import Fraction
from itertools import combinations
import json
from math import gcd, lcm

import columns


def basis(moduli, spend):
    # The product of distinct remaining factors strictly decreases.
    # All inputs remain products of powers of these factors.
    pool = set(moduli) - {1}
    while True:
        for a, b in combinations(sorted(pool), 2):
            spend(1)
            g = gcd(a, b)
            if g > 1:
                pool.difference_update((a, b))
                pool.update({g, a//g, b//g} - {1})
                break
        else:
            return sorted(pool)


def lows(n, d, x, factors, spend):
    # A common coprime basis suffices for the split. Zero extension
    # at a composite block may differ from a prime-by-prime lift.
    out = []
    for m, label in zip(n, x):
        rest, total = m, 0
        for q in factors:
            power = 1
            while rest % q == 0:
                spend(1)
                power *= q
                rest //= q
            if power > 1:
                total += (label % gcd(power, d)) * columns.lift(m, power)
        if rest != 1:
            raise ArithmeticError("incomplete coprime basis")
        out.append(total % m)
    return out


def front(n, d, x, factors, menu, spend):
    active = columns.graph(tuple(gcd(m, d) for m in n), x)
    low = lows(n, d, x, factors, spend)
    candidates = {}
    for G, z in menu.items():
        spend(1)
        H = active & G
        a = tuple((v+d*y) % m for m, v, y in zip(n, low, z))
        if (columns.graph(n, a) != H or
                any((s-t) % gcd(m, d) for s, t, m in zip(a, x, n))):
            raise ArithmeticError("placement violates split")
        candidates.setdefault(H, a)
    choices = {}
    for H in sorted(candidates, key=len):
        spend(1+len(choices))
        if not any(F <= H for F in choices):
            choices[H] = candidates[H]
    return active, choices, frozenset().union(*choices)


def charge(n, choices):
    # Largest achievable minimum lcm of a meeting pair. It is the
    # smallest threshold that forces some such meeting in every labelling.
    total = sum((Fraction(1, m) for m in n), Fraction())
    if frozenset() in choices:
        return dict(threshold=None, bound=str(total), sharp=True,
                    witness=choices[frozenset()])
    cost = lambda e: lcm(n[e[0]], n[e[1]])
    D = max(min(map(cost, H)) for H in choices)
    a = next((a for H, a in choices.items() if len(H)==1 and cost(next(iter(H)))==D), None)
    return dict(threshold=D, bound=str(total-Fraction(1, D)), sharp=a is not None, witness=a)


def evaluate(moduli, d=1, left=None, right=None, target=None, budget=250000):
    n = tuple(moduli)
    r = len(n)
    if any(type(m) is not int or m <= 0 for m in n+(d, budget)):
        raise ValueError("positive integers required for moduli, split and budget")

    def labels(a):
        if type(a) not in (tuple,list) or len(a)!=r or not all(type(v) is int for v in a):
            raise ValueError("use one integer per row")
        return tuple(v % m for m,v in zip(n,a))

    x = labels(left if left is not None else (0,)*r)
    y = labels(right if right is not None else (target if target is not None else x))
    a = labels(target) if target is not None else None
    if a is not None and any((v-w) % gcd(m,d) for m,v,w in zip(n,y,a)):
        raise ValueError("target does not extend the right prefix")
    remaining = budget

    def spend(k):
        nonlocal remaining
        remaining -= k
        if remaining < 0:
            raise ValueError("demonstration budget exceeded, no answer returned")

    spend(1+r*r)
    rest = tuple(m//gcd(m,d) for m in n)
    cutoff = 4**(max(0,(r*max(1,r.bit_length())).bit_length()-1)//4)
    menu, _ = columns.construct(rest, cutoff, spend)
    factors = basis(n+(d,), spend)
    raw, A, K = front(n,d,x,factors,menu,spend)
    old, B, J = front(n,d,y,factors,menu,spend)
    result = dict(residual=rest, left_state=sorted(raw), right_state=sorted(old),
                  left_key=sorted(K), right_key=sorted(J), fixed_suffix=raw <= old,
                  replaces=K <= J, left_price=charge(n,A), right_price=charge(n,B))
    # Work with one representative of each minimal right outcome.
    # If some outcome cannot be matched, all its nonedges form a test.
    for G, z in B.items():
        spend(1+len(A))
        if not any(H <= G for H in A):
            tests = [e for e in combinations(range(r), 2) if e not in G]
            result["obstruction"] = dict(right_residues=z, pairs=tests)
            break
    if ("obstruction" not in result) != result["replaces"]:
        raise ArithmeticError("inconsistent comparison")
    if a is not None:
        G = columns.graph(n, a)
        b = next((v for H,v in A.items() if H <= G), None)
        if K <= J and b is None:
            raise ArithmeticError("failed reconstruction")
        result["target"] = a
        result["replacement"] = b
    return result


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("moduli", type=int, nargs="*")
    cli.add_argument("--split", type=int, default=1)
    for name in ("left","right","target"):
        cli.add_argument("--"+name, type=json.loads, help="JSON array, e.g. [0,1,1]")
    cli.add_argument("--budget", type=int, default=250000)
    arg = cli.parse_args()
    try:
        print(json.dumps(evaluate(arg.moduli, arg.split, arg.left, arg.right,
                                  arg.target, arg.budget), indent=2))
    except ValueError as ex:
        cli.error(str(ex))

