#!/usr/bin/env python3
"""Exact column construction. No period scan and no general factorization.

A sample is a list of zero-based row indices with a nonnegative rational
weight. With samples, the same residues are used for their whole weighted
sum. Without samples the objective is the original covered density.
"""
import argparse
import json
from fractions import Fraction
from itertools import combinations, product
from math import gcd, isqrt, lcm


def graph(n, a):
    return frozenset((i, j) for i, j in combinations(range(len(n)), 2)
                     if (a[i] - a[j]) % gcd(n[i], n[j]) == 0)


def lift(n, q):
    """The CRT idempotent equal to 1 mod q and 0 mod n/q."""
    if q == 1:
        return 0
    other = n // q
    return other * pow(other, -1, q)


def reverse(x, p, k):
    out = 0
    for _ in range(k):
        x, digit = divmod(x, p)
        out = p * out + digit
    return out


def layouts(p, depth, spend):
    # Rows with no digit cover the whole auxiliary interval. They cannot
    # participate in a separation on this column and get coordinate zero.
    E = max(depth, default=0)
    width = [p**(E - d) for d in depth]
    users = [i for i, d in enumerate(depth) if d]
    r = len(depth)
    horizon = p**E
    level = {(-1,) * r: None}
    for _ in users:
        new = {}
        for a in level:
            tips = sorted({0} | {a[j]+width[j] for j in users if a[j] != -1})
            for i in users:
                if a[i] != -1:
                    continue
                for t in tips:
                    spend(1)
                    x = ((t + width[i] - 1) // width[i]) * width[i]
                    if x + width[i] <= horizon:
                        new[a[:i] + (x,) + a[i+1:]] = None
        level = new
    return [tuple(reverse(max(0, x)//w, p, d) for x, w, d in zip(a, width, depth))
            for a in level]


def letters(p, r, active, spend):
    neighbours = [set() for _ in range(r)]
    for i, j in active:
        neighbours[i].add(j)
        neighbours[j].add(i)
    heavy = [i for i in range(r) if len(neighbours[i]) >= p]
    light = [i for i in range(r) if len(neighbours[i]) < p]
    for word in product(range(p), repeat=len(heavy)):
        spend(1)
        a = [0]*r
        for i, x in zip(heavy, word):
            a[i] = x
        for i in light:
            used = {a[j] for j in neighbours[i]}
            a[i] = next(x for x in range(p) if x not in used)
        if all(sum(a[i] != a[j] for j in neighbours[i]) >= p-1 for i in heavy):
            if (p-1)*len(heavy) > 2*sum(a[i] != a[j] for i, j in active):
                raise ArithmeticError("unpaid digit")
            yield tuple(a)


def construct(n, T, spend):
    r = len(n)
    pairs = frozenset(combinations(range(r), 2))
    states = {pairs: (0,)*r}
    remaining = list(n)
    trace = []
    for p in range(2, r+1):
        if any(p % u == 0 for u in range(2, isqrt(p)+1)):
            continue
        depth = [0]*r
        for i in range(r):
            while remaining[i] % p == 0:
                remaining[i] //= p
                depth[i] += 1
        if sum(d > 0 for d in depth) < 2:
            continue
        powers = [p**d for d in depth]
        crt = [lift(m, q) for m, q in zip(n, powers)]
        block = p <= T
        if block:
            words = layouts(p, depth, spend)
        for k in range(1 if block else max(depth)):
            unit = p**k
            layer = [(i, j, min(powers[i], powers[j]) if block else p)
                     for i, j in sorted(pairs) if min(depth[i], depth[j]) > k]
            if not layer:
                break
            new = {}
            count = 0
            for G, a in states.items():
                active = [(i, j, q) for i, j, q in layer if (i, j) in G]
                if not active:
                    new.setdefault(G, a)
                    continue
                options = words if block else letters(p, r, [(i, j) for i, j, _ in active], spend)
                for u in options:
                    spend(1)
                    count += 1
                    sub = G.difference((i, j) for i, j, q in active if (u[i]-u[j]) % q)
                    # All future choices depend only on this remaining
                    # graph at this stage. Retain one complete prefix.
                    if sub not in new:
                        new[sub] = tuple((x + unit*y*z) % m for x, y, z, m in zip(a, u, crt, n))
            if not new:
                raise ArithmeticError("no surviving option")
            trace.append(dict(prime=p, level="block" if block else k+1,
                              before=len(states), choices=count, after=len(new)))
            states = new
    final = {}
    base = [i*lift(m, q) for i, (m, q) in enumerate(zip(n, remaining))]
    for G, a in states.items():
        b = tuple((x+y) % m for x, y, m in zip(a, base, n))
        H = frozenset((i, j) for i, j in G if gcd(remaining[i], remaining[j]) == 1)
        if graph(n, b) != H:
            raise ArithmeticError("CRT and predicted graph disagree")
        final.setdefault(H, b)
    # Strict inclusion filtering is valid for all nonnegative queries.
    minimal = {}
    for G in sorted(final, key=len):
        spend(1 + len(minimal))
        if not any(H <= G for H in minimal):
            minimal[G] = final[G]
    return minimal, trace


def query(n, samples):
    if samples is None:
        return [(tuple(range(len(n))), Fraction(1))]
    if type(samples) is not list:
        raise ValueError("use a JSON array of [indices, weight] pairs")
    out = []
    for entry in samples:
        if not isinstance(entry, (tuple, list)) or len(entry) != 2:
            raise ValueError("bad sample")
        S, w = entry
        if (type(S) not in (list, tuple) or not all(type(i) is int and 0 <= i < len(n) for i in S)
                or len(set(S)) != len(S) or type(w) not in (int, str, Fraction)):
            raise ValueError("use distinct indices in range and integer or string weights")
        w = Fraction(w)
        if w < 0:
            raise ValueError("negative weight")
        out.append((tuple(sorted(S)), w))
    return out


def density(n, G, S, spend):
    spend(1 << len(S))
    total = Fraction()
    for k in range(1, len(S)+1):
        for U in combinations(S, k):
            if all(e in G for e in combinations(U, 2)):
                total += Fraction((-1)**(k+1), lcm(*(n[i] for i in U)))
    return total


def solve(moduli, *, cutoff=None, samples=None, menu=False, budget=250000):
    n = tuple(moduli)
    r = len(n)
    if any(type(m) is not int or m <= 0 for m in n):
        raise ValueError("positive integer moduli required")
    if type(budget) is not int or budget <= 0:
        raise ValueError("a positive budget is required")
    if cutoff is None:
        cutoff = 4**(max(0, (r * max(1, r.bit_length())).bit_length()-1)//4)
    if type(cutoff) is not int or cutoff <= 0:
        raise ValueError("a positive integer cutoff is required")
    left = budget

    def spend(k):
        nonlocal left
        left -= k
        if left < 0:
            raise ValueError("demonstration budget exceeded, no answer returned")

    spend(1+r*r)
    Q = query(n, samples)
    C, trace = construct(n, cutoff, spend)
    best = None
    data = []
    for G, a in C.items():
        score = sum((w*density(n, G, S, spend) for S, w in Q), Fraction())
        if best is None or score > best:
            best, chosen, b = score, G, a
        if menu:
            data.append(dict(meetings=sorted(G), residues=a, score=str(score)))
    ans = dict(cutoff=cutoff, score=str(best), residues=b, menu_size=len(C), stages=trace)
    if samples is None:
        L = lcm(*n)
        c = L*best
        if c.denominator != 1 or not 0 <= c <= L:
            raise ArithmeticError("nonintegral or out-of-range volume")
        ans.update(period=L, covered=int(c), holes=L-int(c))
    ans["meetings"] = sorted(chosen)
    if menu:
        ans["menu"] = data
    ans["units"] = budget-left
    return ans


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("moduli", type=int, nargs="*")
    cli.add_argument("--cutoff", type=int, help="primes at or below this use endpoints")
    cli.add_argument("--samples", type=json.loads, help='e.g. [[[0,1],"1/3"],[[1,2],1]]')
    cli.add_argument("--menu", action="store_true")
    cli.add_argument("--budget", type=int, default=250000, help="local demo work limit")
    args = cli.parse_args()
    try:
        print(json.dumps(solve(args.moduli, cutoff=args.cutoff, samples=args.samples,
                               menu=args.menu, budget=args.budget), indent=2))
    except (ValueError, ZeroDivisionError) as err:
        cli.error(str(err))
