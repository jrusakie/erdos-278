#!/usr/bin/env python3
"""Tiny exact implementation of Theorem 15. See README.md for demo limits."""
from __future__ import annotations

import argparse
import json
import sys
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import permutations, product
from math import gcd, lcm, prod
from pathlib import Path
from typing import Optional

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "paquete" / "examples"))
from frontier import Node, common_point, join, make_tree  # noqa: E402

# Deliberate safety limits for the elementary all-pairs implementation.
MAX_D, MAX_ROWS, MAX_AXIS, MAX_RAYS = 3, 24, 96, 1500
MAX_BITS, MAX_CROSSES = 32768, 20000


class DemoLimit(Exception):
    pass


def check(ok, reason):
    if not ok:
        raise ArithmeticError(reason)


def limit(ok, reason):
    if not ok:
        raise DemoLimit(reason)


def dot(a, b):
    check(len(a) == len(b), "dimension")
    return sum(x * y for x, y in zip(a, b))


@lru_cache(maxsize=MAX_D)
def catalogue(d):
    limit(0 < d <= MAX_D, "interface too large")
    tags = tuple((b, a) for b in range(1, d + 1) if d % b == 0 for a in range(b))
    paints = tuple(product(*(range(b) for b, a in tags)))
    # Large tests first. The proof allows any order.
    masks = tuple(sorted(range(1 << len(tags)), key=lambda t: -bin(t).count("1")))

    def misses(mask, phi):
        return tuple(int(all(x % b != phi[i] for i, (b, a) in enumerate(tags)
                             if mask & (1 << i))) for x in range(d))

    ident = tuple(a for b, a in tags)
    E = tuple(misses(t, ident) for t in masks)
    by_paint = tuple(tuple(misses(t, phi) for phi in paints) for t in masks)
    return tags, paints, E, by_paint


def matrices(d, menu):
    _, paints, E, by_paint = catalogue(d)
    w = len(menu) * len(paints)
    limit(w <= MAX_AXIS, "too many columns")
    M = tuple(tuple(dot(u, row) for u in sorted(menu) for row in rows)
              for rows in by_paint)
    return w, M, E


def generate(n, forms, budget):
    """Integer conical generators. Every crossing uses the previous list."""
    limit(n <= MAX_AXIS, "too many axes")
    S = {tuple(int(j == i) for j in range(n)) for i in range(n)}
    for D in forms:
        old = [(dot(D, x), x) for x in S]
        S = {x for a, x in old if a <= 0}
        pos = [(a, x) for a, x in old if a > 0]
        neg = [(-a, x) for a, x in old if a < 0]
        budget[0] -= len(pos) * len(neg)
        limit(budget[0] >= 0, "too many crossings")
        for a, x in pos:
            for b, z in neg:
                t = tuple(b * xi + a * zi for xi, zi in zip(x, z))
                limit(max(t).bit_length() <= MAX_BITS, "oversize crossing")
                S.add(t)
                limit(len(S) <= MAX_RAYS, "too many generators")
    return S


def thin(d, profiles, budget):
    active = set(profiles)
    for z in sorted(active, reverse=True):
        w, M, E = matrices(d, active - {z})
        forms = []
        for row, test in zip(M, E):
            b = dot(test, z)
            forms.append(tuple(a - b for a in row))
        if any(sum(r) for r in generate(w, forms, budget)):
            active.remove(z)
    check(active, "empty reduced menu")
    return tuple(sorted(active))


def grid(e, menu, budget):
    w, M, E = matrices(e, menu)
    forms = [row + tuple(-x for x in test) for row, test in zip(M, E)]
    rays = generate(w + e, forms, budget)
    positive = [(sum(u[:w]), u[w:]) for u in rays if any(u[:w])]
    check(positive, "no positive generator")
    limit(sum(m.bit_length() for m, y in positive) <= MAX_BITS, "large scale")
    K = prod(m for m, y in positive)
    G = sorted({tuple((K // m) * x for x in y) for m, y in positive})
    return K, G, len(positive)


def unit(n, d, a):
    return tuple(n // d - int(x == a % d) for x in range(d))


def combine(t, d, u, v):
    p, q = t.left.period, t.right.period
    m = lcm(gcd(p, q), d)
    check((len(u), len(v)) == (gcd(p, m), gcd(q, m)), "wrong child cuts")
    return join(u, v, p, q, d, m)


@dataclass
class Record:
    node: Node
    d: int
    basis: tuple
    # For reconstruction, store just the right factor of a numerical pair.
    right_factor: Optional[dict] = None
    left: Optional[Record] = None
    right: Optional[Record] = None


def build(t, d, trace, budget):
    check(t.period % d == 0, "invalid interface")
    limit(d <= MAX_D, "interface too large")
    info = dict(rows=t.rows, d=d)
    if t.left is None:
        raw = {unit(t.period, d, a) for a in range(d)} if t.rows else {(1,)}
        rec = Record(t, d, thin(d, raw, budget))
    else:
        p, q = t.left.period, t.right.period
        e, f = gcd(p, lcm(q, d)), gcd(q, lcm(p, d))
        A = build(t.left, e, trace, budget)
        B = build(t.right, f, trace, budget)
        K, G, count = grid(e, A.basis, budget)
        raw = {}
        for u, v in product(G, B.basis):
            raw.setdefault(combine(t, d, u, v), v)
            limit(len(raw) <= MAX_RAYS, "too many records")
        keep = thin(d, raw, budget)
        check(all(x % K == 0 for z in keep for x in z), "nonintegral survivor")
        basis = tuple(tuple(x // K for x in z) for z in keep)
        rec = Record(t, d, basis, {k: raw[z] for k, z in zip(basis, keep)}, A, B)
        info.update(positive_generators=count, K=K, grid=G,
                    raw=sorted(raw), survivors=keep)
    info.update(basis=rec.basis)
    trace.append(info)
    return rec


def lift(Q, d, a):
    """Section of equation (2). Only factor the small interface."""
    x, m, rem = 0, 1, d
    for p in range(2, d + 1):
        if rem % p:
            continue
        low, high = 1, 1
        while rem % p == 0:
            rem //= p
            low *= p
        while Q % (high * p) == 0:
            high *= p
        x = common_point(x, m, a % low, high)
        m *= high
    return common_point(x, m, 0, Q // m)


def adjust(Q, d, b, y):
    return (b - lift(Q, d, b % d) + lift(Q, d, y)) % Q


def motions(d):
    for g in permutations(range(d)):
        if all(gcd(x - y, d) == gcd(g[x] - g[y], d)
               for x, y in product(range(d), repeat=2)):
            yield g


def replay(R, labels):
    t, d = R.node, R.d
    if t.left is None:
        if not t.rows:
            return (1,)
        return unit(t.period, d, labels[t.rows[0]])
    return combine(t, d, replay(R.left, labels), replay(R.right, labels))


def request(R, z, n, trace):
    t, d = R.node, R.d
    check(z in R.basis, "unknown request")
    if t.left is None:
        labels = {}
        if t.rows:
            a = next(a for a in range(d) if unit(t.period, d, a) == z)
            labels[t.rows[0]] = a
        trace.append(dict(rows=t.rows, request=z, labels=labels))
        return labels
    v = R.right_factor[z]
    b = request(R.right, v, n, trace)
    e, Q = R.left.d, lcm(t.right.period, d)
    tags, paints, _, _ = catalogue(e)
    for x, phi in product(R.left.basis, paints):
        paint = dict(zip(tags, phi))
        bp = {}
        for i, value in b.items():
            r = gcd(n[i], e)
            bp[i] = adjust(Q, e, value, paint[(r, value % r)])
        vp = replay(R.right, bp)
        h = combine(t, d, x, vp)
        for g in motions(d):
            if tuple(h[g[j]] for j in range(d)) != z:
                continue
            a = request(R.left, x, n, trace)
            c = {**a, **bp}
            labels = {i: adjust(t.period, d, value, g.index(value % d))
                      for i, value in c.items()}
            check(replay(R, labels) == z, "failed to realize request")
            trace.append(dict(rows=t.rows, request=z, right=v, left=x, tags=tags,
                              paint=phi, repainted=vp, motion=g, labels=labels))
            return labels
    raise ArithmeticError("no response to request")


def solve(moduli, tree=None):
    n = tuple(moduli)
    limit(len(n) <= MAX_ROWS, "too many rows")
    t = make_tree(n, tree)
    limit(t.period.bit_length() <= 2048, "period exceeds demo budget")
    up, down, budget = [], [], [MAX_CROSSES]
    R = build(t, 1, up, budget)
    (z,) = R.basis
    labels = request(R, z, n, down)
    a = tuple(labels[i] % m for i, m in enumerate(n))
    check(len(up) == len(down) and replay(R, a) == z, "bad reconstruction")
    return dict(period=t.period, holes=z[0], residues=a,
                maximum=str(Fraction(t.period - z[0], t.period)),
                crossings=MAX_CROSSES - budget[0], up=up, down=down)


def self_test():
    from frontier import solve as pareto

    for n, tree in (((), None), ((1,), None), ((7,), None), ((2, 6), [1, 0]),
                    ((2, 3, 5), [2, [0, 1]]), ((2, 6, 10), [0, [1, 2]]),
                    ((2, 6, 10), [[1, 2], 0]), ((2, 4), [0, [1, []]]),
                    ((2, 2), None), ((3, 6), [0, 1])):
        answer = solve(n, tree)
        L = answer["period"]

        def holes(a):
            return sum(all((x - r) % m for m, r in zip(n, a)) for x in range(L))

        truth = min(holes(a) for a in product(*(range(m) for m in n)))
        check(truth == holes(answer["residues"]) == answer["holes"] ==
              pareto(n, tree)["holes"], "discrepancy on " + repr(n))
    D = 10**100
    a, b = D + 1, D + 3
    result = solve([2 * a, 2 * b])
    check(result["holes"] == 2 * a * b - a - b, "large private factors")
    check(sum(result["residues"]) % 2 == 1, "parities")
    print("OK. Ten tiny direct comparisons and a 201-digit period.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("moduli", type=int, nargs="*")
    cli.add_argument("--tree", type=json.loads)
    cli.add_argument("--trace", action="store_true")
    cli.add_argument("--self-test", action="store_true")
    args = cli.parse_args()
    try:
        if args.self_test:
            self_test()
        else:
            result = solve(args.moduli, args.tree)
            if not args.trace:
                del result["up"], result["down"]
            print(json.dumps(result, indent=2))
    except (DemoLimit, ValueError, RecursionError) as err:
        cli.error(str(err))
