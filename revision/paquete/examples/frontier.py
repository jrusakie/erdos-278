#!/usr/bin/env python3
"""Row-tree algorithm for density of a union of residue classes.

Usage: python3 frontier.py 2 6 10
An optional --tree uses zero-based indices, e.g. '[[0,1],2]'.
Each row keeps its own index, even for equal or projected moduli.
This independent implementation is not part of the proof kernel.
"""
from __future__ import annotations

import argparse
import json
from dataclasses import dataclass
from fractions import Fraction
from math import gcd, lcm
from typing import Optional


@dataclass(frozen=True)
class Node:
    rows: tuple
    period: int
    left: Optional[Node] = None
    right: Optional[Node] = None


def chain(indices):
    result = []
    for i in indices:
        result = i if result == [] else [result, i]
    return result


def make_tree(moduli, tree):
    if any(type(n) is not int or n < 1 for n in moduli):
        raise ValueError("Positive integer moduli required")
    if tree is None:
        tree = chain(range(len(moduli)))

    def make(x):
        if type(x) is int and 0 <= x < len(moduli):
            return Node((x,), moduli[x])
        if x == []:
            return Node((), 1)
        if isinstance(x, (list, tuple)) and len(x) == 2:
            l, r = map(make, x)
            return Node(l.rows + r.rows, lcm(l.period, r.period), l, r)
        raise ValueError("Use row indices or binary forks")

    root = make(tree)
    if sorted(root.rows) != list(range(len(moduli))):
        raise ValueError("Use every index exactly once")
    return root


def below(a, b):
    return all(x <= y for x, y in zip(a, b))


def reduce_menu(records):
    # Equal keys were already merged. A later vector cannot dominate an
    # earlier one with smaller sum. Equal-sum distinct vectors never dominate.
    by_weight = sorted((sum(v), v) for v in records)
    kept = {}
    lighter = []
    batch = []
    last = -1
    for weight, v in by_weight:
        if weight != last:
            lighter.extend(batch)
            batch = []
            last = weight
        if not any(below(w, v) for w in lighter):
            kept[v] = records[v]
            batch.append(v)
    return kept


def join(v, w, p, q, d, m):
    out = [0] * d
    for u in range(m):
        out[u % d] += v[u % len(v)] * w[u % len(w)]
    return tuple(out)


def evaluate(node, d, trace, *, merge=join, prune=reduce_menu, check=None):
    if node.period % d:
        raise ArithmeticError("Invalid interface")
    if not node.rows:
        raw = {(1,): ()}
        candidates, m = 1, 1
    elif node.left is None:
        n = node.period
        i, = node.rows
        raw = {tuple(n // d - int(y == a) for y in range(d)): ((i, a),)
               for a in range(d)}
        candidates, m = d, d
    else:
        p, q = node.left.period, node.right.period
        m = lcm(gcd(p, q), d)
        left = evaluate(node.left, gcd(p, m), trace, merge=merge, prune=prune, check=check)
        right = evaluate(node.right, gcd(q, m), trace, merge=merge, prune=prune, check=check)
        candidates = len(left) * len(right)
        raw = {}
        for v, a in left.items():
            for w, b in right.items():
                key = merge(v, w, p, q, d, m)
                if key not in raw:
                    raw[key] = a + b
    kept = prune(raw)
    if check is not None:
        check(node, d, raw, kept)
    trace.append(dict(rows=node.rows, period=node.period, d=d, m=m,
                      pairs_or_leaves=candidates, distinct=len(raw), kept=len(kept)))
    return kept


def solve(moduli, tree=None, **options):
    n = tuple(moduli)
    root = make_tree(n, tree)
    trace = []
    menu = evaluate(root, 1, trace, **options)
    if len(menu) != 1:
        raise ArithmeticError("The root must be a singleton")
    ((holes,), labels), = menu.items()
    a = tuple(x for _, x in sorted(labels))
    if len(a) != len(n) or any(not 0 <= x < m for x, m in zip(a, n)):
        raise ArithmeticError("Malformed witness")
    return dict(period=root.period, holes=holes, residues=a,
                maximum=str(Fraction(root.period - holes, root.period)), trace=trace)


def common_point(x, p, y, q):
    """The unique simultaneous point in [0,lcm(p,q))."""
    g = gcd(p, q)
    if (y - x) % g:
        raise ArithmeticError("Incompatible child points")
    return x + p * (((y - x) // g * pow(p // g, -1, q // g)) % (q // g))


def free_points(node, d, a):
    """One free representative per nonempty fibre of a fixed placement."""
    if not node.rows:
        return (0,)
    if node.left is None:
        i, = node.rows
        return tuple(y if y != a[i] % node.period else
                     (y + d if y + d < node.period else None) for y in range(d))
    p, q = node.left.period, node.right.period
    m = lcm(gcd(p, q), d)
    left = free_points(node.left, gcd(p, m), a)
    right = free_points(node.right, gcd(q, m), a)
    values = [None] * d
    for u in range(m):
        x, y = left[u % len(left)], right[u % len(right)]
        if x is not None and y is not None:
            values[u % d] = common_point(x, p, y, q)
    return tuple(values)


def append_period(moduli, last, tree=None):
    """Solve after adding a modulus divisible by every preceding one."""
    n = tuple(moduli)
    root = make_tree(n, tree)
    if type(last) is not int or last < 1 or last % root.period:
        raise ValueError("The added modulus must be a positive common multiple")
    prefix = solve(n, tree)
    x, = free_points(root, 1, prefix["residues"])
    if (x is None) != (prefix["holes"] == 0):
        raise ArithmeticError("Missing or spurious free point")
    h = max(0, last // root.period * prefix["holes"] - 1)
    return dict(period=last, holes=h, residues=prefix["residues"] + (x or 0,),
                maximum=str(Fraction(last - h, last)), trace=prefix["trace"],
                peeled=last)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("moduli", type=int, nargs="*")
    parser.add_argument("--tree", type=json.loads)
    parser.add_argument("--append-period", type=int)
    parser.add_argument("--trace", action="store_true")
    args = parser.parse_args()
    result = (solve(args.moduli, args.tree) if args.append_period is None else
              append_period(args.moduli, args.append_period, args.tree))
    if not args.trace:
        del result["trace"]
    print(json.dumps(result, indent=2))
