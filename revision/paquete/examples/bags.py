#!/usr/bin/env python3
"""Exact coverage by reversible edge deletion and separator tables.

Rows are indexed from 0. Ties in the automatic ordering are broken by
degree, then index. Supply --order '[0,2,1]' to specify an elimination
order. A budget failure yields no answer. Standard library only.
"""
import argparse
import json
from fractions import Fraction
from itertools import combinations, product
from math import gcd, isqrt, lcm, prod

from columns import graph, lift


def edge(i, j):
    return min(i, j), max(i, j)


def factors(r, values, spend):
    # Only trial primes through r. The rest is not factored.
    values = set(values)
    result = {}
    for p in range(2, r + 1):
        if any(p % u == 0 for u in range(2, isqrt(p)+1)):
            continue
        maximum = 0
        for g in values:
            spend(1)
            h = 0
            while g % p == 0:
                spend(1)
                g //= p
                h += 1
            maximum = max(maximum, h)
        if maximum:
            result[p] = maximum
    return result


def sieve(n, spend):
    r = len(n)
    g = {(i, j): gcd(n[i], n[j]) for i, j in combinations(range(r), 2)}
    D = set(g)
    moves = []
    powers = factors(r, g.values(), spend)
    # Trim the menu exponents to the largest exponent ever queried
    # by any gcd. The gcd of each stride with each g is unchanged.
    base = prod(p**h for p, h in powers.items())

    def strides():
        yield base
        for p, h in powers.items():
            t = base
            for _ in range(h):
                t //= p
                yield t

    def choose():
        for d in strides():
            for i in range(r):
                spend(1 + r)
                adj = tuple(j for j in range(r)
                            if edge(i, j) in D and d % g[edge(i, j)])
                if adj and all(len(adj) < u // gcd(u, d)
                               for u in (g[edge(i, j)] for j in adj)):
                    return i, d, adj

    while (step := choose()) is not None:
        i, _, adj = step
        D.difference_update(edge(i, j) for j in adj)
        moves.append(step)
    return g, D, moves


def repair(n, g, moves, labels):
    a = list(labels)
    for i, d, adj in reversed(moves):
        for t in range(len(adj)+1):
            z = a[i] + t*d
            if all((z-a[j]) % g[edge(i, j)] for j in adj):
                a[i] = z
                break
        else:
            raise ArithmeticError("no legal reverse move")
    return tuple(x % m for x, m in zip(a, n))


def decompose(r, D, order, spend):
    if order is not None:
        order = tuple(order)
        if any(type(x) is not int for x in order) or sorted(order) != list(range(r)):
            raise ValueError("order must be a permutation of zero-based rows")
    adj = {i: set() for i in range(r)}
    for i, j in D:
        adj[i].add(j)
        adj[j].add(i)
    fill = set()

    def cost(i):
        d = len(adj[i])
        spend(1+d*d)
        return sum(k not in adj[j] for j, k in combinations(adj[i], 2)), d, i

    sequence, bags, children = [], {}, {i: [] for i in range(r+1)}
    for t in range(r):
        i = order[t] if order is not None else min(adj, key=cost)
        sequence.append(i)
        bags[i] = tuple(sorted(adj.pop(i)))
        for j in bags[i]:
            adj[j].remove(i)
        for j, k in combinations(bags[i], 2):
            if k not in adj[j]:
                fill.add((j, k))
                adj[j].add(k)
                adj[k].add(j)
    index = {x: j for j, x in enumerate(sequence)}
    for i in sequence:
        parent = min(bags[i], key=index.get, default=r)
        if parent != r and not set(bags[i]) <= set(bags[parent]) | {parent}:
            raise ArithmeticError("running intersection failed")
        children[parent].append(i)
    return sequence, bags, children, fill


def refine(sizes, p, h, spend):
    m = len(sizes)
    # One restricted-growth word on the children of each prefix.
    # This lists every labelled leaf pattern, with unused colours omitted.
    layer = [(0,)*m]
    place = 1
    for _ in range(h):
        active = [d % (place*p) == 0 for d in sizes]
        if not any(active):
            break
        nxt = []
        for source in layer:
            stack = [()]
            while stack:
                spend(1)
                digits = stack.pop()
                k = len(digits)
                if k == m:
                    nxt.append(tuple(x + place*d for x, d in zip(source, digits)))
                    continue
                if not active[k]:
                    stack.append(digits + (0,))
                    continue
                size = 1 + max((digits[j] for j in range(k)
                                if active[j] and source[j] == source[k]), default=-1)
                for d in reversed(range(min(p, size+1))):
                    stack.append(digits + (d,))
        layer = nxt
        place *= p
    return layer


def states(sizes, coords, spend):
    m = len(sizes)
    lists = [refine(sizes, p, h, spend) for p, h, _ in coords]
    spend(m * prod(map(len, lists)))
    return [tuple(sum(col[i]*w for col, (_, _, w) in zip(columns, coords)) % sizes[i]
                  for i in range(m)) for columns in product(*lists)]


def code(q, labels, S):
    return tuple(gcd(q[i], q[j], labels[i]-labels[j]) for i, j in combinations(S, 2))


def path_tests(S, E, g, spend):
    # All simple paths with pinned ends and no internal pin.
    # This optional generator is not needed for the width bound.
    adj = {}
    for i, j in E:
        adj.setdefault(i, set()).add(j)
        adj.setdefault(j, set()).add(i)
    tests = {(i, j): set() for i, j in combinations(sorted(S), 2)}
    for i in S:
        stack = [(i, 0, {i})]
        while stack:
            u, d, seen = stack.pop()
            for v in sorted(adj.get(u, ())):
                spend(1)
                if v in seen:
                    continue
                m = gcd(d, g[edge(u, v)])
                if v in S:
                    tests[edge(i, v)].add(m)
                elif m > 1:  # every extension of gcd 1 is automatic
                    stack.append((v, m, seen | {v}))
    return tuple((i, j, sorted(tests[i, j])) for i, j in sorted(tests))


def path_key(tests, labels):
    return tuple(lcm(*(d for d in ds if (labels[i]-labels[j]) % d == 0))
                 for i, j, ds in tests)


def repaint(q, coords, i, S, source, target):
    """Align the whole separator, including its nonedges, in one move."""
    if code(q, source, S) != code(q, target, S):
        raise ArithmeticError("incompatible separator")
    value = 0
    for p, h, w in coords:
        place = 1
        for _ in range(h):
            # Source-prefix-specific permutations. Only the image of
            # row i needs to be stored, but all shared rows are checked.
            if q[i] % (p*place):
                break
            active = [j for j in S if q[j] % (p*place) == 0]
            perm = {}
            for j in active:
                key = source[j] % place
                f = perm.setdefault(key, list(range(p)))
                u = (source[j] // place) % p
                v = (target[j] // place) % p
                old = f[u]
                f[:] = [v if a == old else old if a == v else a for a in f]
            if any(perm[source[j] % place][(source[j] // place) % p]
                   != (target[j] // place) % p for j in active):
                raise ArithmeticError("one shared letter invalidated another")
            k = (source[i] // place) % p
            value += place*w*perm.get(source[i] % place, range(p))[k]
            place *= p
    return value % q[i]



def assigned(n, L, i, S, D, spend):
    # The first eliminated row of each clique owns that term.
    spend(1 << len(S))
    for k in range(len(S)+1):
        for chosen in combinations(S, k):
            T = (i,) + chosen
            pairs = tuple(edge(u, v) for u, v in combinations(T, 2))
            if all(e in D for e in pairs):
                yield pairs, (-1)**k * (L // lcm(*(n[j] for j in T)))


def check_volume(n, L, H, spend):
    """Second evaluation. Generate cliques of the actual graph only."""
    total = 0
    stack = [(1, 1, tuple(range(len(n))))]
    while stack:
        sign, d, rows = stack.pop()
        for u, i in enumerate(rows):
            spend(1)
            q = lcm(d, n[i])
            total += sign * (L // q)
            later = tuple(j for j in rows[u+1:] if (i, j) in H)
            if later:
                stack.append((-sign, q, later))
    return total


def solve(moduli, *, order=None, trace=False, paths=False, budget=250000):
    n = tuple(moduli)
    r = len(n)
    if any(type(m) is not int or m <= 0 for m in n):
        raise ValueError("positive integer moduli required")
    if type(budget) is not int or budget < 1:
        raise ValueError("a positive budget is required")
    left = budget

    def spend(k):
        nonlocal left
        left -= k
        if left < 0:
            raise ValueError("demonstration budget exceeded, no answer returned")

    spend(1+r*r)
    L = lcm(*n)
    g, D, moves = sieve(n, spend)
    seq, bags, children, fill = decompose(r, D, order, spend)
    w = max(map(len, bags.values()), default=0)
    # Exact truncation to the relevant prime heights, often much
    # smaller than the universal upper bound in the proof.
    Q = lcm(*(g[e] for e in D))
    powers = factors(r, [Q], spend)
    if (Q != prod(p**h for p, h in powers.items()) or
            any(p > 2*w or h > 4*w*max(1, r.bit_length())**2 for p, h in powers.items())):
        raise ArithmeticError("width bound violated")
    coords = [(p, h, lift(Q, p**h)) for p, h in powers.items()]
    q = [lcm(*(g[e] for e in D if i in e)) for i in range(r)]
    tables, cache, details = {}, {}, []
    subgraphs, tests, prices = {}, {}, {}
    for i in seq:
        S = bags[i]
        U = sorted((i, *S))
        sizes = tuple(q[k] for k in U)
        if sizes not in cache:
            cache[sizes] = states(sizes, coords, spend)
        terms = list(assigned(n, L, i, S, D, spend))
        table = {}
        for word in cache[sizes]:
            spend(1 + len(terms) + len(children[i]))
            z = dict(zip(U, word))
            score = sum(t for pairs, t in terms if all(
                (z[u]-z[v]) % g[u, v] == 0 for u, v in pairs))
            for j in children[i]:
                if paths:
                    score += prices[j][path_key(tests[j], z)]
                else:
                    score += tables[j][code(q, z, bags[j])][0]
            key = code(q, z, S)
            if key not in table or table[key][0] < score:
                table[key] = (score, z)
        tables[i] = table
        info = dict(row=i, separator=S, patterns=len(cache[sizes]),
                    keys=len(table), terms=len(terms))
        if paths:
            E = {e for pairs, _ in terms for e in pairs}
            for j in children[i]:
                E.update(subgraphs[j])
            subgraphs[i] = E
            tests[i] = path_tests(S, E, g, spend)
            prices[i] = {}
            for score, z in table.values():
                k = path_key(tests[i], z)
                if prices[i].setdefault(k, score) != score:
                    raise ArithmeticError("path key combined distinct optimal prices")
            info.update(path_keys=len(prices[i]), tests=tests[i])
        details.append(info)

    best = sum(tables[i][()][0] for i in children[r])
    labels, changed = {}, 0
    for i in reversed(seq):
        S = bags[i]
        _, source = tables[i][code(q, labels, S)]
        labels[i] = repaint(q, coords, i, S, source, labels)
        changed += source[i] != labels[i]
        if code(q, source, (i, *S)) != code(q, labels, (i, *S)):
            raise ArithmeticError("backtracking changed a bag")
    pre = tuple(labels[i] for i in range(r))
    result = repair(n, g, moves, pre)
    H = graph(n, result)
    if H != D.intersection(graph(n, pre)):
        raise ArithmeticError("repair changed the intended meetings")
    if check_volume(n, L, H, spend) != best or not 0 <= best <= L:
        raise ArithmeticError("reconstruction gave a different answer")
    answer = dict(period=L, covered=best, holes=L-best, score=str(Fraction(best, L)),
                  residues=result, meetings=sorted(H), width=w, modulus=Q,
                  patterns=sum(row["patterns"] for row in details),
                  repainted=changed, units=budget-left)
    if trace:
        answer.update(net=sorted(D), row_moduli=q, fill=sorted(fill), bags=details, temporary=pre,
                      reverse=[dict(row=i, stride=d, avoid=adj) for i, d, adj in reversed(moves)])
    return answer


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("moduli", type=int, nargs="*")
    cli.add_argument("--order", type=json.loads)
    cli.add_argument("--trace", action="store_true")
    cli.add_argument("--paths", action="store_true", help="use simple-path keys at joins")
    cli.add_argument("--budget", type=int, default=250000, help="local demo work limit")
    args = cli.parse_args()
    try:
        if args.order is not None and type(args.order) is not list:
            raise ValueError("supply the elimination order as a JSON list")
        print(json.dumps(solve(args.moduli, order=args.order,
                               trace=args.trace, paths=args.paths, budget=args.budget), indent=2))
    except (ValueError, TypeError) as err:
        cli.error(str(err))
