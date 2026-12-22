"""Compressed enumeration for maximum union density (standard library).

This implements the existence argument for a list containing every minimal
intersection graph. Different assignments may still give the same graph.
The search is exponential in the number of moduli, independent of the lcm.
"""

from collections import defaultdict, deque
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from math import gcd, isqrt, lcm

from spectrum import compatibility, moduli, pairs, requirements


def split(ns):
    """Divide only by primes at most r. Leave the rough cofactors intact."""
    tails, powers = list(ns), {}
    # After division by smaller primes a composite cannot divide a tail.
    for p in range(2, len(ns) + 1):
        depths = [0] * len(ns)
        for i in range(len(ns)):
            while tails[i] % p == 0:
                tails[i] //= p
                depths[i] += 1
        if any(depths):
            powers[p] = tuple(depths)
    return tuple(tails), powers


def reverse_digits(code, p, depth):
    """Root-first prefix codes correspond to least-significant-first digits."""
    value = 0
    for _ in range(depth):
        code, digit = divmod(code, p)
        value = value * p + digit
    return value


def prefix_patterns(p, depths):
    """Realize every possible prefix forest of the occupied endpoints.

    Inside each node, children are packed left to right in nondecreasing
    order of depth. Positions are measured in units of the deepest level.
    """
    order = sorted((d, i) for i, d in enumerate(depths) if d)
    height = max(depths, default=0)
    # An entry stores depth, left end, next free position, exclusive right end.
    nodes = [[0, 0, 0, p ** height]]
    residues = [0] * len(depths)

    def visit(k):
        if k == len(order):
            yield tuple(residues)
            return
        d, i = order[k]
        width = p ** (height - d)
        for m in range(len(nodes)):
            depth, left, free, right = nodes[m]
            if depth == d:
                residues[i] = reverse_digits(left // width, p, d)
                yield from visit(k + 1)
            elif free + width <= right:
                if free % width:
                    raise ArithmeticError("misaligned prefix interval")
                nodes[m][2] = free + width
                nodes.append([d, free, free, free + width])
                residues[i] = reverse_digits(free // width, p, d)
                yield from visit(k + 1)
                nodes.pop()
                nodes[m][2] = free

    yield from visit(0)


def capacity(cell):
    p, _, _ = cell
    return (p - 1) // 2


def allocate(options):
    """Assign each demand to one cell or return a deficient neighborhood.

    Breadth-first augmenting paths implement bipartite flow with capacities.
    On a failure, all reachable cells are full and all their occupants have
    been reached. The starting unmatched demand certifies the strict deficit.
    """
    occupants = defaultdict(set)
    choice = {}
    for start in options:
        waiting = deque([start])
        reached = {start}
        parent = {}
        last = None
        while waiting and last is None:
            demand = waiting.popleft()
            for cell in options[demand]:
                if cell in parent:
                    continue
                parent[cell] = demand
                if len(occupants[cell]) < capacity(cell):
                    last = cell
                    break
                for other in sorted(occupants[cell]):
                    if other not in reached:
                        reached.add(other)
                        waiting.append(other)
        if last is None:
            if sum(map(capacity, parent)) >= len(reached):
                raise ArithmeticError("deficit certificate failed")
            return None, frozenset(parent)
        while True:
            demand = parent[last]
            old = choice.get(demand)
            choice[demand] = last
            occupants[last].add(demand)
            if old is None:
                break
            occupants[old].remove(demand)
            last = old
    return choice, frozenset()


def freeze(large, tails, separated=frozenset()):
    """Return frozen cells and a simultaneous assignment of separation tasks."""
    options = {}
    for i in range(len(tails)):
        for k in range(i):
            if (k, i) in separated or gcd(tails[i], tails[k]) > 1:
                continue
            cells = [(p, e, v) for p, ds in large.items()
                     for e in range(min(ds[i], ds[k])) for v in (i, k)]
            if cells:
                options[k, i] = cells
    frozen = set()
    while True:
        assigned, deficient = allocate(options)
        if assigned is not None:
            return tuple(sorted(frozen)), assigned
        frozen.update(deficient)
        options = {pair: rest for pair, cells in options.items()
                   if (rest := [c for c in cells if c not in deficient])}


def complete(frozen, values, assigned):
    """Extend every frozen labeling by peeling and reinserting free vertices."""
    colors = dict(zip(frozen, values, strict=True))
    graphs = defaultdict(lambda: defaultdict(set))
    for (i, k), (p, e, _) in assigned.items():
        graphs[p, e][i].add(k)
        graphs[p, e][k].add(i)
    for (p, e), graph in graphs.items():
        todo = {v for v in graph if (p, e, v) not in colors}
        known = set(graph) - todo
        stack = []
        while todo:
            v = next((v for v in sorted(todo) if len(graph[v] & (todo | known)) < p), None)
            if v is None:
                raise ArithmeticError("peeling failed")
            todo.remove(v)
            stack.append(v)
        while stack:
            v = stack.pop()
            blocked = {colors[p, e, u] for u in graph[v] if (p, e, u) in colors}
            colors[p, e, v] = next(c for c in range(p) if c not in blocked)
    return colors


def crt_terms(ns, factors):
    """Precompute the CRT basis vector for each factor of each modulus."""
    result = []
    for i, n in enumerate(ns):
        row = {}
        for label, fs in factors.items():
            f = fs[i]
            if f > 1:
                m = n // f
                row[label] = m * pow(m, -1, f) % n
        result.append(row)
    return result


def candidates(ns, cutoff=None):
    """Yield representatives containing at least one optimizer for each list."""
    ns = moduli(ns)
    r = len(ns)
    if cutoff is None:
        cutoff = max(2, isqrt(r * max(1, r.bit_length())))
    if cutoff < 2:
        raise ValueError("the cutoff must include 2")
    tails, powers = split(ns)
    # A prime occurring at most p times can separate all its users at
    # once. Fix those digits before the flow calculation.
    fixed, separated = {}, set()
    small, large = [], {}
    for p, depths in powers.items():
        users = [i for i, d in enumerate(depths) if d]
        if len(users) <= p:
            fixed[p] = {i: k for k, i in enumerate(users)}
            separated.update((i, j) for i in users for j in users if i < j)
        elif p <= cutoff:
            small.append((p, depths))
        else:
            large[p] = depths
    frozen, assigned = freeze(large, tails, separated)
    factors = {p: tuple(p ** e for e in ds) for p, ds in powers.items()}
    factors[1] = tails
    basis = crt_terms(ns, factors)

    def combine(k, a):
        if k == len(small):
            yield tuple(x % n for x, n in zip(a, ns, strict=True))
            return
        p, ds = small[k]
        for words in prefix_patterns(p, ds):
            b = [x + row.get(p, 0) * w for x, row, w in zip(a, basis, words, strict=True)]
            yield from combine(k + 1, b)

    initial = [i * row.get(1, 0) for i, row in enumerate(basis)]
    for p, ranks in fixed.items():
        for i, digit in ranks.items():
            initial[i] += digit * basis[i][p]
    for values in product(*(range(p) for p, _, _ in frozen)):
        colors = complete(frozen, values, assigned)
        a = initial.copy()
        for (p, e, v), c in colors.items():
            a[v] += c * p ** e * basis[v][p]
        yield from combine(0, a)


@dataclass(frozen=True)
class Optimum:
    density: Fraction
    residues: tuple[int, ...]
    representatives: int


def optimize(ns, cutoff=None):
    ns = moduli(ns)
    edges = pairs(ns)
    terms = requirements(ns, edges)
    best = -1
    witness, trials = (), 0
    for a in candidates(ns, cutoff):
        trials += 1
        mask = compatibility(edges, a)
        volume = sum(w for req, w in terms.items() if mask & req == req)
        if volume > best:
            best, witness = volume, a
    return Optimum(Fraction(best, lcm(*ns)), witness, trials)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("moduli", type=int, nargs="+")
    parser.add_argument("--cutoff", type=int)
    args = parser.parse_args()
    result = optimize(args.moduli, args.cutoff)
    print("Maximum:", result.density)
    print("Residues:", *result.residues)
    print("Representatives:", result.representatives)
