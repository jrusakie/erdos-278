"""Independent finite checks of the formula, monotonicity and reconstruction."""

from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, permutations, product
from math import lcm, prod
import random
import unittest

from extremes import anchor_residues, distinct_volumes, many_minimal_graphs
from optimizer import candidates, freeze, optimize, prefix_patterns
from spectrum import (bits, compatibility, direct_formula, distribution,
                      forest_index, graph_table, integer_log, pairs)


def brute(ns):
    """Enumerate residue tuples and explicitly mark covered positions."""
    period = lcm(*ns)
    rows = [[sum(1 << x for x in range(a, period, n)) for a in range(n)] for n in ns]
    stats = Counter()
    for chosen in product(*rows):
        covered = 0
        for line in chosen:
            covered |= line
        stats[covered.bit_count()] += 1
    return stats


def slow_forest_index(r, edges, mask):
    """Independent definition of D(H) by enumerating every forest."""
    answer = 1
    subset = mask
    while subset:
        group = list(range(r))
        factor = 1
        for k in bits(subset):
            u, v, w = edges[k]
            a, b = group[u], group[v]
            if a == b:
                break
            group = [a if c == b else c for c in group]
            factor *= w
        else:
            answer = lcm(answer, factor)
        subset = (subset - 1) & mask
    return answer


def check_direct(test, ns):
    hist = brute(ns)
    base = prod(ns) + 1
    number = direct_formula(ns, base)
    test.assertEqual(number, sum(c * base ** v for v, c in hist.items()))
    test.assertEqual(max(hist), integer_log(base, number))
    period = lcm(*ns)
    repetitions = period ** len(ns) // prod(ns)
    whole_base = period ** len(ns) + 1
    whole = repetitions * direct_formula(ns, whole_base)
    test.assertEqual(max(hist), integer_log(whole_base, whole))


def check_instance(test, ns, *, use_period=False, cutoffs=(2, None)):
    edges, counts, volumes = graph_table(ns)
    active = {i for i, count in enumerate(counts) if count}
    hist = Counter()
    minimal = set()
    for i in active:
        hist[volumes[i]] += counts[i]
        predecessors = [j for j in active if j & i == j and j != i]
        if not predecessors:
            minimal.add(i)
        for below in predecessors:
            test.assertGreaterEqual(volumes[below], volumes[i], (ns, below, i))
    if use_period:
        test.assertEqual(hist, brute(ns), ns)
    for cutoff in cutoffs:
        reps = {compatibility(edges, a) for a in candidates(ns, cutoff)}
        test.assertTrue(minimal <= reps <= active, (ns, cutoff, minimal - reps))
        test.assertEqual(max(volumes[m] for m in reps), max(hist), ns)
    best = optimize(ns)
    test.assertEqual(Fraction(max(hist), lcm(*ns)), best.density)
    test.assertTrue(all(0 <= a < n for a, n in zip(best.residues, ns, strict=True)))
    if use_period:
        check = sum(any(x % n == a for a, n in zip(best.residues, ns, strict=True))
                    for x in range(lcm(*ns)))
        test.assertEqual(check, max(hist))


def truncations(ns, a):
    """All capped masses, computed directly over a full period."""
    masses = [sum(x % n == r for n, r in zip(ns, a, strict=True))
              for x in range(lcm(*ns))]
    return tuple(sum(min(t, m) for m in masses) for t in range(1, len(ns) + 1))


class TestResults(unittest.TestCase):
    def test_all_graphs_have_distinct_volumes(self):
        for r in (3, 4, 5):
            ns = distinct_volumes(r)
            edges, counts, volumes = graph_table(ns)
            self.assertTrue(all(c > 0 for c in counts))
            self.assertEqual(len(edges), r * (r - 1) // 2)
            self.assertEqual(len(set(volumes)), 1 << len(edges))

    def test_anchor_minimality(self):
        active, ns = many_minimal_graphs(3, 2)
        edges, counts, _ = graph_table(ns)
        seen = set()
        for codes in permutations(range(6), 2):
            mask = compatibility(edges, anchor_residues(active, codes))
            self.assertNotIn(mask, seen)
            seen.add(mask)
            self.assertGreater(counts[mask], 0)
            sub = mask
            while sub:
                sub = (sub - 1) & mask
                self.assertEqual(counts[sub], 0)
        self.assertEqual(len(seen), 30)

    def test_ten_moduli(self):
        # Independent check after separating primes >= 5 and translating
        # the first residue to zero at 2 and 3. Use a bit per integer.
        ns = (6, 10, 14, 15, 21, 22, 26, 33, 35, 39)
        period = lcm(*ns)
        options = []
        for i, n in enumerate(ns):
            choices = []
            for a in range(n):
                if i == 0 and a != 0:
                    continue
                if any(n % p == 0 and a % p != sum(m % p == 0 for m in ns[:i])
                       for p in (5, 7, 11, 13)):
                    continue
                choices.append(sum(1 << x for x in range(a, period, n)))
            options.append(choices)
        self.assertEqual(prod(map(len, options)), 1296)
        top = 0
        for parts in product(*options):
            covered = 0
            for part in parts:
                covered |= part
            top = max(top, covered.bit_count())
        self.assertEqual(top, 16030)
        best = optimize(ns)
        self.assertEqual(best.density, Fraction(top, period))
        self.assertEqual(best.representatives, 656)
        marked = {x for a, n in zip(best.residues, ns, strict=True) for x in range(a, period, n)}
        self.assertEqual(len(marked), top)

    def test_examples(self):
        self.assertEqual(distribution((2, 6, 10)), {15: 30, 18: 30, 20: 30, 22: 30})
        self.assertEqual(optimize((6, 10, 14, 15, 21)).density, Fraction(3, 7))
        self.assertEqual(optimize((3, 6, 9, 12), 2).density, Fraction(25, 36))

    def test_base_evaluation(self):
        for ns in [(), (1,), (1, 2), (2, 6, 10), (2, 2, 2, 2),
                   (3, 6, 9, 12), (4, 8, 12, 16), (3, 4, 5, 6), (6, 10, 15)]:
            check_direct(self, ns)

    def test_all_short_lists(self):
        # 715 multisets including the empty list.
        for r in range(5):
            for ns in combinations_with_replacement(range(1, 10), r):
                check_instance(self, ns, use_period=True)

    def test_large_exponents(self):
        check_instance(self, (2**300, 2**299, 2**500, 2**79, 2**97), cutoffs=(2,))
        check_instance(self, (3**30, 3**29, 3**45, 3**97), cutoffs=(2, 3))
        check_instance(self, (17**128, 19**64, 17**32 * 19**40, 23 * 17**12))

    def test_primes_and_powers(self):
        rng = random.Random(278)
        for _ in range(36):
            ns = tuple(rng.choice((4, 5, 6, 9, 10, 12, 15, 21, 22, 25, 35, 44))
                       for _ in range(5))
            check_instance(self, ns, cutoffs=(2, 3, 5))

    def test_deficiency_and_extension(self):
        # Four vertices overload a ternary cell, while two further vertices
        # can be separated by a higher digit or a different prime.
        large = {3: (1, 1, 1, 1, 0, 0), 5: (1, 0, 0, 0, 1, 1)}
        frozen, assignment = freeze(large, (1,) * 6)
        self.assertEqual(set(frozen), {(3, 0, i) for i in range(4)})
        self.assertEqual(len(assignment), 3)
        check_instance(self, (15, 3, 3, 3, 5, 5), cutoffs=(2, 5))

    def test_forests(self):
        for ns in [(6, 10, 12, 15, 18), (6, 12, 18, 30, 36), (9, 18, 54, 72)]:
            edges = pairs(ns)
            for mask in range(1 << len(edges)):
                self.assertEqual(forest_index(len(ns), edges, mask),
                                 slow_forest_index(len(ns), edges, mask))

    def test_prefix_patterns(self):
        for p, ds in [(2, (0, 1, 2, 3, 4)), (2, (1, 1, 2, 3, 3)), (3, (1, 2, 2, 3))]:
            ns = tuple(p ** d for d in ds)
            edges = pairs(ns)
            seen = set()
            for a in prefix_patterns(p, ds):
                mask = compatibility(edges, a)
                self.assertNotIn(mask, seen)
                seen.add(mask)
            target = {compatibility(edges, a) for a in product(*(range(n) for n in ns))}
            self.assertEqual(seen, target)

    def test_capped_masses(self):
        for ns in [(2, 3, 4, 6), (2, 4, 6, 8), (2, 2, 4, 4, 6), (3, 6, 6, 9)]:
            edges = pairs(ns)
            hist = {}
            for a in product(*(range(n) for n in ns)):
                mask = compatibility(edges, a)
                sums = truncations(ns, a)
                self.assertEqual(hist.setdefault(mask, sums), sums)
            for i, j in product(hist, repeat=2):
                if i & j == i:
                    self.assertTrue(all(x >= y for x, y in zip(hist[i], hist[j], strict=True)))


if __name__ == "__main__":
    unittest.main(verbosity=2)
