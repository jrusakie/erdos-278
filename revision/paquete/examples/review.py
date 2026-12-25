#!/usr/bin/env python3
"""Independent, bounded falsification tests. Standard library only."""
import json
from collections import Counter
from itertools import product, combinations
from math import gcd, lcm, prod

import frontier as f
import short
import glue
import anchors
import columns
import prefixes
import bags
import cuts


def require(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def direct(n, a, L=None):
    if L is None:
        L = lcm(*n)
    require(len(n) == len(a) and all(L % m == 0 for m in n), "bad direct input")
    free = bytearray([1]) * L
    for m, r in zip(n, a):
        free[r % m::m] = bytes(L // m)
    return tuple(i for i, v in enumerate(free) if v)


def dist(n):
    L = lcm(*n)
    residues = product(*(range(m) for m in n))
    return Counter(L - len(direct(n, a)) for a in residues)


def check_menus(n):
    def check(node, d, raw, kept):
        for v, labels in raw.items():
            require(sorted(i for i, _ in labels) == sorted(node.rows), "index dropped")
            points = direct([n[i] for i, _ in labels], [x for _, x in labels])
            counts = Counter(x % d for x in points)
            require(v == tuple(counts[i] for i in range(d)), ("spurious profile", v))
        for v in raw:
            require(v in kept or any(f.below(w, v) for w in kept), ("not dominated", v))
        for u, v in combinations(kept, 2):
            require(not (f.below(u, v) or f.below(v, u)), "non-minimal record")
    return check


def sound(n, sol):
    require(sol["period"] == lcm(*n), "period")
    points = direct(n, sol["residues"])
    require(len(points) == sol["holes"], ("false witness", sol))
    return points


def minima():
    # One case per mathematical issue. No random or unbounded testing.
    examples = [(), (1,), (1, 7), (13,), (2, 4, 8), (3, 9, 27),
                (2, 3, 5), (2, 6, 10), (6, 10, 15), (3, 3, 6),
                (4, 6, 8, 12), (2, 3, 4, 6, 12), (2, 3, 4, 6, 24)]
    out = []
    for n in examples:
        L = lcm(*n)
        D = dist(n)
        sol = f.solve(n, check=check_menus(n))
        sound(n, sol)
        require(sol["holes"] == L - max(D), ("not optimal", n))
        a = [-37] * len(n)
        minimum = sum((-1) ** (k + 1) * (L // lcm(*s))
                      for k in range(1, len(n) + 1) for s in combinations(n, k))
        require(minimum == min(D) == L - len(direct(n, a)), ("minimum", n))
        require(minimum == L - len(direct(n, [0] * len(n))), ("alignment", n))
        out.append([n, L, minimum, sol["holes"]])
    require(out[-2][-1] == 0 and out[-1][-1] == 1, "full cover perturbation")
    return out


def compact():
    small = []
    for n in ((), (1,), (2, 6, 10), (6, 10, 15), (2, 4, 8, 16), (3, 3, 6)):
        s = short.solve(n)
        sound(n, s)
        require(s["holes"] == f.solve(n)["holes"], "two different optimizers")
        small.append((s["covered"], s["residues"], s["tested"], s["retained"]))
    # The upper bound from the sum of the four sizes must be attained.
    D = 10**500 + 7
    n = tuple(x*D for x in (2, 3, 5, 7))
    large = short.solve(n)
    require(large["period"] == 210*D and large["covered"] == sum(210*D//x for x in n)
            and len({x % D for x in large["residues"]}) == 4, "large-period witness")
    # Suppressing one factor of the global budget excludes all optima
    # already on the two-row tower, by Tower.minimum_product.
    require(1 == len(direct((2,4), (0,1))) < len(direct((2,4), (0,0))),
            "budget mutation")
    return dict(small=small, large={k:large[k] for k in
                ("covered", "residues", "tested", "retained", "product")})


def gluing():
    # Opposite binary labels on every side of a triangle.
    cells = [{0:0,1:1}, {1:0,2:1}, {2:0,0:1}]
    pairs = [glue.coordinate([2,2,2], s) for s in combinations(cells, 2)]
    require(all(v is not None for v in pairs) and glue.coordinate([2,2,2], cells) is None,
            "checking pairs of cells separately")
    pivots = glue.coordinate([6,10], [{0:0,1:0}, {0:-2,1:0}])
    require(pivots is not None and
            glue.coordinate([6,10], [{0:0,1:0}, {0:-1,1:0}]) is None,
            "confusing the gcd and lcm of cycle moduli")
    require(glue.recover(0, []) == [] and glue.recover(1, [(0,0,1,2)]) is None and
            glue.recover(2, [(0,1,0,2),(1,0,1,4)]) is None, "degenerate incidence")
    # All three targets fail even if one may reselect the low and high labels.
    P = (0, 3, 10, 105, 108, 115)
    def missed(a):
        return [v for v in P if all((v-x) % m for m, x in zip((6,10,14),a))]
    misses = [missed(a) for a in ((0,5,3), (3,0,3), (3,5,10))]
    require(misses == [[10],[108],[0]] and
            not any(not missed(a) for a in product(range(6),range(10),range(14))),
            "reselecting labels on every pair")
    return dict(pairs=pairs, mixed=pivots, misses=misses)


def layers():
    def opt(n):
        sol = f.solve(n)
        sound(n, sol)
        return sol["holes"]
    A = opt((6,10))
    K = opt((6,10,62)) - 30*A
    H = opt((6,10,4))
    require((A,K,H) == (22,10,31) and len(direct((6,10,4),(0,0,1))) == H and
            min(len(direct((6,10,4),(0,1,i))) for i in range(4)) == 32, "scalar rule")
    require(not direct((3,2,4,6,12),(0,0,1,1,11)) and opt((2,4,2,4)) == 0,
            "converse needs a positive projected deficit")
    points = []
    for p,q,m in ((3,5,7), (5,9,2)):
        separate = 2*(m-1)*opt((2*p,2*q)) + opt((2*p,2*q,4))
        together = opt((2*p,2*q,4*m))
        require(together == separate + min(p,2*m) - 2, "independent exact optima")
        points.append([p, q, m, separate, together])
    require(points[0][-2:] == [295,296], "first layer loss")
    return dict(scalar=[A,K,H], points=points)


def boolean():
    n = (6, 10, 15, 30)
    E = set(combinations(range(4), 2))
    cycle = {(0,2), (0,3), (1,2), (1,3)}
    masks = (cycle, cycle | {(0,1)}, E, set())
    values = [short.score(n, 30, E-H) for H in masks]
    for a, v in zip(((0,0,0,0), (0,1,2,3)), values[2:]):
        require(len(direct(n, a)) == 30-v, "actual placement")
    require(values == [7, 8, 8, 11], "Boolean extension")
    return values


def relaxed(n):
    # Independent loss of the binary geometry at each ternary leaf.
    layers = {0: [], 1: [], 2: []}
    for v in n:
        t = 0
        while v % 3 == 0:
            t += 1
            v //= 3
        require(t in layers and 8 % v == 0, "relaxation expects divisors of 72")
        layers[t].append(8 // v)
    states = {(8,)}
    for t, weights in layers.items():
        if t:
            states = {tuple(sorted(w * 3)) for w in states}
        for c in weights:
            states = {tuple(sorted(w[:i] + (max(0, w[i] - c),) + w[i+1:]))
                      for w in states for i in range(len(w))}
    return min(map(sum, states))


def parity():
    A = (3, 4, 6, 8, 12, 18)
    B = (3, 4, 6, 8, 9, 12, 18, 24, 36, 72)
    a = (2, 3, 0, 1, 4, 16)
    b = (1, 1, 0, 3, 8, 3, 14, 23, 20, 2)
    require(len(direct(A, a)) == 10 and direct(B, b) == (38,), "72 witness")
    sol = f.solve(A, [[1, 3], [0, [2, [4, 5]]]], check=check_menus(A))
    snd = f.append_period(B[:-1], 72, [[[1, 3], [5, 7]], [[[0, 2], [4, 6]], 8]])
    require(len(sound(A, sol)) == 10 and len(sound(B, snd)) == 1, "period 72")
    require((relaxed(A), relaxed(B)) == (9, 0), "mutant ignored parity")
    def conditional(c):
        return min(len(direct(A, a)) for a in product(range(3), (0,), range(6),
                   (c,), range(12), range(18)))
    values = conditional(1), conditional(2)
    require(values == (12, 10), "sorting by number of holes is unsafe")
    return dict(A=sol, B=snd, relaxed=[9, 0], sorted_collision=values,
                given=[direct(A, a), direct(B, b)])


def cycle():
    # Compare both normalisations and deliberately use three rather than two independent parity equalities.
    n = (2, 6, 10)
    L, P = lcm(*n), prod(n)
    subsets = [s for k in range(1, 4) for s in combinations(range(3), k)]
    def old(broken):
        answer = Counter()
        for flags in product((False, True), repeat=len(subsets)):
            family = [s for s, yes in zip(subsets, flags) if yes]
            edges = set(e for s in family for e in combinations(s, 2))
            # Each pair has gcd 2, the only nontrivial common prime power.
            D = 2 ** (len(edges) if broken else min(2, len(edges)))
            terms = Counter({0: P // D})
            for s in family:
                c = (-1) ** (len(s) + 1) * (L // lcm(*(n[i] for i in s)))
                updated = Counter()
                for e, val in terms.items():
                    updated[e+c] += val
                    updated[e] -= val
                terms = updated
            answer.update(terms)
        return {k: a for k, a in sorted(answer.items()) if a}
    D = dist(n)
    require(D == old(False) == {15: 30, 18: 30, 20: 30, 22: 30}, "old polynomial")
    mutant = old(True)
    require(D != mutant, "triangle overcounting not detected")
    factor = L ** len(n) // P
    require(factor == 225, "wrong multiplicity")
    for base_p, multiplier in ((P, 1), (L ** len(n), factor)):
        base = base_p+1
        value = sum(m * multiplier * base ** k for k, m in D.items())
        degree = 0
        while value >= base:
            value //= base
            degree += 1
        require(degree == 22, "leading digit")
    return dict(histogram=dict(sorted(D.items())), factor=factor,
                D_triangle=4, wrong_D=8, wrong_histogram=mutant)


def mutants():
    n = (2, 4)
    def either(v, w, p, q, d, m):
        out = [0] * d
        for z in range(m):
            x, y = v[z % len(v)], w[z % len(w)]
            out[z % d] += x * (q // len(w)) + y * (p // len(v)) - x * y
        return tuple(out)
    def reverse(records):
        keys = [v for v in records if all(w == v or not f.below(v, w) for w in records)]
        return {v: records[v] for v in keys}
    real = f.solve(n)
    wrong = {
        "free_OR": f.solve(n, merge=either)["holes"],
        "keep_larger": f.solve(n, prune=reverse)["holes"],
        "lost_labels": len(direct(n, (0, 0))),
    }
    # Selecting a different 2-mark independently at each parity.
    V = f.evaluate(f.make_tree((2,), 0), 2, [])
    W = f.evaluate(f.make_tree((4,), 0), 2, [])
    wrong["different_branch"] = sum(min(v[i] * w[i] for v in V for w in W) for i in range(2))
    require(real["holes"] == 1 and wrong == {"free_OR": 3, "keep_larger": 2,
            "lost_labels": 2, "different_branch": 0}, ("mutations", real, wrong))
    # Two independent 'best up to repainting' menus cannot be glued literally.
    p = (2, 6)
    rigid = len(direct(p, (0, 0)))
    repainted = len(direct(p, (1, 0)))
    require((rigid, repainted) == (3, 2) and f.solve(p)["holes"] == repainted,
            "independent orbit representatives")
    try:
        f.make_tree(p, [0, 0])
    except ValueError:
        pass
    else:
        raise ArithmeticError("Repeated row index was accepted")
    return dict(truth=1, mutants=wrong, rigid=rigid, repainted=repainted)


def oscillation(p, d, s, X, Y):
    require(0 < s < d < min(X,Y) and all(gcd(x, y) == 1 for x, y in
            combinations((2, p, X, Y), 2)), "bad private factors")
    # Independent exact recurrence on the number of lines spent.
    target = s*p, (d-s)*p
    dp = {(0, 0): 0}
    for _ in range(p):
        fresh = {}
        for (i, j), h in dp.items():
            for a in range(min(target[0]-i, d)+1):
                for b in range(min(target[1]-j, d)+1):
                    k = i+a, j+b
                    fresh[k] = min(fresh.get(k, p*d*d+1), h+(d-a)*(d-b))
        dp = fresh
    r = s*p % d
    expected = r*(d-r)
    require(dp[target] == expected, "nonconstant oscillation")
    pairs = [(X, i) for i in range(d, X)] + [(Y, i) for i in range(d, Y)]
    for i in range(p):
        a = min(d, max(0, s*p-i*d))
        for Q, k in ((X, a), (Y, d-a)):
            for j in range(k):
                pairs.append((p*Q, f.common_point(i, p, j, Q)))
    k = max(Counter(m for m, _ in pairs).values())
    n, labels, used = [2**j for j in range(1,k+1)], [2**j for j in range(k)], Counter()
    for m, b in pairs:
        used[m] += 1
        h = 2 ** used[m]
        n.append(m*h)
        labels.append(f.common_point(0, h, b, m))
    require(len(n) == len(set(n)) and len(direct(n, labels)) == expected, "binary lift")
    return dict(p=p, d=d, s=s, r=r, rows=len(n), period=lcm(*n), holes=expected)


def fast_formula():
    n = (6, 10, 14, 22)
    a = anchors.solve(n)
    require(a["holes"] == f.solve(n)["holes"] == 1490, "sharpened threshold")
    sound(n, a)
    # With all factors included the older sufficient comparison fails.
    require(2*5*7*11 > 3*4*6*10, "example no longer separates the tests")
    b = (10, 14, 18, 22)
    try:
        anchors.solve(b)
    except ValueError as ex:
        require(str(ex) == "one-block criterion fails", "wrong reason for rejection")
    else:
        raise ArithmeticError("missing threshold")
    before = len(direct(b, (1,0,0,0)))
    after = len(direct(b, (1,0,0,1)))
    require(before == 5172 and after == 5160 == f.solve(b)["holes"], "wrong improving move")
    n = (10, 22, 21, 39, 51, 600018, 600114)
    sol = anchors.solve(n)
    require(f.solve(n)["holes"] == sol["holes"], "tree and formula disagree")
    # Independent evaluation by all subfamilies. Limit to six-by-six words,
    # never enumerate a period of length above five quadrillion.
    I = range(len(n))
    pairs = tuple(combinations(I, 2))
    terms = [(frozenset(combinations(S, 2)),
              (-1)**k * (lcm(*n)//lcm(*(n[i] for i in S))))
             for k in range(len(n)+1) for S in combinations(I, k)]
    graphs, values = set(), set()
    for x, y in product(range(6), repeat=2):
        c = sol["residues"][:-2]+[x, y]
        graph = frozenset((i,j) for i,j in pairs if (c[i]-c[j]) % gcd(n[i],n[j])==0)
        h = sum(w for T,w in terms if T <= graph)
        require(h >= sol["holes"] and (h == sol["holes"]) == (x == y == 0),
                "incorrect optimal graph")
        graphs.add(graph)
        if x != y:
            values.add(h)
    require(len(graphs)==36 and len(values)==30, "loss of modular information")
    require(all(not (u <= v or v <= u) for u, v in combinations(graphs,2)),
            "graph containment")
    return dict(single=a, failure=[before, after], multiple=sol, graphs=len(graphs),
                injection_values=len(values))


def columns_test():
    from fractions import Fraction
    # The first five comparisons use direct period counts, including
    # repeated modulus indices, a rough cofactor and the empty problem.
    for n in ((), (1,), (3, 3, 6), (6, 9, 10, 15), (2, 4, 12)):
        result = columns.solve(n, menu=True, cutoff=2)
        sound(n, result)
        require(f.solve(n)["holes"] == result["holes"], "column value")
        for entry in result["menu"]:
            G = columns.graph(n, entry["residues"])
            require(sorted(G) == entry["meetings"], "column prediction")
            holes = len(direct(n, entry["residues"]))
            require(Fraction(entry["score"]) == 1-Fraction(holes, lcm(*n)), "column volume")
    n = (2, 6, 10)
    es = tuple(combinations(range(3), 2))
    ans = columns.solve(n, menu=True)
    require(sound(n, ans) and ans["holes"] == 8 and ans["menu_size"] == 3, "triangle")
    # Raising the lower bound p-1 to p would throw out the whole triangle.
    colors = list(columns.letters(2, 3, es, lambda _: None))
    require(len(colors) == 6 and all(not all(a[i]!=a[j] for i,j in es) for a in colors),
            "stronger digit filter")
    for e in es:
        q = columns.solve(n, samples=[(s, 1) for s in es if s != e])
        require(q["meetings"] == [e], "pair test missing a minimal graph")
    joint = columns.solve(n, samples=[(s, 1) for s in es])
    separate = sum(Fraction(columns.solve(n, samples=[(s,1)])["score"]) for s in es)
    require(joint["score"] == "3/2" and separate == Fraction(23,15), "inconsistent witnesses")
    try:
        columns.solve(n, samples=[([0,1], -1)])
    except ValueError as ex:
        require(str(ex) == "negative weight", "wrong query rejection")
    else:
        raise ArithmeticError("negative weight")
    try:
        columns.solve(n, budget=10)
    except ValueError as ex:
        require("budget exceeded" in str(ex), "wrong budget rejection")
    else:
        raise ArithmeticError("incomplete search accepted")
    # The first two intervals [0,2), [1,2) originally end together.
    # After shifting the second to zero the rightmost tip is still 2.
    # Choosing the second as predecessor would put row 3 at 1.
    n = (2, 4, 12)
    covered = [12-len(direct(n,a)) for a in [(0,2,1), (0,0,1), (0,0,2)]]
    require(covered == [7,7,6], "endpoint tie")
    # In q=18 and d=2 the zero extension of 1 is 9. A naive
    # x + 2y with (x,y)=(1,1) invents a meeting with 0 mod 3.
    fake = (1 + 2) % 18
    exact = (columns.lift(18,2) + 2) % 18
    require((fake,exact)==(3,11) and fake%3==0 and exact%3!=0, "ordinary carry")
    n = (3,4,6,8,12,18)
    A, B = (columns.solve(n, cutoff=T, menu=True) for T in (1,4))
    indexed = []
    for sol in (A, B):
        sound(n, sol)
        scores = {tuple(t["meetings"]):t["score"] for t in sol["menu"]}
        require(sol["holes"]==10 and len(scores)==sol["menu_size"]==15, "digit or block failure")
        for t in sol["menu"]:
            h = len(direct(n, t["residues"]))
            require(Fraction(t["score"])==1-Fraction(h,72), "bad representative")
        indexed.append(scores)
    require(indexed[0]==indexed[1], "minimal graph lost by one rule")
    return dict(classes=ans["menu_size"], pair_score=joint["score"], separate=str(separate),
                repaint=covered, carry=[fake,exact], menu72=A["menu_size"],
                values72=len(set(indexed[0].values())), witnesses72=[A["residues"], B["residues"]])


def bundles_test():
    from fractions import Fraction
    n = (10,22,21,39,51,834,894)
    a = anchors.solve(n)
    b = columns.solve(n, cutoff=1, menu=True)
    require(a["period"] == b["period"] == 10573172610 and
            a["holes"] == b["holes"] == 8175277540, "column/formula check")
    short = a["residues"][:5]
    F = [prod(m//gcd(m,6) - int((x-z)%gcd(m,6)==0) for z,m in zip(short,n)) for x in range(6)]
    require(F == [72800,58344,71400,64064,66300,62832], "short profile")
    p, q = n[-2]//6, n[-1]//6
    require(F[0]!=F[1] and F[0]%p == F[1]%p == 103, "unrestricted decoding mutation")
    W = [x for x in range(6) if all((F[x]-F[y])%u for u in (p,q)
                                     for y in range(6) if x!=y)]
    require(W==[2,3,4,5], "common set")
    D = {frozenset(row["meetings"]): Fraction(row["score"]) for row in b["menu"]}
    holes = set()
    for x, y in product(W, repeat=2):
        if x == y:
            continue
        H = sum(v*(p-(i==x))*(q-(i==y)) for i,v in enumerate(F))
        G = columns.graph(n, short+[x,y])
        require(G in D and 1-D[G]==Fraction(H,a["period"]), "lost minimal value")
        require(H%p == (-q*F[x])%p and H%q == (-p*F[y])%q, "decoding factor")
        holes.add(H)
    require(len(holes)==12 and len(D)==111, "injection count")
    return dict(period=a["period"], holes=a["holes"], collision=[F[0],F[1],p,103],
                retained=W, values=len(holes), menu=len(D))


def prefix_tests():
    from fractions import Fraction
    p = prefixes.evaluate((4,12),2,[0,0],[0,1],[0,1])
    require(p["replaces"] and not p["fixed_suffix"] and
            direct((4,12),p["replacement"]) != direct((4,12),p["target"]) and
            len(direct((4,12),p["replacement"])) == 8 and
            len(direct((4,12),(0,0))) == 9, "freezing a suffix")
    n = (8,24,40,56,88)
    q = prefixes.evaluate(n,4,[0,0,0,1,2],[0,0,1,2,3],[0,4,1,2,3])
    require(not q["replaces"] and q["replacement"] is None and
            len(q["left_key"])==3 and not q["right_key"] and
            not columns.graph(n,q["obstruction"]["right_residues"]) and
            len(q["obstruction"]["pairs"])==10, "three rows for two letters")
    n = (12,60,180)
    a = prefixes.evaluate(n,18,[2,3,9],[5,11,17],[5,11,17])
    require(a["replaces"] and not columns.graph(n,a["replacement"])
            and len(direct(n,a["replacement"]))==161, "split with carry")
    # Use a composite basis element. All four moduli and the split are
    # powers of 6 times factors coprime to 6. The third row is separated.
    n = (36,180,252,396)
    b = prefixes.evaluate(n,6,[2,2,3,2],[0,0,1,0],[0,0,1,0])
    require(prefixes.basis(n+(6,),lambda _: None)==[5,6,7,11] and
            b["replaces"] and b["fixed_suffix"] and
            not columns.graph(n,b["replacement"]), "composite block")
    h = prefixes.evaluate((2,6,10))["left_price"]
    s = prefixes.evaluate((2,3,5))["left_price"]
    require(h["threshold"]==30 and h["sharp"] and h["bound"]=="11/15" and
            len(direct((2,6,10),h["witness"]))==8, "best price")
    require(s == dict(threshold=6,bound="13/15",sharp=False,witness=None) and
            Fraction(1)-Fraction(len(direct((2,3,5),(0,0,0))),30)==Fraction(11,15),
            "strict price")
    try:
        prefixes.evaluate((4,12),2,[0,0],[0,0],[0,1])
    except ValueError as ex:
        require("does not extend" in str(ex), "wrong prefix rejection")
    else:
        raise ArithmeticError("target with different parity")
    return dict(repaint=p["replacement"],failure=q["left_key"],
                carry=a["replacement"],composite=b["replacement"],sharp=h,strict=s)


def six_test():
    from fractions import Fraction
    from math import comb
    P = (3,5,11,13,17,19,23,29,31,37,41,43,47,53,59)
    n = tuple(14*p for p in P)
    V = set(range(15))
    A, B = set(range(7)), set(range(7,15))
    first, second = set(range(3)), set(range(7,11))
    blocks = [A,B]+[u|v for u in (first,A-first) for v in (second,B-second)]
    blocks = [s | set(sorted(V-s)[:8-len(s)]) for s in blocks]
    require(len({tuple(sorted(s)) for s in blocks})==6 and all(len(s)==8 for s in blocks),
            "six distinct majorities")
    price = {}
    labels = {}
    for i,j in combinations(range(15), 2):
        require(gcd(n[i],n[j])==14,"wrong common alphabet")
        s = next(s for s in blocks if {i,j} <= s)
        seat = {u: 2*k for k,u in enumerate(sorted(s-{j}))}
        seat[j] = seat[i]
        seat.update({u:2*k+1 for k,u in enumerate(sorted(V-s))})
        t = tuple(seat[u] for u in range(15))
        require(max(t)<14 and columns.graph(n,t)=={(i,j)}, "extra collision")
        price[i,j] = lcm(n[i],n[j])
        labels[i,j] = t
    pair = max(price,key=price.get)
    D = price[pair]
    total = sum(Fraction(1,m) for m in n)-Fraction(1,D)
    best = labels[pair]
    require(len(price)==105 and pair==(13,14) and D==43778 and
            columns.density(n,columns.graph(n,best),tuple(range(15)),lambda _:None)==total,
            "unique best pair")
    return dict(fixed=comb(15,8),adaptive=len(blocks),pairs=len(price),
                majority=[sorted(s) for s in blocks],D=D,maximum=str(total),residues=best)


def bags_test():
    from fractions import Fraction
    tests = [(), (1,), (2,4,8), (3,5,7), (2,6,10), (6,10,14,18), (4,)*5,
             (6,)*4, (3,4,6,8,12,18)]
    output = []
    for n, wanted in zip(tests,(0,1,7,57,22,239,4,4,62),strict=True):
        a = bags.solve(n,trace=True,paths=True)
        b = bags.solve(n,order=list(reversed(range(len(n)))))
        require(a["covered"] == b["covered"] == wanted and
                len(direct(n,a["residues"])) == len(direct(n,b["residues"])) == a["holes"],
                ("bad bag solution",n))
        output.append(dict(moduli=n,covered=wanted,width=a["width"],residues=a["residues"],
                           patterns=a["patterns"],repainted=a["repainted"]))
    root = a["bags"][0]
    require((root["patterns"],root["keys"],root["path_keys"])==(560,200,184) and
            a["patterns"]==837,"row heights or path keys")
    require(output[4]["repainted"]>0,"backtracking test did not require a permutation")
    # Weakening the strict threshold permits deleting both edges at 0.
    # A completion colouring rows 1 and 2 oppositely cannot be repaired.
    g,D,moves=bags.sieve((2,6,10),lambda _:None)
    require(len(D)==3 and not moves,"triangle removed by an unsafe step")
    try:
        bags.repair((2,6,10),g,[(0,1,(1,2))],(0,0,1))
    except ArithmeticError as err:
        require(str(err)=="no legal reverse move","wrong threshold failure")
    else:
        raise ArithmeticError("non-strict threshold survived")
    n=(154,442,266,286,646)
    t=bags.solve(n,paths=True,trace=True)
    require(t["width"]==2 and len(t["net"])==5 and len(t["fill"])==2 and
            t["meetings"]==[(3,4)] and Fraction(t["score"])==
            sum(Fraction(1,m) for m in n)-Fraction(1,92378),"odd-cycle cost")
    H=columns.graph(n,t["temporary"])
    skip=bags.check_volume(n,t["period"],H,lambda _:None)
    fill=bags.check_volume(n,t["period"],H.intersection(t["net"]+t["fill"]),lambda _:None)
    require((skip,fill,t["covered"])==(10924,11271,11348),"fill or repair control")
    for args in (dict(budget=2),dict(order=[1,1]),dict(order=[0,1]),dict(budget=0)):
        try:
            bags.solve(n,**args)
        except ValueError:
            pass
        else:
            raise ArithmeticError(("input control",args))
    return dict(small=output,separator=[root["keys"],root["path_keys"]],
                odd=dict(rows=n,fill=t["fill"],residues=t["residues"],covered=t["covered"],
                         skipped_repair=skip,charged_fill=fill),unsafe_step_rejected=True)


def path_tests():
    # The internal vertex 2 is the only free label. A detour along
    # a pendant edge does not belong to a simple path between pins.
    def compare(n,E,x,y):
        g={e:gcd(n[e[0]],n[e[1]]) for e in E}
        W=bags.path_tests([0,1],E,g,lambda _:None)
        def counts(a):
            return Counter(frozenset(E).intersection(columns.graph(n,(*a,z)))
                           for z in range(n[2]))
        A,B=counts(x),counts(y)
        same=bags.path_key(W,x)==bags.path_key(W,y)
        require(same==(A==B)==(set(A)==set(B)),("mask tests",n,E,x,y))
        return W,same,[frozenset() in A,frozenset() in B]
    fork={(0,2),(1,2)}
    tail={(0,1),(0,2)}
    k=compare((6,12,10),tail,(0,2),(0,1))
    h=compare((3,6,15),fork,(0,0),(0,1))
    t=compare((2,6,10),fork,(0,0),(0,1))
    require(k[0]==((0,1,[6]),) and k[1] and not h[1] and all(h[2]) and
            not t[1] and t[2]==[True,False],"sharpness of path comparison")
    return dict(tail=k,ternary=h,binary=t)


def cuts_test():
    from fractions import Fraction
    outputs=[]
    for r,E in [(0,[]),(5,[(0,1),(0,2),(1,2),(2,3),(3,4)]),
                (5,[(0,1),(1,2),(0,2),(2,3),(3,4),(1,4)])]:
        data=cuts.solve(r,E)
        # 16 bipartitions for five vertices after fixing vertex 0.
        wanted=max(sum(x[i]!=x[j] for i,j in E)
                   for tail in product((0,1),repeat=max(r-1,0)) for x in [(0,)+tail])
        m=2*(len(E)-wanted)
        require(m-1<Fraction(data["scaled_loss"])<=m and data["maximum_cut"]==wanted and
                data["uncut_ordered"]==m,"incorrect cut decoding")
        outputs.append({k:data[k] for k in ("edges","net","side","width","maximum_cut","uncut_ordered")})
    require(len(outputs[1]["net"])==3 and len(outputs[2]["net"])==6,"2-core")
    # Four independent triangles. No enumeration of periods or global masks.
    r=12
    E={(i,j) for i,j in combinations(range(r),2) if i//3==j//3}
    _,n=cuts.seeds(r,E)
    t=bags.solve(n,trace=True,paths=True)
    want=sum(Fraction(1,d) for d in n)
    for k in range(0,r,3):
        want-=Fraction(1,max(lcm(n[i],n[j]) for i,j in combinations(range(k,k+3),2)))
    require(Fraction(t["score"])==want and set(t["net"])==E and t["width"]==2 and
            len(t["meetings"])==4 and t["patterns"]==28,"disconnected triangles")
    return dict(cuts=outputs,triangles=4,distinct_rows=len(set(n)),period_bits=t["period"].bit_length(),
                patterns=t["patterns"],meetings=t["meetings"],minimal_graphs=3**4)


def family():
    # D=12. Fourteen private rows, 2^14 or more distinct densities.
    D = 12
    primes = (5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53)
    n = (2, 3, 6, 12) + tuple(D*p for p in primes)
    ans = f.solve(n)
    h = prod(p-1 for p in primes)
    require(ans["holes"] == h, "seed extension")
    x, = direct(n[:4], ans["residues"][:4])
    require(all(a % D == x for a in ans["residues"][4:]), "wrong surviving fibre")
    width = max(r["kept"] for r in ans["trace"])
    require(width <= D, "unexpected size")
    return dict(rows=len(n), D=D, period=ans["period"], width=width, holes=h)


if __name__ == "__main__":
    report = dict(bags=bags_test(),paths=path_tests(),cuts=cuts_test(),
                  prefixes=prefix_tests(), six=six_test(), bundles=bundles_test(), columns=columns_test(), anchors=fast_formula(), gluing=gluing(), layers=layers(), compact=compact(), boolean=boolean(), small=minima(), cycle=cycle(), mutants=mutants(), parity=parity(),
                  oscillation=[oscillation(*a) for a in
                      [(3,3,1,7,11),(5,3,1,7,11),(3,4,1,5,7)]], separation=family())
    print(json.dumps(report, indent=2, sort_keys=True))
