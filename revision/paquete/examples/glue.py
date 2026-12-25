#!/usr/bin/env python3
"""A small implementation of the difference-constraint test in the paper.

Input for recover is a vertex count and a list of (i,j,a,m), meaning
f[j] = f[i]+a (mod m). There may be loops, parallel edges and isolated
vertices. None means impossible. No factorisation or period enumeration.
"""
from math import gcd


def meet(x, y):
    """Intersection of two congruences, or None for an empty intersection."""
    a, m = x
    b, n = y
    g = gcd(m, n)
    if (b-a) % g:
        return None
    h = n // g
    t = ((b-a) // g * pow(m // g, -1, h)) % h
    return (a + m*t) % (m*h), m*h


def recover(size, equations):
    if not isinstance(size, int) or size < 0:
        raise ValueError("invalid number of vertices")
    equations = list(equations)
    D = [[(0, 1)] * size for _ in range(size)]
    for i, j, a, m in equations:
        if not (0 <= i < size and 0 <= j < size and m > 0):
            raise ValueError("invalid equation")
        if i == j and a % m:
            return None
        e = meet(D[i][j], (a, m))
        if e is None:
            return None
        r, s = D[i][j] = e
        D[j][i] = (-r) % s, s
    # Keep pivot row k for back substitution.
    for k in range(size):
        if D[k][k][0]:
            return None
        for i in range(k+1, size):
            a, m = D[k][i]
            for j in range(i+1, size):
                b, n = D[k][j]
                e = meet(D[i][j], (b-a, gcd(m, n)))
                if e is None:
                    return None
                r, s = D[i][j] = e
                D[j][i] = (-r) % s, s
    f = [0] * size
    for k in reversed(range(size)):
        solution = (0, 1)
        for j in range(k+1, size):
            a, m = D[k][j]
            solution = meet(solution, (f[j]-a, m))
            if solution is None:
                raise ArithmeticError("invalid pivot invariant")
        f[k] = solution[0]
    if any((f[j]-f[i]-a) % m for i, j, a, m in equations):
        raise ArithmeticError("invalid potential")
    return f


def coordinate(moduli, cells):
    """Cells are dicts of active row indices with their local labels."""
    n = len(moduli)
    if any(r <= 0 for r in moduli):
        raise ValueError("positive high moduli required")
    equations = []
    for x, cell in enumerate(cells):
        for i, a in cell.items():
            if not 0 <= i < n:
                raise ValueError("invalid row index")
            equations.append((n+x, i, a, moduli[i]))
    f = recover(n + len(cells), equations)
    if f is None:
        return None
    return [c % m for c, m in zip(f, moduli)], f[n:]
