"""A finite exercise of the homogeneous-ideal and tensor-row construction.

We compute all multiples at three grades in three small ideals. The double root
example intentionally has singular projective points. No uniform grade or
universal matrix order is inferred from these computations.
"""
from itertools import combinations_with_replacement
from collections import Counter
from math import factorial, prod

import sympy as S

X = S.symbols("a b c d e f")
a, b, c, d, e, f = X                # h or x times (tau, c, w)
flip = dict(zip(X, (a, -b, -c, d, -e, -f), strict=True))
quarter = dict(zip(X, (a, -c, b, d, -f, e), strict=True))
minors = [a*e-b*d, a*f-c*d, b*f-c*e]
circle = [b*b+c*c-a*a, b*e+c*f-a*d, e*e+f*f-d*d]
lower = (d, e, f)


def monomials(n):
    return [prod(X[i] for i in idx)
            for idx in combinations_with_replacement(range(len(X)), n)]


def row_space(forms, D):
    mons = monomials(D)
    row_list = []
    for g in forms:
        deg = S.Poly(g, *X).total_degree()
        for h in monomials(D-deg):
            row_list.append(S.Poly(g*h, *X))
    coeffs = [p.monoms()[0] for p in (S.Poly(m, *X) for m in mons)]
    positions = {c: i for i, c in enumerate(coeffs)}
    sparse = {}
    for i, p in enumerate(row_list):
        for power, value in p.terms():
            sparse[i, positions[power]] = value
    mat = S.SparseMatrix(len(row_list), len(mons), sparse)
    # Check the number of entries before symmetry constraints.
    size = sum(factorial(D)//prod(factorial(v) for v in Counter(indices).values())
               for indices in combinations_with_replacement(range(6), D))
    assert size == 6**D
    return mons, mat


def main():
    if not __debug__:
        raise RuntimeError("Run without optimization flags")
    # h,x constant. The equations are rank one, clock circle, w=0 and x=0.
    common = minors+circle+[c, f]
    simple = common+list(lower)
    singular = common+[u*v for u, v in combinations_with_replacement(lower, 2)]
    rotated = [g.xreplace(quarter) for g in simple]
    empty = simple+rotated
    # Rigid at a single time, incompatible at another for a moving clock.
    for D in (2, 3, 4):
        mons, mat = row_space(simple, D)
        coord = lambda s: S.Matrix([m.subs(dict(zip(X, s, strict=True))) for m in mons])
        p = coord((1, 1, 0, 0, 0, 0))
        q = coord((1, -1, 0, 0, 0, 0))
        powers = p.row_join(q)
        assert (mat*powers).is_zero_matrix and powers.rank() == 2
        assert mat.cols-mat.rank() == 2
        # On this kernel the involution acts by swap.
        involution = S.diag(*[S.cancel(m.xreplace(flip)/m) for m in mons])
        assert involution*p == q and involution*q == p
        mean = (p+q)/2
        assert mean[0] == 1 and involution*mean == mean
        assert mat.col_join(involution-S.eye(len(mons))).rank() == len(mons)-1
        _, bad = row_space(singular, D)
        assert bad.cols-bad.rank() == 4
        # The extra two directions are the x derivatives, one at each point.
        extra = []
        for sign in (1, -1):
            t = S.Symbol('t')
            tangent = coord((1, sign, 0, t, sign*t, 0)).diff(t).subs(t, 0)
            assert (bad*tangent).is_zero_matrix
            assert not (mat*tangent).is_zero_matrix
            extra.append(tangent)
        assert S.Matrix.hstack(p, q, *extra).rank() == 4
        _, both = row_space(empty, D)
        assert both.cols == both.rank()
        print(f"D={D}, symmetric dimension {len(mons)}. "
              "Kernel dimensions 2, 1 after involution, 4 for doubled points, "
              "0 after quarter-turn pullback.")


if __name__ == '__main__':
    main()
