"""Exact small examples of the finite-list test and positive quotient."""
from itertools import product

import sympy as S

J = S.Matrix([[0, -1], [1, 0]])
s = S.Symbol("s", real=True)


def finite_list():
    # F(a,b) = (a-b,5a^2-3a). Parameter = both first components.
    # The two possible values are 0 and 3/5. Both admit self-loops.
    # Coordinates are h,c,w,r1,d1,r2,d2.
    u = S.symbols("u1:7")
    speeds = S.symbols("v0:4")
    aux = S.symbols("y0:4")
    a = S.symbols("a0:4")
    controls = u+speeds+aux+a
    I = S.eye(7)
    e = lambda i: I[i, :]
    K = S.diag(0, J, (speeds[0]-speeds[1])*J, (speeds[2]-speeds[3])*J)
    rows = [e(j+1)-u[j]*e(0) for j in range(6)]
    for j in (1, 3, 5):
        rows.append(u[j-1]*e(j)+u[j]*e(j+1)-e(0))
    rows += [e(j)-s*e(0) for j in (3, 5)]
    for j in range(4):
        rows.append((1 if j < 2 else -1)*speeds[j]*e(2)-aux[j]*e(0))
    for start, end, sign, i in [(3, 5, 1, 0), (5, 3, -1, 2)]:
        den = e(0)-sign*e(1)
        rows.append(e(start)-e(end)-a[i]*den)
        rows.append((5*u[start-1]-3)*e(start)-a[i+1]*den)
    C = S.Matrix.vstack(*rows)
    G = K.row_join(-C.T).col_join(C.row_join(-S.eye(C.rows)))
    assert G+G.T == -2*S.diag(S.zeros(7), S.eye(C.rows))
    assert len(controls) == 18 and G.rows == 26
    assert all(S.Poly(x, *controls, s).total_degree() <= 1 for x in G)
    # Use real indeterminates c,w and check the orbit equation on the circle.
    c, w = S.symbols("c w", real=True)
    for r, d in [(S.Integer(0), 1), (S.Rational(3, 5), S.Rational(4, 5))]:
        column = S.Matrix([1, c, w, r, d, r, d]+[0]*C.rows)
        rate = S.Matrix([0, -w, c, 0, 0, 0, 0]+[0]*C.rows)
        control = dict(zip(controls, list(column[1:7])+[0]*12, strict=True))
        law = G.subs(control).subs(s, r)
        residual = law*column-rate
        for item in residual:
            assert S.rem(item, c**2+w**2-1, c) == 0
    # For every infinite lossless orbit a contact requires r=s=V.
    # The only polynomial roots at such a contact are exactly the two above.
    assert S.Poly(5*s**2-3*s, s).all_roots() == [0, S.Rational(3, 5)]
    print("Finite list: order 26, 18 control coordinates, symbolic affine and energy identities.")
    print("Both constant-data orbits at 0 and 3/5 satisfy the whole circle identity.")


def positive_lift():
    # Stable complement D=-I+qJ. The four polytope vertices are (+/-1,+/-1).
    vertices = list(product((-1, 1), repeat=2))
    P = S.Matrix([[1, x, y] for x, y in vertices]).T
    R = P.T/4
    assert P*R == S.eye(3)
    xi = S.Rational(1, 32)
    lifted, small, margins = [], [], []
    for i, q in enumerate((S.Rational(1, 5), -S.Rational(1, 2))):
        D = -S.eye(2)+q*J
        assert D+D.T == -2*S.eye(2)
        H0 = S.diag(0, D)
        G0 = S.zeros(4)
        for j, (x, y) in enumerate(vertices):
            flip = S.Rational(1, 8)
            G0[vertices.index((-x, -y)), j] = flip
            G0[vertices.index((-x, y)), j] = (1+q*x*y)/2-flip
            G0[vertices.index((x, -y)), j] = (1-q*x*y)/2-flip
            G0[j, j] = -sum(G0[:, j])
        assert P*G0 == H0*P
        H = H0.copy()
        H[0, 1], H[1, 0] = -xi, xi*(1+i*s)
        G = G0+R*(H-H0)*P
        assert (P*G-H*P).applyfunc(S.expand).is_zero_matrix
        assert all(S.Poly(x, s).total_degree() <= 1 for x in G)
        margins.append(min(G[r, c].subs(s, t) for r, c, t in
                           product(range(4), range(4), (0, 1)) if r != c))
        lifted.append(G)
        small.append(H)
    assert min(margins) > 0
    assert lifted[0].diff(s).is_zero_matrix
    assert lifted[1].diff(s).rank() == small[1].diff(s).rank() == 1
    assert all(x != 0 for x in lifted[1].diff(s))
    u = S.Symbol("u")
    L = (1-u)*lifted[0]+u*lifted[1]
    A = (1-u)*small[0]+u*small[1]
    assert (P*L-A*P).applyfunc(S.expand).is_zero_matrix
    print("Polytope lift 3 to 4: exact P G = H P on the affine hull, "
          f"minimum off-diagonals {margins}, dense derivative of rank one.")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without optimization flags")
    finite_list()
    positive_lift()
