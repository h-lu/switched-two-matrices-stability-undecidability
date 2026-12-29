"""Adapted from the author project one_entry.py, using exact arithmetic.

Test the skew equations by explicit polynomials in derivatives.
All arithmetic in the coupling, leading-coefficient and grid tests is exact.
"""
from fractions import Fraction as F
from math import factorial, prod, comb

import sympy as sp

# The derivative helpers below come from the same project's pulse_pair.py.
def multiply(a, b):
    """Product of derivative lists, not lists of Taylor coefficients."""
    return [sum(comb(n, j)*a[j]*b[n-j] for j in range(n+1))
            for n in range(len(a))]


def power(x, n):
    if n == 0:
        return [1]+[0]*(len(x)-1)
    if n == 1:
        return x
    y = power(x, n//2)
    return multiply(y, y) if n % 2 == 0 else multiply(x, multiply(y, y))


def scaled(c, x):
    return [c*q for q in x]


def add(a, b):
    return [x+y for x, y in zip(a, b, strict=True)]


def trig(c, sn, n):
    assert c*c + sn*sn == 1
    a = [F(c), F(-sn), F(-c), F(sn)]
    b = [F(sn), F(c), F(-sn), F(-c)]
    return [a[i % 4] for i in range(n)], [b[i % 4] for i in range(n)]


def convolution(a, b):
    c = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c


def split(d, p, m):
    assert d % 2 == 0 and d//2 > p
    r = d//2-p
    omega = [F(j, 4*d) for j in range(1, r+1)]
    omega += [F(12*m*j) for j in range(1, p+1)]
    factors = [[w**2, 0, 1] for w in omega]

    def polynomial(skip=None):
        result = [F(1)]
        for j, factor in enumerate(factors):
            if j != skip:
                result = convolution(result, factor)
        return result

    cols = []
    l = []
    for j, w in enumerate(omega):
        # (sI-A)^(-1) b det(sI-A), with b having every odd entry 1/d.
        factor = [c/d for c in polynomial(j)]
        cols.extend(([0]+factor, [w*a for a in factor]+[0]))
        den = w*prod(y*y-w*w for i, y in enumerate(omega) if j != i)
        l.extend((0, d/den))
    return omega, cols, polynomial(), l


def choose(k, p):
    assert 1 <= p <= k
    r = 2*k+2
    d = max(4*p+4, r*(r+1)//2+3)
    d += d % 2
    H = d+1
    m = H+k+2
    while True:
        omega, cols, L, l = split(d, p, m)
        eps = 1/(64*(1+sum(abs(row[0]) for row in cols)+L[0]))
        scale = 4*(1+sum(map(abs, l)))
        size = sum(abs(v) for row in cols+[L] for v in row)
        pulse = F(factorial(d+1)*(4*(4*m)**3)**(d+1), 4**m)
        if 8*size*scale*pulse < eps*L[0]:
            break
        m += 8
    w0 = eps*L[0]
    eta = w0/(32*k*size*(H+k)**(d+1))
    assert all(isinstance(x, F) for x in (eps, eta, scale, w0, size, pulse))
    assert eps > 0 and eta > 0 and w0 <= F(1, 64)
    assert 2*k*eta*size*(H+k)**(d+1) < w0/8
    return d, H, m, omega, cols, L, l, eps, scale, eta


def exact_chain(d, omega, cols, L, l, m):
    J = sp.Matrix([[0, -1], [1, 0]])
    A = sp.diag(*(freq*J for freq in omega))
    b = sp.Matrix([F(1, d), 0]*(d//2))
    l = sp.Matrix([l])
    P = sp.Matrix(cols)
    assert l*P == sp.eye(d)[:1, :]
    assert sp.Matrix.vstack(*(l*A**j for j in range(d)))*P == sp.eye(d)
    # Coefficients in front of f through f^(d) vanish individually.
    assert sp.zeros(d, 1).row_join(P) == (A*P).row_join(sp.zeros(d, 1))+b*sp.Matrix([L])
    G = sp.diag(A, 0)
    G[:d, -1] = b
    G[-1, :d] = -b.T
    assert G+G.T == sp.zeros(d+1)

    def a(n):
        return sum(1/(n*n-w*w) for w in omega)/d**2

    table = [a(n) for n in range(1, 4*m+1)]
    assert 4 > table[0] and table[-1] > 0
    assert all(x > y for x, y in zip(table, table[1:]))

    def symbols(n):
        D = sp.I*n
        f = sp.Matrix([D**j for j in range(d+1)])
        return P*f[:-1, :], sp.Matrix([L]).dot(f)

    for n in [3, 4*m]:
        j = n-2
        Vn, ln = symbols(n)
        Vj, lj = symbols(j)
        assert Vn.dot(Vn) == -ln**2*a(n)
        assert sp.expand(Vn.dot(Vj)+ln*lj*(n*a(n)+j*a(j))/(n+j)) == 0
        # Direct division at the second-highest Laurent coefficient.
        leading = -ln**2/Vn.dot(Vn)
        second = -(2*ln*lj+2*leading*Vn.dot(Vj))/Vn.dot(Vn)
        expected = 2*leading*lj/ln*j*(a(n)-a(j))/((n+j)*a(n))
        assert leading == 1/a(n) and second == expected != 0
    return A, b, P


def pulse_contacts(d, H, k, eps, eta, P, L):
    # g has zero jets at both endpoints, and at pi/2 for the correct sign
    # by the high-order binomial agreement. Check the shifted data on them.
    def jets(c, s, left, right):
        cs, _ = trig(F(c), F(s), d+2)
        C = scaled(F(1, 2), cs)
        S = scaled(F(-1, 2), cs)
        C[0] += F(1, 2)
        S[0] += F(1, 2)
        f = [eps]+[F(0)]*d
        for group, Q in [(left, C), (right, S)]:
            for j, x in enumerate(group, 1):
                f = add(f, scaled(x*eta, power(Q, H+j)[1:]))
        X = P*sp.Matrix(f[:-1])
        w = sum(a*b for a, b in zip(L, f, strict=True))
        assert X.dot(X) < F(1, 16) and 0 < w < F(1, 8)
        return X, w

    x = [F(1, j+1) for j in range(k)]
    y = [F(1, j+2) for j in range(k)]
    assert jets(1, 0, x, y) == jets(1, 0, x, x)
    assert jets(-1, 0, y, x) == jets(-1, 0, x, x)
    assert jets(1, 0, x, y) == jets(-1, 0, y, x)
    assert jets(1, 0, y, x) != jets(1, 0, x, y)
    jets(0, 1, x, y)


def test_links(p, A, b, omega):
    d = A.rows
    J = sp.Matrix([[0, -1], [1, 0]])
    W = d+1+p*(d+3)
    z = d
    offsets = [d+1+i*(d+3) for i in range(p)]
    base = sp.diag(A, 0, *(sp.diag(A, 0, w*J) for w in omega[-p:]))
    X, Y = sp.zeros(W), sp.zeros(W)
    X[:d, z], X[z, :d] = b, -b.T
    for start in offsets:
        i, r = start+d, start+d+1
        X[start:i, i], X[i, start:i] = b, -b.T
        X[i, r], X[r, i] = 1, -1
        X[z, r] = 1

    def variation(t):
        for a, start in zip(t, offsets, strict=True):
            Y[start+d+1, z] = -a
        weights = [F(1)]*(d+1)
        for a in t:
            weights += [1/a]*(d+3)
        G = base+(X+Y)/2
        Q = sp.diag(*weights)
        assert (Q*G+G.T*Q).is_zero_matrix
        return G

    t = [F(j+3, j+2) for j in range(p)]
    G = variation(t)
    G1 = variation([F(1)]*p)
    assert (G-G1).rank() == 1
    assert set((G-G1).todok()) == {(start+d+1, z) for start in offsets}
    assert base+base.T == sp.zeros(W)
    # Use a formal linear map from (P,z,r_1,...,r_p) to all auxiliary
    # coordinates. Check the derivative columns as matrices, no time samples.
    def expected(gamma):
        read = sp.zeros(W, d+1+2*p)
        read[:d+1, :d+1] = sp.eye(d+1)
        for i, start in enumerate(offsets):
            r = start+d+1
            j = d+1+2*i
            E = d*sp.eye(d)[:, d-2*p+2*i:d-2*p+2*i+2]
            read[:d, j:j+2] = E
            read[start:r, :d+1] = -gamma[i]*sp.eye(d+1)
            read[start:r-1, j:j+2] = E
            read[r:r+2, j:j+2] = sp.eye(2)
        return read
    ref = sp.diag(A, 0, *(w*J for w in omega[-p:]))
    ref1 = ref.copy()
    ref1[:d, z], ref1[z, :d] = b/2, -b.T/2
    M = expected(t)
    assert G*M == M*ref1 and base*M == M*ref
    for i in range(p):
        change = t.copy()
        change[i] += F(1, 9)
        bad = expected(change)
        diff = G*bad-bad*ref1
        assert diff.todok() == {(offsets[i]+d+1, z): sp.Rational(1, 18)}
    print(f"{p} link(s), auxiliary order {W}, "
          "two-vertex intertwining, metric and parameter mutation checks passed")


def main():
    if not __debug__:
        raise RuntimeError("Run without optimization flags")
    for k, p in [(1, 1), (2, 2)]:
        d, H, m, omega, cols, L, l, eps, _, eta = choose(k, p)
        A, b, P = exact_chain(d, omega, cols, L, l, m)
        pulse_contacts(d, H, k, eps, eta, P, L)
        print(f"k={k}, d={d}, H={H}, m={m}, "
              f"{4*m} frequency bounds and two Laurent ratios checked")
        test_links(p, A, b, omega)


if __name__ == '__main__':
    main()

