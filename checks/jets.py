"""Independent checks of the arc polynomials, data ranks and invariant rows.

All jets here store ordinary Taylor coefficients. The derivative-list routine
in pulses.py is not used to compute any of the series below.
"""
from fractions import Fraction as F
from math import comb, factorial
from itertools import product

import sympy as sp

from pulses import choose


def conv(a, b):
    n = len(a)
    return [sum(a[j]*b[i-j] for j in range(i+1)) for i in range(n)]


def power(a, n):
    r = [F(1)]+[F(0)]*(len(a)-1)
    while n:
        if n % 2:
            r = conv(r, a)
        n //= 2
        if n:
            a = conv(a, a)
    return r


def circle(c, w, d, complex_chart=False):
    # In the non-real chart use w_here = i*sin(theta), t_here = i*theta.
    # Then the two derivative equations are c' = w_here and w_here' = c.
    assert c*c+(-1 if complex_chart else 1)*w*w == 1
    a, b = [F(c)], [F(w)]
    for j in range(1, d+2):
        a.append((b[-1] if complex_chart else -b[-1])/j)
        b.append(a[-2]/j)
    return a, b


def jet_prime(a):
    return [x*factorial(i) for i, x in enumerate(a) if i]


def data(cosine, k, H):
    u = [x/2 for x in cosine]
    u[0] += F(1, 2)
    v = [-x for x in u]
    v[0] += 1
    return [jet_prime(power(b, H+j)) for b in [u, v] for j in range(1, k+1)]


def half_binomial(m):
    row = [F(1)]
    for j in range(1, m+1):
        row.append(row[-1]*(F(3, 2)-j)/j)
    return row


def correct_arc(d, H, m, k, eps, scale, eta, P, poly):
    # Direct evaluation of the truncated polynomial at a rational
    # interior point. Separate powers of sin^2, without a norm estimate.
    cosine, sine = circle(F(3, 5), F(4, 5), d)
    x = conv(sine, sine)
    y = x.copy()
    y[0] -= 1
    terms = half_binomial(m)
    series = [F(0)]*(d+2)
    for term in reversed(terms):
        series = conv(series, y)
        series[0] += term
    even = jet_prime(conv(power(x, m), series))
    odd = jet_prime(power(sine, 2*m+1))
    B = data(cosine, k, H)
    tested = 0
    for corner in product((-1, 1), repeat=2*k):
        data_sum = [eta*sum(a*b for a, b in zip(corner, row, strict=True))
                    for row in zip(*B, strict=True)]
        f = [scale*(u-v)+a for u, v, a in zip(even, odd, data_sum, strict=True)]
        f[0] += eps
        X = [sum(a*b for a, b in zip(row, f[:-1], strict=True)) for row in P]
        w = sum(a*b for a, b in zip(poly, f, strict=True))
        norm2 = sum(a*a for a in X)
        assert norm2 < F(1, 16)
        assert w > 0 and 4*w*w < 1-norm2
        tested += 1
    # Squared height of the derivative at cos(theta) = 1/sqrt(2m+1).
    assert (2*m+1)*F(2*m, 2*m+1)**(2*m) > 1
    return tested


def leading_coefficients(m):
    # Top Laurent coefficients of sum_j (-1)^j C(1/2,j) sin^(2m) cos^(2j).
    # The derivative multiplies by i*(4m-r), r = 0,1,2.
    coef = half_binomial(m)

    def at(r):
        if r % 2:
            return 0
        k = r//2
        result = F(0)
        for j in range(m-k, m+1):
            t = k-(m-j)
            factor = sum((-1)**h*comb(2*m, h)*comb(2*j, t-h) for h in range(t+1))
            result += (-1)**(j+m)*coef[j]*factor / (2**(2*m+2*j))
        return result

    assert at(0) == coef[m] / (2**(4*m)) != 0
    assert at(1) == 0
    assert at(2) == -coef[m-1] / (2**(4*m-2)) != 0
    ratio = at(2)*(4*m-2)/(at(0)*4*m)
    assert ratio != 0
    # The conjugate clock maps chi=2 to 1/2. The linearized ratio
    # includes (N-2)/N. Both must disagree with the reference value.
    assert ratio / 4 != 4*ratio
    assert ratio * F(4*m-2, 4*m) != ratio


def minor_checks(d, H, m, k):
    assert H+k < 2*m+1 < 4*m-2
    # Fourier coefficients of U^n and V^n at positive frequencies.
    # The derivative adds a common nonzero row factor.
    data_hat = sp.Matrix(H+k, 2*k, lambda r, c:
        (-1 if c >= k and (r+1) % 2 else 1) *
        comb(2*(H+c % k+1), H+c % k+1+(r+1)))
    cols = data_hat[::-1, :].T.rref()[1]
    leaders = [H+k-j for j in cols]+[4*m]
    assert len(set(leaders)) == 2*k+1
    for sign in (1, -1):
        wedge = sp.Matrix(2*k+1, 2*k+1, lambda j, q: (sign*leaders[q])**j)
        assert wedge.det() != 0

    for side in (1, -1):
        c, w = circle(side, 0, d)
        mat = sp.Matrix(data(c, k, H)).T
        assert mat[:d, :].rank() == k
        assert (mat[:, k:] if side == 1 else mat[:, :k]).is_zero_matrix
        assert not any(jet_prime(power(w, 2*m+1)))
        assert not any(jet_prime(power(w, 2*m)))
    # Row coordinates ell A^j use the same derivatives as the jet above.
    # In the complex chart multiplying rows and O' by nonzero constants
    # removes the powers of i without changing any tested rank.
    tested = 0
    for c, w, complex_chart in [(0, 1, False), (F(3, 5), F(4, 5), False),
                                (F(5, 4), F(3, 4), True)]:
        cosine, sine = circle(c, w, d, complex_chart)
        base = data(cosine, k, H)
        bswap = data([-v for v in cosine], k, H)
        assert base[k:]+base[:k] == bswap
        # Scale the odd column by w^(-2m-1), uniformly in its jet entries.
        o = jet_prime(power([t/w for t in sine], 2*m+1))
        aug = sp.Matrix(base+[o]).T[:d-1, :]
        swapped = sp.Matrix(bswap+[[-v for v in o]]).T[:d-1, :]
        pivots = aug.T.rref()[1]
        assert len(pivots) == 2*k+1
        a = aug.extract(pivots, list(range(2*k+1)))
        b = swapped.extract(pivots, list(range(2*k+1)))
        delta = a.det()
        assert b.det() == (-1)**(k+1)*delta != 0
        values = [sp.Rational(1, 3+j) for j in range(k)]
        rhs = a*sp.Matrix(values+values+[-1])
        for matrix in (a, b):
            det = matrix.det()
            numerators = matrix.adjugate()*rhs
            assert numerators[-1] == (-det if matrix is a else det)
            for j in range(k):
                assert det*(numerators[j]+numerators[j+k])/2 == delta**2*values[j]
        tested += 1
    return leaders, tested


def main():
    if not __debug__:
        raise RuntimeError("Run without optimization flags")
    for k in (1, 2):
        d, H, m, _, P, L, _, eps, scale, eta = choose(k, k)
        leading_coefficients(m)
        leaders, tested = minor_checks(d, H, m, k)
        count = correct_arc(d, H, m, k, eps, scale, eta, P, L)
        print(f"k={k}, leading frequencies {leaders}, both contacts,"
              f" {tested} real/complex charts, {count} data corners at (3/5,4/5) passed")


if __name__ == "__main__":
    main()
