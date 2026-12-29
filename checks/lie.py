"""Exact Lie span witnesses for small instances of the damped-plane lemma.

The optional --emit mode selects n^2 nested commutators by modular
elimination. Default mode checks the saved *unreduced* bracket words
from scratch. Both modes work entirely over a prime field at a good prime.
"""
import json
from pathlib import Path
import sys

import sympy as S

PRIME = 1000003
CERT = Path(__file__).with_name("lie-witness.json")
HALF = S.Rational(1, 2)
J = S.Matrix([[0, -1], [1, 0]])


def common(s):
    # One two-dimensional U, one auxiliary damped axis, three damped planes.
    K0 = S.diag(J, -S.eye(1))
    R = S.Matrix([[0, 0, 1], [S.Rational(1, 3), 0, 0],
                  [0, 0, 1], [0, 0, HALF],
                  [0, 0, 1], [0, 0, 0]])
    g = K0.row_join(-R.T).col_join(R.row_join(-S.eye(6)))
    H = S.Matrix([[0, 1, -s], [-1, 0, 0], [s, 0, 0]])
    dz = S.diag(*(20*i*J for i in range(1, 4)))
    h = g+S.diag(H, dz)
    assert h+h.T == g+g.T == S.diag(S.zeros(2), -2*S.eye(7))
    return g, h


def linked(t):
    # Each group has U of dimension one, E of dimension one and three planes.
    R = S.Matrix([[0, 1], [S.Rational(1, 3), 0],
                  [0, 1], [0, HALF],
                  [0, 1], [0, 0]])
    local = S.diag(0, -1).row_join(-R.T).col_join(R.row_join(-S.eye(6)))
    g = S.diag(*([local]*(1+len(t))))
    h = g.copy()
    W = S.diag(S.eye(8), *(S.eye(8)/a for a in t))
    for i in range(1+len(t)):
        q = 8*i
        h[q+2:q+8, q+2:q+8] += S.diag(*(20*(3*i+j)*J for j in range(1, 4)))
        if i:
            h[0, q], h[q, 0] = HALF, -t[i-1]*HALF
    assert g.T*W+W*g == h.T*W+W*h == -2*W*S.diag(*([S.diag(0, S.eye(7))]*(1+len(t))))
    return g, h


def pairs():
    c = common(S.Rational(2, 5))
    assert (c[1]-common(0)[1]).rank() == 2
    yield 'euclidean', c
    for p in (1, 2):
        m = linked([S.Rational(j+2, j+1) for j in range(1, p+1)])
        diff = m[1]-linked([S.Integer(1)]*p)[1]
        assert diff.rank() == 1 and set(diff.todok()) == {(8*j, 0) for j in range(1, p+1)}
        yield 'linked'+str(p), m


def modular(mat):
    def reduce(x):
        num, den = S.fraction(x)
        return (int(num)*pow(int(den), -1, PRIME)) % PRIME
    return [reduce(x) for x in mat]


def bracket_sparse(a, b, n):
    out = [0]*(n*n)
    for ij, coeff in enumerate(a):
        if coeff:
            i, j = divmod(ij, n)
            for k in range(n):
                out[i*n+k] += coeff*b[j*n+k]
                out[k*n+j] -= coeff*b[k*n+i]
    return [x % PRIME for x in out]


def select(mats):
    n = mats[0].rows
    gens = [modular(A) for A in mats]
    queue = [(str(i), g) for i, g in enumerate(gens)]
    basis, words = {}, []
    for word, raw in queue:
        v = raw[:]
        while any(v):
            j = next(i for i, a in enumerate(v) if a)
            if j in basis:
                c = v[j]
                v = [(x-c*y) % PRIME for x, y in zip(v, basis[j], strict=True)]
                continue
            scalar = pow(v[j], -1, PRIME)
            basis[j] = [(scalar*x) % PRIME for x in v]
            words.append(word)
            if len(words) == n*n:
                return words
            # Each word prefixes a generator to a previously accepted word.
            for i, g in enumerate(gens):
                queue.append((str(i)+word, bracket_sparse(g, raw, n)))
            break
    raise AssertionError("Lie span smaller than the full matrix algebra")


def replay(mats, words):
    # Recompute raw commutators using matrix multiplication, without using
    # the search queue, its pivots, or its reduced vectors. Verify the
    # determinant by elimination down columns of the full word matrix.
    n = mats[0].rows
    N = n*n
    assert len(words) == len(set(words)) == N
    A = [S.Matrix(n, n, modular(x)) for x in mats]
    raw = {}
    for word in words:
        assert word and set(word) <= {'0', '1'}
        g = A[int(word[0])]
        if len(word) == 1:
            raw[word] = g
        else:
            z = raw[word[1:]]
            raw[word] = (g*z-z*g).applyfunc(lambda x: x % PRIME)
    rows = [list(map(int, raw[w])) for w in words]
    det = 1
    for i in range(N):
        k = next((j for j in range(i, N) if rows[j][i]), None)
        assert k is not None
        if i != k:
            rows[i], rows[k] = rows[k], rows[i]
            det = -det
        det = det*rows[i][i] % PRIME
        inv = pow(rows[i][i], -1, PRIME)
        for j in range(i+1, N):
            if rows[j][i]:
                scale = rows[j][i]*inv % PRIME
                rows[j][i:] = [(v-scale*w) % PRIME
                               for v, w in zip(rows[j][i:], rows[i][i:], strict=True)]
    assert det != 0
    return det


def main():
    if not __debug__:
        raise RuntimeError("Run without optimization flags")
    assert all(PRIME % j for j in range(2, 1001)) and PRIME < 1001**2
    if sys.argv[1:] == ['--emit']:
        selected = {key: select(mats) for key, mats in pairs()}
        CERT.write_text(json.dumps(selected, indent=1, sort_keys=True)+'\n')
    elif sys.argv[1:]:
        raise SystemExit("Expected --emit or no arguments")
    data = json.loads(CERT.read_text())
    assert set(data) == {key for key, _ in pairs()}
    for key, mats in pairs():
        words = data[key]
        det = replay(mats, words)
        print(f"{key}, order {mats[0].rows}, {len(words)} independent words, "
              f"maximum length {max(map(len, words))}, determinant {det} mod {PRIME}.")


if __name__ == '__main__':
    main()
