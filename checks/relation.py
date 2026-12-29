"""Exact finite tests for the mirrored graph and comparison registers.

The small program prints the same tuple repeatedly, with four affine
updates and one comparison. Traces include arbitrary incoming stack tails,
the whole history, and calls interrupting a batch of binary updates.
"""
from fractions import Fraction as F
from typing import NamedTuple

BASE = 128
UNIT, MARK = 5, 11
Q = 5
LEFT, RIGHT, HIST, RET, X, Y = 2, 3, 4, 5, 6, 7
AL, BR = 6, 9


class Point(NamedTuple):
    phase: str
    i: int
    q: int
    regs: tuple


def push(u, a):
    return (u+a)/BASE


def top(u, a):
    return 0 <= BASE*u-a <= 1


def pop(u, a):
    assert top(u, a)
    return BASE*u-a


def label(i, q, sign):
    a = 3+3*(i*Q+q)
    return a if sign == '+' else BASE-1-a


def branch(q, z, x, y):
    if q < 4:
        return 20+3*q
    if z <= x:
        return 32
    if z >= y:
        return 35
    return None


def move(r, i, q, z):
    b = branch(q, z, r[X], r[Y])
    if b is None:
        raise ValueError("blocked")
    t = list(r)
    t[i] = pop(r[i], UNIT)
    t[1-i] = push(r[1-i], UNIT)
    # The toy tape writes a symbol to the left and retains a blank right top.
    t[LEFT] = push(r[LEFT], 44+3*q)
    assert top(r[RIGHT], MARK)
    t[HIST] = push(r[HIST], b)
    if q < 4:
        t[X] = (r[X]+((AL >> q) & 1))/2
        t[Y] = (r[Y]+((BR >> q) & 1))/2
    return tuple(t)


def undo(r, i, q, z):
    t = list(r)
    t[i] = push(r[i], UNIT)
    t[1-i] = pop(r[1-i], UNIT)
    t[LEFT] = pop(r[LEFT], 44+3*q)
    if q < 4:
        t[X] = 2*r[X]-((AL >> q) & 1)
        t[Y] = 2*r[Y]-((BR >> q) & 1)
    t[HIST] = pop(r[HIST], branch(q, z, t[X], t[Y]))
    assert move(tuple(t), i, q, z) == r
    return tuple(t)


def init(r, i):
    t = list(r)
    t[i] = pop(r[i], UNIT)
    for h in [1-i, LEFT, RIGHT, HIST]:
        t[h] = push(r[h], MARK)
    return tuple(t)


def ret_update(r, i, q, sign, pushing):
    t = list(r)
    t[RET] = (push if pushing else pop)(r[RET], label(i, q, sign))
    return tuple(t)


def mirror(point):
    phase, i, q, r = point
    swap = {'E': 'X', 'L': 'D', 'P': 'B', 'X': 'E', 'D': 'L', 'B': 'P'}
    t = list(r)
    t[RET] = 1-r[RET]
    return Point(swap[phase], i, q, tuple(t))


def legal(a, b, z):
    # Direct guards for the nine lines. B denotes the barred state P.
    h, i, q, r = a
    k, j, p, t = b
    if any(v < 0 or v > 1 for v in t):
        return False
    if h+k == 'EL':
        return i == j and p == 0 and init(r, i) == t
    if h+k == 'LD':
        return i == j and p == q and r == t and top(r[i], MARK)
    if h+k == 'LP':
        return i == j and p == (q+1) % Q and move(r, i, q, z) == t
    if h+k in ('PE', 'DE'):
        sign = '+' if h == 'P' else '-'
        return (i+j == 1 and top(r[j], UNIT) and
                t == ret_update(r, i, q, sign, True))
    if h+k in ('XL', 'XB'):
        sign = '+' if k == 'L' else '-'
        return (i+j == 1 and top(r[i], UNIT) and
                t == ret_update(r, j, p, sign, False))
    if h+k == 'BD':
        return i == j and q == (p+1) % Q and move(t, i, p, z) == r
    if h+k == 'DX':
        return i == j and q == 0 and init(t, i) == r
    return False


def body(path, n, z):
    a = path[-1]
    assert a.phase == 'E' and n > 0
    i, start = a.i, a.regs
    r = init(start, i)
    q = 0
    path.append(Point('L', i, q, r))

    def call(r, q, sign, length):
        pushed = ret_update(r, i, q, sign, True)
        path.append(Point('E', 1-i, 0, pushed))
        body(path, length, z)
        actual = ret_update(path[-1].regs, i, q, sign, False)
        path.append(Point('L' if sign == '+' else 'B', i, q, actual))
        assert actual == r
        return actual

    for j in range(1, n):
        r = move(r, i, q, z)
        q = (q+1) % Q
        path.append(Point('P', i, q, r))
        r = call(r, q, '+', j)
    assert top(r[i], MARK)
    path.append(Point('D', i, q, r))
    for j in range(n-1, 0, -1):
        r = call(r, q, '-', j)
        q = (q-1) % Q
        r = undo(r, i, q, z)
        path.append(Point('D', i, q, r))
    t = list(r)
    t[i] = push(r[i], UNIT)
    for h in [1-i, LEFT, RIGHT, HIST]:
        t[h] = pop(r[h], MARK)
    path.append(Point('X', i, 0, tuple(t)))
    assert tuple(t) == start


def first(n, tail):
    registers = [tail, F(1, 63), F(1, 13), F(2, 11), F(7, 8),
                 1-tail, tail, 1-tail]
    r = push(tail, MARK)
    for _ in range(n):
        r = push(r, UNIT)
    registers[0] = r
    return Point('E', 0, 0, tuple(registers))


def main():
    if not __debug__:
        raise RuntimeError("Run without optimization flags")
    for e in range(50):
        a, b = F(1, 2**(e+1)), F(3, 2**(e+2))
        assert 0 < b/2 < a < (a+b)/2 < b < 1
        assert ((a+b)/2-a)/(b-a) == F(1, 2)
    # All four extremal incoming corners, including both ends of every digit.
    for x in (F(0), F(1)):
        for y in (F(0), F(1)):
            u, v = x, y
            for j in range(4):
                u = (u+((AL >> j) & 1))/2
                v = (v+((BR >> j) & 1))/2
            assert u == (AL+x)/16 and v == (BR+y)/16
            assert branch(4, F(1, 2), u, v) is None
            assert branch(4, u, u, v) and branch(4, v, u, v)
    edges = complete = blocked = 0
    rows = set()
    for z in (F(1, 3), F(2, 3), F(1, 2)):
        for tail in (F(0), F(1), F(7, 19)):
            for n in range(1, 8):
                path = [first(n, tail)]
                try:
                    body(path, n, z)
                except ValueError as exc:
                    assert str(exc) == 'blocked' and z == F(1, 2) and n > 5
                    assert path[-1].phase == 'L' and path[-1].q == 4
                    blocked += 1
                else:
                    assert n <= 5 or z != F(1, 2)
                    assert path[0].regs == path[-1].regs
                    complete += 1
                for a, b in zip(path, path[1:]):
                    assert legal(a, b, z) and legal(mirror(b), mirror(a), z)
                    assert mirror(mirror(a)) == a
                    rows.add(a.phase+b.phase)
                    edges += 1
    assert rows == {'EL', 'LD', 'LP', 'PE', 'XL', 'DE', 'XB', 'BD', 'DX'}
    u, v = F(1), F(0)
    for _ in range(128):
        u, v = (3*u-4*v)/5, (4*u+3*v)/5
        assert u*u+v*v == 1 and (u, v) != (1, 0)
    print(f"Comparison traces: {complete} completed, {blocked} blocked, "
          f"{edges} transitions and all their reversals, all nine rules.")
    print("50 slabs, closed guard endpoints, 4 binary corners and 128 rotations passed.")


if __name__ == '__main__':
    main()
