"""Exact rational interval certificate for the dimension-4 strictly-full minimum
and small-star excess-two bounds.

Verifies the scalar constants, the small-star inequalities (N = 2..7, 1 <= b < N),
and the four multidimensional scalar inequalities reducing mu_sf(4) = g(4) = log(16/5)
(Companion Paper I, Section 4).

Usage:
    python3 scripts/verify_dim4_bounds.py

Run with Python 3, without -O (assertions must be enabled). Uses only the
Python standard library (`fractions.Fraction` exact rational arithmetic).
Each interval routine returns True only when the entire closed box is certified.
All decimal string literals below represent exact rational numbers.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product


@lru_cache(None)
def lower(z):
    """Taylor polynomial of exp(z) of order 24 at zero (lower bound for z >= 0)."""
    assert z >= 0
    t = F(1)
    for i in range(24, 0, -1):
        t = 1 + z * t / i
    return t


def upper(z):
    """Upper bound for exp(z) on [0, 4] via a geometric majorant for the Taylor tail."""
    assert 0 <= z <= 4
    return lower(z) + F(1, 10**8)


A = F('1.0778')
B = F('.988')
T = [F('1.5686'), F('2.1981')]
C = F('.6976')
D = F('.4315')
W = F('7.15542')


def two(a, b, h):
    """Lower-left corner (a, b), side h. Checks the first three scalar inequalities."""
    p, q = a + h, b + h
    if 2 * a + b >= 4:
        return True
    d = D - p / 2
    e = C - (2 * p + q) / 3
    f = min(d, F('.30') - (p - b) / 3)
    m = min(lower(b) - 1, lower(b) * max(0, d))
    t = upper((p + 2 * q) / 3)
    u = lower(a + b)
    return (
        u + max(m, e) > T[0] * t
        and u + 1 + max(m, f) > T[1] * t
        and u + lower(b) * max(0, d) > A + B * (p + 2 * q)
    )


def three(a, b, c, h):
    """Lower corner (a, b, c), side h. Checks the fourth scalar inequality."""
    p, q = a + h, b + h
    V = a + 2 * b + 3 * c
    if V >= F('.7'):
        return True
    e = C - (2 * p + q) / 3
    f = min(D - p / 2, F('.30') - (p - b) / 3)
    g = min(e, f + c, F('.22') + (-p + 2 * b + 5 * c) / 4)
    return (
        lower(a + b + c) + max(lower(b + c) + lower(c) - 2, g)
        > A + B * (V + 6 * h)
    )


def check(fn, n, box, maxdepth):
    """Cover the cube [0, box]^n by recursive bisection along every axis."""
    stack = [([F(0)] * n, F(box), 0)]
    count = depth = 0
    while stack:
        x, h, k = stack.pop()
        count += 1
        depth = max(k, depth)
        if fn(*x, h):
            continue
        if k >= maxdepth:
            raise ValueError((x, h))
        h /= 2
        for y in product([0, h], repeat=n):
            stack.append(([u + v for u, v in zip(x, y)], h, k + 1))
    return count, depth


def log_lower(x):
    """Truncated power series for log(x) = 2 atanh((x - 1)/(x + 1)), lower bound for x >= 1."""
    assert x >= 1
    z = (x - 1) / (x + 1)
    return 2 * sum(z**i / i for i in range(1, 22, 2))


def check_constants():
    """Elementary rational estimates used for reduction to the interval boxes."""
    from math import factorial
    assert F(4**25, factorial(25)) * F(26, 22) < F(1, 10**8)
    for r, target in [(2, D), (3, C)]:
        assert F(r + 1, r) * log_lower(F(r**r, (r + 1) ** (r - 1))) > target
    for n in range(2):
        z = (A + n) / (3 * B) - 1
        assert z < 0 and 3 * B / lower(-z) < T[n]
    assert lower(F(4, 3)) > max(T)
    assert lower(F(2)) > A + 4 * B
    assert 1 + F(7, 10) + F(7, 10) ** 2 / 6 > A + B * F(7, 10)
    assert W**2 > 16 * F(16, 5)
    # z times the derivative of 3 z^4 - W z^3 + 2 + 2 A + 12 B log z.
    def derivative(z):
        return 12 * z**4 - 3 * W * z**3 + 12 * B
    l, u = F('1.490452'), F('1.490453')
    assert derivative(1) > 0 > derivative(F(5, 4))
    assert derivative(l) < 0 < derivative(u)
    assert 5 + 2 * A > W
    assert 3 * l**4 + 2 + 2 * A + 12 * B * log_lower(l) > W * u**3


def check_stars():
    """Check g(N - 1) + H_min / 2 >= g(N + b - 1) by exponentiating by 2 N."""
    def exp2g(d):
        return F((d + 1) ** 2) * F(d, d + 1) ** d
    for N in range(2, 8):
        for b in range(1, N):
            assert exp2g(N - 1) ** N * F(N**N, (N - b) ** (N - b)) >= exp2g(N + b - 1) ** N


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    check_constants()
    check_stars()
    print('Scalar constants and small-star cases passed')
    for fn, n, box, maxdepth in [(two, 2, 4, 15), (three, 3, 1, 10)]:
        print(fn.__name__, check(fn, n, box, maxdepth), '(boxes, maximum depth)')
