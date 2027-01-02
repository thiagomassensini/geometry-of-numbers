"""Linear storage in scalar slots. No dense arrays in setup or application."""

import sys
from pathlib import Path
from flint import arb

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "c3-residual-flow"))
import flow as f

if not __debug__ or f.N != 32:
    raise RuntimeError("Use python script.py moments.txt 32")


def dot(a, b):
    return sum((x * y for x, y in zip(a, b)), arb(0))


def nextrow(p, prev, a, b):
    t = [arb(0)] + p
    for i, x in enumerate(p):
        t[i] -= a * x
    for i, x in enumerate(prev):
        t[i] -= b * x
    return t


def generate(h):
    # Same midpoint operation order as #356. Retain only recurrence data.
    n = (len(h) + 1) // 2
    h = [x.mid() for x in h]
    prev = []
    p = [arb(1)]
    last = None
    for j in range(n):
        sq = [arb(0)] * (2 * j + 1)
        for i, x in enumerate(p):
            for k, y in enumerate(p):
                sq[i + k] += x * y
        d = dot(sq, h).mid()
        assert d > 0
        a = (dot(sq, h[1:]).mid() / d).mid() if j < n - 1 else arb(0)
        b = (d / last).mid() if j else arb(0)
        yield a, b, d.sqrt()
        prev, p, last = p, [x.mid() for x in nextrow(p, prev, a, b)], d


def fixed(x, scale):
    # Round exact dyadic midpoint to nearest decimal, ties to even.
    v, e = x.mid().man_exp()
    v = int(v) * scale
    e = int(e)
    if e >= 0:
        return arb(v << e) / scale
    q, r = divmod(v, 1 << (-e))
    half = 1 << (-e - 1)
    return arb(q + int(r > half or (r == half and q % 2))) / scale


def rows(ref, digits):
    scale = 10**digits
    p = [arb(1)]
    prev = []
    for a, b, d in ref:
        v = [fixed(x / d, scale) for x in p]
        assert not v[-1].contains(0)
        yield v
        prev, p = p, [x.mid() for x in nextrow(p, prev, a, b)]


def hankel(h, p, n):
    return [dot(h[i : i + len(p)], p) for i in range(n)]


class Action:
    def __init__(self, h, n, m, digits):
        self.h = h[: 2 * n - 1]
        self.n = n
        self.m = m
        self.digits = digits
        self.ref = list(generate(self.h))
        # True interval monic recurrence for the eliminated span only.
        from itertools import islice

        self.orth = list(islice(f.recurrence(self.h, 0), m))

    def basis(self):
        for i, v in enumerate(rows(self.ref, self.digits)):
            if i >= self.m:
                yield v

    def project(self, z):
        # Riesz representative on lower-degree monomials, reconstructed
        # from the unrounded completed recurrence. Rounding those rows
        # as in the trial basis would invalidate the Schur correction.
        v = [arb(0)] * self.m
        p = [arb(1)]
        prev = []
        cost = arb(0)
        for d, a, b in self.orth:
            t = dot(p, z)
            cost += t * t / d
            coeff = t / d
            for i, x in enumerate(p):
                v[i] += x * coeff
            prev, p = p, nextrow(p, prev, a, b)
        if self.m:
            z = [x - y for x, y in zip(z, hankel(self.h, v, self.n))]
        return [dot(row, z) for row in self.basis()], cost

    def residual(self, h, t, p, c):
        a = hankel(h, p, self.n)
        b = hankel(t, p, self.n)
        # Synthesize before either projection or the quadratic readout.
        e, cost = self.project([x + y for x, y in zip(a, b)])
        return e, c - cost

    def apply(self, d):
        assert len(d) == self.n - self.m
        p = [arb(0)] * self.n
        for x, v in zip(d, self.basis()):
            for i, y in enumerate(v):
                p[i] += x * y
        return self.project(hankel(self.h, p, self.n))[0]

    def margins(self):
        D = []
        W = []
        # Stream one column at a time. Symmetry of the exact form suffices.
        for i, v in enumerate(self.basis()):
            col, _ = self.project(hankel(self.h, v, self.n))
            D.append(col[i])
            W.append(
                (
                    col[i] - sum(x.abs_upper() for j, x in enumerate(col) if j != i)
                ).lower()
            )
        assert all(x > 0 for x in W)
        return D, W
