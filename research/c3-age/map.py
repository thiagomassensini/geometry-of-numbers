"""Measure crossed costs in fixed trial coordinates. Run without -O."""

from pathlib import Path
import csv, sys
from flint import arb, arb_mat, ctx
from prefix import prefix, reserve

ctx.prec = 8500
if not __debug__:
    raise RuntimeError("Run without -O")
h = [arb(line.strip()) for line in Path(sys.argv[1]).read_text().splitlines()]
assert len(h) == 208
s = int(sys.argv[2])
digits = int(sys.argv[3])
tag = "HK"[s] + str(digits)


def ar(x):
    return arb(x.numerator) / x.denominator


def fixed(x):
    if not digits:
        return x.mid()
    b, e = x.mid().man_exp()
    from fractions import Fraction

    scale = 10**digits
    return arb(round(Fraction(int(b)) * Fraction(2) ** int(e) * scale)) / scale


def basis():
    initial = [[ar(x) for x in p] for p in prefix(s)]
    mid = [x.mid() for x in h]
    p = [arb(1)]
    prev = []
    last = None
    for r in range(104):
        sq = [arb(0)] * (2 * r + 1)
        for i, x in enumerate(p):
            for j, y in enumerate(p):
                sq[i + j] += x * y

        def energy(k):
            return sum(x * mid[k + i] for i, x in enumerate(sq)).mid()

        d = energy(s)
        assert d > 0, r
        if r < 10:
            yield initial[r]
        else:
            norm = d.sqrt()
            yield [fixed(x / norm) for x in p]
        if r == 103:
            break
        alpha = (energy(s + 1) / d).mid()
        beta = (d / last).mid() if r else arb(0)
        q = [arb(0)] + p
        for i, x in enumerate(p):
            q[i] -= alpha * x
        for i, x in enumerate(prev):
            q[i] -= beta * x
        prev, p, last = p, [x.mid() for x in q], d


B = arb_mat([row + [0] * (104 - len(row)) for row in basis()])
print(tag, "basis", flush=True)
assert all(B[i, i] > 0 or B[i, i] < 0 for i in range(104))
G = (
    B
    * arb_mat([[h[i + j + s] for i in range(104)] for j in range(104)])
    * B.transpose()
)
print(tag, "gram", flush=True)
W, m, w8 = reserve(s)
m = ar(m)


def row(i, n):
    return (G[i, i] - m - sum(abs(G[i, j]) for j in range(n) if j != i)).lower()


def fmt(x):
    return x.str(14)


with open(tag + ".csv", "w") as f, open(tag + "-steps.csv", "w") as t:
    pairs = csv.writer(f, lineterminator="\n")
    steps = csv.writer(t, lineterminator="\n")
    pairs.writerow(["i", "n", "age", "w", "C", "cross", "cost"])
    steps.writerow(["n", "gamma", "edge2", "edge3", "peak_i", "max_age_bound"])
    envelope = {}
    for n in range(1, 104):
        if n < 8:
            w = [row(i, n) for i in range(n)]
        if n in (8, 9):
            w = list(map(ar, w8 if n == 8 else W))
            assert all(row(i, n) > w[i] for i in range(n))
        C = G[n, n] - m
        assert C > 0 and all(x > 0 for x in w), n
        g = [G[i, n] * G[i, n] / (w[i] * C) for i in range(n)]
        gamma = sum(g)
        assert gamma.is_finite()
        peak = max(range(n), key=lambda i: g[i].abs_upper())
        resolved = all(g[peak] > g[i] for i in range(n) if i != peak)
        assert gamma.abs_upper() < arb(3) / 40, (n, gamma.str(6))
        for i, x in enumerate(g):
            pairs.writerow(
                [i + 1, n + 1, n - i, fmt(w[i]), fmt(C), fmt(G[i, n]), fmt(x)]
            )
            envelope[n - i] = max(envelope.get(n - i, arb(0)), x.abs_upper())

        def share(k):
            return fmt(sum(g[-k:]) / gamma) if gamma > 0 else "unresolved"

        steps.writerow(
            [
                n + 1,
                fmt(gamma),
                share(2),
                share(3),
                peak + 1 if resolved else "unresolved",
                fmt(sum(envelope.values())),
            ]
        )
        if n >= 9:
            q = [
                min(
                    arb(1) / 2,
                    (
                        x.abs_upper() * 4 * (i + 1) * (i + 2) + arb(2) ** (-n - 10)
                    ).upper(),
                )
                for i, x in enumerate(g)
            ]
            assert sum(x.abs_upper() / z for x, z in zip(g, q)) < arb(2) / 5
            w = [((1 - z) * v).lower() for v, z in zip(w, q)] + [(C * 3 / 5).lower()]
    assert sum(envelope.values()) < arb(3) / 40
    with open(tag + "-ages.csv", "w") as af:
        print("age,max_cost_upper", file=af)
        for k, v in sorted(envelope.items()):
            print(k, fmt(v), sep=",", file=af)
    print(tag, "envelope", fmt(sum(envelope.values())))
