"""Direct leading Hurwitz minors, before any Green normalization beyond the seed."""

import csv, sys
from pathlib import Path
from flint import ctx, arb, arb_series

sys.path.insert(
    0, str(Path(__file__).resolve().parent.parent / "c3-green-source-displacement")
)
from source import material, transport, seeds

if not __debug__:
    raise RuntimeError("assertions required")
N = 64
ctx.prec = 8500
ctx.cap = 2 * N + 1


def minors(a, b, stressed=False):
    mat = [
        [
            (b if i % 2 == 0 else a)[j - i // 2] if j >= i // 2 else arb(0)
            for j in range(N)
        ]
        for i in range(N)
    ]
    out = [arb(1)]
    for j in range(N):
        d = mat[j][j]
        assert d < 0 if stressed and j == N - 1 else d > 0, (j, d.str(7))
        out.append(out[-1] * d)
        for i in range(j + 1, N):
            if mat[i][j].is_zero():
                continue
            q = mat[i][j] / d
            for k in range(j + 1, N):
                mat[i][k] -= q * mat[j][k]
    return out


def normalized(H, T):
    ha, hb = seeds(H, N)
    ta, tb = seeds(T, N)
    a = [(-1) ** i * (x + y) / (ha[0] + ta[0]) for i, (x, y) in enumerate(zip(ha, ta))]
    b = [(-1) ** i * (x + y) / (hb[0] + tb[0]) for i, (x, y) in enumerate(zip(hb, tb))]
    assert all(x > 0 for x in a + b)
    assert all(b[i].overlaps((i + 1) * a[i + 1] / a[1]) for i in range(N))
    return a, b


def test(M, w):
    H, T = material(M)
    a, b = normalized(H, T)
    D = minors(a, b)
    W, K = transport(H, T)
    values = []
    for n in range(2, N + 1):
        gap = D[n] / D[n - 2]
        assert gap.overlaps(W[n][0] / W[1][0])
        delta = gap / b[n - 1]
        assert delta > 0

        values.append(gap)
        w.writerow([M, n, D[n].str(14), gap.str(14), delta.str(14), K[n - 1].str(14)])
    print(M, "minimum bits", min(x.rel_accuracy_bits() for x in values), flush=True)
    # Synthetic perturbation of the last available characteristic coefficient.
    # Not asserted to be attainable by a C3 source.
    change = arb(1) / 10**28
    A = a.copy()
    B = b.copy()
    A[N] *= 1 + change
    B[N - 1] *= 1 + change
    assert B[-1].overlaps(N * A[-1] / A[1])
    for seq in (a, b, A, B):
        assert all(x > 0 for x in seq)
        assert all(y * y > x * z for x, y, z in zip(seq, seq[1:], seq[2:]))
    assert all(A[j] > B[j] for j in range(1, N))
    assert all(A[j] * B[j + 1] < A[j + 1] * B[j] for j in range(N - 1))
    assert delta < change
    pert = minors(A, B, True)
    assert all(x.overlaps(y) for x, y in zip(D[:-1], pert[:-1]))
    assert pert[-1].overlaps(D[-1] - change * b[-1] * D[-3])
    print(M, "perturbed gap", (pert[-1] / pert[-3]).str(15), flush=True)
    return values


with open("margins.csv", "w") as fp:
    w = csv.writer(fp, lineterminator="\n")
    w.writerow(["cutoff", "n", "minor", "gap", "relative_gap", "anchor"])
    x = test(1200, w)
    y = test(512, w)
    assert all(a.overlaps(b) for a, b in zip(x, y))
