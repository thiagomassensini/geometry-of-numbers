"""Residual readout in the completed monic recurrence, endpoint only."""

import sys, csv, hashlib
from pathlib import Path
from fractions import Fraction
from flint import arb, arb_mat, arb_series, ctx

root = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(root / "c3-age"))
from rebuild import head_and_factor, material_coefficients, material_tail

if not __debug__:
    raise RuntimeError("run without -O")
assert len(sys.argv) == 2 or (len(sys.argv) == 3 and sys.argv[2] == "32")
ctx.prec = 2200 if len(sys.argv) == 2 else 3600
N = 24 if len(sys.argv) == 2 else 32
ctx.cap = 4 * N + 1
path = Path(sys.argv[1])
assert (
    hashlib.sha256(path.read_bytes()).hexdigest()
    == "1f9ce638af931148acc9b948c0cec2317bb109a3281d1f73f71c3d515eb5450d"
)
full = [arb(x) for x in path.read_text().splitlines()][: 2 * N]
z = arb_series([0, 1])

# Frozen reference and independent LDL control from #354.


def getmom(q):
    return [(-1) ** (k + 1) * q[2 * k + 1] for k in range(2 * N)]


def polar(H, T, l):
    # Four numerator and denominator terms; the quotient is read AFTER
    # synthesizing the source. These are product channels, not a claimed
    # identification with the native TFVD Bezout channels.
    a, b = H, T * l
    A, B = a.derivative(), b.derivative()
    num = (A * a + A * b) + (B * a + B * b)
    den = (a * a + a * b) + (b * a + b * b)
    assert den[0] > 0
    return -num / (2 * den)


def matrix(h, s, n):
    return arb_mat([[h[i + j + s] for j in range(n)] for i in range(n)])


def gram(B, h, s):
    return B * matrix(h, s, B.ncols()) * B.transpose()


def fixed(x, digits):
    if digits == 0:
        return x.mid()
    b, e = x.mid().man_exp()
    scale = 10**digits
    return arb(round(Fraction(int(b)) * Fraction(2) ** int(e) * scale)) / scale


def head_basis(h, s, count=None):
    count = N if count is None else count
    # The entire proposal depends only on the head. Allow a signed pivot,
    # but stop if it is unresolved; a negative pivot is not positivity.
    mid = [x.mid() for x in h]
    p = [arb(1)]
    prev = []
    last = None
    P = []
    signs = []
    for r in range(count):
        sq = [arb(0)] * (2 * r + 1)
        for i, x in enumerate(p):
            for j, y in enumerate(p):
                sq[i + j] += x * y

        def energy(k):
            return sum(x * mid[k + i] for i, x in enumerate(sq)).mid()

        d = energy(s)
        if not (d > 0 or d < 0):
            break
        signs.append(1 if d > 0 else -1)
        P.append([x / abs(d).sqrt() for x in p])
        if r == count - 1:
            break
        alpha = (energy(s + 1) / d).mid()
        beta = (d / last).mid() if r else arb(0)
        q = [arb(0)] + p
        for i, x in enumerate(p):
            q[i] -= alpha * x
        for i, x in enumerate(prev):
            q[i] -= beta * x
        prev, p, last = p, [x.mid() for x in q], d
    return P, signs


def asmat(P, digits):
    n = len(P)
    B = arb_mat([[fixed(x, digits) for x in p] + [arb(0)] * (n - len(p)) for p in P])
    assert all(B[i, i] > 0 or B[i, i] < 0 for i in range(n))
    return B


def schur(G, report=False):
    # LDL on a positive prefix, keep the actual Schur cost, not pairwise proxy.
    n = G.nrows()
    A = arb_mat(G)
    result = []
    failure = None
    for i in range(n):
        d = A[i, i]
        if not d > 0:
            failure = d
            break
        C = G[i, i]
        assert C > 0
        result.append((d, (C - d) / C))
        for j in range(i + 1, n):
            for k in range(j, n):
                v = A[j, k] - A[j, i] * A[i, k] / d
                A[j, k] = v
                A[k, j] = v
    return (result, failure) if report else result


def advance(row, prev, a, b):
    return [row[k + 1] - a * row[k] - b * prev[k] for k in range(len(row) - 1)]


def recurrence(h, s):
    # Q_j(k) = L_s[t^k p_j]. Only degrees through N-2 are needed.
    row = h[s:]
    prev = [arb(0)] * len(row)
    last = None
    trace = arb(0)
    for j in range(N - 1):
        d = row[j]
        assert d > 0, (s, j, d)
        ratio = row[j + 1] / d
        a = ratio - trace
        b = d / last if j else arb(0)
        yield d, a, b
        prev, row = row, advance(row, prev, a, b)
        last, trace = d, ratio


def green(h, s):
    # f(z) = 1/(1-k*z*next(z)); use only coefficients up to index 2*N-2.
    f = [arb(1)] + [x / h[0] for x in h[1 : 2 * N - 1]]
    k = [arb(0)]
    while len(f) > 1:
        k.append(f[1])
        assert k[-1] > 0
        q = [arb(1)]
        for j in range(1, len(f) - 1):
            q.append(f[j + 1] / k[-1] - sum(f[i] * q[j - i] for i in range(1, j + 1)))
        f = q
    d = h[0] if not s else h[1]
    for j in range(N - 1):
        l = 2 * j + s
        a = k[l] + k[l + 1]
        b = k[l] * k[l - 1] if j else arb(0)
        if j:
            d *= b
        yield d, a, b


def read(h, s, p, k):
    return sum(p[i] * h[i + k + s] for i in range(len(p)))


def diag(h, s, p):
    return sum(p[k] * read(h, s, p, k) for k in range(len(p)))


def sq(x):
    return x * x


def emit(w, *xs):
    w.writerow([x.str(16) if isinstance(x, arb) else x for x in xs])


def run():
    refs = []
    for M in (128, 256, 512, 1200):
        head, factor = head_and_factor(M, z)
        H = factor * head
        h0 = getmom(polar(H, arb_series([0]), arb(0)))
        refs.append((M, head, factor, H, h0, [head_basis(h0, s)[0] for s in (0, 1)]))
    deep = refs[-1][1]
    tail, _ = material_tail(1200, z, material_coefficients(1000), 4 * N, wide_disk=True)
    with open("steps.csv", "w") as f, open("channels.csv", "w") as g:
        steps, channels = [csv.writer(v, lineterminator="\n") for v in (f, g)]
        emit(
            steps,
            "cut",
            "sector",
            "digits",
            "n",
            "frozen",
            "cost",
            "pivot",
            "cost_fraction",
            "last_fraction",
            "last_two_fraction",
            "peak",
            "abs_gap_if_mixed_dropped",
            "head_prefix",
            "band_fraction",
            "outside_over_pivot",
        )
        emit(
            channels,
            "cut",
            "sector",
            "digits",
            "n",
            "j",
            "head",
            "return",
            "HH",
            "HT",
            "TH",
            "TT",
            "charge",
        )
        for M, head, factor, H, h0, proposals in refs:
            T = factor * (deep - head + tail)
            delta = getmom(
                -(H * T.derivative() - H.derivative() * T) / (2 * H * (H + T))
            )
            h = [x + y for x, y in zip(h0, delta)]
            assert all(x.overlaps(y) for x, y in zip(full, h))
            for s, P in enumerate(proposals):
                rec = list(green(h, s))
                assert all(
                    x.overlaps(y)
                    for row, ref in zip(rec, recurrence(h, s))
                    for x, y in zip(row, ref)
                )
                for digits in (0, 35, 50):
                    B = asmat(P, digits)
                    base = gram(B, h0, s)
                    k = len(schur(base))
                    assert k < N and base[k, k] < 0
                    ctrl = schur(gram(B, full, s))
                    assert len(ctrl) == N
                    for n in range(1, N):
                        p = [B[n, k] for k in range(n + 1)]
                        c = diag(h0, s, p) + diag(delta, s, p)
                        rows = [
                            [read(v, s, p, k) for k in range(n)] for v in (h0, delta)
                        ]
                        prev = [[arb(0)] * n for _ in rows]
                        costs = []
                        mix = arb(0)
                        tag = (M, "HK"[s], digits, n + 1)
                        for j, (d, a, b) in enumerate(rec[:n]):
                            x, y = rows[0][0], rows[1][0]
                            hh, ht, tt = sq(x) / d, x * y / d, sq(y) / d
                            charge = sq(x + y) / d
                            assert charge.overlaps(hh + ht + ht + tt)
                            costs.append(charge)
                            mix += 2 * ht
                            emit(channels, *tag, j + 1, x, y, hh, ht, ht, tt, charge)
                            prev, rows = rows, [
                                advance(v, z0, a, b) for v, z0 in zip(rows, prev)
                            ]
                        loss = sum(costs)
                        pivot = c - loss
                        assert pivot > 0 and pivot.overlaps(ctrl[n][0]), (
                            tag,
                            pivot,
                            ctrl[n][0],
                        )
                        peak = max(range(n), key=lambda i: costs[i].abs_upper())
                        ok = all(
                            costs[peak] > x for i, x in enumerate(costs) if i != peak
                        )

                        band = sum(x for j, x in enumerate(costs, 1) if abs(j - k) <= 1)
                        outside = sum(
                            (x for j, x in enumerate(costs, 1) if abs(j - k) > 1),
                            arb(0),
                        )
                        if n >= k:
                            assert ok and loss > 0

                        def fraction(k):
                            return sum(costs[-k:]) / loss if loss > 0 else "unresolved"

                        emit(
                            steps,
                            *tag,
                            c,
                            loss,
                            pivot,
                            loss / c,
                            fraction(1),
                            fraction(2),
                            peak + 1 if ok else "unresolved",
                            abs(mix),
                            k,
                            band / loss if loss > 0 else "unresolved",
                            outside / pivot
                        )
            print("passed", M, flush=True)


if __name__ == "__main__":
    run()
