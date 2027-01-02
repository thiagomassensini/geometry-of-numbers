import csv
from flint import arb, arb_series
from displacement import Action, DisplacementAction, f, dot, Path

src = Path(__file__).resolve().parent
with open(src.parent / "c3-residual-border/state-border.csv") as fp:
    old = {tuple(list(r.values())[:6]): r for r in csv.DictReader(fp)}


def gate(op, D, W, e, E, ctrl):
    q = arb(0)
    for it in range(9):
        B = q + sum(x * x / w for x, w in zip(e, W))
        low = E - B
        assert low.lower() <= ctrl.upper() and ctrl.lower() <= (E - q).upper()
        if low > 0:
            return it, low
        d = [(x / y).mid() for x, y in zip(e, D)]
        z = op.apply(d)
        q += 2 * dot(e, d) - dot(d, z)
        e = [x - y for x, y in zip(e, z)]
    raise ArithmeticError("inconclusive")


refs = []
for M in (128, 256, 512, 1200):
    head, factor = f.head_and_factor(M, f.z)
    H = factor * head
    h0 = f.getmom(f.polar(H, arb_series([0]), arb(0)))
    refs.append((M, head, factor, H, h0, [f.head_basis(h0, s)[0] for s in (0, 1)]))
tail, _ = f.material_tail(
    1200, f.z, f.material_coefficients(1000), 4 * f.N, wide_disk=True
)
tests = []
for M, head, factor, H, h0, ps in refs:
    T = factor * (refs[-1][1] - head + tail)
    dt = f.getmom(-(H * T.derivative() - H.derivative() * T) / (2 * H * (H + T)))
    assert all((x + y).overlaps(z) for x, y, z in zip(h0, dt, f.full))
    tests.append((M, h0, dt, ps))
seen = set()
with open("displacement.csv", "w") as out:
    w = csv.writer(out, lineterminator="\n")
    w.writerow(
        "M sector frozen_digits n prefix_digits m iterations lower same_stop same_print".split()
    )
    for s in (0, 1):
        for pd in (12, 24, 35):
            for n in range(1, 32):
                for m in sorted({0, n // 2}):
                    setup = Action(f.full[s:], n, m, pd)
                    op = DisplacementAction(setup)
                    D, W = op.margins()
                    D0,W0=setup.margins()
                    assert all(x.overlaps(y) for x,y in zip(D,D0))
                    for j in range(n-m):
                        x=[arb(int(i==j)) for i in range(n-m)]
                        assert all(a.overlaps(b) for a,b in zip(op.apply(x),setup.apply(x)))
                    x=[arb((-1)**i*(i+1)) for i in range(n-m)]
                    assert all(a.overlaps(b) for a,b in zip(op.apply(x),setup.apply(x)))
                    for M, h0, dt, ps in tests:
                        for digits in (0, 35, 50):
                            tag = tuple(map(str, (M, "HK"[s], digits, n + 1, pd, m)))
                            ref = old[tag]
                            p = [f.fixed(x, digits) for x in ps[s][n]]
                            c = f.diag(h0, s, p) + f.diag(dt, s, p)
                            e, E = setup.residual(h0[s:], dt[s:], p, c)
                            it, low = gate(op, D, W, e, E, arb(ref["control"]))
                            w.writerow(
                                [
                                    *tag,
                                    it,
                                    low.str(16),
                                    int(it == int(ref["iterations"])),
                                    int(low.str(16) == ref["lower"]),
                                ]
                            )
                            seen.add(tag)
            print("passed", s, pd, len(seen), flush=True)
assert seen == set(old) and len(seen) == 4392
