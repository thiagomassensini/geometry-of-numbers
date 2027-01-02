"""Exterior expansion with three formal row labels, read only at full degree."""
import csv
import sys
from pathlib import Path
from flint import arb, arb_series, ctx

root = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(root / "c3-age"))
from rebuild import BOUNDARY, head_and_factor, material_coefficients, material_tail

if not __debug__:
    raise RuntimeError("assertions required")
N = 12
ctx.prec = 1800
ctx.cap = 2*N+1


def minors(lanes):
    # At degree i, (b,t) leaves i-b-t interior rows.
    states = {0: {(0, 0): arb(1)}}
    for i in range(N):
        new = {}
        for j in range(i//2, N):
            k = j-i//2
            row = [f[2*k] if i%2 else (k+1)*f[2*k+2] for f in lanes]
            for mask, poly in states.items():
                if mask & (1 << j):
                    continue
                dst = new.setdefault(mask | (1 << j), {})
                neg = (mask >> (j+1)).bit_count() % 2
                for (b, t), v in poly.items():
                    for key, x in zip(((b,t), (b+1,t), (b,t+1)), row):
                        dst[key] = dst.get(key, 0) + (-v if neg else v)*x
        states = new
        yield i+1, states[(1 << (i+1))-1]


def run(out, details):
    z = arb_series([0, 1])
    deep, factor = head_and_factor(1200, z)
    rem, _ = material_tail(1200, z, material_coefficients(500), 2*N, wide_disk=True)
    with (root / "green-orientation/margins.csv").open() as f:
        ref = {int(r["n"]): arb(r["minor"]) for r in csv.DictReader(f)
               if r["cutoff"] == "1200"}
    previous = {}
    for m in (128, 512, 1200):
        head, _ = head_and_factor(m, z)
        edge = sum(arb(b)/729**2 * (-(arb(1)/2+z)*arb(3*m+2+k).log()).exp()
                   for k, b in enumerate(BOUNDARY))
        lanes = (factor*(head-edge), factor*edge, factor*(deep-head+rem))
        for n, poly in minors(lanes):
            assert len(poly) == (n+1)*(n+2)//2
            for (b,t), x in sorted(poly.items()):
                details.writerow([m,n,n-b-t,b,t,x.str(160)])
            raw = sum(poly.values())
            pure = poly[0,0] + poly[n,0] + poly[0,n]
            mixed = sum(x for key,x in poly.items() if key not in ((0,0),(n,0),(0,n)))
            assert raw.overlaps(pure+mixed)
            a0, a1 = (sum(f[k] for f in lanes) for k in (0,2))
            assert a0 > 0 and a1 > 0 and raw > 0, (m,n,raw.str(8))
            delta = raw / (a0**(n//2) * a1**((n+1)//2))
            assert delta.overlaps(ref[n] if n > 1 else arb(1))
            assert all(delta.overlaps(d) for d in previous.setdefault(n, []))
            previous[n].append(delta)
            vals = (delta, pure/raw, mixed/raw, sum(abs(x) for x in poly.values())/raw)
            out.writerow([m,n,*(x.str(12) for x in vals)])


with open("summary.csv","w",newline="") as f, open("terms.csv","w",newline="") as g:
    out, details = (csv.writer(h, lineterminator="\n") for h in (f,g))
    out.writerow(["M","n","delta","pure/raw","mixed/raw","sum_abs/raw"])
    details.writerow(["M","n","interior","boundary","tail","coefficient"])
    run(out,details)

# Replay the signed readout from decimal balls without access to the source.
replay = {}
with open("terms.csv") as f:
    for r in csv.DictReader(f):
        key = int(r["M"]), int(r["n"])
        replay[key] = replay.get(key, 0) + arb(r["coefficient"])
assert len(replay) == 3*N and all(x > 0 for x in replay.values())
