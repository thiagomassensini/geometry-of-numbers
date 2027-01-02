"""Connected Hankel tests on the completed jets and an exact Gaussian mixture."""
import csv
import sys
from pathlib import Path
from fractions import Fraction as Q
from math import factorial
from flint import arb, arb_series, ctx
sys.path.insert(0, str(Path(__file__).resolve().parent.parent/"c3-age"))
from rebuild import BOUNDARY, head_and_factor, material_coefficients, material_tail

if not __debug__:
    raise RuntimeError("assertions required")


def connected(a):
    h = []
    for j in range(len(a)-1):
        v = (j+1)*a[j+1] - sum(a[j-i]*(-1)**i*h[i] for i in range(j))
        h.append((-1)**j*v/a[0])
    return h


def det(h, n, s):
    a = [[h[s+i+j] for j in range(n)] for i in range(n)]
    d = 1
    for i in range(n):
        d *= a[i][i]
        for j in range(i+1,n):
            t = a[j][i]/a[i][i]
            for k in range(i+1,n):
                a[j][k] -= t*a[i][k]
    return d


def mixture():
    p = Q(49999,100000)
    a = [sum((p if i else 1)*Q(1, factorial(2*i)*2**(k-i)*factorial(k-i))
             for i in range(k+1)) for k in range(7)]
    h = connected(a)
    assert all(x > 0 for x in h)
    print("h", *h)
    for n in range(1,4):
        for s in range(8-2*n):
            d = det(h,n,s)
            assert (d < 0 if (n,s)==(3,1) else d > 0)
            print(n,s,d)
    return h


def rows(h, size):
    table = {(n,s):det(h,n,s) for n in range(size+1)
             for s in range(len(h)-2*n+2)}
    for n in range(1,size):
        for s in range(len(h)-2*n):
            x,y,z = (table[n,s+i] for i in range(3))
            rhs = table[n+1,s]*table[n-1,s+2]
            gap = x*z-y*y
            assert gap.overlaps(rhs) and rhs > 0 and gap > 0
            yield (n,s), (x*z/(y*y),gap/(y*y),rhs)


def c3():
    ctx.prec, ctx.cap = 2600, 65
    z = arb_series([0,1])
    deep, fac = head_and_factor(1200,z)
    tail,_ = material_tail(1200,z,material_coefficients(600),64,wide_disk=True)
    prev = {}
    with open("reserves.csv","w") as fp:
        out = csv.writer(fp,lineterminator="\n")
        out.writerow("cutoff n shift ratio excess connected_product".split())
        for m in (128,512,1200):
            head,_ = head_and_factor(m,z)
            edge = sum(arb(b)/729**2*(-(arb(1)/2+z)*arb(3*m+2+k).log()).exp()
                       for k,b in enumerate(BOUNDARY))
            lanes = (fac*(head-edge),fac*edge,fac*(deep-head+tail))
            a = [sum(f[2*k] for f in lanes) for k in range(33)]
            h = connected(a)
            assert all(x > 0 for x in h)
            for key, vals in rows(h,16):
                assert all(all(x.overlaps(y) for x,y in zip(vals,old))
                           for old in prev.setdefault(key,[]))
                prev[key].append(vals)
                out.writerow([m,*key,*(x.str(18) for x in vals)])
    assert len(prev)==240


if __name__ == "__main__":
    mixture()
    c3()
