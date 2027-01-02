"""Forward from one synthesized row. The older determinants are audit data only."""
import csv
import sys
from pathlib import Path
from fractions import Fraction as Q
from flint import arb, arb_series, ctx
base = Path(__file__).resolve().parent.parent / "green-connected-reserves"
sys.path.insert(0,str(base))
from probe import BOUNDARY, head_and_factor, material_tail, material_coefficients, connected

if not __debug__:
    raise RuntimeError("assertions required")


def initial(h):
    return [x*z/y**2 for x,y,z in zip(h,h[1:],h[2:])]


def advance(p,x,y,z):
    k = (x-1)*(z-1)/(y-1)**2
    return y*y/p*k, k, y*k-p


def control():
    h = list(map(Q,(base/"mixture.txt").read_text().splitlines()[0].split()[1:]))
    row = initial(h)
    assert all(x>1 for x in row)
    z,k,pay = advance(Q(1),*row[1:])
    assert 0 < z < 1 and pay < 0
    print("mixture R21", z, float(z))


def audit(m,h,out):
    with (base/"reserves.csv").open() as fp:
        ref = {(int(t["n"]),int(t["shift"])):arb(t["excess"])
               for t in csv.DictReader(fp) if int(t["cutoff"])==m}
    prev = [arb(1)]*(len(h))
    row = initial(h)
    speed = row[:]
    checked, losses = 0, 0
    records = []
    charges = []
    for n in range(1,16):
        for s,x in enumerate(row):
            assert x > 1 and (x-1).overlaps(ref[n,s]), (m,n,s)
            checked += 1
        nxt, vel = [], []
        for s,(x,y,z) in enumerate(zip(row,row[1:],row[2:])):
            p = prev[s+2]
            assert y > p and 1-(x-1)*(z-1)/(y-1)**2 <= (arb(91)/100)*(1-p/y)
            future,k,pay = advance(p,x,y,z)
            assert pay > 0 and future > y
            assert k < 1 or k > 1
            losses += int(k < 1)
            charge = (1-k)/(1-p/y)
            charges.append((charge,n,s))
            v = speed[s+1]*k
            assert v > 1 and v.overlaps(future/y)
            nxt.append(future)
            vel.append(v)
            gain = (future-1)/(y-1)
            records.append((gain,n,s,k,v))
            out.writerow([m,n,s,*(q.str(22) for q in (k,charge,pay,v-1,gain,future-1))])
        prev,row,speed = row,nxt,vel
    assert checked == len(ref) == 240 and len(records)==210
    gain,n,s,k,v = min(records,key=lambda t:float(t[0]))
    assert all(gain < g for g,i,j,*_ in records if (i,j)!=(n,s))
    worst,i,j = max(charges,key=lambda t:float(t[0]))
    assert all(worst > q for q,a,b in charges if (a,b)!=(i,j))
    print("max charge",m,i,j,worst.str(15))
    print(m,checked,len(records),losses,n,s,gain.str(14),k.str(14),v.str(14))


def main():
    ctx.prec,ctx.cap = 2600,65
    control()
    z = arb_series([0,1])
    deep,fac = head_and_factor(1200,z)
    tail,_ = material_tail(1200,z,material_coefficients(600),64,wide_disk=True)
    with open("transport.csv","w") as fp:
        out = csv.writer(fp,lineterminator="\n")
        out.writerow("M n s bend signed_charge slack speed_minus_one excess_gain next_excess".split())
        for m in (128,512,1200):
            head,_ = head_and_factor(m,z)
            edge = sum(arb(b)/729**2*(-(arb(1)/2+z)*arb(3*m+2+k).log()).exp()
                       for k,b in enumerate(BOUNDARY))
            lanes = (fac*(head-edge),fac*edge,fac*(deep-head+tail))
            h = connected([sum(f[2*j] for f in lanes) for j in range(33)])
            audit(m,h,out)


if __name__=="__main__":
    main()
