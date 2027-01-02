"""Recover the complete adaptive state from the larger source Schur action."""
import csv
from action_from_source import *
from displacement import dot
from action import generate
ctx.prec=8500
H,T=material()
W,K=transport(H,T)
# Once the completed material state is known, the trial polynomial is read
# only from the head. The reference coordinates are fixed as in #358.
ctx.prec=3600
src=Path(__file__).resolve().parent
with open(src.parent/"c3-residual-border/state-border.csv") as fp:
    old={tuple(list(r.values())[:6]):r for r in csv.DictReader(fp)}
tests=[]
for M in (128,256,512,1200):
    head,fac=f.head_and_factor(M,f.z)
    H=fac*head
    h0=f.getmom(f.polar(H,arb_series([0]),arb(0)))
    tests.append((M,[f.head_basis(h0,s)[0] for s in (0,1)]))

def gate(op,D,U,e,E,ctrl):
    q=arb(0)
    for it in range(9):
        B=q+sum(x*x/u for x,u in zip(e,U))
        low=E-B
        assert low.lower()<=ctrl.upper() and ctrl.lower()<=(E-q).upper()
        if low>0:return it,low
        d=[(x/y).mid() for x,y in zip(e,D)]
        z=op.apply(d)
        q+=2*dot(e,d)-dot(d,z)
        e=[x-y for x,y in zip(e,z)]
    raise ArithmeticError("inconclusive")

count=0
with open("source-gates.csv","w") as fp:
    w=csv.writer(fp,lineterminator="\n")
    w.writerow("M sector frozen_digits n prefix_digits m iterations lower same_stop same_print".split())
    for s in (0,1):
        for pd in (12,24,35):
            for n in range(1,32):
                ref=list(generate(f.full[s:s+2*n-1]))
                for m in sorted({0,n//2}):
                    op=make(W,ref,n,m,s,pd)
                    big=make(W,[],n+1,m,s,pd)
                    D,U=op.margins()
                    basis=list(op.basis())
                    for M,ps in tests:
                        for digits in (0,35,50):
                            tag=tuple(map(str,(M,"HK"[s],digits,n+1,pd,m)))
                            record=old[tag]
                            p=[f.fixed(x,digits) for x in ps[s][n]][m:]
                            z=big.core(p)
                            e=[dot(v,z) for v in basis]
                            E=dot(p,z)
                            it,low=gate(op,D,U,e,E,arb(record["control"]))
                            w.writerow([*tag,it,low.str(16),int(it==int(record["iterations"])),int(low.str(16)==record["lower"])])
                            count+=1
                    fp.flush()
            print("passed",s,pd,count,flush=True)
assert count==4392
