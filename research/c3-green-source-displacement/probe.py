import sys,csv
from pathlib import Path
from flint import arb,arb_series,ctx
root=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(root/"c3-displacement"))
from displacement import DisplacementAction,Action,conv,f
from source import material,transport,boundary
def overlaps(x,y):return len(x)==len(y) and all(a.overlaps(b) for a,b in zip(x,y))
def lowT(q,x,k):return conv(q,x,k)
def upT(q,x,k):return conv(q,x[::-1],k)[::-1]
def hank(c,x,k):return conv(c,x[::-1],2*k-1)[k-1:]
def make(W,ref,n,m,s,pd):
    k=n-m
    lam,q,h=boundary(W,m,k,s)
    c=h[s:]
    op=object.__new__(DisplacementAction)
    op.n,op.m,op.k,op.digits,op.ref=n,m,k,pd,ref
    if m==0:
        op.h=[lam*x for x in c]
    else:
        op.g=[lam*x for x in lowT(q,[arb(0)]+c[:k-1],k)]
        op.b=q
        x=[arb(0)]*(k-1)+[arb(1)]
        op.anchor=[lam*x for x in lowT(q,hank(c,upT(q,x,k),k),k)]
    return op

ctx.prec=8500
H,T=material()
W,K=transport(H,T)
print("material anchors",len(K), "minimum relative bits",min(x.rel_accuracy_bits() for x in K),flush=True)
# Independent readout from the historical moment file (only for comparison).
prod=K[0]/2
from itertools import islice
old=[[d for d,a,b in f.recurrence(f.full,s)] for s in (0,1)]
for j in range(2*len(old[0])):
    if j:prod*=K[j]
    assert prod.overlaps(old[j%2][j//2]), (j,prod,old[j%2][j//2])
print("canonical pivots compared",2*len(old[0]),flush=True)
# Repartition the same material signal, retain full split through Green transport.
H2,T2=material(512)
W2,K2=transport(H2,T2)
assert overlaps(K,K2)
assert all(overlaps(a,b) for a,b in zip(W,W2))
print("cutoff repartition anchors",len(K2),flush=True)
ctx.prec=3600
count=cols=0
with open("source-action.csv","w") as fp:
    w=csv.writer(fp,lineterminator="\n")
    w.writerow("sector n m pd columns anchor_overlap signed_overlap min_anchor_bits".split())
    for s in (0,1):
        for pd in (12,24,35):
            for n in range(1,32):
                for m in sorted({0,n//2}):
                    setup=Action(f.full[s:],n,m,pd)
                    oldop=DisplacementAction(setup)
                    op=make(W,setup.ref,n,m,s,pd)
                    k=n-m
                    a=op.core([arb(0)]*(k-1)+[arb(1)])
                    assert overlaps(a,oldop.core([arb(0)]*(k-1)+[arb(1)]))
                    if m:assert overlaps(op.anchor,oldop.anchor)
                    for j in range(k):
                        x=[arb(int(i==j)) for i in range(k)]
                        assert overlaps(op.core(x),oldop.core(x)),(s,n,m,j)
                        assert overlaps(op.apply(x),oldop.apply(x)),(s,n,m,j)
                        cols+=1
                    x=[arb((-1)**i*(i+1)) for i in range(k)]
                    assert overlaps(op.apply(x),oldop.apply(x))
                    D,U=op.margins()
                    assert all(x>0 for x in U)
                    count+=1
                    w.writerow([s,n,m,pd,k,1,1,min(x.rel_accuracy_bits() for x in a if not x.contains(0))])
                    fp.flush()
            print("passed",s,pd,count,cols,flush=True)
assert count==366 and cols==4506
