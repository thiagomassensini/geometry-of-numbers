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
