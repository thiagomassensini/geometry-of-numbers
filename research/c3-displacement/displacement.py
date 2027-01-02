"""Schur displacement generators; interval convolution, no dense core."""
import sys
from pathlib import Path
from flint import arb, arb_poly
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "c3-stream-action"))
from action import Action, f, dot, nextrow, rows, hankel

def conv(a,b,n):
    p=arb_poly(a)*arb_poly(b)
    return [p[i] if i<len(p) else arb(0) for i in range(n)]

def upper(a,x):
    return conv([arb(0)]+a,x[::-1],len(x))[::-1]

def deflate(old,z):
    v=[arb(0)]*old.m
    p,prev=[arb(1)],[]
    for D,a,b in old.orth:
        t=dot(p,z)/D
        for i,x in enumerate(p):
            v[i]+=x*t
        prev,p=p,nextrow(p,prev,a,b)
    return [x-y for x,y in zip(z,hankel(old.h,v,old.n))][old.m:]

class DisplacementAction:
    def __init__(self,old):
        self.n,self.m,self.digits=old.n,old.m,old.digits
        self.k=self.n-self.m
        self.ref=old.ref
        if self.m:
            self.g=deflate(old,[arb(0)]+old.h[:self.n-1])
            self.b=deflate(old,[arb(1)]+[arb(0)]*(self.n-1))
            self.anchor=deflate(old,old.h[self.n-1:2*self.n-1])
        else:
            self.h=old.h
    def basis(self):
        for i,v in enumerate(rows(self.ref,self.digits)):
            if i>=self.m:
                yield v[self.m:]
    def core(self,p):
        k=self.k
        x=p[::-1]
        if not self.m:
            return conv(self.h,x,2*k-1)[k-1:]
        a=conv(self.anchor,x,k)
        b=conv(self.g,upper(self.b[::-1],x),k)
        c=conv(self.b,upper(self.g[::-1],x),k)
        return [u-v+w for u,v,w in zip(a,b,c)]
    def apply(self,d):
        p=[arb(0)]*self.k
        for x,v in zip(d,self.basis()):
            for i,y in enumerate(v):
                p[i]+=x*y
        z=self.core(p)
        return [dot(v,z) for v in self.basis()]
    def margins(self):
        D,W=[],[]
        for i,v in enumerate(self.basis()):
            z=self.core(v+[arb(0)]*(self.k-len(v)))
            col=[dot(row,z) for row in self.basis()]
            D.append(col[i])
            W.append((col[i]-sum(x.abs_upper() for j,x in enumerate(col) if j!=i)).lower())
        assert all(x>0 for x in W)
        return D,W
    def slots(self):
        return 3*self.n+(3*self.k if self.m else 2*self.n-1)

def advance(g,b,anchor,column):
    """Remove the first coordinate; pivot must be certified nonzero.
    All three boundary arrays are transformed by the same elimination.
    """
    assert not column[0].contains(0)
    ratio=[x/column[0] for x in column[1:]]
    return tuple([v[i+1]-r*v[0] for i,r in enumerate(ratio)] for v in (g,b,anchor))

def advance_action(op):
    """Return a new core with the same reference and one more eliminated direction."""
    assert op.k>1
    x=[arb(1)]+[arb(0)]*(op.k-1)
    col=op.core(x)
    if op.m:
        g,b,a=op.g,op.b,op.anchor
    else:
        g=[arb(0)]+op.h[:op.n-1]
        b=x
        a=op.h[op.n-1:2*op.n-1]
    nxt=object.__new__(DisplacementAction)
    nxt.n,nxt.m,nxt.k,nxt.digits,nxt.ref=op.n,op.m+1,op.k-1,op.digits,op.ref
    nxt.g,nxt.b,nxt.anchor=advance(g,b,a,col)
    return nxt
