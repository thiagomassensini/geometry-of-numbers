"""Certified real compact enclosure for L=log Phi; infinite modes bounded."""
from flint import arb,ctx
from fractions import Fraction
import csv
ctx.prec=256
# Phi = 2 e^(u/2) sum exp(-s) P(s), P=4s²-6s.
P=[[0,-6,4]]
for r in range(4):
    p=P[-1]; q=[Fraction(0)]*(len(p)+1)
    for j,c in enumerate(p):
        q[j]+=(Fraction(1,2)+2*j)*c
        q[j+1]-=2*c
    P.append(q)

def ball(x):
    x=Fraction(x);return arb(x.numerator)/x.denominator

def poly(p,s):
    out=arb(0)
    for c in reversed(p):out=out*s+ball(c)
    return out

def deriv(u):
    s0=arb.pi()*(2*u).exp()
    pref=2*(u/2).exp()
    out=[arb(0)]*5
    for n in range(1,12):
        s=s0*n*n
        e=(-s).exp()
        for r,p in enumerate(P):out[r]+=pref*e*poly(p,s)
    for r,p in enumerate(P):
        # 2 exp(u/2) < 4 on [0,1/2].
        # For s≥3n²≥432, s^d exp(-s) decreases;
        # exp(-3n²) ≤ 2^(-3n²), geometric ratio <1/2.
        d=len(p)-1
        C=sum(abs(c) for c in p)
        E=8*ball(C)*(arb(432)**d)*(arb(2)**(-432))
        out[r]+=arb(0,E.abs_upper())
    return out

def certify(a,b,kind):
    stack=[(a,b)]; count=0; minimum=None; minwidth=None
    while stack:
        l,r=stack.pop()
        u=ball((l+r)/2)+arb(0,ball((r-l)/2))
        F,F1,F2,F3,F4=deriv(u)
        if F>0:
            v=F1/F; w=F2/F
            if kind=="origin":
                # - L'''' = -F''''/F +4F'F'''/F² +3(F''/F)²
                #            -12(F'/F)²F''/F +6(F'/F)^4
                test=-F4/F+4*v*F3/F+3*w*w-12*v*v*w+6*v**4
            else:
                test=v-u*(w-v*v)
            if test>0:
                lo=test.lower()
                minimum=lo if minimum is None else min(minimum,lo)
                minwidth=r-l if minwidth is None else min(minwidth,r-l)
                count+=1
                continue
        if r-l<Fraction(1,2**22):
            raise ArithmeticError((kind,l,r,test if F>0 else F))
        mid=(l+r)/2
        stack.extend([(l,mid),(mid,r)])
    return count,minimum,minwidth

if __name__=="__main__":
    with open("compact.csv","w") as fp:
        w=csv.writer(fp,lineterminator="\n")
        w.writerow(["kind","left","right","boxes","lower","smallest_width"])
        for a,b,kind in [(Fraction(0),Fraction(1,16),"origin"),(Fraction(1,16),Fraction(1,2),"curvature")]:
            count,lo,h=certify(a,b,kind)
            row=[kind,str(a),str(b),count,lo.str(16),str(h)]
            print(*row,flush=True);w.writerow(row)
