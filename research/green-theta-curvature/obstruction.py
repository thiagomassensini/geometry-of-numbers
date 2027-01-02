"""A strictly log-concave-in-square density with negative third minor."""
from fractions import Fraction as Q
from math import factorial
from flint import arb,ctx
ctx.prec=256
def ar(x):
    x=Q(x);return arb(x.numerator)/x.denominator
def rising(a,n):
    out=Q(1)
    for j in range(n):out*=a+j
    return out
def coeff(k,e):
    # Phi_e(u)=exp(-u²-e u⁶), divided by the Gaussian half-mass.
    # 1-v ≤ exp(-v) ≤ 1-v+v²/2, v≥0.
    g=Q(1,4**k*factorial(k))
    l=g*(1-e*rising(Q(2*k+1,2),3))
    width=g*e*e*rising(Q(2*k+1,2),6)/2
    return ar(l+width/2)+arb(0,ar(width/2).abs_upper())
e=Q(1,10**6)
a,b,c,d=[coeff(k,e) for k in range(4)]
D2=b*b-2*a*c
D3=3*a*b*d-4*a*c*c+b*b*c
assert all(x>0 for x in (a,b,c,d,D2))
assert D3<0
print("epsilon",e)
print("D2",D2.str(18))
print("D3",D3.str(18))
