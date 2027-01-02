"""C3 source jets -> Green densities -> Schur boundary. No moment ratios in setup."""
import sys
from pathlib import Path
from flint import arb, arb_series, ctx
root=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(root/"c3-age"))
from rebuild import head_and_factor, material_tail, material_coefficients

def material(M=1200, order=1300, degree=128):
    z=arb_series([0,1])
    head,fac=head_and_factor(1200,z)
    tail,_=material_tail(1200,z,material_coefficients(order),degree,wide_disk=True)
    if M==1200:
        return fac*head,fac*tail
    h,f=head_and_factor(M,z)
    return f*h,f*(head-h+tail)

def seeds(F,N):
    # W_j(z)=V_j(u) at u²=-z. W_1 comes from C_0/u=V_0'/u.
    return ([(-1)**k*F[2*k] for k in range(N+1)],
            [(-1)**k*(2*k+2)*F[2*k+2] for k in range(N)])

def reduce(a,b,c):
    return [b[i]-c*a[i] for i in range(1,len(b))]

def transport(H,T,N=64):
    # Carry head and tail separately; determine each anchor only after synthesis.
    ha,hb=seeds(H,N); ta,tb=seeds(T,N)
    a=[x+y for x,y in zip(ha,ta)]
    b=[x+y for x,y in zip(hb,tb)]
    W=[a]; K=[]
    for j in range(N):
        # Synthesize first, then read the shared ratio. The separate lanes
        # are carried with the same ratios and independently checked.
        assert all(x.overlaps(y+z) for x,y,z in zip(a,ha,ta))
        assert all(x.overlaps(y+z) for x,y,z in zip(b,hb,tb))
        assert a[0]>0 and b[0]>0, (j,a[0],b[0])
        c=b[0]/a[0]
        K.append(c); W.append(b)
        a,b=b,reduce(a,b,c)
        ha,hb=hb,reduce(ha,hb,c)
        ta,tb=tb,reduce(ta,tb,c)
    return W,K

def quotient(a,b,N):
    return arb_series(a[:N],prec=N)/arb_series(b[:N],prec=N)

def boundary(W,m,k,s):
    a,b=W[2*m:2*m+2]
    # Telescoping Q_m = (W_{2m}/W_0)/(W_{2m}(0)/W_0(0)).
    lam=a[0]/(2*W[0][0])
    q=quotient(a,W[0],k)/(2*lam)
    f=quotient(b,a,2*k-1+s)
    return lam,[q[i] for i in range(k)],[f[i] for i in range(2*k-1+s)]
