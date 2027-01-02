"""Collective moments under the algebraic Vandermonde functional."""
import sys,csv
from pathlib import Path
from fractions import Fraction as Q
from itertools import permutations
from math import factorial
from flint import arb,arb_series,ctx
base=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(base/"green-connected-reserves"))
from probe import BOUNDARY,head_and_factor,material_tail,material_coefficients,connected,det

def sign(p):
    return (-1)**sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p)))

def tensor(h,n,s):
    # Exact unrestricted signed expansion of the square of the Vandermonde.
    tot=Q(0)
    ps=[(p,sign(p)) for p in permutations(range(n))]
    for p,a in ps:
        for q,b in ps:
            x=Q(a*b)
            for i in range(n):x*=h[s+p[i]+q[i]]
            tot+=x
    return tot/factorial(n)

def multiply(P,Qp):
    out={}
    for a,x in P.items():
        for b,y in Qp.items():
            k=tuple(i+j for i,j in zip(a,b))
            out[k]=out.get(k,0)+x*y
    return {a:x for a,x in out.items() if x}

def vandermonde(n):
    sq={(0,)*n:1}
    for i in range(n):
        for j in range(i+1,n):
            a=[0]*n;b=a[:];c=a[:]
            a[i]=2;b[i]=b[j]=1;c[j]=2
            sq=multiply(sq,{tuple(a):1,tuple(b):-2,tuple(c):1})
    return sq

def eval_poly(P,h,s):
    r=Q(0)
    for powers,c in P.items():
        v=Q(c)
        for k in powers:v*=h[s+k]
        r+=v
    return r

def exact_checks():
    # No positive measure assumption: arbitrary signed formal moment table.
    cnt=ins=shared=0
    samples=[[Q((-1)**i*(i*i+5),i+1) for i in range(16)],
             [Q(2**i-3*5**i+7*7**i-2*11**i) for i in range(16)]]
    for h in samples:
        for n in range(1,5):
            for s in range(5):
                try:d=det(h,n,s)
                except ZeroDivisionError:continue
                assert tensor(h,n,s)==d
                # Add one point to the (n-1) point Vandermonde.
                P={a+(0,):b for a,b in vandermonde(n-1).items()}
                for i in range(n-1):
                    a=[0]*n;b=a[:];c=a[:]
                    a[i]=2;b[i]=b[-1]=1;c[-1]=2
                    P=multiply(P,{tuple(a):1,tuple(b):-2,tuple(c):1})
                assert P==vandermonde(n)
                assert eval_poly(P,h,s)==factorial(n)*d
                cnt+=1;ins+=1
                # A common base functional at (n-1,s) for all four reserves.
                base_mass=tensor(h,n-1,s)
                if not base_mass:continue
                q=[tensor(h,n-1,s+r)/base_mass for r in range(5)]
                f=[eval_poly(P,h,s+r)/(factorial(n-1)*base_mass) for r in range(5)]
                assert all(f[r]==n*tensor(h,n,s+r)/base_mass for r in range(5))
                if f[1]*f[2]*f[3]*q[3] and f[1]*f[3]!=f[2]**2:
                    x,y,z=[f[r]*f[r+2]/f[r+1]**2 for r in range(3)]
                    p=q[2]*q[4]/q[3]**2
                    G=[f[r]*f[r+2]-f[r+1]**2 for r in range(3)]
                    slack=y*(x-1)*(z-1)/(y-1)**2-p
                    num=q[3]**2*f[2]**2*G[0]*G[2]-q[2]*q[4]*f[1]*f[3]*G[1]**2
                    den=q[3]**2*f[1]*f[3]*G[1]**2
                    assert slack==num/den
                    shared+=1
    print("exact signed tensor/insertion checks",cnt,ins,"nondegenerate common-source slack checks",shared,flush=True)

def collective(a,b,c,d,e):
    # Five unnormalized moments of P; normalized to E[1]=E[X]=1.
    A=a*c/b**2
    B=a*a*d/b**3
    D=a**3*e/b**4
    C=A-1
    T=B-3*A+2
    U=D-4*B+6*A-3-3*C*C
    # Recover full moment from centered cumulants, no discarding products.
    D0=1+6*C+4*T+3*C*C
    g=B-A*A
    cross=A*(D0+U)-B*B
    K=C*cross*A**4/(B*B*g*g)
    y=B/(A*A)
    return A,B,D,C,T,U,D0,g,cross,K,y

def audit(M,h,out):
    ref={}
    with (base/"green-reserve-transport/transport.csv").open() as fp:
        for r in csv.DictReader(fp):
            if int(r["M"])==M:ref[int(r["n"]),int(r["s"])]=r
    table={(n,s):arb(det(h,n,s)) for n in range(17)
           for s in range(len(h)-2*n+2)}
    total=0;negative=0;worst=None
    for n,s in sorted(ref):
        rr=ref[n,s]
        a,b,c,d,e=[table[n,s+i] for i in range(5)]
        A,B,D,C,T,U,D0,g,cross,K,y=collective(a,b,c,d,e)
        p=table[n-1,s+2]*table[n-1,s+4]/table[n-1,s+3]**2
        assert A>1 and y>1 and B>0 and C>0 and g>0 and y>p and p>0
        assert (D0+U).overlaps(D)
        # Lower threshold on fourth collective cumulant, not theta cumulant.
        target=p
        floor=B*B/A+target*B*g*g/(C*A**3)-D0
        alpha=arb(91)/100
        target91=(1-alpha)*y+alpha*p
        floor91=B*B/A+target91*B*g*g/(C*A**3)-D0
        margin=U-floor
        margin91=U-floor91
        assert margin>0 and margin91>0
        gamma=(1-K)/(1-p/y)
        assert gamma.overlaps(arb(rr["signed_charge"]))
        assert K.overlaps(arb(rr["bend"]))
        # Same material budget recovered linearly in the fourth cumulant.
        gain=C*A**3/(B*g*g)
        assert (gain*margin).overlaps(y*K-p)
        assert (gain*margin91).overlaps(y*K-target91)
        mass=table[n-1,s]
        q=[table[n-1,s+i]/mass for i in range(5)]
        f=[n*table[n,s+i]/mass for i in range(5)]
        G=[f[i]*f[i+2]-f[i+1]**2 for i in range(3)]
        num=q[3]**2*f[2]**2*G[0]*G[2]-q[2]*q[4]*f[1]*f[3]*G[1]**2
        den=q[3]**2*f[1]*f[3]*G[1]**2
        assert num>0 and den>0 and (num/den).overlaps(y*K-p)
        rel=margin/(abs(U)+abs(floor))
        negative+=int(U<0)
        if worst is None or rel<worst[0]:worst=(rel,n,s)
        out.writerow([M,n,s,*[x.str(22) for x in (C,T,U,floor,margin,floor91,margin91,gamma,rel,num/den)]])
        total+=1
    assert total==210
    print(M,total,"negative collective k4",negative,"min relative reserve",worst[1:],worst[0].str(12),flush=True)

def obstruction():
    h=list(map(Q,(base/"green-connected-reserves/mixture.txt").read_text().splitlines()[0].split()[1:]))
    # R(2,1) uses n=1,s=1.
    A,B,D,C,T,U,D0,g,cross,K,y=collective(*h[1:6])
    # Here all operations are exact Fractions, not floats.
    floor=B*B/A+B*g*g/(C*A**3)-D0
    assert U-floor<0 and y*K<1
    print("mixture fourth-cumulant reserve",U-floor,"R21",y*y*K,flush=True)

if __name__=="__main__":
    exact_checks()
    obstruction()
    ctx.prec,ctx.cap=2600,65
    z=arb_series([0,1])
    deep,fac=head_and_factor(1200,z)
    tail,_=material_tail(1200,z,material_coefficients(600),64,wide_disk=True)
    with open("collective.csv","w") as fp:
        out=csv.writer(fp,lineterminator="\n")
        out.writerow("M n s k2 k3 k4 threshold margin threshold91 margin91 charge relative_margin common_slack".split())
        for M in (128,512,1200):
            H,_=head_and_factor(M,z)
            edge=sum(arb(b)/729**2*(-(arb(1)/2+z)*arb(3*M+2+k).log()).exp()
                     for k,b in enumerate(BOUNDARY))
            lanes=(fac*(H-edge),fac*edge,fac*(deep-H+tail))
            h=connected([sum(f[2*j] for f in lanes) for j in range(33)])
            audit(M,h,out)
