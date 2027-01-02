"""Exact rational diagnostic of the tenth direction; no Lean source certificate."""
from pathlib import Path
from fractions import Fraction as F
import re, math
root=Path(__file__).resolve().parent.parent
S=10**60
def boxes(path):
    return [tuple(F(int(x),S) for x in z) for z in re.findall(r'Box\.finite\s+\(?(-?\d+)\)?\s+\(?(-?\d+)\)?',path.read_text())]
def add(a,b): return a[0]+b[0],a[1]+b[1]
def neg(a): return -a[1],-a[0]
def mul(a,b):
    p=[x*y for x in a for y in b];return min(p),max(p)
def div(a,b):
    assert b[0]>0
    return mul(a,(1/b[1],1/b[0]))
def rat(x):return F(x),F(x)
def isum(xs):
    a=rat(0)
    for x in xs:a=add(a,x)
    return a
def quant(a,S):return F(math.floor(a[0]*S),S),F(math.ceil(a[1]*S),S)
def table(p,name):
    t=p.read_text().split('def '+name)[1].split('\ndef ')[0]
    return [F(int(a),int(b)) for a,b in re.findall(r'\((-?\d+)\s*/\s*(\d+)\s*:\s*ℚ\)',t)]
def bx(p,name):
    t=p.read_text().split('def '+name)[1].split('\ndef ')[0]
    return [tuple(F(int(x),S) for x in z) for z in re.findall(r'Box\.finite\s+\(?(-?\d+)\)?\s+\(?(-?\d+)\)?',t)]
def mag(a):return max(abs(x) for x in a)
def old_basis(shift):
    p=root/('seventh-even-centered-source/EvenTrialData.lean' if shift==0 else 'ridge-occupation-seven/OddSevenTrial.lean')
    r=table(p,'trialCoefficientData')
    t=table(root/'correlated-hankel-eight/EightTrial.lean','newColumn')
    z=table(root/'correlated-hankel-nine/NineTrial.lean','newColumn')
    return [[r[7*a+i] for a in range(7)]+[F(0)]*3 for i in range(7)]+[t[8*shift:8*shift+8]+[F(0)]*2,z[9*shift:9*shift+9]+[F(0)]]
def reserve(shift):
    p=root/('seventh-even-centered-source/EvenTrialData.lean' if shift==0 else 'ridge-occupation-seven/OddSevenTrial.lean')
    old=bx(p,'trialPairingTable')
    eight=bx(root/'correlated-hankel-eight/EightTrial.lean','newPairingTable')[8*shift:8*shift+8]
    nine=bx(root/'correlated-hankel-nine/NineTrial.lean','newPairingTable')[9*shift:9*shift+9]
    G=[[old[7*i+j] if i<7 and j<7 else eight[min(i,j)] for j in range(8)] for i in range(8)]
    m=F(1001,10000) if shift else F(3801,10000)
    w=[G[i][i][0]-sum(max(mag(G[i][j]),mag(G[j][i])) for j in range(8) if j!=i)-m for i in range(8)]
    u=list(map(mag,nine[:-1])); C=nine[-1][0]-m
    rho=F(72,100) if shift else F(91,100)
    spend=[min(v,(1-rho)*a) for v,a in zip(u,w)]
    return [a-z for a,z in zip(w,spend)]+[C-sum(v*v/z for v,z in zip(u,spend))],m
raw=boxes(root/'correlated-hankel-nine/box-input.txt')
t=raw[-3:]+boxes(Path(__file__).with_name('theta-eval.txt'))
def coeff(j):
    k=j-16
    return mul(rat((-1)**j),div(add(mul(rat(4*(2*j)*(2*j-1)),t[k-1]),neg(t[k])),rat(4*math.factorial(2*j))))
# Use the historical 60-digit coefficient enclosures for c0..18.
B=raw[:-3]+boxes(root/'correlated-hankel-nine/NineSource.lean')[-2:]
assert len(B)==19
# Recover the full shared theta moment vector. Earlier three tables use
# '.finite' rather than 'Box.finite'; parse them separately.
def single(path,name):
    txt=(root/path).read_text().split('def '+name)[1]
    a,b=re.search(r'\.finite\s+\(?(-?\d+)\)?\s+\(?(-?\d+)\)?',txt).groups()
    return F(int(a),S),F(int(b),S)
theta=boxes(root/'sixth-even-source-schur/ThetaTwentyTwo.lean')+[
    single('sixth-odd-twelve-sources/OddSourceTwentyFour.lean','thetaTwentyFourBox'),
    single('seventh-even-centered-source/SourceTwentySix.lean','thetaTwentySixBox'),
    single('ridge-occupation-seven/OddSevenSource.lean','thetaTwentyEightBox'),
    single('correlated-hankel-eight/EightSource.lean','thetaThirtyBox')]+t
assert len(theta)==21
# c = constant + A theta, with both incidences kept in each theta column.
TA=[[F(0) for _ in range(21)] for _ in range(21)]
TA[0][0]=-F(1,4)
for j in range(1,21):
    TA[j][j-1]=F((-1)**j*4*(2*j)*(2*j-1),4*math.factorial(2*j))
    TA[j][j]=F(-(-1)**j,4*math.factorial(2*j))
def from_theta(theta):
    return [add(rat(F(1,2) if j==0 else 0),isum(mul(rat(TA[j][k]),theta[k]) for k in range(21))) for j in range(21)]
# A is also used by the sensitivity contraction below.
full_theta=theta
for mode in ('historical-grid','exact-division','exact-division-17-20','shared-theta','target-8','target-16','target-32','target-selective'):
    shared=mode=='shared-theta' or mode.startswith('target-')
    factor=int(mode.split('-')[1]) if mode.startswith('target-') and mode!='target-selective' else 1
    factors=[16 if 12<=2*k<=34 else 1 for k in range(21)] if mode=='target-selective' else [factor]*21
    theta=[((a+b)/2-(b-a)/(2*f),(a+b)/2+(b-a)/(2*f)) for (a,b),f in zip(full_theta,factors)]
    boxes20=B+[quant(coeff(j),S) if mode=='historical-grid' else coeff(j) for j in (19,20)]
    if mode=='exact-division-17-20':boxes20=raw[:-3]+[coeff(j) for j in range(17,21)]
    if shared: boxes20=from_theta(theta)
    TC=[(a+b)/2 for a,b in theta]; TE=[add(b,neg(rat(c))) for b,c in zip(theta,TC)]
    C=[(a+b)/2 for a,b in boxes20]; E=[add(b,neg(rat(c))) for b,c in zip(boxes20,C)]
    H=[];D=[];L=[];R=[]
    # Rounding at 100 decimal digits for the interval recurrence, to isolate
    # the effect of the old coefficient boxes from evaluation rounding.
    T=10**100
    for n in range(20):
        H.append((-(n+1)*C[n+1]-sum(H[k]*C[n-k] for k in range(n)))/C[0])
        D.append([(-(n+1)*(j==n+1)-sum(D[k][j]*C[n-k] for k in range(n))-sum(H[k]*(j==n-k) for k in range(n+1)))/C[0] for j in range(21)])
        L.append(quant(isum(mul(rat(D[n][j]),E[j]) for j in range(21)),T))
        R.append(quant(div(neg(add(isum(mul(R[k],boxes20[n-k]) for k in range(n)),isum(mul(L[k],E[n-k]) for k in range(n+1)))),boxes20[0]),T))
    for shift in (0,1):
        def inner(p,q):return sum(p[i]*q[j]*H[i+j+shift] for i in range(10) for j in range(10))
        P=old_basis(shift)
        A=[[inner(p,q) for q in P]+[inner(p,[F(int(k==9)) for k in range(10)])] for p in P]
        for k in range(9):
            pivot=A[k][k];A[k]=[x/pivot for x in A[k]]
            for j in range(9):
                if j!=k:
                    x=A[j][k]; A[j]=[a-x*b for a,b in zip(A[j],A[k])]
        p=[F(int(k==9))-sum(A[j][-1]*P[j][k] for j in range(9)) for k in range(10)]
        diag=inner(p,p)
        print(mode,'sector',shift,'monic reference pivot',float(diag),flush=True)
        if diag<=0:continue
        scale=10**int(round(-math.log10(float(diag))/2))
        if mode.startswith('target-') and shift==0:scale*=10
        pp=[round(x*scale*10**35)/F(10**35) for x in p];P.append(pp)
        G=[]
        for i,v in enumerate(P):
            w=[sum(v[a]*pp[b] for a in range(10) for b in range(10) if a+b+shift==n) for n in range(20)]
            ref=sum(w[n]*H[n] for n in range(20))
            dl=[sum(w[n]*D[n][j] for n in range(20)) for j in range(21)]
            l=isum(mul(rat(dl[j]),E[j]) for j in range(21))
            if shared:
                dt=[sum(dl[j]*TA[j][k] for j in range(21)) for k in range(21)]
                l=isum(mul(rat(dt[k]),TE[k]) for k in range(21))
            e=isum(mul(rat(w[n]),R[n]) for n in range(20))
            G.append(add(add(rat(ref),l),e))
            if i==9:
                j=19+shift
                half=abs(dl[j])*(E[j][1]-E[j][0])/2
                contributions=sorted(((abs(dl[k])*(E[k][1]-E[k][0])/2,k) for k in range(21)),reverse=True)
                print('largest coefficient-linear halfwidths',[(k,float(v)) for v,k in contributions[:5]],flush=True)
                if shared:
                    prim=sorted(((abs(dt[k])*(TE[k][1]-TE[k][0])/2,2*k) for k in range(21)),reverse=True)
                    print('largest shared theta halfwidths',[(k,float(v)) for v,k in prim[:5]],flush=True)
                corner=[boxes20[k][0 if dl[k]>0 else 1] for k in range(21)]
                if shared:
                    tc=[theta[k][0 if dt[k]>0 else 1] for k in range(21)]
                    corner=[a for a,b in from_theta([rat(v) for v in tc])]
                hc=[]
                for n in range(20):hc.append((-(n+1)*corner[n+1]-sum(hc[k]*corner[n-k] for k in range(n)))/corner[0])
                bad=sum(w[n]*hc[n] for n in range(20))
                assert all(a<=x<=b for x,(a,b) in zip(corner,boxes20))
                print('exact corner evaluation',float(bad),'negative',bad<0,flush=True)
                # Vary only the last coefficient, with every lower coefficient
                # fixed at its midpoint. Exact affine dependence, not a Taylor approximation.
                last_only=ref-half
                assert dl[j]==-F(j)*pp[-1]**2/C[0]
                print('last-only independent-coefficient exact value',float(last_only),flush=True)
                print('scale',scale,'ref',float(ref),'linear',tuple(map(float,l)),'remainder',tuple(map(float,e)),'last coefficient alone halfwidth',float(half), 'corner negative',ref-half<0,flush=True)
        reserves,m=reserve(shift)
        c=G[-1][0]-m
        cost=sum(mag(a)**2/w for a,w in zip(G[:-1],reserves))
        if mode=='historical-grid': assert last_only<0 and bad<0
        if mode=='shared-theta' and shift==1:assert bad<0
        if mode=='target-16':assert c>0 and cost<c
        if mode=='target-selective':assert c>0 and cost/c < (F(156,1000) if shift else F(2,1000))
        print('scale-free necessary budget ratio',float(cost/G[-1][0]) if G[-1][0]>0 else 'not applicable',flush=True)
        print('prefix min',float(min(reserves)),'new surplus',float(c),'cross cost',float(cost),'Gamma',float(cost/c) if c>0 else 'not applicable',flush=True)
