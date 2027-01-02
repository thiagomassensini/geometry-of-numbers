"""Frozen head reference, signed tail homotopy; no completed-source fitting.
Run with python-flint 0.8.0, without -O.
"""
import sys, csv, math, hashlib
from pathlib import Path
from fractions import Fraction
from flint import arb, arb_series, arb_mat, ctx
sys.path.insert(0, str(Path(__file__).resolve().parent.parent/'c3-age'))
from rebuild import head_and_factor, material_coefficients, material_tail

N=24
ctx.prec=2200
ctx.cap=4*N+1
if not __debug__: raise RuntimeError("run without -O")
assert len(sys.argv)==3
path=Path(sys.argv[1])
assert hashlib.sha256(path.read_bytes()).hexdigest()=="1f9ce638af931148acc9b948c0cec2317bb109a3281d1f73f71c3d515eb5450d"
full=[arb(x) for x in path.read_text().splitlines()][:2*N]
out=Path(sys.argv[2]);out.mkdir(exist_ok=True,parents=True)
z=arb_series([0,1])
def getmom(q):
    return [(-1)**(k+1)*q[2*k+1] for k in range(2*N)]
def polar(H,T,l):
    # Four numerator and denominator terms; the quotient is read AFTER
    # synthesizing the source. These are product channels, not a claimed
    # identification with the native TFVD Bezout channels.
    a,b=H,T*l
    A,B=a.derivative(),b.derivative()
    num=(A*a+A*b)+(B*a+B*b)
    den=(a*a+a*b)+(b*a+b*b)
    assert den[0]>0
    return -num/(2*den)
def matrix(h,s,n):
    return arb_mat([[h[i+j+s] for j in range(n)] for i in range(n)])
def gram(B,h,s):
    return B*matrix(h,s,B.ncols())*B.transpose()
def fixed(x,digits):
    if digits==0:return x.mid()
    b,e=x.mid().man_exp(); scale=10**digits
    return arb(round(Fraction(int(b))*Fraction(2)**int(e)*scale))/scale
def head_basis(h,s):
    # The entire proposal depends only on the head. Allow a signed pivot,
    # but stop if it is unresolved; a negative pivot is not positivity.
    mid=[x.mid() for x in h]; p=[arb(1)]; prev=[];last=None; P=[];signs=[]
    for r in range(N):
        sq=[arb(0)]*(2*r+1)
        for i,x in enumerate(p):
            for j,y in enumerate(p):sq[i+j]+=x*y
        def energy(k):return sum(x*mid[k+i] for i,x in enumerate(sq)).mid()
        d=energy(s)
        if not (d>0 or d<0):break
        signs.append(1 if d>0 else -1)
        P.append([x/abs(d).sqrt() for x in p])
        if r==N-1:break
        alpha=(energy(s+1)/d).mid()
        beta=(d/last).mid() if r else arb(0)
        q=[arb(0)]+p
        for i,x in enumerate(p):q[i]-=alpha*x
        for i,x in enumerate(prev):q[i]-=beta*x
        prev,p,last=p,[x.mid() for x in q],d
    return P,signs
def asmat(P,digits):
    n=len(P)
    B=arb_mat([[fixed(x,digits) for x in p]+[arb(0)]*(n-len(p)) for p in P])
    assert all(B[i,i]>0 or B[i,i]<0 for i in range(n))
    return B
def schur(G,report=False):
    # LDL on a positive prefix, keep the actual Schur cost, not pairwise proxy.
    n=G.nrows()
    A=arb_mat(G); result=[]; failure=None
    for i in range(n):
        d=A[i,i]
        if not d>0:
            failure=d;break
        C=G[i,i]
        assert C>0
        result.append((d,(C-d)/C))
        for j in range(i+1,n):
            for k in range(j,n):
                v=A[j,k]-A[j,i]*A[i,k]/d
                A[j,k]=v;A[k,j]=v
    return (result,failure) if report else result
def fmt(x):return x.str(12)
def maxabs(xs):return max([arb(0)]+[x.abs_upper() for x in xs])
def write(writer,row):writer.writerow(row)
with (out/'summary.csv').open('w') as f,(out/'pairs.csv').open('w') as pfile,(out/'steps.csv').open('w') as sf,(out/'terminal-intervals.csv').open('w') as tf:
    w=csv.writer(f,lineterminator='\n');pw=csv.writer(pfile,lineterminator='\n')
    sw=csv.writer(sf,lineterminator='\n')
    tw=csv.writer(tf,lineterminator='\n')
    write(tw,['cutoff','sector','k','independent_prefix','shared_factor_prefix','last_pivot'])
    write(sw,['cutoff','sector','digits','lambda','n','head_diagonal','material_diagonal','readout_diagonal','max_material_cross','pivot','innovation_fraction'])
    write(w,['cutoff','sector','digits','lambda','n','head_positive_prefix','head_negative_count','lambda_positive_prefix','direct_positive_prefix','raw_tail_endpoint_prefix','first_failed_pivot','max_head_cross','max_delta_cross','max_full_cross','max_schur_cost_fraction'])
    write(pw,['cutoff','sector','digits','lambda','i','n','head_cross','delta_cross','readout_cross','diagonal'])
    # Use exact historical cutoff acceleration. Source cutoffs and Gamma
    # orders deliberately varied; remainder included in every tail.
    references=[]
    for M,order in [(128,240),(256,400),(512,700),(1200,1000)]:
        head,factor=head_and_factor(M,z)
        H=factor*head
        h0=getmom(polar(H,arb_series([0]),arb(0)))
        proposals=[head_basis(h0,s) for s in (0,1)]
        references.append((M,order,head,factor,H,h0,proposals))
    # Only after all four proposals are frozen, recover the deep tail.
    deephead=references[-1][2]
    deeptail,deep_error=material_tail(1200,z,material_coefficients(1000),4*N,wide_disk=True)
    for M,order,head,factor,H,h0,proposals in references:
        raw,error=(deeptail,deep_error) if M==1200 else material_tail(M,z,material_coefficients(order),4*N,wide_disk=True)
        Traw=factor*raw
        # Cutoff independence: tail_M = head_1200 - head_M + tail_1200.
        # This does not modify the reference head or the frozen coefficients.
        T=factor*(deephead-head+deeptail)
        assert all(T[k].overlaps(Traw[k]) for k in range(4*N+1))
        raw_endpoint=getmom(polar(H,Traw,arb(1)))
        assert all(raw_endpoint[k].overlaps(full[k]) for k in range(2*N))
        print('cutoff',M,'remainder',error.str(6),flush=True)
        for s,(P,signs) in enumerate(proposals):
            for digits in (0,35,50):
                B=asmat(P,digits); n=len(P)
                G0=gram(B,h0,s); Gfull=gram(B,full,s)
                rawpos=len(schur(gram(B,raw_endpoint,s)))
                headpos= len(schur(G0))
                assert headpos<n and G0[headpos,headpos]<0
                labels=['0','0.5','0.9','0.99','0.999','1']
                if digits==50:
                    labels += ['1-1e-'+str(k) for k in range(4,65,4)]
                for label in labels:
                    l=1-arb(label[2:]) if label.startswith('1-') else arb(label)
                    h=getmom(polar(H,T,l))
                    # Exact rational-function difference, evaluated as a series;
                    # completion cancels in ratio, no subtracting independent logs.
                    delta=[arb(0)]*(2*N) if l==0 else getmom(-(H*T.derivative()-H.derivative()*T)*l/(2*H*(H+T*l)))
                    assert all(h[k].overlaps(h0[k]+delta[k]) for k in range(2*N))
                    if l==1:assert all(h[k].overlaps(full[k]) for k in range(2*N)),M
                    D=gram(B,delta,s); G=gram(B,h,s)
                    assert all(G[i,j].overlaps(G0[i,j]+D[i,j]) for i in range(n) for j in range(n))
                    if l==1: assert all(G[i,j].overlaps(Gfull[i,j]) for i in range(n) for j in range(n))
                    # Independent full-source reconstruction tightens endpoint
                    # evidence, but the tail-side defect itself stays untouched.
                    direct,failure=schur(G,True)
                    S=schur(Gfull if l==1 else G)
                    if l==1:assert len(S)==n and len(direct)==n, (M,s,digits,len(direct))
                    cost=maxabs([v for _,v in S])
                    pairs=[(i,j) for j in range(n) for i in range(j)]
                    write(w,[M,'HK'[s],digits,label,n,headpos,signs.count(-1),len(S),len(direct),rawpos,("none" if failure is None else fmt(failure)),
                        fmt(maxabs([G0[i,j] for i,j in pairs])),
                        fmt(maxabs([D[i,j] for i,j in pairs])),
                        fmt(maxabs([G[i,j] for i,j in pairs])),fmt(cost)])
                    for j in range(n):
                        pivot=fmt(S[j][0]) if j<len(S) else 'unresolved-or-negative'
                        # compute pivot/diagonal directly, rather than 1-cost
                        innovation=fmt(S[j][0]/(Gfull[j,j] if l==1 else G[j,j])) if j<len(S) else ''
                        write(sw,[M,'HK'[s],digits,label,j+1,fmt(G0[j,j]),fmt(D[j,j]),fmt(G[j,j]),fmt(maxabs([D[i,j] for i in range(j)])),pivot,innovation])
                    if l==1:
                        for i,j in pairs:write(pw,[M,'HK'[s],digits,label,i+1,j+1,fmt(G0[i,j]),fmt(D[i,j]),fmt(G[i,j]),fmt(G[j,j])])
                    if digits==50 and l==1:
                        print(M,'HK'[s],n,'head positive',headpos,'full positive',len(S),'delta',fmt(maxabs([D[i,j] for i,j in pairs])),'Schur cost',fmt(cost),flush=True)

                if digits==50:
                    # Entire interval lambda in [1-10^-k,1]; retain lm
                    # directly rather than subtracting two nearby balls.
                    W=H*T.derivative()-H.derivative()*T
                    for k in range(4,81,4):
                        eps=arb(10)**(-k)
                        lm=arb(-eps/2,eps/2)
                        l=1+lm
                        kernel=-W/(2*(H+T)*(H+T*l))
                        gap=getmom(kernel*lm)
                        hh=[a+b for a,b in zip(full,gap)]
                        I=schur(gram(B,hh,s))
                        # Preserve the common missing fraction until completing
                        # every bilinear contraction, rather than enclosing it
                        # independently in each moment.
                        J=schur(Gfull+gram(B,getmom(kernel),s)*lm)
                        write(tw,[M,'HK'[s],k,len(I),len(J),fmt(J[-1][0]) if J else 'none'])
