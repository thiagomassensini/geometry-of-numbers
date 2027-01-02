"""Reusable prefix preconditioner and a posteriori bound on the ENTIRE tail.
Run: python border.py moments.txt 32 (flow.py validates hash of moments).
"""
import sys,csv,os
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'c3-residual-flow'))
import flow as f
from flint import arb,arb_mat,arb_series

N=f.N
STATE=os.environ.get("RESIDUAL_STATE")=="1"
assert N==32
def dot(a,b):return sum((x*y for x,y in zip(a,b)),arb(0))
def mv(A,x):return [dot(row,x) for row in A]
def fmt(x):return x.str(16)
def sq(x):return x*x
def margins(A):
    return [(A[i][i]-sum((max(A[i][j].abs_upper(),A[j][i].abs_upper()) for j in range(len(A)) if j!=i),arb(0))).lower() for i in range(len(A))]
def eliminate(A,h,t,c,m):
    # Do not lose the head/return identity in the partial readout.
    A=[row[:] for row in A];h=h[:];t=t[:]
    for k in range(m):
        d=A[k][k];assert d>0
        c-=sq(h[k]+t[k])/d
        for j in range(k+1,len(A)):
            a=A[j][k]/d
            h[j]-=a*h[k];t[j]-=a*t[k]
            for i in range(j,len(A)):
                x=A[i][j]-A[i][k]*A[k][j]/d
                A[i][j]=x;A[j][i]=x
    return [row[m:] for row in A[m:]],h[m:],t[m:],c

def gate(A,h,t,c,ctrl):
    w=margins(A)
    assert all(x>0 for x in w)
    r=[x+y for x,y in zip(h,t)]
    y=[arb(0) for _ in r]  # trial, not a solved direction
    data=[]
    e=r[:];q=arb(0)
    if STATE:
        del y,r  # carry only the residual vector and accumulated signed readout
    for it in range(9):
        if not STATE:
            Ay=mv(A,y);e=[x-z for x,z in zip(r,Ay)]
            # complete full signed contraction before taking the remainder squares
            q=2*dot(r,y)-dot(y,Ay)
        rem=sum((sq(x)/z for x,z in zip(e,w)),arb(0))
        # true residual cost lies between q and q+rem
        B=q+rem
        low=c-B;high=c-q
        assert low.lower()<=ctrl.upper() and high.upper()>=ctrl.lower()
        data.append((it,low>0,rem,B,low,high))
        if low>0:break
        if STATE:
            d=[(x/A[i][i]).mid() for i,x in enumerate(e)]
            Ad=mv(A,d)
            q+=2*dot(e,d)-dot(d,Ad)
            e=[x-z for x,z in zip(e,Ad)]
        else:
            y=[(v+x/A[i][i]).mid() for i,(v,x) in enumerate(zip(y,e))]
    return data,min(w)

refs=[]
for M in (128,256,512,1200):
    head,factor=f.head_and_factor(M,f.z)
    H=factor*head
    h0=f.getmom(f.polar(H,arb_series([0]),arb(0)))
    refs.append((M,head,factor,H,h0,[f.head_basis(h0,s)[0] for s in (0,1)]))
deep=refs[-1][1]
tail,_=f.material_tail(1200,f.z,f.material_coefficients(1000),4*N,wide_disk=True)
# Precompute independently of any new head proposal, over the already
# certified completed prefix. The nth test uses degrees strictly < n-1.
pre={}
for s in (0,1):
    P,signs=f.head_basis(f.full,s,N-1)
    assert len(P)==N-1
    # Signed reference construction does not certify any target pivot;
    # coercivity of the prefix is checked independently by row margins.
    for digits in (12,24,35):
        B0=f.asmat(P,digits)
        G=f.gram(B0,f.full,s)
        B=arb_mat([[B0[i,j] for j in range(N-1)]+[0] for i in range(N-1)])
        pre[s,digits]=(B,G)

with open('state-border.csv' if STATE else 'border.csv','w') as ff,open('state-iterations.csv' if STATE else 'iterations.csv','w') as gg:
    w=csv.writer(ff,lineterminator='\n');v=csv.writer(gg,lineterminator='\n')
    w.writerow(['cut','sector','frozen_digits','n','prefix_digits','m','iterations','certified','min_margin','remaining_energy','bound','lower','control','fraction_of_pivot'])
    v.writerow(['cut','sector','frozen_digits','n','prefix_digits','m','iteration','certified','error_budget','upper_cost','pivot_lower','pivot_upper'])
    totals={}
    for M,head,factor,H,h0,proposals in refs:
        T=factor*(deep-head+tail)
        delta=f.getmom(-(H*T.derivative()-H.derivative()*T)/(2*H*(H+T)))
        h=[x+y for x,y in zip(h0,delta)]
        assert all(x.overlaps(y) for x,y in zip(f.full,h))
        for s,P in enumerate(proposals):
            for digits in (0,35,50):
                C=f.asmat(P,digits)
                ctrl=f.schur(f.gram(C,f.full,s))
                assert len(ctrl)==N
                # Full cross readout with separate head and return; no optimal
                # correction is used to construct this array.
                for pd in (12,24,35):
                    B,G=pre[s,pd]
                    CH=B*f.matrix(h0,s,N)*C.transpose()
                    CT=B*f.matrix(delta,s,N)*C.transpose()
                    CF=B*f.matrix(f.full,s,N)*C.transpose()
                    assert all((CH[i,j]+CT[i,j]).overlaps(CF[i,j]) for i in range(N-1) for j in range(N))
                    for n in range(1,N):
                        p=[C[n,k] for k in range(n+1)]
                        c=f.diag(h0,s,p)+f.diag(delta,s,p)
                        A=[[G[i,j] for j in range(n)] for i in range(n)]
                        rh=[CH[i,n] for i in range(n)];rt=[CT[i,n] for i in range(n)]
                        for m in sorted(set((0,n//2))):
                            Q,hh,tt,E=eliminate(A,rh,rt,c,m)
                            d,margin=gate(Q,hh,tt,E,ctrl[n][0])
                            tag=(M,'HK'[s],digits,n+1,pd,m)
                            for it,ok,rem,U,low,high in d:
                                v.writerow([*tag,it,int(ok),fmt(rem),fmt(U),fmt(low),fmt(high)])
                            it,ok,rem,U,low,high=d[-1]
                            w.writerow([*tag,it,int(ok),fmt(margin),fmt(E),fmt(U),fmt(low),fmt(ctrl[n][0]),fmt(low/ctrl[n][0])])
                            key=(pd,m==0)
                            count=totals.setdefault(key,[0,0,0])
                            count[0]+=1;count[1]+=int(ok);count[2]=max(count[2],it)
        print('cut',M,'totals',totals,flush=True)
