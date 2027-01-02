from fractions import Fraction as Q
import sympy as S

def conv(a,b,N):
    return [sum((a[i]*b[k-i] for i in range(k+1) if i<len(a) and k-i<len(b)),Q(0)) for k in range(N)]

def series(k,g,N):
    f=[Q(k)]
    for i in range(1,N):
        f.append(sum((f[j]*g[i-1-j] for j in range(i)),Q(0)))
    return f

count=0
for sign in [1,-1]:
    N=16
    ks=[Q(1,i+2)*(sign if i==5 else 1) for i in range(28)]
    fs=[[Q(0)]*N for _ in range(len(ks)+1)]
    for j in reversed(range(len(ks))):
        fs[j]=series(ks[j],fs[j+1],N)
    for s in [0,1]:
        for n in range(1,7):
            H=S.Matrix(n,n,lambda i,j:fs[0][i+j+s]/2)
            for m in range(n):
                k=n-m
                P=[Q(1)]+[Q(0)]*(k-1)
                for j in range(2*m):
                    P=conv(P,[x/ks[j] for x in fs[j]],k)
                T=S.Matrix(k,k,lambda i,j:P[i-j] if i>=j else 0)
                d=Q(1,2)
                for j in range(2*m):
                    d*=ks[j]
                K=S.Matrix(k,k,lambda i,j:fs[2*m][i+j+s])
                A=d*T*K*T.T
                R=H[m:,m:] if m==0 else H[m:,m:]-H[m:,:m]*H[:m,:m].inv()*H[:m,m:]
                assert A==R
                Z=S.Matrix(k,k,lambda i,j:int(i==j+1))
                v=S.Matrix([0]+fs[2*m][s:s+k-1])
                e=S.eye(k)[:,0]
                g=d*T*v
                b=T*e
                assert Z*R-R*Z.T==g*b.T-b*g.T
                assert A[:,k-1]==R[:,k-1]
                count+=1
print(f'{count} exact rational Schur / displacement / border identities; positive and signed coefficients, both sectors')
