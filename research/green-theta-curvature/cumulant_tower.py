"""Exact check of the all-order triangular cumulant reduction."""
import sympy as S
from fractions import Fraction as Q
count=0
for sign in (1,-1):
    for N in range(1,17):
        A=[Q(3,2)]+[Q(sign**k*(k*k+1), (k+2)**3) for k in range(1,N+1)]
        # Inverse series of A.
        inv=[1/A[0]]
        for j in range(1,N):
            inv.append(-sum(A[k]*inv[j-k] for k in range(1,j+1))/A[0])
        g=[sum((k+1)*A[k+1]*inv[j-k] for k in range(j+1)) for j in range(N)]
        h=[(-1)**j*g[j] for j in range(N)]
        H=S.Matrix(N,N,lambda i,j:0 if j<i//2 else (A[j-i//2] if i%2 else (j-i//2+1)*A[j-i//2+1]))
        T=S.Matrix(N,N,lambda i,j:inv[j-i] if j>=i else 0)
        C=H*T
        assert all(C[i,j]==(int(j==i//2) if i%2 else (g[j-i//2] if j>=i//2 else 0)) for i in range(N) for j in range(N))
        p=(N+1)//2
        s=1 if N%2==0 else 0
        K=S.Matrix(p,p,lambda i,j:h[i+j+s])
        assert H.det()/A[0]**N==K.det()
        count+=1
print(count,"exact all-order-pattern triangular reductions, orders 1--16, two signed inputs")
