"""Exact counterexample to using the original shift after congruence."""
import sympy as s
H=s.Matrix(4,4,lambda i,j:sum(a**(i+j) for a in range(1,5)))
Z=s.zeros(4)
for i in range(1,4):
    Z[i,i-1]=1
B=s.diag(1,2,3,4)
A=B*H*B.T
T=B*Z*B.inv()
assert (Z*H-H*Z.T).rank()==2
assert (Z*A-A*Z.T).det()==13456
assert (T*A-A*T.T).rank()==2
# Verify the elimination law for every nonempty remaining suffix.
v=s.Matrix([0,4,10,30])
e=s.eye(4)[:,0]
for m in (1,2,3):
    J,C,D=H[:m,:m],H[m:,:m],H[m:,m:]
    P=(-C*J.inv()).row_join(s.eye(4-m))
    S=D-C*J.inv()*C.T
    g,b=P*v,P*e
    W=Z[m:,m:]
    assert W*S-S*W.T==g*b.T-b*g.T
print("rank 2 -> naive rank 4 -> conjugated rank 2; all suffixes verified")
