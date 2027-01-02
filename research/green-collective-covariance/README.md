# Collective covariance, product tilt and common insertion budget

Continuation of #365. No positive spectral representation of the C3
moment sequence is assumed. The historical spatial covariance note was
not recovered in this run; no identification with that particular
covariance is claimed.

## Algebraic functional and polarization

Let L[x^j]=h_j be the real polynomial moment functional obtained after
complete C3 synthesis and connected logarithmic readout. Define
tau(n,s)=det[h_(i+j+s)]_(i,j<n), tau(0,s)=1. On multivariate monomials
define L^{tensor n}[prod x_i^k_i]=prod h_(k_i), extended linearly.
With P=prod x_i and Vandermonde Delta,

    n! tau(n,s)= L^{tensor n}[P^s Delta^2].

Expanding Delta twice, one can permute tensor variables in one permutation
sum, leaving n! times the determinant expansion. This argument requires
no positivity. In particular, if tau(n,s) is nonzero, write E for the
functional normalized by n! tau(n,s) with weight P^s Delta². Then
E[P^r]=tau(n,s+r)/tau(n,s). If E[P] != 0, set X=P/E[P].
With C=E[(X-1)^2] we have E[1]=E[X]=1 and C=R(n,s)-1.
For two algebraically independent copies under E⊗E,
C=(E⊗E)[(X-X')²]/2. Signed weights are allowed: positivity of
a squared polynomial is NOT assumed. Lean signed_pair proves the
finite signed-weight polarization; the all-order polynomial
Vandermonde expansion is a handwritten algebraic proof tested exactly
in collective.py, not a mechanized Andréief theorem.

## Shift is product tilt and a fourth-cumulant threshold

The normalized shift is E_(n,s+1)[F]=E[P F]/E[P].
Define collective cumulants C=k2, T=k3, U=k4 of normalized X by
C=E[X²]-1, T=E[X³]-3E[X²]+2,
U=E[X⁴]-4E[X³]+6E[X²]-3-3C².
These are formal cumulants of the collective signed functional, not the
theta cumulants or historical spatial material covariance.

Put A=1+C, B=1+3C+T, D0=1+6C+4T+3C², D=D0+U, g=B-A².
Three adjacent reserves are x=A, y=B/A², z=AD/B², obtained
by tilting the same functional, not assuming probability positivity.
In particular C_(n,s+1)=(C+T-C²)/(1+C)².
The complete bend K=(x-1)(z-1)/(y-1)² satisfies

    y K = C A² (A(D0+U)-B²)/(B g²).

With p=R(n-1,s+2), define
    F(target)=B²/A+target B g²/(C A³)-D0.
Then
    yK-target = [C A³/(B g²)] (U-F(target)).
For A,B,C>0, g!=0, diagonal growth is equivalent to U>F(p).
The 91% loss budget from #365 is equivalent to
    U >= F((1-alpha)y+alpha p), alpha=91/100,
when y>p>0. The entire residual is affine in the fourth collective
cumulant. In particular neither a positive nor negative U alone decides
it. The slope is positive under the specified current-prefix conditions
and no future positivity is used.

## A single common insertion functional for all four reserves

Let E0=E_(n-1,s), P0=prod_{i<n-1} x_i, with empty product 1,
and Q_x(y)=prod_{i<n-1}(y-x_i).
Adding one point gives Delta_n²=Delta_(n-1)² Q_x(y)².
Define five pairs of quantities on the same base state:
    q_r=E0[P0^r]
    f_r=E0[P0^r L_y(y^(s+r) Q_x(y)^2)],  r=0,...,4.

No independent scalar bound on the polynomial Q_x is taken. Its square
retains all its mixed terms. The algebraic tensor expansion yields
q_r=tau(n-1,s+r)/tau(n-1,s),
f_r=n tau(n,s+r)/tau(n-1,s).
Thus x=f0 f2/f1², y=f1 f3/f2², z=f2 f4/f3²,
p=q2 q4/q3². Both rows live on the same underlying (n-1)-point functional.
Set G_i=f_i f_(i+2)-f_(i+1)^2. Then

    yK-p =
    [q3² f2² G0 G2 - q2 q4 f1 f3 G1²] /
    [q3² f1 f3 G1²].

When the denominator is positive, the entire budget is a sign of one
polynomial difference of correlated products of insertion quantities.
The 91% version is the same formula with target=(1-alpha)y+alpha p,
or after clearing denominators
q3² f2^4 G0 G2 >= [(1-alpha)q3² f1 f3+alpha q2 q4 f2²] f1 f3 G1².
All sign conditions must be checked. This is a representation, not a
sign theorem for the C3 source. The actual logarithmic C3 functional
is not the positive theta measure of raw characteristic moments.

## Recorded finite tests

- 40 exact signed rational tensor and insertion Vandermonde checks
  (orders 1..4); 35 nondegenerate common-source slack tests.
- The #364 Gaussian mixture fails precisely the collective fourth
  cumulant threshold at n=1,s=1, reproducing R(2,1)<1 exactly.
- 630 C3 transitions (210 per repartition, same deep tail) passed both
  fourth-cumulant thresholds and common-source polynomial slack.
  Uses determinants only to evaluate the collective moments, not
  a new determinant-free algorithm and not independent quadrature.
- 45 negative collective fourth cumulants in each repartition;
  all satisfy their thresholds. Worst relative fourth-cumulant
  surplus (observed, margin/(|U|+|F(p)|)) ~2.69287e-6 at (1,27);
  it is not the worst consumption Gamma, which is at (5,12).
- Every I/E/T coefficient is synthesized before connected readout.
  The Vandermonde and insertion products are then retained complete.
  No individual native TFVD channel identification is claimed.

Run python -B collective.py in this directory, with python-flint.
Lean verifies two tilts, cumulant algebra, threshold factorization and
equivalence, signed pair and common slack; no analytic proof of
the C3 source-side inequality is claimed. The next challenge is a
source-specific bound on the joint insertion polynomial, not merely
more finite positivity tests.
