# Hankel displacement and a transportable Schur boundary

Continuation of #357. All moment arrays use the completed signal, not a head-only
Gram. No positivity at arbitrary order is claimed.

## Algebra

For the ordinary lower shift Z and Hankel H, ZH-HZ^t = ve_0^t-e_0v^t,
where v=(0,h_s,...,h_(s+n-2)). The interior vanishes entry by entry.

Partition H into J,C^t; C,D, with a nonsingular leading m-by-m block J.
Put P=[-CJ^-1,I], L=[I;0], S=PHP^t. Then PH L=0, and
PZ=Z_k P+E L^t for some E, because Z has zero upper-right block and
lower-right block Z_k. Transposition gives the other cross term. Thus

    Z_k S-S Z_k^t = g b^t-b g^t,  g=Pv, b=Pe_0.

Both generators are transported together; rank is at most two.
If B is the lower triangular reference, the residual action is
A=B_tail S B_tail^t. The proper shift is T=B_tail Z_k B_tail^-1,
not Z_k. The same two-generator law holds with B_tail g, B_tail b.
Exact.py shows a positive definite 4-by-4 Hankel whose diagonal
congruence has ordinary-shift displacement determinant 13456 (rank four),
but conjugated-shift displacement rank two.

The generators alone do not identify S: e_(k-1)e_(k-1)^t has zero
displacement. Preserve a=S[:,k-1]. This is sufficient, not a proof of
minimality. With reversal Jrev, let F=S Jrev; its columns satisfy
F[:,0]=a and F[:,j+1]=Z_k F[:,j]-g rev(b)[j]+b rev(g)[j].
Let L(v) denote lower triangular Toeplitz convolution and U(v) the
strict upper triangular Toeplitz operation, U(v)[i,j]=v[j-i-1] for j>i.
Then, with x=rev(p),

    Sp = L(a)x - L(g)U(rev(b))x + L(b)U(rev(g))x.

This follows by unrolling the column recurrence and regrouping the
finite sum. All five convolutions use Arb polynomial arithmetic.
The alternative m=0 stores raw Hankel moments and uses one convolution.

## Incremental elimination

Given a nonzero first pivot c_0 and c=S[:,0], let t=c[1:]/c_0.
The next state is

    (g',b',a')=(g[1:]-t*g[0], b[1:]-t*b[0], a[1:]-t*a[0]).

This is simply P_step times each array; the last column of the Schur
complement follows the same rule. The new column c can be obtained
from the convolutional action on e_0. The recurrence need not retain
the original moments or eliminated prefix for the action. Pivots must
be certified nonzero; recurrence alone does not establish positivity.
Interval widths may grow and require adaptive precision/rebuilding.

## Relation to TFVD and cutoff

The completed moments enter before construction of P or the reference.
Initial residual and energy still use the #357 setup, which synthesizes
head+tail before projection and quadratic readout. All corrections use
the full action. No claim is made that these generators individually
identify the four native Bézout channels. Cutoff invariance of the
completed operator implies invariance of the *exact* generators for a
fixed coordinate choice; interval representations can differ.
The nonlinear elimination is not distributed over head and tail.

## Storage and cost

For m>0 the persistent action has 3n recurrence-reference slots + 3k
boundary slots, k=n-m. For m=0 it has 5n-1 slots. Compare #357
(5n-1+3m) and the symmetric dense triangle k(k+1)/2.
Choose the minimum; displacement is not always the best representation.
The slot model excludes temporaries, reserve vectors, source/setup and
the adaptive residual/energy. No constant-memory claim.
The convolutional core complexity is that of polynomial multiplication
(five products); regenerating the reference still costs quadratic work.
benchmark.csv is an illustrative single-machine median of seven calls,
not a guarantee of speedup. Setup times are excluded.

## Reproduction

Using the #353 208-pivot moment file, from this directory:
    python probe.py /path/to/moments.txt 32
    python bench.py /path/to/moments.txt 32
    python advance_probe.py /path/to/moments.txt 32
    python exact.py

Probe uses both sectors, historical frozen references and all #356
configurations; in addition it checks every action column and a signed
test vector against the #357 action for each distinct setup.
Advance probe tests successive eliminations, comparing core and full
action against direct reconstruction. These are finite interval checks.
Lean Displacement.lean formalizes entry cancellation, abstract Schur
transport, generator transport, congruence and anchor nonuniqueness;
the convolution and implementation are not verified in Lean.

Lean validation: `./check.sh ~/csa-regularized-20270101`.

## Recorded validation

All 4,392 configurations passed; CSV byte-identical to #357. 366 distinct setups, 4,506 unit columns and 366 signed-vector checks. 104 successive eliminations checked separately in both sectors. Five Lean axiom reports accepted. Benchmark n=31,m=12: 190 -> 150 slots, 22.68 -> 20.61 ms in this run.
