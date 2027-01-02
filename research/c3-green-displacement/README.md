# Green source to displacement state

Bridge from the historical N/log X conversation (13 Dec 2026, PDF pp. 63–72, 145–146) to #358.
This note is an algebraic derivation, not an all-order positivity result.

Let f_j(z)=G_j(-z) where the completed material Green profiles obey
E_(j+1)=I O_j, O_(j+1)=κ_j I E_j-I² O_j, I the tail integral;
κ_j=∫t O_j / ∫E_j and f_j=κ_j/(1-z f_(j+1)).
The initial normalization is f_0=2 sum h_i z^i.
Assume regular formal series and all denominators and eliminated pivots
nonzero in the finite prefix concerned. No positivity assumption is needed
for the algebraic identities.

Define A_j=f_j/κ_j, with constant coefficient 1.
For H_s(f) the Hankel array with entries [z^(i+j+s)]f,
the historical kernel identities give
H_0(f_j)=κ_j T(A_j) diag(1,H_1(f_(j+1))) T(A_j)^t,
H_1(f_j)=κ_j T(A_j) H_0(f_(j+1)) T(A_j)^t,
with finite truncations of the appropriate sizes and T lower triangular Toeplitz.
For a unit-lower block triangular congruence the Schur complement transforms
by the trailing diagonal block. For Toeplitz T this block is the shorter T
of the same series. Thus after m leading eliminations in either sector s,

  S_m^(s) = λ_m T(Q_m) H_s(f_(2m)) T(Q_m)^t,
  λ_m = (1/2) product_{j=0}^{2m-1} κ_j,
  Q_m = product_{j=0}^{2m-1} A_j.

Empty products equal 1. Derivation: for s=0 first remove the scalar
block in H_0, then substitute the H_1 identity without another elimination;
for s=1 first substitute H_1, then remove the scalar block in H_0.
Both routes use T(A_j)T(A_(j+1))=T(A_j A_(j+1)).
Induct on m. The original array is H_s(f_0)/2.

T(Q_m) commutes with the ordinary lower shift Z. If v=(0,c_s,c_(s+1),...)
where c_i=[z^i]f_(2m), and e=e_0, then

  g=λ_m T(Q_m)v, b=T(Q_m)e,
  Z S_m-S_m Z^t=g b^t-b g^t.

These are a valid generator pair, not necessarily the same pair as #358
(the skew product is invariant under determinant-one mixing).
The missing anchor is a=λ_m T(Q_m) H_s(f_(2m)) T(Q_m)^t e_(k-1).
All these operations can use coefficient convolutions and a Hankel action
without assembling a Hankel matrix. This identifies a route from the
material profiles; no material C3 recomputation is performed in this note.
The complete TFVD source must be synthesized before forming the ratios.
The Q_m product remains needed for action, whereas the canonical pivots alone
read off λ_m κ_(2m) and λ_m κ_(2m) κ_(2m+1).
These agree with d_i=h_0 product_{j=1}^i κ_j in the interleaved ordering.
Hence positivity of the nonzero material anchors is the direct obligation;
low displacement rank and signed algebra are not substitutes for it.
The N/log X trace relation κ_(j+1)=(μ_j-μ_(j+1))/2 locates another sufficient
obligation: strict decrease of the normalized second moments, with mass
regularity. Bounded sums do not prove every increment positive.

Run python exact.py (SymPy). Finite synthetic rational series, both sectors,
positive and signed anchor sequences, 84 Schur/displacement/anchor comparisons.
No Lean formalization in this note; next step direct C3 profile reconstruction
and interval comparison of the complete compressed action against #358.
