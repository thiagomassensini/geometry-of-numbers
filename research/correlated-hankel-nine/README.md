# Direction-resolved Schur reserve and ninth canonical Hankel pair

Stacked on #348 (273c5833056d1938e347afa8731d38e5e640295e), retaining the
source certificate #347. The eighth-order trial bases are **unchanged**.
Only the ninth column is chosen by an exact solve on the reference old Gram.
The complete signed correlation readout, including nonlinear remainder, is
used for nine new pairings per sector. All 64 old entries per sector reuse
their existing proof-backed boxes.

## Directional reserve

The scalar criterion of #348 uses a common prior margin for all directions.
Instead let the old symmetric block satisfy the quadratic form bound
G >= m I + diag(w_i), with w_i > 0. For its new border v and diagonal c,
it suffices that sum_i v_i^2/w_i <= c-m. This follows by completing all
squares separately. DirectionalReserve.step proves the pointwise statement
for arbitrary finite dimension; budget allows componentwise enclosures
after full source contraction. row_reserve proves a lower diagonal bound
via symmetric off-diagonal majorants u_ij (zero diagonal):
a_i = lower(g_ii) - sum_j u_ij; w_i=a_i-m.
The majorants use the maximum of both orientations, not an assumption that
the numerical boxes are identical. NineMargin verifies the actual ninth
border budget for the certified source, with exact rational computation
and no unproved sign premise. DirectionalReserve.transport returns the next
diagonal reserve vector: if keep_i < w_i and sum_i v_i²/(w_i-keep_i) <=
c-m-next, the enlarged block is bounded below by mI plus the retained
old reserves and next. The material certificate retains half of every old
reserve and half of the lower bound of the new diagonal surplus.

The target is the #348 floor plus its reserve at dimension nine:
m_even=0.3801 and m_odd=0.1001. Diagnostic ratios with the same prefix and
new column, in trial coordinates:

| sector | uniform #348 budget consumption | directional budget consumption |
|---|---:|---:|
| even | 0.3540603304 | 0.0068744439 |
| odd | 51.6576932262 | 0.0718447866 |

The uniform inequality is inconclusive for the odd block using these
enclosures. It is not a counterexample to positivity or necessarily to the
actual unboxed inequality. Scale changes obey beta² -> lambda² beta² and
c -> lambda² c for a fixed new vector, so scaling alone cannot remove the
limiting ratio beta²/(delta*c) of this particular upper/lower bound. The
directional criterion uses the genuine different reserves of the old
directions, rather than trying to repair a common scalar bound.

## Source and positivity

NineTheta extends the tabled theta quadrature proof through p=36 by
the stronger first-mode exponential lower bound (same grid and retained
modes). NineSource uses c17=-(4488*T32-T34)/(4*34!) and
c18=(5040*T34-T36)/(4*36!), and the earlier source boxes unchanged.
The centered recurrence encloses all 18 native moments. For the ninth
step, the extra arbitrary 10^6-unit padding in each nonlinear remainder
box was removed; the resulting outward-rounded boxes are checked again
by the kernel. This matters at the ninth order, since the previous
padding alone would amplify in the high-scale trial basis.

NineCertificate checks all nine ordered pivots and original congruence.
Diagnostic final transformed pivot boxes (rounded display):

| sector | lower | upper |
|---|---:|---:|
| even | 3.0713554778034258 | 3.1913956550448517 |
| odd | 6.303633178318251 | 10.599551737216988 |

RidgeOccupationNine transports the canonical pair through size nine,
positive boundary energy through dimension eighteen, a shared existential
late-cutoff margin, and the remaining global tests beginning at index 9
(first unresolved size 10). All-order positivity remains open. The
directional condition is sufficient and does not give an invariant
region without controlling the next reserves; it does not establish a
uniform lower spectral bound in native, unscaled coordinates. No
independent C3 quadrature or RH proof is claimed.

## Reproduction

Use Lean 4.32.0 and the compiled CSA, GoN, #345, #346 and #347 outputs:

    bash research/correlated-hankel-nine/check.sh CSA GON CSA_CARRIER SIX_OUTPUT SEVEN_OUTPUT EIGHT_OUTPUT

Optional generator (exact rational / outward integer interval arithmetic):

    python3 research/correlated-hankel-nine/generate.py research/correlated-hankel-nine/box-input.txt

The four generated modules are rechecked by Lean. The numeric ratio and
pivot display is a diagnostic; the actual directional margin and strict
pivot signs are mathematical statements in Lean. No main CI coverage
or clean full build is implied by directed validation.

## Directed HEX validation (2027-01-01)

All eleven new Lean modules passed with warnings as errors on Lean 4.32.0
using the existing compiled dependencies. All 65 printed axiom reports
passed the CSA checker (only propext, Classical.choice and Quot.sound, or
no axioms). Four generated modules reproduced byte for byte separately.
The finite ninth directional margin and stronger half-reserve statement
are both kernel-checked, not just numerical tests. The prior #348 scalar
criterion remains unchanged, and the new vector-reserve criterion is a
conditional transport theorem in arbitrary finite dimension.
