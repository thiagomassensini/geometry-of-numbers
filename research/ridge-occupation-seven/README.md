# Seventh canonical Hankel pair and C2 occupation

2027-01-01. Stacked on GoN #345 (edcf6fa7a1974470adb4b66b64324e2983158367).
CSA #132 supplies the signed-occupation estimate at arbitrary fixed order.
The historical even seventh centered source certificate is reused, not replaced.

## Source and witness construction

The new odd certificate uses the actual completed-native characteristic
coefficients, not a hypothesis that moments belong to decimal boxes.
For the last coefficient, the previously derived theta integration formula gives
`c_14 = (3024 T_26 - T_28)/(4 * 28!)`.
The existing certified T26 and T28 enclosures are retained in OddSevenSource.
The exact recurrence for h is c0*h_n = -(n+1)c_(n+1) - sum_(k<n) h_k*c_(n-k).
OddSevenReference checks a rational reference recurrence and its derivative.
OddSevenEvaluation transports the linear variation and its full nonlinear
remainder, with an interval induction checked over the 14 moment indices.
OddSevenBoxes only caches the proved enclosures.

OddSevenTrial selects a rational upper triangular invertible trial matrix P,
using solves on rational references (not on the unknown exact source).
Each entry of P^t K7 P is enclosed as the complete signed double sum, before
Schur elimination. OddSevenCertificate checks these boxes and the seven
recursive Schur pivots; the determinant of P is strictly positive.
The congruence transports the resulting positive definiteness back to K7
and the existing K6/Schur criterion gives positivity of the native last pivot.
No equality to a rounded point moment, diagonal approximation, or presumed
positive source factorization is used.

RidgeOccupationSeven transports the finite pair through the established
canonical/native equality and the C2 boundary energy. The same all-order
fixed-size occupation estimate as #345 is reused; no new assumption about
the sign of the signed overlap is introduced. Compactness yields one
existential positive margin for all sizes 1..7 and both sectors, for
sufficiently late radial index and thereafter sufficiently late cutoff.
Cutoff thresholds may depend on the radial index.

The two global tests are reduced to indices n >= 7 (first unresolved size 8).
This is a finite certification, not an arbitrary-order positivity theorem,
nor an independent direct arithmetic C3 quadrature or a proof of RH.

## Reproduction

Use Lean 4.32.0 with the precompiled GoN research dependencies, including
seventh-even-centered-source and seventh-odd-canonical-source and the CSA
C2CutoffOccupation dependencies from #132. The #345 script reconstructs the
#118 boundary compatibility module in a separate directory. Run:

    bash research/ridge-occupation-seven/check.sh /path/to/csa /path/to/built-gon /path/to/csa/compiled/lib

Optionally provide as fourth argument the already verified #345 output directory.
All new proof modules are checked with warnings as errors and the audit checks
their printed axiom dependencies. Neither the main GoN CI nor a clean full build
is implied by this directed check.

The witness generator is optional; the checked Lean source is authoritative:

    python3 research/ridge-occupation-seven/generate_witnesses.py research/ridge-occupation-seven/box-input.txt

The input is a recorded Lean evaluation of historical coefficient boxes and
the theta moment 28 box. The generator uses exact rational arithmetic and
outward integer interval rounding; all its cached enclosures are checked
again in Lean, not trusted as numerical oracles.

## Directed HEX validation (2027-01-01)

All eight new Lean modules compiled with warnings as errors on Lean 4.32.0
using the already built dependencies and the #345 validation output.
The 41 printed axiom reports passed the repository axiom checker:
only propext, Classical.choice and Quot.sound (or no axioms).
The six generated files were regenerated independently and compared byte
for byte. The final trial pivot box, displayed as a rounded diagnostic,
is approximately [0.1052658031, 0.1743088600]; this is in trial coordinates,
not the original native Schur pivot. The kernel verifies strict positivity;
the decimal presentation is not a separate formal interval theorem.
