# Material Green source -> compressed Schur action and adaptive state

Continuation of #359. This uses the actual C3/48 completed material source
(rebuild.py from #353), not a fraction continued from the canonical moment
table. The source coefficients are certified by the existing C3 Gamma disk
tail bounds; no additional theta quadrature or height sweep.

## Two profiles suffice for Green transport

Let F(u) be the completed even characteristic, and put
W_j(z)=V_j(u) at u²=-z, where V_j is the cosh transform of E_j.
The historical seed O_0=tE_0 gives V_1=V_0'/u. Hence the finite jets are
W_0[k]=(-1)^k F[2k], W_1[k]=(-1)^k (2k+2)F[2k+2].
The two-step confluent Green identities give

    κ_j=W_(j+1)(0)/W_j(0)
    W_(j+2)=(W_(j+1)-κ_j W_j)/z.

Each step loses one available coefficient; constant cancellation is exact by
definition, not division by an interval containing zero. The recurrence uses
the characteristic jets, not its logarithmic derivative or Hankel matrices.
Complete source identification and boundary conditions are inherited from the
historical Green and C3 constructions; no all-order positivity is assumed.

For head H and complete tail T, both seed lanes are built separately. The
full seed is their sum, then κ is read only from the complete state. The same
κ transports both lanes; every full coefficient is checked for overlap with
the sum of the separate lanes. Because interval arithmetic duplicates
dependencies, full synthesis is also propagated directly for a tighter ball.
The first split-only diagnostic at 3600 bits/order 1000 became inconclusive
at stage 61 (zero included, not negative). The final run uses 8500 bits, order
1300, degree 128. Cutoffs 1200 and 512 are two partitions of the *same* source
with the common 1200 tail, not independent truncations; all 64 anchors and
every transported coefficient are compared. Individual native TFVD Bézout
channels are not identified here.

## Telescoping of the reference and pivot

Let n denote a material Green index in this paragraph. The fraction from
#359 is f_j=W_(j+1)/W_j, so A_j=f_j/κ_j. For a Hankel prefix of m directions,

    λ_m = W_(2m)(0)/(2 W_0(0)),
    Q_m = [W_(2m)(z)/W_0(z)]/[W_(2m)(0)/W_0(0)].

Both products in #359 telescope exactly. The pivot readout itself is
d_n=W_(n+1)(0)/(2 W_0(0)). These statements assume the needed denominators
nonzero, not positivity in infinite depth. Material.lean certifies
scalar telescope, normalized product, Green ratio and shared-channel
linearity, not the full interval program or formal series construction.

The state (g,b,a) is reconstructed by convolutions from Q_m, f_(2m)
and λ_m, as in #359. The generator gauge may differ from #358, so compare
the complete action, not individual generators. Last-column anchors
are compared directly. m=0 uses the Hankel coefficient array from the
material profile; neither core forms a dense matrix. The reference rows
are intentionally frozen to the historical #358 coordinates (generated
from the historical certified moment file), to isolate the new material
action. The moment file is not used for deriving W, κ, f, Q or the core.

## Recover the complete adaptive state via one enlarged action

Let S^(n+1)_m denote the material complement on monomials m,...,n.
For a frozen polynomial p of degree n, truncate its coefficients to those
indices, denoted p_tail. Then

    z=S^(n+1)_m p_tail,
    E=p_tail^t z,
    e=B_tail z[0:n-m].

The eliminated monomials do not contribute to the Schur form. This is
equivalent to the old projection formula, but no Riesz solve for the
eliminated prefix is used. All terms use the full source; H/T are not
separately projected or assigned independent anchors. The trial polynomial
is generated from the head only; the historical reference coordinates
are reused, not optimized against the new source response.
gate_probe.py tests the same adaptive updates (q,e) and reserve criterion
as #356, using source-derived E,e and action. The historical interval
control is retained solely as a comparison, not used to select the
correction or decide the new positivity bound.

## Reproduction

With the #353 moment file (SHA checked by flow.py):
    python -B probe.py /path/to/moments.txt 32
    python -B gate_probe.py /path/to/moments.txt 32

probe checks core and transformed action for all unit columns, signed
vectors, final column, and positive reserve margins. gate_probe computes
the complete adaptive state for the historical configurations. The source
calculation itself is independent of the moment file; the reference,
comparisons and trial-head construction are as described above.
No all-order positivity, constant total memory, or independent C3 tail
bound is claimed. No timing superiority claim.

## Recorded results

64 positive material anchors (minimum 3991 relative bits), 62 pivot overlaps with the historical recurrence, 64 cutoff-repartition anchor comparisons plus all coefficient overlaps. 366 action setups, 4506 unit columns (core and transformed), 366 signed-vector and final-column checks; all reserve margins positive. 4392 adaptive states passed; source-gates.csv byte-identical to #358. Five Lean axiom reports accepted.
