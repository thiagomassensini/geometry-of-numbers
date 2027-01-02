# Theta curvature, a third-order obstruction and the cumulant tower

Continuation of #362. This proves the sufficient order-two condition by a
hybrid analytic/Arb certificate; it does not prove all-order positivity.
The completed theta density and its evenness are inherited from #362:
Phi(u)=2 exp(u/2) sum_{n≥1} (4s_n²-6s_n) exp(-s_n),
s_n=π n² exp(2u), u≥0. The boundary has already been absorbed exactly.
Write L=log Phi, D=L'-u L''. Then
(log Phi(sqrt(t)))''=-D(sqrt(t))/(4 t^(3/2)) for t>0.

## Compact range, including the origin

Derivative polynomials satisfy P_0=4s²-6s and
P_(r+1)=(1/2-2s)P_r+2s P'_r. Derivatives of Phi through fourth
order are 2 exp(u/2) times sum exp(-s_n) P_r(s_n).
On [0,1/2], 2 exp(u/2)<4. Use n=1..11 explicitly; for n≥12,
s_n≥3n²≥432. If d=deg P_r≤6, C=sum of absolute coefficients,
|P_r(s)|≤C s^d. The function s^d exp(-s) decreases for s≥432.
Thus each omitted term is bounded by 4 C (3n²)^d 2^(-3n²),
whose successive ratio ≤(13/12)^12 2^-75 < 1/2.
The entire omitted tail is bounded by 8 C 432^d 2^-432.
curvature.py encloses all these derivatives in Arb and adaptively
bisects real intervals (not a point grid). It verifies:
- on [0,1/16], -L'''' > 13 (64 boxes);
- on [1/16,1/2], D > 0 (650 boxes, least certified bound > 1.13e-5).
Evenness gives L'(0)=L'''(0)=0. Integrating L''''<-13 yields
L'''(u)<-13u; D'=-uL''' gives D(u)>13u³/3 for 0<u≤1/16.

## Entire infinite tail, no spatial sampling

For u≥1/2 put s=s_1≥8, let l_n be the log of the nth positive
mode, p_n the full normalized modal weights. Then
L'=sum p_n l'_n, L''=sum p_n l''_n + Var_p(l'_n).
Consequently D=sum p_n D_n - u Var_p(l'_n), retaining the
mixing cost. Modal derivatives are
l'_n=9/2-2s_n+6/(2s_n-3),
l''_n=-4s_n-24s_n/(2s_n-3)^2.
Hence D_n≥9/2 for u≥1/2. Center the variance at l'_1:
Var ≤ sum_{n≥2} p_n (l'_n-l'_1)^2.
For n≥2, p_n≤Phi_n/Phi_1≤2 n^4 exp(-(n²-1)s),
and |l'_n-l'_1|≤3(n²-1)s.
It follows that Var≤18 s² sum_{n≥2} n^8 exp(-(n²-1)s).
Use n^8≤256*26^(n-2), n²-1≥3+5(n-2), so the sum is at most
256 exp(-3s)/(1-26 exp(-5s))≤512 exp(-3s).
Using u≤s (exp(2u)≥1+2u) and s≥8,
u Var≤9216 s³ exp(-3s)≤9216*512 exp(-24)<9/32
(the last inequality uses exp(1)>2).
Thus D>135/32 on the entire tail. All sums/derivatives converge locally
uniformly by exponential decay; the finite variance identity passes to
the limit with finite second moments. Together with the compact certificate
this gives strict log-concavity in the square on (0,∞), extending to the
endpoint by positivity and smooth evenness. The angular reflection from
#362 now yields strictly positive second minor, hence fourth cumulant <0.
This analytic/integral reasoning and interval computation are outside Lean;
Lean proves the algebraic finite variance and cumulant identities.

## Obstruction: the same curvature is insufficient in order three

Take Phi_e(u)=exp(-u²-e u⁶), e>0. Its logarithm in the square is -t-e t³,
strictly concave for t>0. In the Gaussian half-mass normalization let
A_k(e)=integral Phi_e u^(2k)/(2k)! divided by integral exp(-u²).
A_k(0)=1/(4^k k!), A_k'(0)=-(k+1/2)_3 A_k(0).
With a=A0,b=A1,c=A2,d=A3 the raw minors are
D2=b²-2ac and D3=3abd-4ac²+b²c.
The first variation at e=0 is +15/16 for D2 and -3/256 for D3.
For an explicit non-infinitesimal example e=1/1000000, use
1-v≤exp(-v)≤1-v+v²/2 for v≥0 to enclose each A_k with exact Gaussian
moment ratios. obstruction.py confirms D2>0 and D3<0 with Arb.
This is a smooth positive, integrable, even shared density, not a C3 source.
It disproves sufficiency of the curvature condition for general order,
not positivity of the true material source.

## Exact higher-order cumulant readout

Use probabilistic cumulants k_j of the symmetrized normalized density,
not the Green anchor notation. For D_N=det H(A,B) before profile
normalization, the first identities are
12 D2/A0² = -k4,
1440 D3/A0³ = 3 k2 k6 - 10 k4²,
1209600 D4/A0⁴ = 10 k4 k8 - 21 k6².
These use the ordinary exponential series A(z)/A0=exp(sum k_(2j) z^j/(2j)!).
The Lean third and fourth identities verify this polynomial algebra.

There is an all-order triangular reduction, not an all-order sign proof.
Put g=A'/A, h_j=(-1)^j [z^j]g=(-1)^j k_(2j+2)/(2(2j+1)!).
Right multiply the N-order Hurwitz block by upper triangular Toeplitz T(1/A).
Each shifted A row becomes the corresponding unit row; each shifted B=A'
row becomes a shifted g row. The determinant of T is A0^-N.
Move the r=floor(N/2) unit rows first, then reverse remaining rows.
For N=2r the total permutation sign is (-1)^r; the surviving size-r block
is [g_(1+i+j)]. The alternating signs converting g to h cancel (-1)^r.
For N=2r+1 the total sign is +1 and the surviving size-(r+1) block
is [g_(i+j)], whose alternating signs also cancel. Hence

    D_(2r)/A0^(2r) = det [h_(1+i+j)]_(i,j<r)
    D_(2r+1)/A0^(2r+1) = det [h_(i+j)]_(i,j<r+1).

This reconnects the integral orientation to the canonical cumulant Hankel
towers directly (consistent with #361 mass/pivot identity).
It identifies the collective constraint needed at higher orders, not a
new independent characterization of their positivity. Exact rational
test cumulant_tower.py verifies 32 finite synthetic cases (orders 1..16,
two signed inputs); the general triangular argument is handwritten.
cumulants.py computes k2,k4,k6,k8 and both quadratic reserves from the
complete C3 jets (I,E,T synthesized before normalization and nonlinear
readout). The ratio 3 k2 k6/(10 k4²) ≈ 2.41071974, while
10 k4 k8/(21 k6²) ≈ 1.18572432, in each of three repartitions.
These share the deep tail and inherited C3 bounds, not independent sources.
No individual identification of native TFVD Bézout channels.

## Reproduction
Run python -B curvature.py, obstruction.py, cumulant_tower.py, cumulants.py
in this directory. Seven Lean axiom reports checked in the CSA environment.
No formal analytic proof of the infinite theta series or interval code is
claimed. Positivity of every order and transfer of the curvature condition
to higher Green profiles remain open.
