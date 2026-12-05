# Next exact consumers in the retained B06 spectrum subtree

Registered after reading Issue #1 through 7441475782. These are next-batch
interfaces, not claims that the first batch has proved geometric production.

## T7: direct consumption of the published original frame

Import `CriticalEmbedding.SignedPencils.P04.HermitianCrossing` from published
main 6625cb0f0b998ada37c46741b9f28c1e6d3fa75f. Given the original actual
continuous real symmetric form S, three alternating forms A, a positive
subspace of dimension at least five and one independent three-reading point,
call `exists_positive_crossing_frame` ONCE. Pass those same witnesses and
readings to `transverse_spectral_window_of_readings`. Output the actual
whole-plane restrictions, actual complex PosDef block and actual R' > 0
on a common interval. No separate frame election proof or extra a∈P premise.

File: `SelectedFrame.lean`; dependency: published original frame -> B06 T6 -> T7.

## G7: bracket an explicitly quadratic irrational by the same actual ratio

First use Mathlib rational density to find q : ℚ with a < q+sqrt 2 < b for
any a<b. Set alpha=q+sqrt 2. Use `irrational_sqrt_two.ratCast_add` for
irrationality. Produce the concrete integer polynomial

    (q.den * alpha - q.num)^2 - 2*q.den^2 = 0,

whose leading coefficient is positive; this is not just an arbitrary irrational.

For a differentiable real function R with R'(t)>0 on a nonempty interval,
use the actual mean value theorem to obtain strictly ordered endpoint values.
Choose positive endpoints inside the noncentral part of T6's interval, retain
R>0 there, and choose alpha strictly between them. Produce a positive margin
eta with R(tMinus)+eta<alpha and alpha+eta<R(tPlus). The same endpoints and
alpha must occur in all conclusions. No requested inequality is an input.

File: `QuadraticRatioBracket.lean`; dependencies: T6, Mathlib MeanValue,
rational density and irrational_sqrt_two. The installation Diophantine bound,
actual opened Schur/physical curve and positive-Hessian producer remain outside
this auxiliary scope. No public entry, original path or shared Lake file changes.

## G1d: same physical rows restricted by the elected real pair

After checking the original team's MarkedPhaseSpan/MarkedPhasePivots sources,
the missing matrix consumer is isolated in PhysicalPairRestriction.lean.
Reuse ConjugateInertia.physicalRealForm for S, and define J by the imaginary
part of the SAME phaseRowGram(X,F). Prove J alternating. For every complex
column map P prove phaseRowGram(XP,FP)=Pᴴ phaseRowGram(X,F) P. For the actual
real pair a,c, use its real-to-complex column matrix P to identify this with
restrictedHermitianBlock S J a c. Finally, for the same H satisfying just
H(XP)=FP, identify the actual sqrt-weighted two-column Gram with that block.
No independent copy of the row table, Gram-equality assumption, positive-H
producer, or frame election is allowed. This is a successor to G1c/I2/T4.

The G7 actual-plane consumer instantiates d(t) with the same elected
planeDiscriminant, uses planeSpectralRatio_eq as equality of whole functions
(including derivatives), and intersects its scalar radius with the T6
compatibility/PosDef radius. Its closed noncentral interval retains every
actual plane test and the uniform derivative floor.

## G1e/G7b: terminal consumers of the same established spectrum

PhysicalPairSpectrum.lean will consume G1d and the existing signed-root
theorems. Its position/covector table, pair columns and H must be the same
objects throughout. It identifies the actual weighted operator's scalar
spectral ratio with the plane ratio; an eventual same-plane phase equation
then gives equality of derivatives by Mathlib EventuallyEq.deriv_eq, without
an unnecessary assumption that H or its CFC square root is differentiable.
This does not construct H or the physical ordinary opening.

SpectralCenter.lean is a scalar consumer of G7: for a given real function f,
closed interval [l,r], positive derivative floor mu and an actual endpoint
bracket f(l)<alpha<f(r), use Mathlib IVT and mean-value bounds to produce the
unique interior t with f(t)=alpha and the quantitative inverse bound
abs(s-t) <= abs(f(s)-alpha)/mu for every s in [l,r]. Then specialize to G7's
same quadraticSurd q and same actual plane curve. This is not the
Installation module's parameter-dependent geometric center or Diophantine
estimate. No new convexity/mean-value theorem is reproved.

## R1/R2: physical compatibility inputs, without a phase-existence assumption

After checking the original BinaryCompatibility, CompatibilityContinuation,
CompatibilityNeighborhood and current marked-phase sources, isolate two
consumer nodes. They do not redo the original quadratic expansion or IFT.

R1, PhysicalCompatibilityChart.lean: for the same real-linear position and
covector maps X,F on a right space and the same b₁,b₂, construct the actual
real contraction tables Pνμ=F(bν)[:,1] dot X(bμ)[:,0] and
Qνμ=F(bν)[:,0] dot X(bμ)[:,1]. Identify the original compatibilityChart(P,Q,s)
with the actual Ω₀₁ of Xb+s*conj Xb,Fb+s*conj Fb, and its hermitianOffDiagonal
with phaseRowGram(Xb,Fb)₀₁. Then call the original compatibility_simple_root
from actual Ω₀₁=0 and Im T₀₁≠0. No independent right-basis assumption or
positive-H producer is needed for these identities.

R2, PhysicalCompatibilityForms.lean: define A,B as the real/imaginary real
bilinear forms of the SAME Ω=XᵀF−FᵀX, prove them alternating, and prove the
selected real pair's Ω matrix is zero from its two actual A/B readings.
Provide the matrix/conjugation covariance needed to retain independence of
the same three evaluation rows (A,B,J) after the I2 sign choice. Reuse the
existing matrix-pair and sign-scaling APIs; do not assume compatibility from
an H whose existence itself requires compatibility. The original positive
Hessian existence producer remains the original team's responsibility.

## E1: one election from the same physical table

PhysicalPlaneElection.lean will compose already assigned producers rather
than select any new unrelated frame. Inputs are actual X,F, rank(Re T)≥9,
and existence of one independent evaluation of physicalReadingForms(X,F).
I2 selects original versus conjugated X,F and a positive ≥5-dimensional P;
R2 preserves the same three-reading independence through that choice.
Call the original exists_positive_crossing_frame exactly once on these
selected tables and pass its same a,c₀,c₁/readings to SpectralCenter.
The output retains the table choice and produces the closed noncentral
interval, one positive quadraticSurd, its margins and unique center, and
for every interval parameter the actual two-column Ω=0, phaseRowGram.PosDef
and the ratio derivative floor. The matrix Ω conclusion comes from R2's
actual A/B readings, not from a hypothetical H. H existence and the
actual physical pencil/table production remain upstream and are not inputs
disguised as a proof of the global theorem.

## R3: commute the same right input with the same real left restriction

After the R1/R2 registrations and a fresh check of all 207 Issue comments,
isolate PhysicalLeftRestriction.lean. For a real-linear table map
M : W →ₗ[ℝ] Matrix ι κ ℝ and the same real a,c : κ → ℝ, define
restrictPhysicalLeftPair M a c as right multiplication by the actual real
two-column matrix [a,c], using Matrix.mulRightLinearMap and LinearMap.comp.
Prove that physicalRightColumns of this map at the same b : Fin 2 → W
equals columnsOfRealImag (M (b 0)) (M (b 1)) * realPairColumns a c.
Only the contracted left index κ needs Fintype; no right-basis independence,
ambient finiteness or extra phase assumption is introduced. This is the
missing semantic exchange needed to feed R2's actual compatibility and
Gram identity into R1. The complex right-chart parameter and real
left-plane parameter remain distinct. The proof agent owns this new file;
all already frozen sources remain unchanged.
