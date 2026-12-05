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
