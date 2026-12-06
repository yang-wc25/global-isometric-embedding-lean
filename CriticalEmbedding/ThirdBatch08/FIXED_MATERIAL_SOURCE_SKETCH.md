# Same-matrix spectral failure under an interior scalar draw

This is a mathematical interface sketch. No new claim, Lean declaration or compiler result is attached. It uses the actual B06 witness from FixedMaterialDivisorReserve (Git blob 8e3ca2629cd3ee5de2ea1b461309b290dc1a91f9), the T8-B bounded-source-law estimate, and the T8-C exact equivalence when available.

**Quantifiers.** Start with the full fixed-material inputs and crossing hypotheses of B06. Destructure its existing existential once. Retain its actual functions g,H,U,V,Z and its reference material centre, crossing time, smooth hitting time τ, outer time bounds L<R, radius ρ, derivative parameter m>0, and spectral bounds 0<c<C. Retain the original target tolerance ε₀ of the single quadratic irrational at τ(p). Choose a single natural N with C/c≤N before any p, source law or requested sampling tolerance. For every p with dist(p,p₀)≤ρ, every L<a≤b<R, every actual measure Q on the scalar time line, every D∈[0,∞] such that Q≤D·(Lebesgue restricted to [a,b]), and every 0<εₛ≤min(1,c/C), set

    λ₊(t) = spectralPlus(gramCross(Z(p,t)), gramDet(Z(p,t))),
    λ₋(t) = spectralMinus(gramCross(Z(p,t)), gramDet(Z(p,t))),
    A(t)  = spectralRatio(gramCross(Z(p,t)), gramDet(Z(p,t))).

Then, as an inequality between extended nonnegative reals,

    Q{t | ¬ ShiftedCurlFloor εₛ (λ₊(t)) (λ₋(t))}
      ≤ D · (ofReal(m/2))⁻¹ · ofReal(4(2N+3)εₛ).

The shifted condition uses the original pointwise factor |λ₋(t)|. One may derive the uniform c-factor afterward. On the complement each shifted denominator is strictly nonzero, using c>0 and εₛ>0. εₛ is free in the displayed range and need not equal the specific ε₀ at the hitting time. This conclusion concerns the sampled t for each fixed p and is uniform in those p through the one set of B06 constants. There is no random draw of the material coordinate.

**Existing interval extension.** Fix p. The B06 jet statement yields continuity of A on [L,R], and m/2<deriv A(t) throughout it. Apply the existing Set.IccExtend to the restriction of A to the subtype [L,R]. Its resulting global scalar function F is continuous by continuous_IccExtend_iff and agrees with the actual A on the whole [L,R] by Set.IccExtend_of_mem. The extension always evaluates A at a point of [L,R], so its range lies in [−N,N] everywhere. For each t∈[a,b], the open interval (L,R) is a neighbourhood on which F=A. Ordinary deriv F(t)=deriv A(t), including at both endpoints a and b. Consequently |deriv F(t)|≥m/2 on [a,b]. Clamping to the smaller [a,b] instead would fail to preserve this two-sided derivative at the new endpoints. No extension or global measurability assumption on g,H,U,V,Z or the original whole-line A appears.

**Original one-dimensional law inside T8-B.** Use the one-point transverse base Unit, transverse measure δ_(), transverse set univ, scalar proposal Q′=map (t↦((),t)) Q, and observation f(u,t)=F(t). The measurable map domination, map_smul, and the following actual identity supply the T8-B source hypothesis:

    map (t↦((),t)) (volume.restrict [a,b])
      = (δ_()).prod (volume.restrict [a,b])
      = ((δ_()).prod volume).restrict (univ ×ˢ [a,b]).

The first equality is Measure.dirac_prod with restricted real Lebesgue measure, which is σ-finite. The second is Measure.prod_restrict and restrict_univ. No SFinite instance for arbitrary Q is required. Borel measurability of the clamped arithmetic event follows by a countable union of strict sublevels of continuous scalar functions; map_apply evaluates its Q′-mass as Q-mass. Since δ_()(univ)=1 and F has the same ratio range, T8-B directly gives the claimed coefficient. One can alternatively express the clamped failure as the preimage of T8-A's actual measurable boundedRatioBadSet N εₛ using the already attained global range.

**Recover the actual spectral event.** Source domination evaluated on the measurable complement of [a,b] shows Q([a,b]ᶜ)=0, including D=∞. On [a,b], B06 gives λ₋<0, c<λ₊<C and c<|λ₋|<C. The spectralRatio definition gives A=λ₊/|λ₋|. Hence c/C<A<C/c≤N, and εₛ≤c/C forces the scalar guard everywhere. T8-C now identifies ¬ShiftedCurlFloor for the same two eigenvalues with the full arithmetic failure of F on [a,b], including all positive denominators and all integer numerators. Their sets are Q-almost-everywhere equal. MeasureTheory.measure_congr applies even without any global measurability of the physical fields away from this guard. This gives the displayed bound for the actual spectral event. Using the old forward implication alone would give the containment needed for an upper bound but would omit the exact equality.

**Application boundary.** A bounded smooth proposal on a normalized interval sent to t by a nonzero contraction d supplies D=O(d⁻¹) only after including its own density normalization and its true [a,b] support. If d=r_S h^σ, εₛ=h^η, and εₛ≤min(1,c/C), the estimate has the paper's order h^(η−σ) for this scalar-draw model. Uniformity across actual angular charts, the identification of the B06 scalar crossing with a chart of the genuinely sampled angle/radius at a fixed site, transverse measured slices, and the two-width dependency graph remain additional mathematical interfaces. B06 allows constant central ξ and moving left data. Its actual Z is a witness for the stated fixed-material crossing, which alone does not establish that it parametrizes the physical proposal law in Q02.03. The new content relative to B06 would be the estimate on an actual interior draw with a specified law and the same eigenvalues. Its earlier divisor guarantee is at the exceptional single hitting time.
