# P02: current reuse and the remaining geometric and operator identifications

## Scope

This is B10's independent source and mathematical review of the high-corank
pencil argument, at target main b304a112525dc2d1864477d9b21f3902f4d808f7 and the
fixed manuscript 60a95780c6dbbfca98a43b67b6837965cf17ff1d, TeX blob
c823daa54a9eac94ac2c2fc5926082c84ab415ab. It creates no Lean declaration, claim or
native verification result. Original #6 retains P02, B03 retains its compact
parametrix/finite-factor bridges, and B04 retains the actual Hardy–Koszul and
Toeplitz constructions. B01's existing review did not transfer their ownership.
The three existing B10 direct agents found no new mathematical contradiction
in this argument. Theorem 1 remains OPEN.

The original Phase 1 audit and the later continuation must be read together:
some numerical and operator leaves missing in the early snapshot are now
present. The source-only findings below do not upgrade an unassembled
geometric interface to a theorem. [Current original-owner blueprint][blueprint] ·
[Third continuation, 36–53][continuation] · [Original #6 claim][claim6]

## 1. Exact test-plane quantifiers

For integers 1 ≤ c ≤ n put

    d = ceil(8 c³ log₂(3n) + 8 c² log₂(c+1)) + 20.

The paper asserts that every real (d+1)-dimensional test plane for every
linear real n × n pencil has a nonzero vector with corank at least c.
No symmetry, injectivity, parity of n, or transversality of that pencil is
assumed. A kernel direction, where the entire matrix is zero, is permitted.
The ambient vector space need not be finite-dimensional if the chosen test
plane is finite-dimensional.

SignedPencilScratch.RealPencilHighCorankClaim states this quantifier order.
It is a proposition definition, not a proof of the claim. Its positive finrank
equality supplies FiniteDimensional for the test plane by the separate theorem
finiteDimensional_testPlane_of_finrank. [Current signature, 9–27][signature]

The application to signed directions uses c=96. The dimension estimate only
puts this plane inside a definite plane on an absolute tail. Obtaining an
attained exact-corank-96 stratum with the required angular transversality is
a later application of the election, not an extra assumption of the universal
linear-pencil result. [Paper, 1622–1634 and 1897–1921][paper]

## 2. The first geometric K-class connection

Write ℓ for the class of the complexification of the real tautological line,
and z=ℓ−1. For integers m≥1 and N>0, the divisibility statement is

    N z = 0 in K⁰(RP^(2m−1))  ⇒  2^(m−1) divides N.

In the paper, equality in the actual bundle Grothendieck group supplies a
common stabilizing bundle. Compactness and a finite partition of unity embed
that bundle as a summand of a finite trivial bundle, so its orthogonal
complement converts the stable isomorphism into

    N λℂ ⊕ 1^s ≃ 1^(N+s).

The third continuation already supplies the finite-complement part. The
published splitting has L J=id and complement ker L; this direct complement
suffices for stabilization and is not a claim that L=J* or that the constructed
complement is orthogonal. Choosing a Hermitian orthogonal complement is an
optional mathematical realization. [Actual retraction complement][complement]
The continuation explicitly retains the preceding connection from equality in the same
geometric group completion to the common stabilizer, followed by the actual
equivariant unitary symbol and its Hardy compression. An abstract scalar
equality or a newly assumed stable isomorphism would not supply this input.
[Owner's exact boundary, 38–42][continuation] · [Paper, 1651–1673][paper]

The pulled-back complexified tautological line is an ordinary trivial line
on the antipodal sphere. In its tautological unit frame, the deck action on
the fiber is the sign representation. The invariant trace to be extracted is
a character of the actual Fredholm
operator, not just the dimension of an abstract kernel.

## 3. Spectral gaps and compact closed pieces

Under the negation of the corank conclusion, the full-rank set U₀ together
with the gaps Uⱼ={σⱼ<σⱼ₊₁}, 1≤j<c, cover the projective test plane. The small
spectral subbundles have rank j. The pencil identifies their orthogonal
complements. When K⁰ is defined only on compact spaces, first obtain a compact
closed refinement Yⱼ⊆Uⱼ, then restrict these actual bundles before using
their exterior-power identities. Empty pieces are allowed.

P02.testPlaneGapCover already takes the actual pencil A, the nominated test
plane D and the negated rank-drop conclusion, and produces the same coordinate
pencil, a covering family of compact closed Yⱼ and their inclusions in its
singular gaps. Its conclusion is about closed subsets; it does not claim to
construct a triangulation or CW subcomplexes. The owner's continuous extension
route uses those closed subsets directly. [Current theorem, 26–49][test-cover] ·
[Closed-cover plan, 6–18][closed-plan]

In the universal ring Z[L]/(L²−1), the joint evaluation
 a+bL ↦ (a+b,a−b) in Z × Z is injective. The separate evaluations each have
a kernel. Joint injectivity justifies
the integral coefficient calculation before specialization to the geometric
K ring. Taking degrees j+1 through 2j+1 and multiplying by the adjugate yields
Dⱼ z=0 on the same Yⱼ, using the unit coordinate [Λ⁰Kⱼ]=1. One must not divide
by 2 or by Dⱼ in that possibly torsion-containing ring. The actual exterior-power
Whitney identity in the same ring remains an original #6 producer.
[Paper, 1809–1837][paper] · [Continuation, 44–53][continuation]

## 4. The closed-cover product needs the actual common complex

Separate local equations Dⱼ z=0 do not on their own give the stated global
annihilator. For each piece the paper uses the actual local stable isomorphism,
extends it to a global bundle map dⱼ:Eⱼ→Fⱼ and forms the finite graded tensor
product of all these same two-term complexes.

At a covered point, at least one factor is invertible. Its reverse map supplies
a contraction of the tensor complex with the graded signs. The invertible
factor can vary from point to point. Fiberwise exactness gives locally constant
image ranks by induction along the finite complex; orthogonal complements
split the resulting exact bundle sequences. The alternating class is zero,
namely

    (∏ⱼ Dⱼ) z^c = 0.

Now z²=−2z gives the positive global annihilator
I=2^(c−1)∏ⱼDⱼ. The number of factors is c, including the full-rank gap j=0.
[Paper, 1873–1899][paper]

The owner's alternative construction first combines local continuous
contractions by a finite partition of unity, then normalizes h to h d h.
Its documented algebraic hypotheses are d²=0, dh+hd=p, dp=d and ph=h;
the intended conclusions are (hdh)²=0, d(hdh)+(hdh)d=p and (d+hdh)²=p.
These ring identities are already explicitly reserved by the original owner.

For such a partition, use open neighborhoods where the extended factor is
actually invertible. The interiors of the original closed Yⱼ need not cover.
The extension gives inverse equations on Yⱼ, then openness of invertibility
supplies the neighborhoods. The same fixed graded ambient operator space can
then be used for the local contraction maps and their weighted sum. An
unproved local inverse or a different tensor complex in each summand would
not discharge this obligation. [Closed-cover plan, 15–33][closed-plan]

## 5. The numerical contradiction is already represented

The determinant bounds are positive for every 0≤j<c≤n:

    1 ≤ Dⱼ ≤ (j+1)! (3n)^((j+1)²).

Let H=c³log₂(3n)+c²log₂(c+1), m=floor((d+1)/2). The bounds give
log₂ I≤H+c−1, while m−1≥4H+9>H+c−1. If d=2b, the restriction used is
RP^(2b−1) and m=b. If d=2b+1, it uses RP^(2b+1) and m=b+1.
Thus 0<I<2^(m−1) contradicts the geometric divisibility conclusion.

The current P02/AnnihilatorBound.lean includes
gapAnnihilator_lt_torsionPower and torsionPower_not_dvd_gapAnnihilator.
These statements do not need to be reproved by B10, and the old early-stage
numerical gap must not be reported as current. Their application still needs
the genuine global relation I z=0 and the divisibility derived from that same
geometric z. [Current numerical source, 54–112][integer]

## 6. The actual even-to-odd operator and its character

On Hardy space tensored with the exterior algebra, let Γ be exterior parity
and let Θ be the product of exterior parity with the Hardy antipodal action.
D=δ+δ* anticommutes with Γ and commutes with Θ. The vacuum has exterior
degree zero and is fixed by Θ. The index-one operator is

    T = D|Γ⁺ : Γ⁺ → Γ⁻.

The whole self-adjoint D has ordinary index zero. Its kernel equality with the
vacuum line alone does not make that whole operator an index-one operator.

For the manuscript's m≥1, use the actual compact-square result, whose Lean
signature explicitly requires hm : 0 < m, and the original compact-parametrix
restriction theorem to obtain Fredholmness of T. This use does not assert that
the same compact-square interface handles m=0. [Exact compactness source][compact] Identify its adjoint with the
opposite restriction. The full harmonic kernel, evenness and nonzero vacuum
give ker T equal to that line and ker T*=0. The existing
fredholmIndexTrace_eq_one_of_harmonic_line accepts precisely a Fredholm T,
an intertwined source/target action, a nonzero fixed vacuum, its kernel equality
and the adjoint-kernel equality. It then gives character value one. Identifying
the whole representation also uses the actual kernel and cokernel; one
character value alone is not enough. [Current unit-index interface, 17–33][unit] ·
[Existing B03 parity handoff, 5–11][parity]

For the single example m=1, N=1 and s=0, the one-variable check is D⁺=S*.
With the stable symbol U(z)=z from the sign source to the trivial target,
T_U=S. The two orders give SS*=1−P_vac and
S*S=1. Their compact difference has the indicated minus sign, and the final
nonidentity character equation is −2=2(−1). [Existing check, 13–22][parity]

In general both paths must share one Hardy factor and the same finite
stabilizing and exterior factors. Their corners are

| Corner | Group action in the order (Hardy, stabilizing factor, exterior sector) |
| --- | --- |
| Source | τ_H ⊗ τ_V ⊗ Γ_even |
| After D⁺ first | τ_H ⊗ τ_V ⊗ Γ_odd |
| After T_U first | τ_H ⊗ τ_W ⊗ Γ_even |
| Target | τ_H ⊗ τ_W ⊗ Γ_odd |

The two orders differ by a compact after actual Toeplitz compression. Tensor
association, commutation and coordinate isometries must transport both arrows
and both actions into the literal model used by the finite-tensor index
theorems. The existing scalar index, an arbitrary permutation, or separate
Hardy factors would not prove this identity. Equivariant additivity yields

    V + (ind_G T_U) Λ^odd = (ind_G T_U) Λ^even + W,
    −2N = 2^m χ_(ind_G T_U)(τ).

The actual involution representations on kernel and cokernel make this trace
an integer. The arithmetic consumer uses exponent parameter t=m−1, including
t=0 at m=1. [Four-corner handoff, 24–47][parity] ·
[Composition and compact invariance][trace]

## 7. Public-source status and unchanged responsibility

The complete b304 tree does not contain the particular planned paths
P02/ProjectorGroupCompletion.lean, ProjectorRestriction.lean,
ProjectorMapExtension.lean, ClosedClassExtension.lean,
NormalizedContraction.lean, UnitaryStableSymbol.lean or
FredholmCompositionSquare.lean. The corresponding SphereKoszulSymbol,
SphereToeplitzParametrix, SphereMatrixAntipodal, SphereKoszulAntipodal,
SphereTensorToeplitzAmplification and SphereTensorToeplitzAmplifiedCompact
paths under NewBatch04 are also absent at this fixed commit. These path checks
do not dispute owner-reported local work and do not make those nodes available
for a new claim. They only prevent citing an unavailable file as an import
from this main snapshot.

The source versions reviewed here include:

| Source | Git blob |
| --- | --- |
| SignedPencils/PROOF_BLUEPRINT.md | 59332a953d3320deb921f4e890d99cf8985f8fcd |
| SignedPencils/AUDIT.md | 6c7f220fda07f749f92436fde93a5fd0fb854456 |
| SignedPencils/CLOSED_COVER_PLAN.md | da65200dff73811c00ad44a207ea149771a01a69 |
| SignedPencils/CONTINUATION_BATCH_3.md | d2a2f7c558280e55ce57bc9d8337b54b3ebb0db6 |
| Checks/PencilSignature.lean | 47e3278769fee182ad3d70049af3f83d923611db |
| P02/TestPlaneGapCover.lean | 727840797b6d6b768a5916d8ef4ba5b24dd9b387 |
| P02/AnnihilatorBound.lean | 9a912b83fb8fd05adcf68f2f9213ae03edf3684b |
| P02/FredholmUnitIndex.lean | caf52b83e4ccf5bca1b3970257af816f16b0e1ad |
| P02/FredholmTraceSector.lean | f46d16cd9120120f1eecefd7705c3b7a7783253d |
| P02/BundleComplement.lean | 5cefab01f343cea835056ea01ff6f1fada63f12c |
| NewBatch04/KoszulCompact.lean | 2789695ef3703111334a11c9460b9341a4cbfe36 |
| CompactParametrix/TOEPLITZ_PARITY_INDEX_HANDOFF.md | 305e0be4ba0ced1ae25b93714c2ba630be617e38 |

The exact missing connections are the original owners' current geometric and
operator producers. This review supplies no extra premise for the pencil
theorem or the embedding theorem, and it does not register a B10 replacement
for any of those nodes.

[paper]: https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex
[blueprint]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/b304a112525dc2d1864477d9b21f3902f4d808f7/CriticalEmbedding/SignedPencils/PROOF_BLUEPRINT.md
[continuation]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/b304a112525dc2d1864477d9b21f3902f4d808f7/CriticalEmbedding/SignedPencils/CONTINUATION_BATCH_3.md
[claim6]: https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7415623799
[signature]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/b304a112525dc2d1864477d9b21f3902f4d808f7/CriticalEmbedding/SignedPencils/Checks/PencilSignature.lean
[test-cover]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/b304a112525dc2d1864477d9b21f3902f4d808f7/CriticalEmbedding/SignedPencils/P02/TestPlaneGapCover.lean
[closed-plan]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/b304a112525dc2d1864477d9b21f3902f4d808f7/CriticalEmbedding/SignedPencils/CLOSED_COVER_PLAN.md
[integer]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/b304a112525dc2d1864477d9b21f3902f4d808f7/CriticalEmbedding/SignedPencils/P02/AnnihilatorBound.lean
[unit]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/b304a112525dc2d1864477d9b21f3902f4d808f7/CriticalEmbedding/SignedPencils/P02/FredholmUnitIndex.lean
[parity]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/b304a112525dc2d1864477d9b21f3902f4d808f7/CriticalEmbedding/CompactParametrix/TOEPLITZ_PARITY_INDEX_HANDOFF.md
[trace]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/b304a112525dc2d1864477d9b21f3902f4d808f7/CriticalEmbedding/SignedPencils/P02/FredholmTraceSector.lean
[complement]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/b304a112525dc2d1864477d9b21f3902f4d808f7/CriticalEmbedding/SignedPencils/P02/BundleComplement.lean
[compact]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/b304a112525dc2d1864477d9b21f3902f4d808f7/CriticalEmbedding/NewBatch04/KoszulCompact.lean
