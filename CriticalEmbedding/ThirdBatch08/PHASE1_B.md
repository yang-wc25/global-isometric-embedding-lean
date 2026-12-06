# T8-B: actual stratum law consumer — frozen interface plan

This plan fixes a second complementary consumer beneath the existing Q02.03 node. It consumes T8-A and the third-batch #10 slicing producer. Single owned path: `CriticalEmbedding/ThirdBatch08/DominatedDiophantine.lean`. Single public name: `CriticalEmbedding.ThirdBatch08.measure_diophantine_failure_le_of_dominated_prod_Icc`. The formula using `ProbabilityTheory.cond` in the earlier design becomes a possible anonymous specialization. There is no new law, predicate or site type. At this phase the producer body and its native verification are pending.

## Exact frozen public header

```lean
open Set MeasureTheory
open scoped ENNReal

namespace CriticalEmbedding.ThirdBatch08

theorem measure_diophantine_failure_le_of_dominated_prod_Icc
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) {B : Set Y}
    (hB : MeasurableSet B) {lo hi c : ℝ} (hc : 0 < c)
    {f : Y × ℝ → ℝ} (hf : Measurable f)
    (hfloor : ∀ y ∈ B, ∀ t ∈ Set.Icc lo hi,
      c ≤ |deriv (fun u : ℝ => f (y, u)) t|)
    (Q : Measure (Y × ℝ)) (M : ℝ≥0∞)
    (hdom : Q ≤ M • (μ.prod volume).restrict (B ×ˢ Set.Icc lo hi))
    (R : ℕ) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hrange : ∀ᵐ p ∂Q, f p ∈ Set.Icc (-(R : ℝ)) (R : ℝ)) :
    Q {p | ∃ j : ℕ, 0 < j ∧ ∃ i : ℤ,
        |(j : ℝ) * f p - (i : ℝ)| < ε / (j : ℝ)^2}
      ≤ M * (μ B * (ENNReal.ofReal c)⁻¹) *
          ENNReal.ofReal (4 * (2 * (R : ℝ) + 3) * ε)

end CriticalEmbedding.ThirdBatch08
```

Here ν = (μ.prod volume).restrict D with D = B ×ˢ Icc lo hi. The source domination in hdom follows, for example, from an actual law `Q = ν.withDensity w` and `w ≤ᵐ[ν] fun _ => M`, using Mathlib's `MeasureTheory.withDensity_mono` and `MeasureTheory.withDensity_const`. No property of the scalar pushforward appears as a hypothesis.

## Dependency and event identity

Let S = boundedRatioBadSet R ε and F be the full strict failure event in the displayed conclusion. The range hypothesis identifies F and f ⁻¹' S **under Q**, so `measure_congr` gives Q F = Q (f ⁻¹' S). Apply hdom to f ⁻¹' S. Then `Measure.le_map_apply hf.aemeasurable S` bounds ν (f ⁻¹' S) by (ν.map f) S. Use TB10.N01 on this same μ, B, interval, c and f to bound (ν.map f) S by (μ B * (ofReal c)⁻¹) * volume S. T8-A bounds volume S. All inequalities multiply nonnegative extended real factors. Neither T8-A's interval covering nor TB10.N01's derivative/Jacobian slicing is repeated.

The event F is the pointwise negation of original `CriticalEmbedding.Correction.Phase1.DiophantineRatio ε (f p)`. The true ratio's window is needed Q-almost everywhere to convert F to the bounded preimage. Applying a range certificate only on a set of Q-mass less than one incurs the remainder Q(range failure) in addition to the displayed price.

## Why prefer this header to the normalized box header

| Feature | Direct law | Conditional box specialization |
|---|---|---|
| Law priced | The actual Q, allowing correlated coordinates and a bounded smooth joint density. | Uniform conditional product law P = ProbabilityTheory.cond λ D with λ = μ.prod volume. |
| Range | Q-almost everywhere. | P-almost everywhere, equivalent to ν-a.e. for finite-positive box mass. Replacing Q by P too early would strengthen the support hypothesis for original nonuniform strata. |
| Scalar domination | Derived from TB10.N01 using the same slice derivatives. | Also derived from TB10.N01; any later comparison with nonuniform Q is an additional step. |
| Nondegeneracy | The inequality uses c>0, and no positivity/finiteness of μ B, ordering of lo,hi, or normalization of Q. | The probability formula needs 0<μ B<∞ and lo<hi, equivalently positivity and finiteness of the product mass in this model. |
| Uniform coefficient | Take 0<h≤h₀≤1, η≥0 (the paper takes η>0), σ>0 and integer dᵥ≥1. Then 0<ε=h^η≤1. With M ≤ ofReal(A_den h^(−dᵥσ)), μ B ≤ ofReal(A_perp h^((dᵥ−1)σ)), R≤R₀ and c≥c_slice>0, the bound is ofReal(4(2R₀+3)A_den A_perp/c_slice · h^(η−σ)). The finite nonnegative A_den,A_perp, radius R₀ and strictly positive c_slice are fixed uniformly for every h, label of either width and comparison claimed, after fixing the permitted geometric, primary, and stratum data. For dᵥ=1 the transverse factor is h^0. Decay needs η>σ. | Instantiate Q=P and M=(λ D)⁻¹. The equality defining cond gives hdom. Cancel μ B against λ D=(μ B)*ofReal(hi−lo) to recover ofReal(4(2R+3)ε/(c(hi−lo))). |

Empty/reversed or singleton intervals make ν=0; hdom forces Q=0 even for M=∞, by the extended nonnegative scalar action on the zero measure. With μ B=0 the same conclusion holds. If μ B=∞ or M=∞ the extended-real inequality still makes sense; it can give a vacuous upper bound. In particular ε=0 forces the actual strict failure event to be empty and the displayed right side equals zero by the ENNReal multiplication convention. A strictly subunit bound gives a common good sample when Q is a probability measure, with almost-sure source and range support. It does not assemble a simultaneous good tuple across different labels.

This is one candidate with one source-law hypothesis, one quantitative output and two named upstream producers. It adds no public normalized corollary.

**Pinned density and coordinate adapters.** Given `Q = ν.withDensity w` and `hw : w ≤ᵐ[ν] (fun _ => M)`, rewrite Q and use `by simpa only [MeasureTheory.withDensity_const] using (MeasureTheory.withDensity_mono hw)` for hdom; both declarations apply to any `w : X → ℝ≥0∞` and measure ν, with no separate measurability or finiteness assumption. At M=0 the bound forces Q=0, and at M=∞ it preserves ν-null sets while imposing no finite bound on sets of positive ν-mass. For a measurable coordinate map φ, `Measure.map_mono hdom hφ` followed by `Measure.map_smul M hφ.aemeasurable` gives `Q.map φ ≤ M • ν.map φ`; a second measurable coordinate ψ combines by `Measure.map_map hψ hφ`, or for the composition identity alone use `AEMeasurable.map_map_of_aemeasurable` with ψ a.e.-measurable under Q.map φ and φ a.e.-measurable under Q (use ν and ν.map φ when transporting the reference measure). [Density order](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Measure/WithDensity.lean#L96-L105) · [Constant density](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Measure/WithDensity.lean#L198) · [Pushing scalar multiples](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Measure/Map.lean#L142-L145) · [Order and composition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Measure/Map.lean#L205-L215) · [A.e. composition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Measure/AEMeasurable.lean#L160-L164).

## Coordination and release boundary

Registered on Issue #1 as [comment 7461030493](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7461030493); the full comment was read back without a byte change. This registration does not claim any B production proof.

The fresh review used main `02d8e1bc3f2868cc16e4c3ae7ba60d3a1b49a393`, complete non-truncated tree `0b5994724369fad508263ff4ae7824636a5bd841` (12,271 entries), and Issue #1 through comment `7460985613` (640 comments). The nine root, target and configuration blobs match the already-read intake contents. No AGENTS.md or claims/ directory occurs in this tree; no alternative shared ledger is created. This path and public declaration were not present or assigned in the reviewed tree and claims.

The fixed source is `yang-wc25/global-isometric-embedding@60a95780c6dbbfca98a43b67b6837965cf17ff1d`, TeX blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`, lines 2808–2829 and 2846–2851. The original Correction and NewBatch08 owners keep the actual ratio, source coordinates, density, two-width sampling and complete Q02.03. TB10.N01 keeps the derivative/Rolle/Jacobian/Fubini producer. No shared definition, root import, Lake configuration or pin is changed.

This plan replaces the provisional normalized-box direction announced in comment `7460616403`. The direct source-law estimate is the only proposed new public declaration. Conditional uniform sampling is a specialization, not the actual nonuniform stratum law. Its proof does not assume a scalar pushforward bound: that bound must come from the genuine TB10.N01 producer on the same inputs.

At plan freeze, T8-A production strict Lean has exited 0 and its corrected independent consumers have exited 0, with actual axioms restricted to propext, Classical.choice and Quot.sound. Its Lake gates remain in progress and are logged separately. TB10.N01 still has only its phase-one files on the reviewed main; no successful upstream implementation is presumed. Implementation of this consumer starts only after this plan and its independent review are published and fully read back. Any later native acceptance must use the actual verified upstream module, not a local axiom or assumed theorem. Theorem 1 and the original geometric sampling obligations remain OPEN.
