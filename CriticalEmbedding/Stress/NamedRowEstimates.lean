import CriticalEmbedding.Stress.KernelPersistenceLocal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

/-!
# The actual named-row Gram estimate near zero coupling

The score operator takes values in Euclidean space, so its squared norm is
exactly the sum of squared readings. It retains the original row names and
permits zero masks. One neighborhood works for every named list of the given
size, including when there are no such lists.
-/

noncomputable section
open Set Filter
open scoped Topology

namespace CriticalEmbedding.Stress

variable {I S : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- The given named readings, zero outside the nominated list, with the
Euclidean target norm rather than the function-space supremum norm. -/
def namedScoreOperator (s : Finset I) (row : I → S →L[ℝ] ℝ) :
    S →L[ℝ] EuclideanSpace ℝ I :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => if i ∈ s then row i else 0)

omit [Fintype I] in
@[simp] theorem namedScoreOperator_apply (s : Finset I) (row : I → S →L[ℝ] ℝ)
    (v : S) (i : I) :
    namedScoreOperator s row v i = if i ∈ s then row i v else 0 := by
  by_cases hi : i ∈ s <;> simp [namedScoreOperator, hi]

theorem namedScoreOperator_norm_sq (s : Finset I) (row : I → S →L[ℝ] ℝ) (v : S) :
    ‖namedScoreOperator s row v‖ ^ 2 = ∑ i ∈ s, (row i v) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp

theorem continuous_namedScoreOperator {X : Type*} [TopologicalSpace X]
    (s : Finset I) (row : X → I → S →L[ℝ] ℝ)
    (hrow : ∀ i, Continuous (fun x => row x i)) :
    Continuous (fun x => namedScoreOperator s (row x)) := by
  have hfamily : Continuous (fun x => fun i => if i ∈ s then row x i else 0) := by
    apply continuous_pi
    intro i
    by_cases hi : i ∈ s
    · simpa only [hi, ite_true] using hrow i
    · simpa only [hi, ite_false] using
        (continuous_const : Continuous (fun _ : X => (0 : S →L[ℝ] ℝ)))
  have hpi := (ContinuousLinearMap.piEquivL ℝ S (fun _ : I => ℝ)).continuous.comp hfamily
  exact continuous_const.clm_comp hpi

theorem continuousOn_namedScoreOperator {X : Type*} [TopologicalSpace X]
    (V : Set X) (s : Finset I) (row : X → I → S →L[ℝ] ℝ)
    (hrow : ∀ i, ContinuousOn (fun x => row x i) V) :
    ContinuousOn (fun x => namedScoreOperator s (row x)) V := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_namedScoreOperator s (fun x : V => row x)
    (fun i => continuousOn_iff_continuous_domRestrict.mp (hrow i))

variable {P K T : Type*} [TopologicalSpace P] [TopologicalSpace K] [CompactSpace K]
  [FiniteDimensional ℝ S] [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- The original common Gram floor persists on every actual nearby kernel,
uniformly over all named lists of the nominated size. -/
theorem named_row_floors_persist
    (B : P × K → S →L[ℝ] T) (row : P × K → I → S →L[ℝ] ℝ)
    (hB : Continuous B) (hrow : ∀ i, Continuous (fun z => row z i)) (p₀ : P)
    (m : ℕ) (κ : ℝ) (hκ : 0 < κ)
    (h₀ : ∀ s : Finset I, s.card = m → ∀ k v, B (p₀, k) v = 0 →
      κ * ‖v‖ ^ 2 ≤ ∑ i ∈ s, (row (p₀, k) i v) ^ 2) :
    ∀ᶠ p in 𝓝 p₀, ∀ s : Finset I, s.card = m → ∀ k v, B (p, k) v = 0 →
      (κ / 2) * ‖v‖ ^ 2 ≤ ∑ i ∈ s, (row (p, k) i v) ^ 2 := by
  apply Filter.eventually_all.mpr
  intro s
  by_cases hs : s.card = m
  · have h := kernel_norm_floor_persists B (fun z => namedScoreOperator s (row z))
      hB (continuous_namedScoreOperator s row hrow) p₀ κ hκ
      (fun k v hker => by simpa only [namedScoreOperator_norm_sq] using h₀ s hs k v hker)
    exact h.mono fun p hp _ k v hker => by
      simpa only [namedScoreOperator_norm_sq] using hp k v hker
  · exact Filter.Eventually.of_forall fun _ h => (hs h).elim

/-- A single positive coupling radius for all named lists, using continuity
only on the actual neighborhood where the row inverses are defined. -/
theorem exists_named_row_floor_interval_of_continuousOn
    (U : Set ℝ) (hU : U ∈ 𝓝 (0 : ℝ))
    (B : ℝ × K → S →L[ℝ] T) (row : ℝ × K → I → S →L[ℝ] ℝ)
    (hB : ContinuousOn B (U ×ˢ (univ : Set K)))
    (hrow : ∀ i, ContinuousOn (fun z => row z i) (U ×ˢ (univ : Set K)))
    (m : ℕ) (κ : ℝ) (hκ : 0 < κ)
    (h₀ : ∀ s : Finset I, s.card = m → ∀ k v, B (0, k) v = 0 →
      κ * ‖v‖ ^ 2 ≤ ∑ i ∈ s, (row (0, k) i v) ^ 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, |ε| < δ → ε ∈ U ∧
      ∀ s : Finset I, s.card = m → ∀ k v, B (ε, k) v = 0 →
        (κ / 2) * ‖v‖ ^ 2 ≤ ∑ i ∈ s, (row (ε, k) i v) ^ 2 := by
  have hall : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ s : Finset I, s.card = m → ∀ k v,
      B (ε, k) v = 0 → (κ / 2) * ‖v‖ ^ 2 ≤ ∑ i ∈ s, (row (ε, k) i v) ^ 2 := by
    apply Filter.eventually_all.mpr
    intro s
    by_cases hs : s.card = m
    · obtain ⟨δ, hδ, hgood⟩ := exists_kernel_floor_interval_of_continuousOn U hU B
        (fun z => namedScoreOperator s (row z)) hB
        (continuousOn_namedScoreOperator _ s row hrow) κ hκ
        (fun k v hker => by simpa only [namedScoreOperator_norm_sq] using h₀ s hs k v hker)
      apply Metric.eventually_nhds_iff.mpr
      refine ⟨δ, hδ, ?_⟩
      intro ε hε _ k v hker
      have he : |ε| < δ := by simpa only [Real.dist_eq, sub_zero] using hε
      simpa only [namedScoreOperator_norm_sq] using (hgood ε he).2 k v hker
    · exact Filter.Eventually.of_forall fun _ h => (hs h).elim
  have hboth := (show ∀ᶠ ε in 𝓝 (0 : ℝ), ε ∈ U from hU).and hall
  obtain ⟨δ, hδ, hgood⟩ := Metric.eventually_nhds_iff.mp hboth
  refine ⟨δ, hδ, fun ε hε => hgood ?_⟩
  simpa only [Real.dist_eq, sub_zero] using hε

#print axioms namedScoreOperator_norm_sq
#print axioms continuous_namedScoreOperator
#print axioms continuousOn_namedScoreOperator
#print axioms named_row_floors_persist
#print axioms exists_named_row_floor_interval_of_continuousOn

end CriticalEmbedding.Stress
