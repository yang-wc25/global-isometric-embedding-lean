import CriticalEmbedding.Coefficients.Continuation.AllMaskedListFloors
import CriticalEmbedding.Stress.SecondMarkRowRank

/-! The smaller fixed label list at the second mark, manuscript lines
1452–1458. A genuine completion supplies the subspace where both quadratic
energies agree, with the same quantitative floor. -/

namespace CriticalEmbedding.Coefficients.Continuation

open Set
open scoped Classical

variable {I W : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W]

/-- The subspace consists exactly of vectors annihilated by the added
labels. Its dimension bound adds the smaller list size before subtraction. -/
def CompletedListFloor (row : I → W →ₗ[ℝ] ℝ) (s : Finset I) (k : ℕ) (κ : ℝ) : Prop :=
  ∃ t : Finset I, s ⊆ t ∧ t.card = k ∧ ∃ U : Submodule ℝ W,
    (∀ v : W, v ∈ U ↔ ∀ i ∈ t \ s, row i v = 0) ∧
    Module.finrank ℝ W + s.card - k ≤ Module.finrank ℝ U ∧
    ∀ v ∈ U, (∑ i ∈ s, (row i v) ^ 2) = ∑ i ∈ t, (row i v) ^ 2 ∧
      κ * ‖v‖ ^ 2 ≤ ∑ i ∈ s, (row i v) ^ 2

theorem completedListFloorOfNamedGram (row : I → W →ₗ[ℝ] ℝ) (s : Finset I)
    (k : ℕ) (hs : s.card ≤ k) (hk : k ≤ Fintype.card I) (κ : ℝ)
    (hfloor : ∀ t : Finset I, t.card = k → ∀ v, κ * ‖v‖ ^ 2 ≤ ∑ i ∈ t, (row i v) ^ 2) :
    CompletedListFloor row s k κ := by
  classical
  obtain ⟨t, hst, _, ht⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ s) hs
    (show k ≤ (Finset.univ : Finset I).card by simpa using hk)
  let extra := t \ s
  let C : W →ₗ[ℝ] (extra → ℝ) := LinearMap.pi (fun i : extra => row i.val)
  have hker (v : W) : v ∈ C.ker ↔ ∀ i ∈ extra, row i v = 0 := by
    change C v = 0 ↔ _
    constructor
    · intro hv i hi
      exact congrFun hv ⟨i, hi⟩
    · intro h
      exact funext fun i => h i.val i.property
  have hcard : extra.card = k - s.card := by
    rw [show extra = t \ s from rfl, Finset.card_sdiff_of_subset hst, ht]
  have hrange : Module.finrank ℝ C.range ≤ k - s.card := by
    calc
      _ ≤ Module.finrank ℝ (extra → ℝ) := Submodule.finrank_le _
      _ = k - s.card := by rw [Module.finrank_pi, Fintype.card_coe, hcard]
  have hdim := C.finrank_range_add_finrank_ker
  refine ⟨t, hst, ht, C.ker, hker, by omega, ?_⟩
  intro v hv
  have heq : (∑ i ∈ s, (row i v) ^ 2) = ∑ i ∈ t, (row i v) ^ 2 := by
    apply Finset.sum_subset hst
    intro i hi hnot
    rw [(hker v).mp hv i (Finset.mem_sdiff.mpr ⟨hi, hnot⟩)]
    norm_num
  exact ⟨heq, (hfloor t ht v).trans_eq heq.symm⟩

variable {P V F : Type*} [TopologicalSpace P] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- On each actual marked kernel, all smaller lists retain the single
compact masked floor on their respective completion subspaces. The
second-mark span bound reuses the named-row theorem in the stress module. -/
theorem compactCompletedMaskedScores (K : Set P) (hK : IsCompact K) (B : P → V →L[ℝ] F)
    (row : P → I → V →L[ℝ] ℝ) (mask : P → I → ℝ)
    (hB : ContinuousOn B K) (hrow : ∀ i, ContinuousOn (fun z => row z i) K)
    (hmask : ∀ i, ContinuousOn (fun z => mask z i) K)
    (k₀ d k₁ : ℕ) (hbudget : k₀ + d ≤ k₁) (hcount : k₁ ≤ Fintype.card I)
    (hloss : ∀ z ∈ K, (Finset.univ.filter fun i => mask z i = 0).card ≤ d)
    (hdetect : ∀ z ∈ K, ∀ v : V, B z v = 0 → v ≠ 0 →
      ∀ t : Finset I, t.card = k₀ → ∃ i ∈ t, row z i v ≠ 0) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ z ∈ K, ∀ s : Finset I, s.card ≤ k₁ →
      let Wz := (B z).toLinearMap.ker
      let f := fun i => (mask z i • row z i).toLinearMap.domRestrict Wz
      CompletedListFloor f s k₁ κ ∧
      Module.finrank ℝ Wz + s.card - k₁ ≤ Module.finrank ℝ (CriticalEmbedding.Stress.markedRowSpan f s) := by
  obtain ⟨κ, hκ, hfixed⟩ := compactAllMaskedListFloors K hK B row mask hB hrow hmask
    k₀ d k₁ hbudget hloss hdetect
  refine ⟨κ, hκ, ?_⟩
  intro z hz s hs
  let Wz := (B z).toLinearMap.ker
  let f (i : I) := (mask z i • row z i).toLinearMap.domRestrict Wz
  have hf (t : Finset I) (ht : t.card = k₁) (v : Wz) :
      κ * ‖v‖ ^ 2 ≤ ∑ i ∈ t, (f i v) ^ 2 := hfixed t ht z hz v.val v.property
  refine ⟨completedListFloorOfNamedGram f s k₁ hs hcount κ hf, ?_⟩
  have h := CriticalEmbedding.Stress.second_mark_rank_of_named_gram f s k₁ hs hcount κ hκ hf
  change Module.finrank ℝ Wz + s.card - k₁ ≤ Module.finrank ℝ (CriticalEmbedding.Stress.markedRowSpan f s)
  omega

#print axioms completedListFloorOfNamedGram
#print axioms compactCompletedMaskedScores

end CriticalEmbedding.Coefficients.Continuation
