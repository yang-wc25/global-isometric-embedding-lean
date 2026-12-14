import CriticalEmbedding.Feedback.HistoryRetainedWords

/-! # The same surviving reference and pencil after deleting zero masses

The reference and the fastest letter were already chosen on the
original angular draw. Carry both back to the installed labels.
The determinant is evaluated at the same covector in the same frame.
-/

noncomputable section
open Set Function Manifold Bundle
open scoped BigOperators ContDiff Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
variable {n levels : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "Cov" => StrongDual ℝ (CriticalEmbedding.E n)

theorem history_retained_pencil {J : Type*} [Fintype J] [DecidableEq J]
    (family : Fin levels → PhysicalBand n M) {Bank : Fin levels → Type*}
    (slot : ∀ t, Fin (family t).count ↪ Bank t)
    (scale : Fin levels → ℝ)
    (same : ∀ t i, (family t).wavelength i = scale t)
    (pencil : (Σ t, Bank t) → Cov → Matrix J J ℝ)
    (frozen : (Σ t, Bank t) → (Σ t, Bank t) → Cov)
    (low gap : ℝ)
    (m : Fin (Fintype.card (Label family)) →₀ ℤ) :
    let idx := historyRetainedIndex family slot
    let full := m.embDomain idx
    (∃ a ∈ full.support, ∃ fast ∈ full.support,
      let coeff := fun b : Σ t, Bank t => (full b:ℝ)*(scale fast.1/scale b.1)
      (∀ b ∈ full.support, 0 < scale fast.1 ∧ scale fast.1 ≤ scale b.1 ∧
        low ≤ |coeff b| ∧ |coeff b| ≤ 4) ∧
      gap < |(pencil a (∑ b ∈ full.support, coeff b • frozen a b)).det|) →
    ∃ i ∈ m.support, ∃ fast ∈ m.support,
      let coeff := fun j => (m j:ℝ)*(wave family fast/wave family j)
      (∀ j ∈ m.support, 0 < wave family fast ∧ wave family fast ≤ wave family j ∧
        low ≤ |coeff j| ∧ |coeff j| ≤ 4) ∧
      gap < |(pencil (idx i) (∑ j ∈ m.support, coeff j • frozen (idx i) (idx j))).det| := by
  intro idx full draw
  obtain ⟨a,ha,f,hf,bounds,det⟩ := draw
  have support : full.support = m.support.map idx := rfl
  rw [support] at ha hf
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨fast,hfast,rfl⟩ := Finset.mem_map.mp hf
  have aligned (j) : wave family j = scale (idx j).1 :=
    same (read family j).1 (read family j).2
  have signed (j) : full (idx j) = m j := by simp [full]
  refine ⟨i,hi,fast,hfast,?_⟩
  intro coeff
  constructor
  · intro j hj
    have cost := bounds (idx j) (by rw [support]; exact Finset.mem_map.mpr ⟨j,hj,rfl⟩)
    unfold coeff
    rw [aligned fast,aligned j]
    rw [signed] at cost
    exact cost
  · have equality := history_retained_frequency family slot scale same m
      (wave family fast) (frozen (idx i))
    dsimp only at equality
    unfold coeff
    rw [← equality,aligned fast]
    exact det

#print axioms history_retained_pencil

end CriticalEmbedding.Feedback.PhysicalBand
