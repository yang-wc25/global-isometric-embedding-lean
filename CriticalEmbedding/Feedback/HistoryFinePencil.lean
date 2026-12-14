import CriticalEmbedding.Feedback.HistoryRetainedWords

/-! # Fixed fine reference for the surviving physical pencil

The original draw tested this very reference wavelength. Deleting
zero masses only renames the surviving indices. In particular there
is no rescaling of a previously measured determinant.
-/

noncomputable section
open Set Function Manifold Bundle
open scoped BigOperators ContDiff Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Installation
variable {n stage levels : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "Cov" => StrongDual ℝ (CriticalEmbedding.E n)

theorem history_fine_pencil {J : Type*} [Fintype J] [DecidableEq J]
    (par : PhysicalFeedbackParameters n stage) (h : ℝ)
    (family : Fin levels → PhysicalBand n M) {Bank : Fin levels → Type*}
    (slot : ∀ t, Fin (family t).count ↪ Bank t)
    (same : ∀ t i, (family t).wavelength i = (bandWidth par levels h (t.val+1))^2)
    (pencil : (Σ t, Bank t) → Cov → Matrix J J ℝ)
    (frozen : (Σ t, Bank t) → (Σ t, Bank t) → Cov)
    (m : Fin (Fintype.card (Label family)) →₀ ℤ) :
    let idx := historyRetainedIndex family slot
    let full := m.embDomain idx
    let reference := h^(blockExponent stage+2*par.β)
    let scale := fun t : Fin levels => (bandWidth par levels h (t.val+1))^2
    (∃ a ∈ full.support,
      let coeff := fun b : Σ t, Bank t => (full b:ℝ)*(reference/scale b.1)
      (∀ b ∈ full.support, 0 < reference ∧ reference ≤ scale b.1 ∧
        h^(2*par.β) ≤ |coeff b| ∧ |coeff b| ≤ 4) ∧
      h^par.detLoss < |(pencil a (∑ b ∈ full.support, coeff b • frozen a b)).det|) →
    ∃ i ∈ m.support,
      let coeff := fun j => (m j:ℝ)*(reference/wave family j)
      (∀ j ∈ m.support, 0 < reference ∧ reference ≤ wave family j ∧
        h^(2*par.β) ≤ |coeff j| ∧ |coeff j| ≤ 4) ∧
      h^par.detLoss < |(pencil (idx i) (∑ j ∈ m.support, coeff j • frozen (idx i) (idx j))).det| := by
  intro idx full reference scale draw
  obtain ⟨a,ha,bounds,det⟩ := draw
  have support : full.support = m.support.map idx := rfl
  rw [support] at ha
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ha
  have aligned (j) : wave family j = scale (idx j).1 :=
    same (read family j).1 (read family j).2
  have signed (j) : full (idx j) = m j := by simp [full]
  refine ⟨i,hi,?_⟩
  intro coeff
  constructor
  · intro j hj
    have cost := bounds (idx j) (by rw [support]; exact Finset.mem_map.mpr ⟨j,hj,rfl⟩)
    unfold coeff
    rw [aligned j]
    rw [← signed j]
    exact cost
  · have sumEq :
        (∑ b ∈ full.support, ((full b:ℝ)*(reference/scale b.1)) • frozen (idx i) b) =
          ∑ j ∈ m.support, coeff j • frozen (idx i) (idx j) :=
      history_retained_frequency family slot scale same m reference (frozen (idx i))
    rw [← sumEq]
    exact det

#print axioms history_fine_pencil

end CriticalEmbedding.Feedback.PhysicalBand
