import CriticalEmbedding.Feedback.HistoryMixedCoefficients

/-! # Retaining a single draw after zero mass deletions

Use the indexing of the physical superposition itself.  A retained
letter is indexed first by its band and then by its position in the
uncut draw for that band. The embedding preserves signed multiplicity
after cancellation, all visible support incidences and the full
normalized frequency sum tested by the simultaneous draw.
-/

noncomputable section
open Set Function Manifold Bundle
open scoped BigOperators ContDiff Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
variable {n levels : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
variable (family : Fin levels → PhysicalBand n M) {Bank : Fin levels → Type*}
  (slot : ∀ t, Fin (family t).count ↪ Bank t)

def historyRetainedIndex : Fin (Fintype.card (Label family)) ↪ (Σ t, Bank t) where
  toFun i := ⟨(read family i).1,slot (read family i).1 (read family i).2⟩
  inj' := by
    have each : Injective (fun p : Label family => (⟨p.1,slot p.1 p.2⟩ : Σ t, Bank t)) := by
      rintro ⟨t,i⟩ ⟨s,j⟩ same
      have eq : t = s := congrArg Sigma.fst same
      subst s
      have sub : slot t i = slot t j := eq_of_heq (Sigma.mk.inj_iff.mp same).2
      exact congrArg (fun l => (⟨t,l⟩ : Label family)) ((slot t).injective sub)
    exact each.comp (read family).injective

#print axioms historyRetainedIndex

theorem history_retained_word
    (zone : (Σ t, Bank t) → Finset (Σ t, Bank t))
    (m : Fin (Fintype.card (Label family)) →₀ ℤ)
    (multiple : 2 ≤ m.support.card) (mass : (∑ a ∈ m.support, |(m a:ℝ)|) ≤ 4) :
    let idx := historyRetainedIndex family slot
    let full := m.embDomain idx
    (∀ a ∈ m.support, ∀ b ∈ m.support, idx b ∈ zone (idx a)) →
    2 ≤ full.support.card ∧ (∑ a ∈ full.support, |(full a:ℝ)|) ≤ 4 ∧
    (∀ a ∈ full.support, ∀ b ∈ full.support, b ∈ zone a) ∧
    (∀ a ∈ full.support, ∃ i ∈ m.support, idx i = a) ∧
    (∀ i, full (idx i) = m i) := by
  intro idx full nearby
  have support : full.support = m.support.map idx := rfl
  have same (i) : full (idx i) = m i := by simp [full]
  have pre (a) (ha : a ∈ full.support) : ∃ i ∈ m.support, idx i = a :=
    Finset.mem_map.mp (support ▸ ha)
  refine ⟨by rw [support,Finset.card_map]; exact multiple,?_,?_,pre,same⟩
  · rw [support,Finset.sum_map]
    simpa only [same] using mass
  · intro a ha b hb
    obtain ⟨i,hi,rfl⟩ := pre a ha
    obtain ⟨j,hj,rfl⟩ := pre b hb
    exact nearby _ hi _ hj

#print axioms history_retained_word

theorem history_retained_frequency
    (scale : Fin levels → ℝ)
    (same : ∀ t i, (family t).wavelength i = scale t)
    (m : Fin (Fintype.card (Label family)) →₀ ℤ)
    (fast : ℝ) (freq : (Σ t, Bank t) → StrongDual ℝ (CriticalEmbedding.E n)) :
    let idx := historyRetainedIndex family slot
    let full := m.embDomain idx
    (∑ a ∈ full.support, ((full a:ℝ)*(fast/scale a.1)) • freq a) =
      ∑ i ∈ m.support, ((m i:ℝ)*(fast/wave family i)) • freq (idx i) := by
  intro idx full
  have support : full.support = m.support.map idx := rfl
  rw [support,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro i _
  have coeff : full (idx i) = m i := by simp [full]
  have waveEq : wave family i = scale (idx i).1 :=
    same (read family i).1 (read family i).2
  rw [coeff,waveEq]

#print axioms history_retained_frequency

end CriticalEmbedding.Feedback.PhysicalBand
