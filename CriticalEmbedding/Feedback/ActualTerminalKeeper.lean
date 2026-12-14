import CriticalEmbedding.Feedback.ActualTerminalStrain
import CriticalEmbedding.Feedback.CovectorJets

/-! Keep the final balance and the two unentered source terms at the
same physical center. A zeroth spatial moment suffices at the exit.
No sum over differential orders or rescaled support radius is charged. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Convergence
open scoped Classical ContDiff Topology
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

/-- Use the actual rectangle at spatial moment zero. Each derivative
uses its own estimate, so the uniform price is paid only once. -/
theorem registered_terminal_visit_keeper {P m J : ℕ} (grade : J ≤ m)
    (c : X) (d : Pos) (mask gate : X → ℝ) (term : SchwartzMap X V)
    (flat : ∀ z ∈ tsupport mask, gate =ᶠ[𝓝 z] fun _ => 1)
    (held : tsupport (term : X → V) ⊆ (fun y => c+(d:ℝ) • y) ⁻¹' tsupport mask)
    {C : ℝ} (moments : ∀ p l : ℕ, p ≤ P → l ≤ m → SchwartzMap.seminorm ℝ p l term ≤ 4^p*C) :
    (∀ y, gate (c+(d:ℝ) • y) • term y = term y) ∧
    ForcingJet J d univ univ (fun z => term ((d:ℝ)⁻¹ • (z-c))) C := by
  constructor
  · intro y
    by_cases hit : y ∈ tsupport (term : X → V)
    · have one : gate (c+(d:ℝ) • y) = 1 := (flat _ (held hit)).eq_of_nhds
      rw [one,one_smul]
    · have zero : term y = 0 := image_eq_zero_of_notMem_tsupport hit
      rw [zero,smul_zero]
  have bound (l : ℕ) (hl : l ≤ J) : SchwartzMap.seminorm ℝ 0 l term ≤ C := by
    simpa only [pow_zero,one_mul] using moments 0 l (Nat.zero_le _) (hl.trans grade)
  have nn : 0 ≤ C := (apply_nonneg _ _).trans (bound 0 (Nat.zero_le _))
  have unit : ForcingJet J ⟨1,one_pos⟩ univ univ (term : X → V) C := by
    refine ⟨term.smooth'.contDiffOn,term.smooth'.contDiffOn.of_le (by simp),nn,?_⟩
    intro l hl y _
    simpa only [one_pow,pow_zero,one_mul] using
      (SchwartzMap.le_seminorm ℝ 0 l term y).trans (bound l hl)
  exact registered_fine_terminal_shift unit c d

/-- Combine the priced output of the final solve with both genuine
unentered visits. Their common bound may be zero. -/
theorem registered_terminal_last_keeper {J : ℕ} (c : X) (d : Pos) (gate : X → ℝ)
    (balance left right : SchwartzMap X V) {E A B cap : ℝ}
    (kept : ∀ y, gate (c+(d:ℝ) • y) • balance y = balance y)
    (paid : ForcingJet J d univ univ (fun z => balance ((d:ℝ)⁻¹ • (z-c))) E)
    (first : (∀ y, gate (c+(d:ℝ) • y) • left y = left y) ∧
      ForcingJet J d univ univ (fun z => left ((d:ℝ)⁻¹ • (z-c))) A)
    (second : (∀ y, gate (c+(d:ℝ) • y) • right y = right y) ∧
      ForcingJet J d univ univ (fun z => right ((d:ℝ)⁻¹ • (z-c))) B)
    (price₁ : A ≤ cap) (price₂ : B ≤ cap) :
    let last := balance + left + right
    (∀ y, gate (c+(d:ℝ) • y) • last y = last y) ∧
    ForcingJet J d univ univ (fun z => last ((d:ℝ)⁻¹ • (z-c))) (E+2*cap) := by
  intro last
  constructor
  · intro y
    change gate (c+(d:ℝ) • y) • (balance y+left y+right y) = balance y+left y+right y
    rw [smul_add,smul_add,kept y,first.1 y,second.1 y]
  rw [two_mul,← add_assoc]
  exact ForcingJet.add isOpen_univ (Subset.refl _)
    (ForcingJet.add isOpen_univ (Subset.refl _) paid (first.2.increase price₁))
    (second.2.increase price₂)

#print axioms registered_terminal_visit_keeper
#print axioms registered_terminal_last_keeper

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
