import CriticalEmbedding.Feedback.PrimaryOrderRequests
import CriticalEmbedding.Feedback.CovectorJets

/-! The original section readings and their terminal complex reconstruction.
All rectangle requests, tests and physical widths remain the original ones. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Convergence
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open scoped Classical ContDiff BigOperators
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "X" => CriticalEmbedding.E n

/-- Carry both tests and both real sections with their actual norms. -/
def RegisteredFineReading (rect : Finset (ℕ × ℕ)) (tests : Fin 2 → V)
    (F : SchwartzMap X (V →L[ℝ] ℂ)) (value : ℝ) : Prop :=
    let evaluate := fun j => ContinuousLinearMap.apply ℝ ℂ (tests j)
    let re := (ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.reCLM
    let im := (ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.imCLM
    0 ≤ value ∧
    (∀ j, (rect.sup (schwartzSeminormFamily ℂ X ℂ)) (SchwartzMap.postcompCLM (evaluate j) F) ≤
      ‖evaluate j‖ * value) ∧
    (rect.sup (schwartzSeminormFamily ℝ X (StrongDual ℝ V)))
      (SchwartzMap.postcompCLM re F) ≤ ‖re‖ * value ∧
    (rect.sup (schwartzSeminormFamily ℝ X (StrongDual ℝ V)))
      (SchwartzMap.postcompCLM im F) ≤ ‖im‖ * value

theorem RegisteredFineReading.increase {rect : Finset (ℕ × ℕ)} {tests : Fin 2 → V}
    {F : SchwartzMap X (V →L[ℝ] ℂ)} {a b : ℝ} (read : RegisteredFineReading rect tests F a)
    (le : a ≤ b) : RegisteredFineReading rect tests F b :=
  ⟨read.1.trans le,fun j => (read.2.1 j).trans (mul_le_mul_of_nonneg_left le
      (ContinuousLinearMap.opNorm_nonneg (ContinuousLinearMap.apply ℝ ℂ (tests j)))),
    read.2.2.1.trans (mul_le_mul_of_nonneg_left le
      (ContinuousLinearMap.opNorm_nonneg ((ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.reCLM))),
    read.2.2.2.trans (mul_le_mul_of_nonneg_left le
      (ContinuousLinearMap.opNorm_nonneg ((ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.imCLM)))⟩
#print axioms RegisteredFineReading.increase

set_option maxHeartbeats 12000000 in
/-- The last rectangle contains each pair (0,i) through order J.
Use the supremum separately at each derivative order. -/
theorem registered_fine_terminal_unit
    (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (N J ℓ : ℕ)
    (F : SchwartzMap X (V →L[ℝ] ℂ)) (value : ℝ) :
    let rect := registeredPrimaryRectangles ids N J (ℓ+1) (Fin.last (ℓ+1))
    let re := (ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.reCLM
    let im := (ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.imCLM
    let family := schwartzSeminormFamily ℝ X (StrongDual ℝ V)
    (rect.sup family) (SchwartzMap.postcompCLM re F) ≤ value →
    (rect.sup family) (SchwartzMap.postcompCLM im F) ≤ value →
    ForcingJet J ⟨1,one_pos⟩ univ univ (F : X → V →L[ℝ] ℂ) (2*value) := by
  intro rect re im family realPart imagPart
  have finalRect : rect = registeredPrimaryRequest ids (registeredPrimarySectionSlots ids) J := by
    change registeredPrimaryRequest ids (registeredPrimarySectionSlots ids)
      (registeredPrimaryOrder ids (registeredPrimarySectionSlots ids) N J (ℓ+1-(ℓ+1))) = _
    rw [Nat.sub_self] <;> rfl
  have direct (i : ℕ) (hi : i ≤ J) : (0,i) ∈ rect := by
    rw [finalRect]
    exact Finset.mem_union_right _ (Finset.mem_Iic.mpr
      (show ((0,i) : ℕ × ℕ) ≤ (J,J+1) from ⟨Nat.zero_le _,hi.trans (Nat.le_succ _)⟩))
  have paid (g : SchwartzMap X (StrongDual ℝ V)) (cap : (rect.sup family) g ≤ value) :
      ForcingJet J ⟨1,one_pos⟩ univ univ (g : X → StrongDual ℝ V) value := by
    have sm : ContDiff ℝ ∞ (g : X → StrongDual ℝ V) := g.smooth'
    refine ⟨sm.contDiffOn,sm.contDiffOn.of_le (by simp),(apply_nonneg _ _).trans cap,?_⟩
    intro i hi y _
    have bound : SchwartzMap.seminorm ℝ 0 i g ≤ value :=
      (Seminorm.le_finset_sup_apply (p:=family) (x:=g) (direct i hi)).trans cap
    change (1:ℝ)^i * ‖iteratedFDeriv ℝ i (g : X → StrongDual ℝ V) y‖ ≤ value
    rw [one_pow,one_mul]
    apply le_trans _ bound
    simpa only [pow_zero,one_mul] using SchwartzMap.le_seminorm ℝ 0 i g y
  have lift (f : ℝ →L[ℝ] ℂ) (iso : ∀ t, ‖f t‖ = ‖t‖)
      (g : SchwartzMap X (StrongDual ℝ V)) (cap : (rect.sup family) g ≤ value) :
      ForcingJet J ⟨1,one_pos⟩ univ univ (fun y => f.comp (g y)) value := by
    let L := (ContinuousLinearMap.compL ℝ V ℝ ℂ) f
    have norm : ‖L‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro v
      rw [one_mul]
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro q
      change ‖f (v q)‖ ≤ ‖v‖*‖q‖
      rw [iso]
      exact v.le_opNorm q
    have jet := paid g cap
    exact (ForcingJet.linear isOpen_univ (Subset.refl univ) L jet).increase
      (mul_le_of_le_one_left jet.budget.2.1 norm)
  have hr := lift Complex.ofRealCLM (fun t => by
    change ‖(t:ℂ)‖ = ‖t‖
    rw [Complex.norm_real]) (SchwartzMap.postcompCLM re F) realPart
  have hi := lift (Complex.I • Complex.ofRealCLM) (fun t => by
    change ‖Complex.I*(t:ℂ)‖ = ‖t‖
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real]) (SchwartzMap.postcompCLM im F) imagPart
  rw [two_mul]
  apply ForcingJet.congr isOpen_univ (Subset.refl univ)
    (ForcingJet.add isOpen_univ (Subset.refl univ) hr hi)
  intro y _
  apply ContinuousLinearMap.ext
  intro q
  change F y q = ((F y q).re : ℂ) + Complex.I * ((F y q).im : ℂ)
  rw [mul_comm Complex.I,Complex.re_add_im]

#print axioms registered_fine_terminal_unit

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
