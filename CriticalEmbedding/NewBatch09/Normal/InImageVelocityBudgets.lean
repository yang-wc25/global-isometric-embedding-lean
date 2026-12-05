import CriticalEmbedding.NewBatch09.Normal.InImagePositionBudgets
import CriticalEmbedding.NewBatch09.Normal.VelocitySelfGramBudget
import CriticalEmbedding.NewBatch09.Normal.SupportedNormalJets

/-! Joint position, full velocity and complete self-Gram budgets for the
same generated field, locally and under a true global support buffer. -/

noncomputable section
open Set Manifold
open scoped BigOperators ContDiff

namespace CriticalEmbedding.NewBatch09

open CriticalEmbedding.Installation
open CriticalEmbedding.Installation.NativeAccelerationJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000

variable {n p q : ℕ}
local notation "Form" => E n →L[ℝ] E n →L[ℝ] ℝ

private local instance dualNorm : NormedAddCommGroup (E n →L[ℝ] ℝ) := inferInstance
private local instance dualSpace : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
private local instance formNorm : NormedAddCommGroup Form := ContinuousLinearMap.toNormedAddCommGroup
private local instance formSpace : NormedSpace ℝ Form := inferInstance

/-- One higher input grade produces the joint tables for the same actual
position, its complete derivative, and the whole two-slot self-Gram. -/
theorem inImage_frame_velocity_selfGram_jetBudgets (μ : ℝ) (F : E n → E p)
    (frame : E n → E q →L[ℝ] E p) (strength : E n → E q →L[ℝ] E q)
    (W : E n → Form) {O : Set (E n)} (hO : IsOpen O) (J : ℕ)
    (δ : {r : ℝ // 0 < r}) (B a T KE KA : ℝ) (R : Fin q → ℝ) (ha : 0 < a)
    (hrow : ∀ i, ContDiffOn ℝ ∞
      (normalizedNormalShapeRow μ F
        (fun x => frame x (strength x (EuclideanSpace.single i 1)))) O)
    (hW : ContDiffOn ℝ ∞ W O)
    (hclass : ∀ x ∈ O, normalRowEntryMap μ F
      (fun i y => frame y (strength y (EuclideanSpace.single i 1))) x ∈
        FirstJetClass.firstJets B a)
    (hR : ∀ i, WeightedJetBound (J+1) δ O
      (normalizedNormalShapeRow μ F
        (fun x => frame x (strength x (EuclideanSpace.single i 1)))) (R i))
    (hT : WeightedJetBound (J+1) δ O W T)
    (hframe : JetBudget (J+1) δ O O frame KE)
    (hstrength : JetBudget (J+1) δ O O strength KA) :
    let N := inImageNormalDisplacement μ F
      (fun i x => frame x (strength x (EuclideanSpace.single i 1))) W
    let P := 2^(J+1) * (2^(J+1) * KE * KA) *
      halfCoefficientJetBudget (J+1) a (‖bilinearEntries n‖ * ∑ i, R i)
        (‖bilinearEntries n‖ * T)
    JetBudget (J+1) δ O O N P ∧
      JetBudget J δ O O (fderiv ℝ N) (P / (δ : ℝ)) ∧
      JetBudget J δ O O
        (fun x => orderedGram (fderiv ℝ N x) (fderiv ℝ N x))
        (2^J * (P / (δ : ℝ))^2) := by
  dsimp only
  have hpos := inImage_frame_position_jetBudget μ F frame strength W hO
    (J+1) δ B a T KE KA R ha hrow hW hclass hR hT hframe hstrength
  exact ⟨hpos, velocity_selfGram_jetBudget _ hO (Set.Subset.refl _) J δ hpos⟩

/-- A closed-support buffer upgrades all three actual tables to global
regularity and observation sets at the identical position/derivative prices. -/
theorem inImage_frame_global_velocity_selfGram_jetBudgets (μ : ℝ) (F : E n → E p)
    (frame : E n → E q →L[ℝ] E p) (strength : E n → E q →L[ℝ] E q)
    (W : E n → Form) {O : Set (E n)} (hO : IsOpen O) (hbuf : tsupport W ⊆ O)
    (J : ℕ) (δ : {r : ℝ // 0 < r}) (B a T KE KA : ℝ) (R : Fin q → ℝ)
    (ha : 0 < a)
    (hrow : ∀ i, ContDiffOn ℝ ∞
      (normalizedNormalShapeRow μ F
        (fun x => frame x (strength x (EuclideanSpace.single i 1)))) O)
    (hW : ContDiffOn ℝ ∞ W O)
    (hclass : ∀ x ∈ O, normalRowEntryMap μ F
      (fun i y => frame y (strength y (EuclideanSpace.single i 1))) x ∈
        FirstJetClass.firstJets B a)
    (hR : ∀ i, WeightedJetBound (J+1) δ O
      (normalizedNormalShapeRow μ F
        (fun x => frame x (strength x (EuclideanSpace.single i 1)))) (R i))
    (hT : WeightedJetBound (J+1) δ O W T)
    (hframe : JetBudget (J+1) δ O O frame KE)
    (hstrength : JetBudget (J+1) δ O O strength KA) :
    let N := inImageNormalDisplacement μ F
      (fun i x => frame x (strength x (EuclideanSpace.single i 1))) W
    let P := 2^(J+1) * (2^(J+1) * KE * KA) *
      halfCoefficientJetBudget (J+1) a (‖bilinearEntries n‖ * ∑ i, R i)
        (‖bilinearEntries n‖ * T)
    JetBudget (J+1) δ Set.univ Set.univ N P ∧
      JetBudget J δ Set.univ Set.univ (fderiv ℝ N) (P / (δ : ℝ)) ∧
      JetBudget J δ Set.univ Set.univ
        (fun x => orderedGram (fderiv ℝ N x) (fderiv ℝ N x))
        (2^J * (P / (δ : ℝ))^2) := by
  let U : Fin q → E n → E p :=
    fun i x => frame x (strength x (EuclideanSpace.single i 1))
  let N := inImageNormalDisplacement μ F U W
  let P := 2^(J+1) * (2^(J+1) * KE * KA) *
    halfCoefficientJetBudget (J+1) a (‖bilinearEntries n‖ * ∑ i, R i)
      (‖bilinearEntries n‖ * T)
  have hlocal : JetBudget (J+1) δ O O N P :=
    inImage_frame_position_jetBudget μ F frame strength W hO
      (J+1) δ B a T KE KA R ha hrow hW hclass hR hT hframe hstrength
  have hsmooth : ContDiff ℝ (J+1 : ℕ) N := by
    apply contMDiff_iff_contDiff.mp
    apply contMDiff_of_tsupport
    intro x hx
    exact (hlocal.1.contDiffAt (hO.mem_nhds
      (hbuf (tsupport_inImageNormalDisplacement_subset μ F U W hx)))).contMDiffAt
  have hglobal : JetBudget (J+1) δ Set.univ Set.univ N P :=
    ⟨hsmooth.contDiffOn,
      inImageNormalDisplacement_weightedJetBound_univ μ F U W hbuf (J+1) δ P hlocal.2⟩
  exact ⟨hglobal, velocity_selfGram_jetBudget N isOpen_univ (Set.Subset.refl _) J δ hglobal⟩

end CriticalEmbedding.NewBatch09
