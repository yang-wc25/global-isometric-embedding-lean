import CriticalEmbedding.SignedPencils.P04.RegisteredResidualScaleError
import CriticalEmbedding.SignedPencils.P03.PhysicalFrameNormalReader

/-! # One residual error budget on the compact raw and material set

The material partial derivative of the complete slow operator is
continuous in both variables. Compactness bounds that partial before the
terminal width and before a point of the original raw ball are selected.
-/

noncomputable section
namespace CriticalEmbedding.SignedPencils.P04
open Module Set Manifold GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.Endpoint CriticalEmbedding.Stress CriticalEmbedding.Incidence
open CriticalEmbedding.Coefficients.Continuation CriticalEmbedding.SignedPencils.P03
open scoped BigOperators ContDiff Classical

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 4096

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} {J P V W : Type*} [Fintype J] [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem registered_joint_slow_block_smooth (b : Basis (Fin n) ℝ (Eu n)) (φ mask : J → Eu n → ℝ)
    (B : J → P × Eu n → Eu 4 →L[ℝ] V) (L : P × Eu n → V →L[ℝ] W)
    (h : Fin ((n+1).choose 2)) (U : Set (Eu n)) (O : Set (P × Eu n))
    (op : IsOpen U) (atPoint : MapsTo Prod.snd O U) (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i) U)
    (hm : ∀ i, ContDiffOn ℝ ∞ (mask i) U) (hB : ∀ i, ContDiffOn ℝ ∞ (B i) O) (hL : ContDiffOn ℝ ∞ L O) :
    ContDiffOn ℝ ∞ (fun z : P × Eu n => registeredSlowResidualBlock b φ mask
      (fun i a => B i (z.1,a)) (fun a => L (z.1,a)) h z.2) O := by
  let X := StrongDual ℝ (Eu n)
  let Q := pencilStressReading (terminalCovectorBasis b) (Pi.single h 1)
  let A := registeredContinuousStressForm (X := X) Q
  unfold registeredSlowResidualBlock
  apply ContDiffOn.sum (s := Finset.univ)
  intro i _
  have hg : ContDiffOn ℝ ∞ (fderiv ℝ (φ i)) U := (hφ i).fderiv_of_isOpen op (by simp)
  have hw := ((hm i).mul ((A.contDiff.comp_contDiffOn hg).clm_apply hg)).comp contDiff_snd.contDiffOn atPoint
  exact hw.smul (hL.clm_comp ((hB i).clm_comp (contDiffOn_const (c := (ContinuousLinearMap.proj i : (J → Eu 4) →L[ℝ] Eu 4)))))

/-- Freeze the raw parameter and differentiate only in the material slot.
The insertion has norm at most one, including at dimension zero. -/
theorem registered_material_slice (F : P × Eu n → W) (p : P) (x : Eu n)
    (h : DifferentiableAt ℝ F (p,x)) :
    HasFDerivAt (fun y => F (p,y))
      ((fderiv ℝ F (p,x)).comp (ContinuousLinearMap.inr ℝ P (Eu n))) x ∧
    ‖fderiv ℝ (fun y => F (p,y)) x‖ ≤ ‖fderiv ℝ F (p,x)‖ := by
  let incl := ContinuousLinearMap.inr ℝ P (Eu n)
  have insert : HasFDerivAt (fun y : Eu n => (p,y)) incl x :=
    hasFDerivAt_prodMk_right (𝕜 := ℝ) p x
  have slice : HasFDerivAt (fun y => F (p,y)) ((fderiv ℝ F (p,x)).comp incl) x :=
    h.hasFDerivAt.comp x insert
  refine ⟨slice,?_⟩
  rw [slice.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro u
  have size : ‖incl u‖ = ‖u‖ := by
    change max ‖(0:P)‖ ‖u‖ = ‖u‖
    rw [norm_zero, max_eq_right (norm_nonneg u)]
  exact ((fderiv ℝ F (p,x)).le_opNorm (incl u)).trans_eq
    (congrArg (fun t : ℝ => ‖fderiv ℝ F (p,x)‖ * t) size)

/-- The prescribed positive column tolerance may be the one returned by
the registered sampling cover. The same radius and tolerance work for
all raw parameters and all material points of the compact set. -/
theorem registered_raw_ball_residual_width (b : Basis (Fin n) ℝ (Eu n)) (φ mask : J → Eu n → ℝ)
    (B : J → P × Eu n → Eu 4 →L[ℝ] V) (L : P × Eu n → V →L[ℝ] W)
    (K O : Set (P × Eu n)) (U : Set (Eu n)) (compact : IsCompact K) (inside : K ⊆ O)
    (openO : IsOpen O) (openU : IsOpen U) (atPoint : MapsTo Prod.snd O U)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i) U) (hm : ∀ i, ContDiffOn ℝ ∞ (mask i) U)
    (hB : ∀ i, ContDiffOn ℝ ∞ (B i) O) (hL : ContDiffOn ℝ ∞ L O) :
    ∃ C : ℝ, 0<C ∧ ∀ η : ℝ, 0<η → ∃ width : ℝ, 0<width ∧
      ∀ (p : P) (c : Eu n) (s : ℝ), 0<s → s<width → ∀ y : Eu n, (p,c+s • y)∈K →
      ∀ h : Fin ((n+1).choose 2),
      let A := registeredSlowResidualBlock b φ mask (fun i a => B i (p,a)) (fun a => L (p,a)) h
      let phase := fun (z : Eu n) (i : J) => ((φ i (c+s • z)/s : ℝ) : Real.Angle)
      let col := fun z => A (c+s • z) (fun i => fourHarmonicAccelerationColumn (phase z i))
      let x := c+s • y
      let «D» := ContinuousLinearMap.pi (fun i => (fderiv ℝ (φ i) x).smulRight (fourHarmonicAccelerationVelocity (phase y i)))
      ‖fderiv ℝ col y - (A x).comp «D»‖ ≤ s*C ∧ s*C<η := by
  let M := fun h (z : P × Eu n) => registeredSlowResidualBlock b φ mask
    (fun i a => B i (z.1,a)) (fun a => L (z.1,a)) h z.2
  let incl := ContinuousLinearMap.inr ℝ P (Eu n)
  have hs h : ContDiffOn ℝ ∞ (M h) O :=
    registered_joint_slow_block_smooth b φ mask B L h U O openU atPoint hφ hm hB hL
  have hpartial h : ContDiffOn ℝ ∞ (fun z => (fderiv ℝ (M h) z).comp incl) O :=
    ((hs h).fderiv_of_isOpen openO (by simp) : ContDiffOn ℝ ∞ (fderiv ℝ (M h)) O).clm_comp contDiffOn_const
  have bounds (h : Fin ((n+1).choose 2)) :
      ∃ R : ℝ, ∀ z ∈ K, ‖(fderiv ℝ (M h) z).comp incl‖ ≤ R :=
    compact.exists_bound_of_continuousOn (f := fun z => (fderiv ℝ (M h) z).comp incl)
      ((hpartial h).continuousOn.mono inside)
  choose A hA using bounds
  obtain ⟨R,hR,angle⟩ := registered_acceleration_readings_bounded (J:=J)
  let total : ℝ := 1 + ∑ h, max 0 (A h)
  have htotal : 0<total := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => le_max_left _ _)
  let cap := total*R
  have hcap : 0<cap := mul_pos htotal hR
  refine ⟨cap,hcap,?_⟩
  intro η hη
  refine ⟨η/cap,div_pos hη hcap,?_⟩
  intro p c s hspos width y hy h block phase col x «D»
  have op := openO.mem_nhds (inside hy)
  have foot := openU.mem_nhds (atPoint (inside hy))
  have src : HasFDerivAt (fun a : Eu n => (p,a)) incl x :=
    hasFDerivAt_prodMk_right (𝕜 := ℝ) p x
  have hpart : fderiv ℝ block x = (fderiv ℝ (M h) (p,x)).comp incl :=
    (registered_material_slice (M h) p x (((hs h).contDiffAt op).differentiableAt (by simp))).1.fderiv
  have hd (i : J) : ContDiffOn ℝ ∞ (fderiv ℝ (φ i)) U := (hφ i).fderiv_of_isOpen openU (by simp)
  have err := (registered_residual_scale_error b φ mask (fun i a => B i (p,a)) (fun a => L (p,a)) h c s hspos y
    (fun i => ((hm i).contDiffAt foot).differentiableAt (by simp))
    (fun i => ((hd i).contDiffAt foot).differentiableAt (by simp))
    (fun i => ((hφ i).contDiffAt foot).differentiableAt (by simp))
    (fun i => (((hB i).contDiffAt op).differentiableAt (by simp)).comp x src.differentiableAt)
    (((hL.contDiffAt op).differentiableAt (by simp)).comp x src.differentiableAt)).2.2
  have hbound : ‖fderiv ℝ block x‖ ≤ total := by
    rw [hpart]
    calc
      _ ≤ A h := hA h (p,x) hy
      _ ≤ max 0 (A h) := le_max_right _ _
      _ ≤ ∑ k, max 0 (A k) := Finset.single_le_sum (fun k _ => le_max_left 0 (A k)) (Finset.mem_univ h)
      _ ≤ total := le_add_of_nonneg_left zero_le_one
  exact ⟨err.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hbound (angle (phase y)) (norm_nonneg _) htotal.le) hspos.le),(lt_div_iff₀ hcap).mp width⟩

end CriticalEmbedding.SignedPencils.P04
#print axioms CriticalEmbedding.SignedPencils.P04.registered_material_slice
#print axioms CriticalEmbedding.SignedPencils.P04.registered_raw_ball_residual_width
