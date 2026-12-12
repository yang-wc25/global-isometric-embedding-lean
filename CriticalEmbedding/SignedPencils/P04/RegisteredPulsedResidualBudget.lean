import CriticalEmbedding.SignedPencils.P04.RegisteredInitialPulseAngle
import CriticalEmbedding.SignedPencils.P04.RegisteredRawBallResidualBudget

/-! # Earlier-pulse dependence of the actual four-slot weak derivative

The raw parameter ranges over the same compact set as the material
point. The terminal phases and the earlier angle have their own
frequencies. Both material prices are determined on the lifted circle
before either frequency or the raw parameter is chosen.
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
variable {n : ℕ} {J Q V Y : Type*} [Fintype J] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Both prices include the full material weak operator, with the moving
reader, squared covectors, masks and the angular dependence of every
four-slot coefficient. -/
theorem registered_pulsed_residual_budget (b : Basis (Fin n) ℝ (Eu n)) (φ mask : J → Eu n → ℝ)
    (B : J → Q → Eu n → Real.Angle → Eu 4 →L[ℝ] V) (L : Eu n → V →L[ℝ] Y)
    (ψ : Eu n → ℝ) (K : Set (Q × Eu n)) (U : Set (Eu n)) (compact : IsCompact K)
    (inside : MapsTo Prod.snd K U) (op : IsOpen U) (hφ : ∀ j, ContDiffOn ℝ ∞ (φ j) U)
    (hm : ∀ j, ContDiffOn ℝ ∞ (mask j) U) (hψ : ContDiffOn ℝ ∞ ψ U) (hL : ContDiffOn ℝ ∞ L U)
    (hB : ∀ j, ContDiffOn ℝ ∞ (fun a : (Q × ℝ) × Eu n => B j a.1.1 a.2 (a.1.2 : Real.Angle)) (univ ×ˢ U)) :
    ∃ C₂ C₃ : ℝ, 0<C₂ ∧ 0<C₃ ∧ ∀ η : ℝ, 0<η → ∃ reserve : ℝ, 0<reserve ∧
    ∀ (r s : ℝ), 0<r → 0<s → s<reserve → s/r<reserve → ∀ (q : Q) (c y : Eu n), (q,c+s • y)∈K →
    ∀ h : Fin ((n+1).choose 2),
      let x := c+s • y
      let A := registeredSlowResidualBlock b φ mask (fun j v => B j q v ((ψ v/r : ℝ) : Real.Angle)) L h
      let phase := fun v j => ((φ j (c+s • v)/s : ℝ) : Real.Angle)
      let col := fun v => A (c+s • v) (fun j => fourHarmonicAccelerationColumn (phase v j))
      let fast := ContinuousLinearMap.pi (fun j => (fderiv ℝ (φ j) x).smulRight (fourHarmonicAccelerationVelocity (phase y j)))
      DifferentiableAt ℝ col y ∧ ‖fderiv ℝ col y-(A x).comp fast‖≤s*C₂+(s/r)*C₃ ∧ s*C₂+(s/r)*C₃<η := by
  let O := (univ : Set Q) ×ˢ U
  let N := (univ : Set (Q × ℝ)) ×ˢ U
  let block := fun (h : Fin ((n+1).choose 2)) (a : Q × Eu n) θ =>
    registeredSlowResidualBlock b φ mask (fun j v => B j a.1 v θ) L h a.2
  let shuffle := fun z : (Q × Eu n) × ℝ => ((z.1.1,z.2),z.1.2)
  have hshuffle : ContDiff ℝ ∞ shuffle :=
    ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).prodMk (contDiff_snd.comp contDiff_fst)
  have spatial : MapsTo (Prod.snd : (Q × ℝ) × Eu n → Eu n) N U := fun _ ha => ha.2
  have lift h : ContDiffOn ℝ ∞ (fun a : (Q × Eu n) × ℝ => block h a.1 (a.2 : Real.Angle)) (O ×ˢ univ) := by
    have all := registered_joint_slow_block_smooth b φ mask
      (fun j (a : (Q × ℝ) × Eu n) => B j a.1.1 a.2 (a.1.2 : Real.Angle)) (fun a => L a.2) h U N op spatial
      hφ hm hB (hL.comp contDiff_snd.contDiffOn spatial)
    exact all.comp hshuffle.contDiffOn (fun z hz => ⟨mem_univ _,hz.1.2⟩)
  obtain ⟨C,«D»,hC,hD,buy⟩ := registered_earlier_pulse_scale_budget block (fun z => ψ z.2) K O compact
    (fun x hx => ⟨mem_univ _,inside hx⟩) (isOpen_univ.prod op) lift
    (hψ.comp contDiff_snd.contDiffOn (fun _ ha => ha.2))
  obtain ⟨R,hR,reading⟩ := registered_acceleration_readings_bounded (J:=J)
  refine ⟨C*R,«D»*R,mul_pos hC hR,mul_pos hD hR,?_⟩
  intro η hη
  obtain ⟨res,hres,small⟩ := buy (η/R) (div_pos hη hR)
  refine ⟨res,hres,?_⟩
  intro r s hr hs narrow ratio q c y hy h x A phase col fast
  have pay := small r s hr hs narrow ratio h (q,x) hy
  let W := fun a : Q × Eu n => block h a ((ψ a.2/r : ℝ) : Real.Angle)
  have hpartial : ‖fderiv ℝ A x‖ ≤ ‖fderiv ℝ W (q,x)‖ :=
    (registered_material_slice W q x pay.1).2
  have spatialPoint : x ∈ U := inside hy
  have nbh := op.mem_nhds spatialPoint
  have liftedPoint : ((q,ψ x/r),x) ∈ N := ⟨mem_univ _,spatialPoint⟩
  have openN : IsOpen N := isOpen_univ.prod op
  have liftedNbh := openN.mem_nhds liftedPoint
  have hd (j : J) : ContDiffOn ℝ ∞ (fderiv ℝ (φ j)) U := (hφ j).fderiv_of_isOpen op (by simp)
  have hspeed : DifferentiableAt ℝ (fun v => ψ v/r) x := by
    simp only [div_eq_mul_inv]
    exact ((hψ.contDiffAt nbh).differentiableAt (by simp)).mul_const r⁻¹
  have hangle : DifferentiableAt ℝ (fun v => ((q,ψ v/r),v)) x :=
    ((differentiableAt_const (c := q)).prodMk hspeed).prodMk differentiableAt_id
  have hj := registered_residual_scale_error b φ mask (fun j v => B j q v ((ψ v/r : ℝ) : Real.Angle)) L h c s hs y
    (fun j => ((hm j).contDiffAt nbh).differentiableAt (by simp))
    (fun j => ((hd j).contDiffAt nbh).differentiableAt (by simp))
    (fun j => ((hφ j).contDiffAt nbh).differentiableAt (by simp))
    (fun j => (((hB j).contDiffAt liftedNbh).differentiableAt (by simp)).comp
      (f := fun v => ((q,ψ v/r),v)) x hangle)
    ((hL.contDiffAt nbh).differentiableAt (by simp))
  refine ⟨hj.1,?_,?_⟩
  · calc
      _ ≤ s*(‖fderiv ℝ A x‖*‖fun j => fourHarmonicAccelerationColumn (phase y j)‖) := hj.2.2
      _ ≤ s*(‖fderiv ℝ W (q,x)‖*R) := mul_le_mul_of_nonneg_left
        (mul_le_mul hpartial (reading (phase y)) (norm_nonneg _) (norm_nonneg (fderiv ℝ W (q,x)))) hs.le
      _ = (s*‖fderiv ℝ W (q,x)‖)*R := (mul_assoc _ _ _).symm
      _ ≤ (s*C+(s/r)*«D»)*R := mul_le_mul_of_nonneg_right pay.2.1 hR.le
      _ = _ := by ring
  · calc
      _ = (s*C+(s/r)*«D»)*R := by ring
      _ < η := (lt_div_iff₀ hR).mp pay.2.2

end CriticalEmbedding.SignedPencils.P04
#print axioms CriticalEmbedding.SignedPencils.P04.registered_pulsed_residual_budget
