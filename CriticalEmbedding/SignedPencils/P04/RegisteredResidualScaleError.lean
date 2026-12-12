import CriticalEmbedding.SignedPencils.P04.RegisteredCarriedTensorJet
import CriticalEmbedding.SignedPencils.P04.RegisteredMarkedResidualJet

/-! # Exact scale factor for the slow part of a registered residual jet

The entire slow operator contains the mask, squared covector, output
reader and material four-column family. Differentiating the angular
argument gives the leading velocity. Every derivative of the slow
operator carries the same installed radius.
-/

noncomputable section
namespace CriticalEmbedding.SignedPencils.P04
open Module Manifold GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.Stress
open CriticalEmbedding.Endpoint CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.Incidence
open scoped BigOperators Classical ContDiff InnerProductSpace
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 4096

/-- Write the finite-dimensional stress form as a continuous bilinear map. -/
def registeredContinuousStressForm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (Q : LinearMap.BilinForm ℝ X) : X →L[ℝ] X →L[ℝ] ℝ :=
  ((LinearMap.toContinuousLinearMap : Module.Dual ℝ X ≃ₗ[ℝ] (X →L[ℝ] ℝ)).toLinearMap.comp Q).toContinuousLinearMap

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} {J V W : Type*} [Fintype J] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def registeredSlowResidualBlock (b : Basis (Fin n) ℝ (Eu n)) (φ mask : J → Eu n → ℝ)
    (B : J → Eu n → Eu 4 →L[ℝ] V) (L : Eu n → V →L[ℝ] W) (h : Fin ((n+1).choose 2))
    (x : Eu n) : (J → Eu 4) →L[ℝ] W :=
  ∑ i, originalMaskedSquareEntry (terminalCovectorBasis b) (fun j => fderiv ℝ (φ j) x) (fun j => mask j x) i h •
    ((L x).comp ((B i x).comp (ContinuousLinearMap.proj i : (J → Eu 4) →L[ℝ] Eu 4)))

theorem registeredSlowResidualBlock_apply (b : Basis (Fin n) ℝ (Eu n)) (φ mask : J → Eu n → ℝ)
    (B : J → Eu n → Eu 4 →L[ℝ] V) (L : Eu n → V →L[ℝ] W) (h : Fin ((n+1).choose 2))
    (x : Eu n) (r : J → Eu 4) :
    registeredSlowResidualBlock b φ mask B L h x r = ∑ i, originalMaskedSquareEntry
      (terminalCovectorBasis b) (fun j => fderiv ℝ (φ j) x) (fun j => mask j x) i h • L x (B i x (r i)) := by
  simp only [registeredSlowResidualBlock,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply]

theorem registeredSlowResidualBlock_differentiableAt (b : Basis (Fin n) ℝ (Eu n)) (φ mask : J → Eu n → ℝ)
    (B : J → Eu n → Eu 4 →L[ℝ] V) (L : Eu n → V →L[ℝ] W) (h : Fin ((n+1).choose 2)) (x : Eu n)
    (hm : ∀ i, DifferentiableAt ℝ (mask i) x) (hg : ∀ i, DifferentiableAt ℝ (fderiv ℝ (φ i)) x)
    (hB : ∀ i, DifferentiableAt ℝ (B i) x) (hL : DifferentiableAt ℝ L x) :
    DifferentiableAt ℝ (registeredSlowResidualBlock b φ mask B L h) x := by
  unfold registeredSlowResidualBlock
  apply DifferentiableAt.fun_sum
  intro i _
  exact (registered_masked_square_material_jet b (φ i) (mask i) x h (hm i) (hg i)).1.smul
    (hL.clm_comp ((hB i).clm_comp (differentiableAt_const (c := (ContinuousLinearMap.proj i : (J → Eu 4) →L[ℝ] Eu 4)))))

/-- Separate the leading angular derivative in the full operator norm.
This is an identity for the derivative of the actual column formula,
including all material motion of the reader and the spray. -/
theorem registered_residual_scale_error (b : Basis (Fin n) ℝ (Eu n)) (φ mask : J → Eu n → ℝ)
    (B : J → Eu n → Eu 4 →L[ℝ] V) (L : Eu n → V →L[ℝ] W) (h : Fin ((n+1).choose 2))
    (c : Eu n) (s : ℝ) (hs : 0<s) (y : Eu n)
    (hm : ∀ i, DifferentiableAt ℝ (mask i) (c+s • y)) (hg : ∀ i, DifferentiableAt ℝ (fderiv ℝ (φ i)) (c+s • y))
    (hφ : ∀ i, DifferentiableAt ℝ (φ i) (c+s • y)) (hB : ∀ i, DifferentiableAt ℝ (B i) (c+s • y))
    (hL : DifferentiableAt ℝ L (c+s • y)) :
    let point := fun z : Eu n => c+s • z
    let x := point y
    let M := registeredSlowResidualBlock b φ mask B L h
    let r := fun (z : Eu n) (i : J) => fourHarmonicAccelerationColumn ((φ i (point z)/s : ℝ) : Real.Angle)
    let r₁ := fun i => fourHarmonicAccelerationVelocity ((φ i x/s : ℝ) : Real.Angle)
    let «D» := ContinuousLinearMap.pi (fun i => (fderiv ℝ (φ i) x).smulRight (r₁ i))
    let col := fun z => M (point z) (r z)
    DifferentiableAt ℝ col y ∧
      fderiv ℝ col y - (M x).comp «D» = s • (fderiv ℝ M x).flip (r y) ∧
      ‖fderiv ℝ col y - (M x).comp «D»‖ ≤ s * (‖fderiv ℝ M x‖ * ‖r y‖) := by
  intro point x M r r₁ «D» col
  let scale := s • ContinuousLinearMap.id ℝ (Eu n)
  have hp : HasFDerivAt point scale y := (hasFDerivAt_const_add_iff c).2 scale.hasFDerivAt
  have hM := registeredSlowResidualBlock_differentiableAt b φ mask B L h x hm hg hB hL
  have hfast : HasFDerivAt r «D» y := by
    apply hasFDerivAt_pi.mpr
    intro i
    let β := fderiv ℝ (φ i) x
    have cancel : s⁻¹ • β.comp scale = β := by
      ext v
      change s⁻¹ * β (s • v) = β v
      rw [map_smul,smul_eq_mul,← mul_assoc,inv_mul_cancel₀ hs.ne',one_mul]
    have ha : HasFDerivAt (fun z => φ i (point z)/s) β y := by
      have hj := ((hφ i).hasFDerivAt.comp y hp).const_smul s⁻¹
      change HasFDerivAt (fun z => s⁻¹ • φ i (point z)) (s⁻¹ • β.comp scale) y at hj
      rw [cancel] at hj
      simpa only [Function.comp_def,smul_eq_mul,div_eq_mul_inv,mul_comm] using hj
    have hd := ((fourHarmonicAcceleration_readings.2.2.1 (φ i x/s)).hasFDerivAt).comp y ha
    convert hd using 1 <;> first | rfl | ext v <;> rfl
  have hj := (hM.hasFDerivAt.comp y hp).clm_apply hfast
  have eqn : fderiv ℝ col y - (M x).comp «D» = s • (fderiv ℝ M x).flip (r y) := by
    apply ContinuousLinearMap.ext
    intro v
    have jv := DFunLike.congr_fun hj.fderiv v
    change fderiv ℝ col y v = M x («D» v) + fderiv ℝ M x (s • v) (r y) at jv
    change fderiv ℝ col y v - M x («D» v) = s • fderiv ℝ M x v (r y)
    rw [jv,map_smul,ContinuousLinearMap.smul_apply,add_sub_cancel_left]
  refine ⟨hj.differentiableAt,eqn,?_⟩
  rw [eqn,norm_smul,Real.norm_eq_abs,abs_of_pos hs]
  apply mul_le_mul_of_nonneg_left _ hs.le
  have hflip := (fderiv ℝ M x).flip.le_opNorm (r y)
  rw [ContinuousLinearMap.opNorm_flip] at hflip
  exact hflip

open Set
attribute [local instance] CriticalEmbedding.NewBatch05.realAngleChartedSpace
private local instance : CompactSpace Real.Angle := by
  letI : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2 * Real.pi))
  infer_instance

/-- One bound for all phase values, including both representatives of
a cut of the radian torus. -/
theorem registered_acceleration_readings_bounded :
    ∃ R : ℝ, 0<R ∧ ∀ (θ : J → Real.Angle), ‖fun j => fourHarmonicAccelerationColumn (θ j)‖ ≤ R := by
  obtain ⟨M,hm⟩ := isCompact_univ.exists_bound_of_continuousOn (f := fourHarmonicAccelerationColumn)
    fourHarmonicAcceleration_readings.1.continuous.continuousOn
  have positive : 0 < max 1 M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨max 1 M,positive,?_⟩
  intro θ
  exact (pi_norm_le_iff_of_nonneg positive.le).2 fun j =>
    (hm (θ j) (mem_univ _)).trans (le_max_right _ _)

theorem registeredSlowResidualBlock_smooth (b : Basis (Fin n) ℝ (Eu n)) (φ mask : J → Eu n → ℝ)
    (B : J → Eu n → Eu 4 →L[ℝ] V) (L : Eu n → V →L[ℝ] W) (h : Fin ((n+1).choose 2))
    (U : Set (Eu n)) (op : IsOpen U) (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i) U)
    (hm : ∀ i, ContDiffOn ℝ ∞ (mask i) U) (hB : ∀ i, ContDiffOn ℝ ∞ (B i) U) (hL : ContDiffOn ℝ ∞ L U) :
    ContDiffOn ℝ ∞ (registeredSlowResidualBlock b φ mask B L h) U := by
  let X := StrongDual ℝ (Eu n)
  let Q := pencilStressReading (terminalCovectorBasis b) (Pi.single h 1)
  let A := registeredContinuousStressForm (X := X) Q
  unfold registeredSlowResidualBlock
  apply ContDiffOn.sum (s := Finset.univ)
  intro i _
  have hg : ContDiffOn ℝ ∞ (fderiv ℝ (φ i)) U := (hφ i).fderiv_of_isOpen op (by simp)
  exact ((hm i).mul ((A.contDiff.comp_contDiffOn hg).clm_apply hg)).smul
    (hL.clm_comp ((hB i).clm_comp (contDiffOn_const (c := (ContinuousLinearMap.proj i : (J → Eu 4) →L[ℝ] Eu 4)))))

/-- A single constant controls all primitive stress columns and all
terminal angles on the compact slow chart. The width may be chosen
after this constant has been obtained. -/
theorem registered_compact_residual_scale_error (b : Basis (Fin n) ℝ (Eu n))
    (φ mask : J → Eu n → ℝ) (B : J → Eu n → Eu 4 →L[ℝ] V) (L : Eu n → V →L[ℝ] W)
    (K U : Set (Eu n)) (compact : IsCompact K) (inside : K ⊆ U) (op : IsOpen U)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i) U) (hm : ∀ i, ContDiffOn ℝ ∞ (mask i) U)
    (hB : ∀ i, ContDiffOn ℝ ∞ (B i) U) (hL : ContDiffOn ℝ ∞ L U) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : Eu n) (s : ℝ), 0<s → ∀ (y : Eu n), c+s • y ∈ K →
      ∀ (h : Fin ((n+1).choose 2)),
      let x := c+s • y
      let A := registeredSlowResidualBlock b φ mask B L h
      let phase := fun (z : Eu n) (i : J) => ((φ i (c+s • z) / s : ℝ) : Real.Angle)
      let col := fun z => A (c+s • z) (fun i => fourHarmonicAccelerationColumn (phase z i))
      let «D» := ContinuousLinearMap.pi (fun i => (fderiv ℝ (φ i) x).smulRight (fourHarmonicAccelerationVelocity (phase y i)))
      ‖fderiv ℝ col y - (A x).comp «D»‖ ≤ s*C := by
  let A := registeredSlowResidualBlock b φ mask B L
  have hd (h : Fin ((n+1).choose 2)) : ContDiffOn ℝ ∞ (fderiv ℝ (A h)) U :=
    (registeredSlowResidualBlock_smooth b φ mask B L h U op hφ hm hB hL).fderiv_of_isOpen op (by simp)
  have bounds (h : Fin ((n+1).choose 2)) :
      ∃ R : ℝ, ∀ x ∈ K, ‖fderiv ℝ (A h) x‖ ≤ R :=
    compact.exists_bound_of_continuousOn (f := fderiv ℝ (A h)) ((hd h).continuousOn.mono inside)
  choose C hC using bounds
  obtain ⟨M,hM,hθ⟩ := registered_acceleration_readings_bounded (J:=J)
  let total : ℝ := 1 + ∑ h, max 0 (C h)
  have pos : 0 < total := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => le_max_left _ _)
  refine ⟨total*M,mul_pos pos hM,?_⟩
  intro c s hs y hy h x block phase col «D»
  have «near» := op.mem_nhds (inside hy)
  have hg (i : J) : ContDiffOn ℝ ∞ (fderiv ℝ (φ i)) U := (hφ i).fderiv_of_isOpen op (by simp)
  have err := (registered_residual_scale_error b φ mask B L h c s hs y
    (fun i => ((hm i).contDiffAt «near»).differentiableAt (by simp))
    (fun i => ((hg i).contDiffAt «near»).differentiableAt (by simp))
    (fun i => ((hφ i).contDiffAt «near»).differentiableAt (by simp))
    (fun i => ((hB i).contDiffAt «near»).differentiableAt (by simp)) ((hL.contDiffAt «near»).differentiableAt (by simp))).2.2
  have term : max 0 (C h) ≤ ∑ k, max 0 (C k) :=
    Finset.single_le_sum (fun k _ => le_max_left 0 (C k)) (Finset.mem_univ h)
  have bound : ‖fderiv ℝ block x‖ ≤ total := by
    calc
      _ ≤ C h := hC h x hy
      _ ≤ max 0 (C h) := le_max_right _ _
      _ ≤ ∑ k, max 0 (C k) := term
      _ ≤ total := le_add_of_nonneg_left zero_le_one
  exact err.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul bound (hθ (phase y)) (norm_nonneg _) pos.le) hs.le)

end CriticalEmbedding.SignedPencils.P04
#print axioms CriticalEmbedding.SignedPencils.P04.registered_residual_scale_error

#print axioms CriticalEmbedding.SignedPencils.P04.registered_compact_residual_scale_error
