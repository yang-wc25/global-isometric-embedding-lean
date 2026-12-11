import CriticalEmbedding.Stress.ReferenceNormalSprayFourierEnergy

/-! # Price of the earlier pulse in a held-row derivative

A real angle lift of the old pulse has one derivative bound on an
entire compact material set. Every lift of its angle has the same
derivative as a representative in the closed principal interval.
Substituting the true earlier phase divides only its angular derivative
by the earlier radius.
-/

noncomputable section
namespace CriticalEmbedding.SignedPencils.P04

open Set Module Filter Topology
open scoped BigOperators ContDiff Classical

variable {X V I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype I]

/-- Uniformity of the derivative on all real angle representatives,
including representatives of either side of the cut. -/
theorem registered_pulse_lift_compact_bound (P : I → X → Real.Angle → V)
    (K U : Set X) (compact : IsCompact K) (inside : K⊆U) (op : IsOpen U)
    (smooth : ∀ i, ContDiffOn ℝ ∞ (fun a : X × ℝ => P i a.1 (a.2 : Real.Angle)) (U ×ˢ univ)) :
    ∃ B : ℝ, 0<B ∧ ∀ i x, x∈K → ∀ t : ℝ,
      ‖fderiv ℝ (fun a : X × ℝ => P i a.1 (a.2 : Real.Angle)) (x,t)‖≤B := by
  let f := fun i (a : X × ℝ) => P i a.1 (a.2 : Real.Angle)
  let L := K ×ˢ Icc (-Real.pi) Real.pi
  let O := U ×ˢ (univ : Set ℝ)
  have opO : IsOpen O := op.prod isOpen_univ
  have ins : L⊆O := fun _ ha => ⟨inside ha.1,mem_univ _⟩
  have hj (i : I) : ContDiffOn ℝ ∞ (fderiv ℝ (f i)) O := (smooth i).fderiv_of_isOpen opO (by simp)
  choose C bound using fun i => (compact.prod isCompact_Icc).exists_bound_of_continuousOn ((hj i).continuousOn.mono ins)
  let B := 1+∑ i, max 0 (C i)
  have hsum : 0≤∑ i, max 0 (C i) := Finset.sum_nonneg fun _ _ => le_max_left _ _
  refine ⟨B,by dsimp [B]; linarith,?_⟩
  intro i x hx t
  let t₀ := (t : Real.Angle).toReal
  let Δ : X × ℝ := (0,t₀-t)
  have zeroAngle : ((t₀-t : ℝ) : Real.Angle)=0 := by
    rw [Real.Angle.coe_sub,Real.Angle.coe_toReal,sub_self]
  have same : (fun a : X × ℝ => f i (a+Δ))=f i := by
    funext a
    change P i (a.1+0) ((a.2+(t₀-t) : ℝ) : Real.Angle)=_
    rw [add_zero,Real.Angle.coe_add,zeroAngle,add_zero]
  have shift : (x,t)+Δ=(x,t₀) := by
    apply Prod.ext
    · exact add_zero _
    · change t+(t₀-t)=t₀
      ring
  have hx₀ : (x,t₀)∈L := ⟨hx,(t : Real.Angle).neg_pi_lt_toReal.le,(t : Real.Angle).toReal_le_pi⟩
  have hd := ((smooth i).contDiffAt (opO.mem_nhds (ins hx₀))).differentiableAt (by simp)
  have h₀ : HasFDerivAt (f i) (fderiv ℝ (f i) (x,t₀)) ((x,t)+Δ) := by rw [shift]; exact hd.hasFDerivAt
  have h₁ := h₀.comp (x,t) ((hasFDerivAt_id (x,t)).add_const Δ)
  have eqn : fderiv ℝ (f i) (x,t)=fderiv ℝ (f i) (x,t₀) := by
    have shifted : fderiv ℝ (fun a : X × ℝ => f i (a+Δ)) (x,t) = fderiv ℝ (f i) (x,t₀) := by
      simpa only [Function.comp_def,id_eq,ContinuousLinearMap.comp_id] using h₁.fderiv
    rw [same] at shifted
    exact shifted
  change ‖fderiv ℝ (f i) (x,t)‖≤B
  rw [eqn]
  calc
    _ ≤ C i := bound i (x,t₀) hx₀
    _ ≤ max 0 (C i) := le_max_right _ _
    _ ≤ ∑ j, max 0 (C j) := Finset.single_le_sum (fun j _ => le_max_left 0 (C j)) (Finset.mem_univ i)
    _ ≤ B := le_add_of_nonneg_left zero_le_one

/-- One pair of constants precedes both radii. The earlier angle
enters with its own coefficient, and the cap is independent of its
representative on the real line. -/
theorem registered_earlier_pulse_scale_budget (P : I → X → Real.Angle → V) (ψ : X → ℝ)
    (K U : Set X) (compact : IsCompact K) (inside : K⊆U) (op : IsOpen U)
    (smooth : ∀ i, ContDiffOn ℝ ∞ (fun a : X × ℝ => P i a.1 (a.2 : Real.Angle)) (U ×ˢ univ))
    (hψ : ContDiffOn ℝ ∞ ψ U) :
    ∃ C₀ C₁ : ℝ, 0<C₀ ∧ 0<C₁ ∧ ∀ η : ℝ, 0<η → ∃ reserve : ℝ, 0<reserve ∧
    ∀ (r s : ℝ), 0<r → 0<s → s<reserve → s/r<reserve → ∀ i x, x∈K →
      let W := fun z => P i z ((ψ z/r : ℝ) : Real.Angle)
      DifferentiableAt ℝ W x ∧ s*‖fderiv ℝ W x‖≤s*C₀+(s/r)*C₁ ∧ s*C₀+(s/r)*C₁<η := by
  obtain ⟨B,hB,bound⟩ := registered_pulse_lift_compact_bound P K U compact inside op smooth
  have hβ : ContDiffOn ℝ ∞ (fderiv ℝ ψ) U := hψ.fderiv_of_isOpen op (by simp)
  obtain ⟨phaseBound,hD⟩ := compact.exists_bound_of_continuousOn (hβ.continuousOn.mono inside)
  let M := max 1 phaseBound
  have hM : 0<M := zero_lt_one.trans_le (le_max_left _ _)
  have hC : 0<B + B*M := add_pos hB (mul_pos hB hM)
  refine ⟨B,B*M,hB,mul_pos hB hM,?_⟩
  intro η hη
  let reserve := η/(B+B*M)
  refine ⟨reserve,div_pos hη hC,?_⟩
  intro r s hr hs small ratio i x hx W
  let β := r⁻¹ • fderiv ℝ ψ x
  let G := fun a : X × ℝ => P i a.1 (a.2 : Real.Angle)
  let g := fun t : X => (t,ψ t/r)
  have hβ₀ := ((hψ.contDiffAt (op.mem_nhds (inside hx))).differentiableAt (by simp)).hasFDerivAt.const_smul r⁻¹
  have hφ : HasFDerivAt (fun t => ψ t/r) β x := by
    have scaled : (fun t : X => ψ t / r) = r⁻¹ • ψ := by
      funext t
      rw [Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
    rw [scaled]
    exact hβ₀
  have hg : HasFDerivAt g ((ContinuousLinearMap.id ℝ X).prod β) x := (hasFDerivAt_id x).prodMk hφ
  have hG : DifferentiableAt ℝ G (g x) :=
    ((smooth i).contDiffAt ((op.prod isOpen_univ).mem_nhds ⟨inside hx,mem_univ _⟩)).differentiableAt (by simp)
  have hW : HasFDerivAt W ((fderiv ℝ G (g x)).comp ((ContinuousLinearMap.id ℝ X).prod β)) x := hG.hasFDerivAt.comp x hg
  have hv : ‖β‖≤M/r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
    calc
      _ ≤ r⁻¹*M := mul_le_mul_of_nonneg_left ((hD x hx).trans (le_max_right _ _)) (inv_nonneg.mpr hr.le)
      _ = M/r := by ring
  have H : ‖(ContinuousLinearMap.id ℝ X).prod β‖≤1+M/r := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    change max ‖v‖ ‖β v‖≤(1+M/r)*‖v‖
    rw [add_mul,one_mul]
    exact max_le (le_add_of_nonneg_right (by positivity)) ((β.le_opNorm v).trans
      ((mul_le_mul_of_nonneg_right hv (norm_nonneg _)).trans (le_add_of_nonneg_left (norm_nonneg v))))
  have deriv : ‖fderiv ℝ W x‖≤B*(1+M/r) := by
    rw [hW.fderiv]
    exact ((fderiv ℝ G (g x)).opNorm_comp_le _).trans
      (mul_le_mul (bound i x hx (ψ x/r)) H (norm_nonneg _) hB.le)
  refine ⟨hW.differentiableAt,?_,?_⟩
  · calc
      _ ≤ s*(B*(1+M/r)) := mul_le_mul_of_nonneg_left deriv hs.le
      _ = _ := by ring
  · calc
      _ < reserve*B + reserve*(B*M) := add_lt_add
        (mul_lt_mul_of_pos_right small hB) (mul_lt_mul_of_pos_right ratio (mul_pos hB hM))
      _ = η := by rw [← mul_add]; exact div_mul_cancel₀ _ hC.ne'

end CriticalEmbedding.SignedPencils.P04
#print axioms CriticalEmbedding.SignedPencils.P04.registered_earlier_pulse_scale_budget
