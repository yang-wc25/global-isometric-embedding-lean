import CriticalEmbedding.Installation.DonorJets
import CriticalEmbedding.Installation.NativeRadialTensorJets

noncomputable section
open Set
open scoped Topology ContDiff
open CriticalEmbedding.Installation
open CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Installation.NativeCircleJets

variable {n N q : ℕ}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)
local notation "W" => EuclideanSpace ℝ (Fin q)

set_option maxHeartbeats 1000000 in
theorem CriticalEmbedding.ThirdBatch07.strong_donor_hessian_reference_jets (J : ℕ) (O S : Set D) (hO : IsOpen O) (hSO : S ⊆ O)
    (μ C t A B Q : ℝ) (hμ : 0 < μ) (hC : 0 < C)
    (b : D → ℝ) (U : D → V) (Lft : D → V →L[ℝ] W) (u₀ : W)
    (hb : JetBudget (J+2) nativeScale O S b B)
    (hU : ContDiffOn ℝ (J+2 : ℕ) U O)
    (hdU : positiveJets (J+1) S U (t*Q))
    (hLft : JetBudget J nativeScale O S Lft A)
    (hrow : ∀ x ∈ O ∩ tsupport b, Lft x (U x) = C⁻¹ • u₀) :
    let Z := DonorJets.position U b μ C
    JetBudget J nativeScale O S
      (fun x => μ⁻¹ •
        ((ContinuousLinearMap.compL ℝ D V W (Lft x)).comp
          (fderiv ℝ (fderiv ℝ Z) x)))
      (B * ‖u₀‖ / (2*C^2) + 3*((2 : ℝ)^J)^2*A*B*(t*Q)/(2*C))
  := by
  classical
  intro Z
  let k : ℝ := μ / (2*C)
  let Y : D → V := fun x => b x • U x
  let R := fun x => μ⁻¹ •
    ((ContinuousLinearMap.compL ℝ D V W (Lft x)).comp (fderiv ℝ (fderiv ℝ Z) x))
  change JetBudget J nativeScale O S R _
  have hZ : Z = fun x => k • Y x := by
    funext x
    simp only [Z, DonorJets.position, Y, k, smul_smul]
  have hY : ContDiffOn ℝ (J+2 : ℕ) Y O := hb.1.smul hU
  have hZreg : ContDiffOn ℝ (J+2 : ℕ) Z O := by
    rw [hZ]
    exact hY.const_smul k
  have hdZ : ContDiffOn ℝ (J+1 : ℕ) (fderiv ℝ Z) O :=
    hZreg.fderiv_of_isOpen hO (by norm_num [Nat.cast_add, add_assoc])
  have hddZ : ContDiffOn ℝ J (fderiv ℝ (fderiv ℝ Z)) O :=
    hdZ.fderiv_of_isOpen hO (by simp)
  have hR : ContDiffOn ℝ J R O :=
    (((ContinuousLinearMap.compL ℝ D V W).contDiff.comp_contDiffOn hLft.1).clm_comp hddZ).const_smul (μ⁻¹)
  have hcost : 0 ≤ B * ‖u₀‖ / (2*C^2) + 3*((2 : ℝ)^J)^2*A*B*(t*Q)/(2*C) := by
    have ha := hLft.2.1
    have hB := hb.2.1
    have hq := hdU.1
    positivity
  refine ⟨hR, NativeRadialTensorJets.vector_tensor_jet_bound J O S hO hSO R hR _ hcost ?_⟩
  intro v w hv hw
  have hJ : (J : ℕ∞ω) ≤ (J+2 : ℕ) := by
    exact_mod_cast (show J ≤ J+2 by omega)
  have hJ1 : ((J+1 : ℕ) : ℕ∞ω) ≤ (J+2 : ℕ) := by
    exact_mod_cast (show J+1 ≤ J+2 by omega)
  have htwo : (2 : ℕ∞ω) ≤ (J+2 : ℕ) := by
    exact_mod_cast (show 2 ≤ J+2 by omega)
  have hbJ : JetBudget J nativeScale O S b B :=
    ⟨hb.1.of_le hJ, hb.2.1, fun j hj => hb.2.2 j (by omega)⟩
  have db : positiveJets J S b B := by
    refine ⟨hb.2.1, ?_⟩
    intro j hj x hx
    simpa [nativeScale] using hb.2.2 (j+1) (by omega) x hx
  have du : positiveJets J S U (t*Q) :=
    ⟨hdU.1, fun j hj => hdU.2 j (by omega)⟩
  have bfirst (z : D) (hz : ‖z‖ ≤ 1) :=
    first_slot_jets J O S hO hSO b z hz B (hb.1.of_le hJ1) db
  have ufirst (z : D) (hz : ‖z‖ ≤ 1) :=
    first_slot_jets J O S hO hSO U z hz (t*Q) (hU.of_le hJ1) du
  have bsecond := hessian_slot_jets J O S hO hSO b v w hv hw B hb.2.1 hb.1
    (fun j hj x hx => by
      simpa [nativeScale] using hb.2.2 (j+2) (by omega) x hx)
  have usecond := hessian_slot_jets J O S hO hSO U v w hv hw (t*Q) hdU.1 hU
    (fun j hj x hx => hdU.2 (j+1) (by omega) x hx)
  let main := fun x => NativeCircleAcceleration.hessian b x v w • u₀
  let slow := fun x =>
    fderiv ℝ b x w • fderiv ℝ U x v + fderiv ℝ b x v • fderiv ℝ U x w +
      b x • NativeCircleAcceleration.hessian U x v w
  have bmain : JetBudget J nativeScale O S main (B * ‖u₀‖) := by
    let u : ℝ →L[ℝ] W := (ContinuousLinearMap.id ℝ ℝ).smulRight u₀
    have hu : ‖u‖ ≤ ‖u₀‖ := by
      apply u.opNorm_le_bound (norm_nonneg _)
      intro z
      change ‖z • u₀‖ ≤ ‖u₀‖ * ‖z‖
      rw [norm_smul, mul_comm]
    refine ⟨bsecond.1.smul contDiffOn_const, mul_nonneg hb.2.1 (norm_nonneg _), ?_⟩
    intro j hj x hx
    have hj' : (j : ℕ∞ω) ≤ J := by exact_mod_cast hj
    have habs : ‖iteratedFDeriv ℝ j (fun y => NativeCircleAcceleration.hessian b y v w) x‖ ≤ B := by
      simpa [nativeScale] using bsecond.2.2 j hj x hx
    have hcomp := u.norm_iteratedFDeriv_comp_left (bsecond.1.contDiffAt (hO.mem_nhds (hSO hx))) hj'
    calc
      (nativeScale : ℝ)^j * ‖iteratedFDeriv ℝ j main x‖
          = ‖iteratedFDeriv ℝ j (u ∘ fun y => NativeCircleAcceleration.hessian b y v w) x‖ := by
            change (1 : ℝ)^j * ‖iteratedFDeriv ℝ j main x‖ = ‖iteratedFDeriv ℝ j main x‖
            rw [one_pow, one_mul]
      _ ≤ ‖u‖ * ‖iteratedFDeriv ℝ j (fun y => NativeCircleAcceleration.hessian b y v w) x‖ := hcomp
      _ ≤ ‖u₀‖ * B := mul_le_mul hu habs (norm_nonneg _) (norm_nonneg _)
      _ = B * ‖u₀‖ := mul_comm _ _
  have left := JetBudget.smul hO hSO (bfirst w hw) (ufirst v hv)
  have right := JetBudget.smul hO hSO (bfirst v hv) (ufirst w hw)
  have last := JetBudget.smul hO hSO hbJ usecond
  have bslow : JetBudget J nativeScale O S slow (3*(2:ℝ)^J*B*(t*Q)) :=
    JetBudget.le (JetBudget.add hO hSO (JetBudget.add hO hSO left right) last) (le_of_eq (by ring))
  have heval : ‖ContinuousLinearMap.id ℝ (V →L[ℝ] W)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro P
    simp
  have readSlow : JetBudget J nativeScale O S (fun x => Lft x (slow x))
      (3*((2:ℝ)^J)^2*A*B*(t*Q)) :=
    JetBudget.le (JetBudget.bilinear hO hSO (ContinuousLinearMap.id ℝ (V →L[ℝ] W)) heval hLft bslow)
      (le_of_eq (by ring))
  let paid := fun x => (1/(2*C^2)) • main x + (1/(2*C)) • Lft x (slow x)
  have bpaid : JetBudget J nativeScale O S paid
      (B*‖u₀‖/(2*C^2) + 3*((2:ℝ)^J)^2*A*B*(t*Q)/(2*C)) := by
    have h := JetBudget.add hO hSO (JetBudget.const_smul hO hSO (1/(2*C^2)) bmain)
      (JetBudget.const_smul hO hSO (1/(2*C)) readSlow)
    apply JetBudget.le h
    rw [abs_of_nonneg (show 0 ≤ 1/(2*C^2) by positivity),
      abs_of_nonneg (show 0 ≤ 1/(2*C) by positivity)]
    exact le_of_eq (by ring)
  have coeff : μ⁻¹ * k = (2*C)⁻¹ := by
    simp only [k, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hμ.ne', one_mul]
  have coeff₂ : (2*C)⁻¹ * C⁻¹ = (2*C^2)⁻¹ := by
    rw [← mul_inv_rev]
    congr 1
    ring
  have hmatch : Set.EqOn (fun x => R x v w) paid O := by
    intro x hx
    have hlead : Lft x (NativeCircleAcceleration.hessian b x v w • U x) = C⁻¹ • main x := by
      rw [map_smul]
      by_cases hs : x ∈ tsupport b
      · rw [hrow x ⟨hx, hs⟩]
        simp only [main, smul_smul, mul_comm (NativeCircleAcceleration.hessian b x v w)]
      · have hopen : IsOpen ((tsupport b)ᶜ) := (isClosed_tsupport b).isOpen_compl
        have hdb : Filter.EventuallyEq (𝓝 x) (fderiv ℝ b) (fun _ => (0 : D →L[ℝ] ℝ)) := by
          filter_upwards [hopen.mem_nhds hs] with z hz
          have hb0 : Filter.EventuallyEq (𝓝 z) b (fun _ => (0 : ℝ)) := by
            filter_upwards [hopen.mem_nhds hz] with y hy
            exact image_eq_zero_of_notMem_tsupport (f := b) hy
          rw [hb0.fderiv_eq]
          exact fderiv_const_apply _
        have hzero : NativeCircleAcceleration.hessian b x v w = 0 := by
          change fderiv ℝ (fderiv ℝ b) x v w = 0
          rw [hdb.fderiv_eq]
          simp
        simp only [main, hzero, zero_smul, smul_zero]
    have hscale : NativeCircleAcceleration.hessian Z x v w =
        k • NativeCircleAcceleration.hessian Y x v w := by
      rw [hZ]
      simpa [NativeCircleAcceleration.hessian] using
        (NativeCircleAcceleration.hessian_smul (fun _ : D => k) Y O hO contDiffOn_const
          (hY.of_le htwo) x v w hx)
    have hprod : NativeCircleAcceleration.hessian Y x v w =
        NativeCircleAcceleration.hessian b x v w • U x + slow x := by
      simpa only [Y, slow, add_assoc] using
        NativeCircleAcceleration.hessian_smul b U O hO (hb.1.of_le htwo) (hU.of_le htwo) x v w hx
    change μ⁻¹ • Lft x (NativeCircleAcceleration.hessian Z x v w) = _
    rw [hscale, hprod, map_smul, map_add, hlead]
    simp only [paid, smul_add, smul_smul, ← mul_assoc, coeff, coeff₂, one_div]
  refine ⟨hcost, ?_⟩
  intro j hj x hx
  have hnear : Filter.EventuallyEq (𝓝 x) (fun y => R y v w) paid := by
    filter_upwards [hO.mem_nhds (hSO hx)] with y hy
    exact hmatch hy
  rw [(hnear.iteratedFDeriv ℝ j).eq_of_nhds]
  exact bpaid.2.2 j hj x hx
