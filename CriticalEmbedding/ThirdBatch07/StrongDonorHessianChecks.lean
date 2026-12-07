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

-- Use the same operator-space instances as the tensor lifting theorem.
private local instance firstNorm : NormedAddCommGroup (D →L[ℝ] V) := inferInstance
private local instance firstSpace : NormedSpace ℝ (D →L[ℝ] V) := inferInstance
private local instance secondNorm : NormedAddCommGroup (D →L[ℝ] D →L[ℝ] V) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance secondSpace : NormedSpace ℝ (D →L[ℝ] D →L[ℝ] V) := inferInstance

set_option maxHeartbeats 1000000

private def readHessian (μ : ℝ) (L : D → V →L[ℝ] W) (Z : D → V) (x : D) :
    D →L[ℝ] D →L[ℝ] W :=
  μ⁻¹ • ((ContinuousLinearMap.compL ℝ D V W (L x)).comp (fderiv ℝ (fderiv ℝ Z) x))

private def slowSlot (b : D → ℝ) (U : D → V) (v w x : D) : V :=
  fderiv ℝ b x w • fderiv ℝ U x v + fderiv ℝ b x v • fderiv ℝ U x w +
    b x • NativeCircleAcceleration.hessian U x v w

private theorem readHessian_contDiffOn (J : ℕ) {O : Set D} (hO : IsOpen O)
    (μ : ℝ) (L : D → V →L[ℝ] W) (Z : D → V)
    (hL : ContDiffOn ℝ J L O) (hZreg : ContDiffOn ℝ (J+2 : ℕ) Z O) :
    ContDiffOn ℝ J (readHessian μ L Z) O := by
  have hdZ : ContDiffOn ℝ (J+1 : ℕ) (fderiv ℝ Z) O :=
    hZreg.fderiv_of_isOpen hO (by norm_num [Nat.cast_add, add_assoc])
  have hddZ : ContDiffOn ℝ J (fderiv ℝ (fderiv ℝ Z)) O :=
    hdZ.fderiv_of_isOpen hO (by simp)
  have hpost : ContDiffOn ℝ J (fun x => ContinuousLinearMap.compL ℝ D V W (L x)) O :=
    (ContinuousLinearMap.compL ℝ D V W).contDiff.comp_contDiffOn hL
  exact (hpost.clm_comp hddZ).const_smul μ⁻¹

private theorem fixedVector_budget (J : ℕ) {O S : Set D} (hO : IsOpen O) (hSO : S ⊆ O)
    (g : D → ℝ) (B : ℝ) (h : JetBudget J nativeScale O S g B) (w : W) :
    JetBudget J nativeScale O S (fun x => g x • w) (B * ‖w‖) := by
  let u : ℝ →L[ℝ] W := (ContinuousLinearMap.id ℝ ℝ).smulRight w
  have hu : ‖u‖ ≤ ‖w‖ := by
    apply u.opNorm_le_bound (norm_nonneg _)
    intro z
    change ‖z • w‖ ≤ ‖w‖ * ‖z‖
    rw [norm_smul, mul_comm]
  refine ⟨h.1.smul contDiffOn_const, mul_nonneg h.2.1 (norm_nonneg _), ?_⟩
  intro j hj x hx
  have hj' : (j : ℕ∞ω) ≤ J := by exact_mod_cast hj
  have hg : ‖iteratedFDeriv ℝ j g x‖ ≤ B := by simpa [nativeScale] using h.2.2 j hj x hx
  have hh := u.norm_iteratedFDeriv_comp_left (h.1.contDiffAt (hO.mem_nhds (hSO hx))) hj'
  change (1 : ℝ)^j * ‖iteratedFDeriv ℝ j (u ∘ g) x‖ ≤ B * ‖w‖
  rw [one_pow, one_mul, mul_comm B]
  exact hh.trans (mul_le_mul hu hg (norm_nonneg _) (norm_nonneg _))

private theorem slowSlot_budget (J : ℕ) {O S : Set D} (hO : IsOpen O) (hSO : S ⊆ O)
    (b : D → ℝ) (U : D → V) (B T : ℝ) (v w : D) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hb : JetBudget (J+2) nativeScale O S b B) (hU : ContDiffOn ℝ (J+2 : ℕ) U O)
    (hdU : positiveJets (J+1) S U T) :
    JetBudget J nativeScale O S (slowSlot b U v w) (3*(2:ℝ)^J*B*T) := by
  have hJ : (J : ℕ∞ω) ≤ (J+2 : ℕ) := by
    exact_mod_cast (show J ≤ J+2 by omega)
  have hJ1 : ((J+1 : ℕ) : ℕ∞ω) ≤ (J+2 : ℕ) := by
    exact_mod_cast (show J+1 ≤ J+2 by omega)
  have hbJ : JetBudget J nativeScale O S b B :=
    ⟨hb.1.of_le hJ, hb.2.1, fun j hj => hb.2.2 j (by omega)⟩
  have db : positiveJets J S b B := by
    refine ⟨hb.2.1, ?_⟩
    intro j hj x hx
    simpa [nativeScale] using hb.2.2 (j+1) (by omega) x hx
  have du : positiveJets J S U T :=
    ⟨hdU.1, fun j hj => hdU.2 j (by omega)⟩
  have bfirst (z : D) (hz : ‖z‖ ≤ 1) :=
    first_slot_jets J O S hO hSO b z hz B (hb.1.of_le hJ1) db
  have ufirst (z : D) (hz : ‖z‖ ≤ 1) :=
    first_slot_jets J O S hO hSO U z hz T (hU.of_le hJ1) du
  have usecond := hessian_slot_jets J O S hO hSO U v w hv hw T hdU.1 hU
    (fun j hj x hx => hdU.2 (j+1) (by omega) x hx)
  have left := JetBudget.smul hO hSO (bfirst w hw) (ufirst v hv)
  have right := JetBudget.smul hO hSO (bfirst v hv) (ufirst w hw)
  have last := JetBudget.smul hO hSO hbJ usecond
  exact JetBudget.le (JetBudget.add hO hSO (JetBudget.add hO hSO left right) last)
    (le_of_eq (by ring))

private def paidSlot (C : ℝ) (b : D → ℝ) (U : D → V) (Lft : D → V →L[ℝ] W)
    (u₀ : W) (v w x : D) : W :=
  (1/(2*C^2)) • (NativeCircleAcceleration.hessian b x v w • u₀) +
    (1/(2*C)) • Lft x (slowSlot b U v w x)

private theorem paidSlot_budget (J : ℕ) {O S : Set D} (hO : IsOpen O) (hSO : S ⊆ O)
    (C A B T : ℝ) (hC : 0 < C) (b : D → ℝ) (U : D → V) (Lft : D → V →L[ℝ] W)
    (u₀ : W) (v w : D) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hb : JetBudget (J+2) nativeScale O S b B) (hU : ContDiffOn ℝ (J+2 : ℕ) U O)
    (hdU : positiveJets (J+1) S U T) (hLft : JetBudget J nativeScale O S Lft A) :
    JetBudget J nativeScale O S (paidSlot C b U Lft u₀ v w)
      (B*‖u₀‖/(2*C^2) + 3*((2:ℝ)^J)^2*A*B*T/(2*C)) := by
  have bsecond := hessian_slot_jets J O S hO hSO b v w hv hw B hb.2.1 hb.1
    (fun j hj x hx => by
      simpa [nativeScale] using hb.2.2 (j+2) (by omega) x hx)
  have bmain := fixedVector_budget J hO hSO (fun x => NativeCircleAcceleration.hessian b x v w)
    B bsecond u₀
  have bslow := slowSlot_budget J hO hSO b U B T v w hv hw hb hU hdU
  have heval : ‖ContinuousLinearMap.id ℝ (V →L[ℝ] W)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro P
    simp
  have readSlow : JetBudget J nativeScale O S (fun x => Lft x (slowSlot b U v w x))
      (3*((2:ℝ)^J)^2*A*B*T) :=
    JetBudget.le (JetBudget.bilinear hO hSO (ContinuousLinearMap.id ℝ (V →L[ℝ] W)) heval hLft bslow)
      (le_of_eq (by ring))
  have h := JetBudget.add hO hSO (JetBudget.const_smul hO hSO (1/(2*C^2)) bmain)
    (JetBudget.const_smul hO hSO (1/(2*C)) readSlow)
  apply JetBudget.le h
  rw [abs_of_nonneg (show 0 ≤ 1/(2*C^2) by positivity),
    abs_of_nonneg (show 0 ≤ 1/(2*C) by positivity)]
  exact le_of_eq (by ring)

private theorem readHessian_slot_eq (J : ℕ) {O : Set D} (hO : IsOpen O)
    (μ C : ℝ) (hμ : 0 < μ) (b : D → ℝ) (U : D → V) (Lft : D → V →L[ℝ] W)
    (u₀ : W) (hb : ContDiffOn ℝ (J+2 : ℕ) b O) (hU : ContDiffOn ℝ (J+2 : ℕ) U O)
    (hrow : ∀ x ∈ O ∩ tsupport b, Lft x (U x) = C⁻¹ • u₀) (v w : D) :
    Set.EqOn (fun x => readHessian μ Lft (DonorJets.position U b μ C) x v w)
      (paidSlot C b U Lft u₀ v w) O := by
  classical
  let Z := DonorJets.position U b μ C
  let k : ℝ := μ / (2*C)
  let Y : D → V := fun x => b x • U x
  have hZ : Z = fun x => k • Y x := by
    funext x
    simp only [Z, DonorJets.position, Y, k, smul_smul]
  have htwo : (2 : ℕ∞ω) ≤ (J+2 : ℕ) := by
    exact_mod_cast (show 2 ≤ J+2 by omega)
  have coeff : μ⁻¹ * k = (2*C)⁻¹ := by
    simp only [k, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hμ.ne', one_mul]
  have coeff₂ : (2*C)⁻¹ * C⁻¹ = (2*C^2)⁻¹ := by
    rw [← mul_inv_rev]
    congr 1
    ring
  intro x hx
  let main := fun x => NativeCircleAcceleration.hessian b x v w • u₀
  have hlead : Lft x (NativeCircleAcceleration.hessian b x v w • U x) = C⁻¹ • main x := by
    rw [map_smul]
    by_cases hs : x ∈ tsupport b
    · rw [hrow x ⟨hx, hs⟩]
      simp only [main, smul_smul, mul_comm (NativeCircleAcceleration.hessian b x v w)]
    · have hn : x ∉ tsupport (fderiv ℝ b) :=
        fun hx' => hs (tsupport_fderiv_subset (f := b) ℝ hx')
      have hz : NativeCircleAcceleration.hessian b x v w = 0 := by
        simp only [NativeCircleAcceleration.hessian, fderiv_of_notMem_tsupport ℝ hn,
          ContinuousLinearMap.zero_apply]
      simp only [main, hz, zero_smul, smul_zero]
  have hscale : NativeCircleAcceleration.hessian Z x v w =
      k • NativeCircleAcceleration.hessian Y x v w := by
    rw [hZ]
    change fderiv ℝ (fderiv ℝ (k • Y)) x v w = k • fderiv ℝ (fderiv ℝ Y) x v w
    simp only [fderiv_const_smul_field, Pi.smul_apply, ContinuousLinearMap.smul_apply]
  have hprod : NativeCircleAcceleration.hessian Y x v w =
      NativeCircleAcceleration.hessian b x v w • U x + slowSlot b U v w x := by
    simpa only [Y, slowSlot, add_assoc] using
      NativeCircleAcceleration.hessian_smul b U O hO (hb.of_le htwo) (hU.of_le htwo) x v w hx
  change μ⁻¹ • Lft x (NativeCircleAcceleration.hessian Z x v w) =
    (1/(2*C^2)) • main x + (1/(2*C)) • Lft x (slowSlot b U v w x)
  rw [hscale, hprod, map_smul, map_add, hlead]
  simp only [smul_add, smul_smul, ← mul_assoc, coeff, coeff₂, one_div]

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
  have hZ : ContDiffOn ℝ (J+2 : ℕ) Z O := by
    change ContDiffOn ℝ (J+2 : ℕ) (fun x => (μ/(2*C) * b x) • U x) O
    exact (contDiffOn_const.mul hb.1).smul hU
  have hR := readHessian_contDiffOn J hO μ Lft Z hLft.1 hZ
  have hcost : 0 ≤ B * ‖u₀‖ / (2*C^2) + 3*((2 : ℝ)^J)^2*A*B*(t*Q)/(2*C) := by
    have ha := hLft.2.1
    have hB := hb.2.1
    have hq := hdU.1
    positivity
  refine ⟨hR, NativeRadialTensorJets.vector_tensor_jet_bound J O S hO hSO
    (readHessian μ Lft Z) hR _ hcost ?_⟩
  intro v w hv hw
  have hpaid := paidSlot_budget J hO hSO C A B (t*Q) hC b U Lft u₀ v w hv hw
    hb hU hdU hLft
  have heq := readHessian_slot_eq J hO μ C hμ b U Lft u₀ hb.1 hU hrow v w
  refine ⟨hcost, ?_⟩
  intro j hj x hx
  have hg := heq.eventuallyEq_of_mem (hO.mem_nhds (hSO hx))
  rw [(hg.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hpaid.2.2 j hj x hx
