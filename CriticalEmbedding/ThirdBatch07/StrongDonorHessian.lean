import CriticalEmbedding.ThirdBatch07.StrongDonorHessianChecks
import CriticalEmbedding.ThirdBatch09.WeightedPolarResponse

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

private local instance terminalFirstNorm {k : ℕ} :
    NormedAddCommGroup (D →L[ℝ] EuclideanSpace ℝ (Fin k)) := inferInstance
private local instance terminalFirstSpace {k : ℕ} :
    NormedSpace ℝ (D →L[ℝ] EuclideanSpace ℝ (Fin k)) := inferInstance
private local instance terminalSecondNorm {k : ℕ} :
    NormedAddCommGroup (D →L[ℝ] D →L[ℝ] EuclideanSpace ℝ (Fin k)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance terminalSecondSpace {k : ℕ} :
    NormedSpace ℝ (D →L[ℝ] D →L[ℝ] EuclideanSpace ℝ (Fin k)) := inferInstance

private def terminalPost (L : D → V →L[ℝ] W) (Z : D → V) (x : D) :
    D →L[ℝ] D →L[ℝ] W :=
  (ContinuousLinearMap.compL ℝ D V W (L x)).comp (fderiv ℝ (fderiv ℝ Z) x)

private theorem terminalPosition_budget (J : ℕ) {O S : Set D} (hO : IsOpen O) (hSO : S ⊆ O)
    (μ C B T M : ℝ) (b : D → ℝ) (U : D → V)
    (hb : JetBudget (J+2) nativeScale O S b B) (hU : ContDiffOn ℝ (J+2 : ℕ) U O)
    (hdU : positiveJets (J+1) S U T) (hvalue : ∀ x ∈ S, ‖U x‖ ≤ M) :
    JetBudget (J+2) nativeScale O S (DonorJets.position U b μ C)
      (|μ/(2*C)| * ((2:ℝ)^(J+2)*B*max M T)) := by
  have hfull : JetBudget (J+2) nativeScale O S U (max M T) := by
    refine ⟨hU, hdU.1.trans (le_max_right _ _), ?_⟩
    intro j hj x hx
    cases j with
    | zero =>
      simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using
        (show ‖U x‖ ≤ max M T from (hvalue x hx).trans (le_max_left _ _))
    | succ j =>
      simpa only [nativeScale, one_pow, one_mul] using
        (show ‖iteratedFDeriv ℝ (j+1) U x‖ ≤ max M T from
          (hdU.2 j (by omega) x hx).trans (le_max_right _ _))
  have hpos : DonorJets.position U b μ C = (μ/(2*C)) • (fun x : D => b x • U x) := by
    funext x
    change (μ/(2*C) * b x) • U x = (μ/(2*C)) • (b x • U x)
    rw [smul_smul]
  rw [hpos]
  exact JetBudget.const_smul hO hSO _ (JetBudget.smul hO hSO hb hfull)

private theorem terminalPost_regular (J : ℕ) {O : Set D} (hO : IsOpen O)
    (L : D → V →L[ℝ] W) (Z : D → V)
    (hL : ContDiffOn ℝ J L O) (hZ : ContDiffOn ℝ (J+2 : ℕ) Z O) :
    ContDiffOn ℝ J (terminalPost L Z) O := by
  have hd : ContDiffOn ℝ (J+1 : ℕ) (fderiv ℝ Z) O :=
    hZ.fderiv_of_isOpen hO (by norm_num [Nat.cast_add, add_assoc])
  have hdd : ContDiffOn ℝ J (fderiv ℝ (fderiv ℝ Z)) O :=
    hd.fderiv_of_isOpen hO (by simp)
  have hpost : ContDiffOn ℝ J (fun x => ContinuousLinearMap.compL ℝ D V W (L x)) O :=
    (ContinuousLinearMap.compL ℝ D V W).contDiff.comp_contDiffOn hL
  exact hpost.clm_comp hdd

private theorem terminalPost_budget (J : ℕ) {O S : Set D} (hO : IsOpen O) (hSO : S ⊆ O)
    (L : D → V →L[ℝ] W) (Z : D → V) (R K : ℝ)
    (hL : JetBudget J nativeScale O S L R) (hZ : JetBudget (J+2) nativeScale O S Z K) :
    JetBudget J nativeScale O S (terminalPost L Z) ((2:ℝ)^J*R*K) := by
  have hreg := terminalPost_regular J hO L Z hL.1 hZ.1
  have hcost := mul_nonneg (mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) J) hL.2.1) hZ.2.1
  refine ⟨hreg, NativeRadialTensorJets.vector_tensor_jet_bound J O S hO hSO
    (terminalPost L Z) hreg _ hcost ?_⟩
  intro v w hv hw
  have hslot := hessian_slot_jets J O S hO hSO Z v w hv hw K hZ.2.1 hZ.1
    (fun j hj x hx => by simpa [nativeScale] using hZ.2.2 (j+2) (by omega) x hx)
  have heval : ‖ContinuousLinearMap.id ℝ (V →L[ℝ] W)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro F
    simp
  exact (JetBudget.bilinear hO hSO (ContinuousLinearMap.id ℝ (V →L[ℝ] W))
    heval hL hslot).2

private theorem terminalPost_split (μ : ℝ) (L₀ L₁ : D → V →L[ℝ] W) (Z : D → V) :
    (fun x => μ⁻¹ • terminalPost L₁ Z x) =
      (fun x => μ⁻¹ • terminalPost L₀ Z x) +
        terminalPost (fun x => μ⁻¹ • (L₁ x - L₀ x)) Z := by
  funext x
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  let z : V := fderiv ℝ (fderiv ℝ Z) x v w
  change μ⁻¹ • L₁ x z = μ⁻¹ • L₀ x z + μ⁻¹ • (L₁ x z - L₀ x z)
  rw [smul_sub]
  abel

private theorem terminalPost_cost (J : ℕ) (μ C R B M : ℝ) (hμ : 0 < μ) (hC : 0 < C) :
    (2:ℝ)^J*R*(|μ/(2*C)| * ((2:ℝ)^(J+2)*B*M)) =
      4*μ*((2:ℝ)^J)^2*R*B*M/(2*C) := by
  rw [abs_of_pos (div_pos hμ (mul_pos (by norm_num) hC)), pow_add]
  ring

theorem CriticalEmbedding.ThirdBatch07.strong_donor_hessian_terminal_jets
    (J : ℕ) (O S : Set D) (hO : IsOpen O) (hSO : S ⊆ O)
    (μ C t A B Q M_U D_C : ℝ) (hμ : 0 < μ) (hC : 0 < C)
    (b : D → ℝ) (U : D → V) (L₀ L₁ : D → V →L[ℝ] W) (u₀ : W)
    (hb : JetBudget (J+2) nativeScale O S b B)
    (hU : ContDiffOn ℝ (J+2 : ℕ) U O)
    (hdU : positiveJets (J+1) S U (t*Q))
    (hL₀ : JetBudget J nativeScale O S L₀ A)
    (hrow : ∀ x ∈ O ∩ tsupport b, L₀ x (U x) = C⁻¹ • u₀)
    (hvalue : ∀ x ∈ S, ‖U x‖ ≤ M_U)
    (hD : JetBudget J nativeScale O S (fun x => μ⁻¹ • (L₁ x - L₀ x)) D_C) :
    let Z := DonorJets.position U b μ C
    JetBudget J nativeScale O S
      (fun x => μ⁻¹ •
        ((ContinuousLinearMap.compL ℝ D V W (L₁ x)).comp
          (fderiv ℝ (fderiv ℝ Z) x)))
      (B*‖u₀‖/(2*C^2) + 3*((2:ℝ)^J)^2*A*B*(t*Q)/(2*C)
        + 4*μ*((2:ℝ)^J)^2*D_C*B*max M_U (t*Q)/(2*C))
  := by
  intro Z
  have href : JetBudget J nativeScale O S (fun x => μ⁻¹ • terminalPost L₀ Z x)
      (B*‖u₀‖/(2*C^2) + 3*((2:ℝ)^J)^2*A*B*(t*Q)/(2*C)) :=
    CriticalEmbedding.ThirdBatch07.strong_donor_hessian_reference_jets
      J O S hO hSO μ C t A B Q hμ hC b U L₀ u₀ hb hU hdU hL₀ hrow
  have hpos := terminalPosition_budget J hO hSO μ C B (t*Q) M_U b U hb hU hdU hvalue
  have hdelta := terminalPost_budget J hO hSO (fun x => μ⁻¹ • (L₁ x - L₀ x))
    Z D_C _ hD hpos
  rw [terminalPost_cost J μ C D_C B (max M_U (t*Q)) hμ hC] at hdelta
  change JetBudget J nativeScale O S (fun x => μ⁻¹ • terminalPost L₁ Z x) _
  rw [terminalPost_split μ L₀ L₁ Z]
  exact JetBudget.add hO hSO href hdelta

theorem CriticalEmbedding.ThirdBatch07.strong_donor_hessian_polar_terminal_jets
    (J : ℕ) (a M : ℝ) (ha : 0 < a) (hM : 0 ≤ M) :
    ∃ K > (0 : ℝ), ∀ (O S : Set D), IsOpen O → S ⊆ O →
      ∀ (μ C t A B Q M_U : ℝ), 0 < μ → μ ≤ 1 → 0 < C →
      ∀ (f u : D → V) (b : D → ℝ) (U : D → V)
        (L₀ : D → V →L[ℝ] W) (u₀ : W),
      ContDiffOn ℝ ∞ f O → ContDiffOn ℝ ∞ u O →
      (∀ x ∈ O, ∀ v : D, a * ‖v‖ ≤ ‖fderiv ℝ f x v‖) →
      (∀ x ∈ O, ‖fderiv ℝ u x‖ ≤ a/12) →
      WeightedJetBound (J+1) nativeScale O (fderiv ℝ f) M →
      WeightedJetBound (J+1) nativeScale O (fderiv ℝ u) M →
      JetBudget (J+2) nativeScale O S b B → ContDiffOn ℝ (J+2 : ℕ) U O →
      positiveJets (J+1) S U (t*Q) → JetBudget J nativeScale O S L₀ A →
      (∀ x ∈ O ∩ tsupport b, L₀ x (U x) = C⁻¹ • u₀) →
      (∀ x ∈ S, ‖U x‖ ≤ M_U) →
      (∀ x ∈ O, (L₀ x).comp
        (PolarGap.firstJetNormal (fderiv ℝ f x)).starProjection = L₀ x) →
      let T := fun x : D => GlobalEmbedding.NormalPolar.actualPolarOperator
        (PolarGap.firstJetNormal (fderiv ℝ (f + μ • u) x)).starProjection
        (PolarGap.firstJetNormal (fderiv ℝ f x)).starProjection
      let L₁ := fun x : D => (L₀ x).comp (ContinuousLinearMap.adjoint (T x))
      let Z := DonorJets.position U b μ C
      JetBudget J nativeScale O S
        (fun x => μ⁻¹ •
          ((ContinuousLinearMap.compL ℝ D V W (L₁ x)).comp
            (fderiv ℝ (fderiv ℝ Z) x)))
        (B*‖u₀‖/(2*C^2) + 3*((2:ℝ)^J)^2*A*B*(t*Q)/(2*C)
          + 4*μ*((2:ℝ)^J)^2*((2:ℝ)^J*A*K)*B*max M_U (t*Q)/(2*C))
  := by
  classical
  obtain ⟨K, hK, bound⟩ :=
    CriticalEmbedding.ThirdBatch09.exists_weighted_frameResponse_jets (n := n) (N := N) J a M ha hM
  refine ⟨K, hK, ?_⟩
  intro O S hO hSO μ C t A B Q M_U hμ hμ₁ hC f u b U L₀ u₀ hf hu
    hell hsmall hdf hdu hb hU hdU hL₀ hrow hvalue hnormal T L₁ Z
  let Fop := NormalResponse.frameResponse (fderiv ℝ f) (fderiv ℝ u) μ
  have hF : JetBudget J nativeScale O O Fop K :=
    bound nativeScale μ hμ hμ₁ O hO (fderiv ℝ f) (fderiv ℝ u)
      (hf.fderiv_of_isOpen hO (by simp)) (hu.fderiv_of_isOpen hO (by simp))
      hell hsmall hdf hdu
  let Ad : (V →L[ℝ] V) ≃ₗᵢ[ℝ] (V →L[ℝ] V) := ContinuousLinearMap.adjoint
  have hAd : JetBudget J nativeScale O S (fun x => Ad (Fop x)) K := by
    refine ⟨Ad.contDiff.comp_contDiffOn hF.1, hF.2.1, ?_⟩
    intro j hj x hx
    change (nativeScale : ℝ)^j * ‖iteratedFDeriv ℝ j (Ad ∘ Fop) x‖ ≤ K
    rw [Ad.norm_iteratedFDeriv_comp_left Fop x j]
    exact hF.2.2 j hj x (hSO hx)
  let read := fun x => (L₀ x).comp (Ad (Fop x))
  let Δ := fun x => μ⁻¹ • (L₁ x - L₀ x)
  have hcomp : JetBudget J nativeScale O S read ((2:ℝ)^J*A*K) :=
    JetBudget.bilinear hO hSO (ContinuousLinearMap.compL ℝ V V W)
      (ContinuousLinearMap.norm_compL_le ℝ V V W) hL₀ hAd
  have heq : Set.EqOn Δ read O := by
    intro x hx
    let P := (PolarGap.firstJetNormal (fderiv ℝ f x)).starProjection
    have hP : Ad P = P :=
      ContinuousLinearMap.isSelfAdjoint_iff'.mp
        (isSelfAdjoint_starProjection (PolarGap.firstJetNormal (fderiv ℝ f x)))
    have hactual : Fop x = μ⁻¹ • (T x - P) :=
      (NormalResponse.actualNormalResponse_eventuallyEq f u μ O hO x hx
        (hf.of_le (by simp)) (hu.of_le (by simp))).eq_of_nhds.symm
    have hfix : (L₀ x).comp P = L₀ x := hnormal x hx
    change μ⁻¹ • ((L₀ x).comp (Ad (T x)) - L₀ x) = (L₀ x).comp (Ad (Fop x))
    rw [hactual, map_smul, map_sub, hP]
    apply ContinuousLinearMap.ext
    intro z
    have hp := congrArg (fun L : V →L[ℝ] W => L z) hfix
    change L₀ x (P z) = L₀ x z at hp
    change μ⁻¹ • (L₀ x (Ad (T x) z) - L₀ x z) =
      L₀ x (μ⁻¹ • (Ad (T x) z - P z))
    rw [map_smul, map_sub, hp]
  have hΔ : JetBudget J nativeScale O S Δ ((2:ℝ)^J*A*K) := by
    refine ⟨hcomp.1.congr (fun x hx => heq hx), hcomp.2.1, ?_⟩
    intro j hj x hx
    have hgerm : Filter.EventuallyEq (𝓝 x) Δ read := by
      filter_upwards [hO.mem_nhds (hSO hx)] with y hy
      exact heq hy
    rw [(hgerm.iteratedFDeriv ℝ j).eq_of_nhds]
    exact hcomp.2.2 j hj x hx
  exact CriticalEmbedding.ThirdBatch07.strong_donor_hessian_terminal_jets
    J O S hO hSO μ C t A B Q M_U ((2:ℝ)^J*A*K) hμ hC b U L₀ L₁ u₀
    hb hU hdU hL₀ hrow hvalue hΔ
