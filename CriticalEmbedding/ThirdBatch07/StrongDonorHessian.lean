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
  classical
  intro Z
  let P := max M_U (t*Q)
  let k := μ / (2*C)
  let Δ : D → V →L[ℝ] W := fun x => μ⁻¹ • (L₁ x - L₀ x)
  let H := fderiv ℝ (fderiv ℝ Z)
  let post (L : D → V →L[ℝ] W) (x : D) :=
    (ContinuousLinearMap.compL ℝ D V W (L x)).comp (H x)
  have hUfull : JetBudget (J+2) nativeScale O S U P := by
    refine ⟨hU, hdU.1.trans (le_max_right _ _), ?_⟩
    intro j hj x hx
    cases j with
    | zero =>
      simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero]
      exact (hvalue x hx).trans (le_max_left _ _)
    | succ j =>
      simp only [one_pow, one_mul]
      exact (hdU.2 j (by omega) x hx).trans (le_max_right _ _)
  let K := |k| * ((2:ℝ)^(J+2)*B*P)
  have hZ : JetBudget (J+2) nativeScale O S Z K := by
    have heq : Z = k • (fun x : D => b x • U x) := by
      funext x
      change (k * b x) • U x = k • (b x • U x)
      rw [smul_smul]
    rw [heq]
    exact JetBudget.const_smul hO hSO k (JetBudget.smul hO hSO hb hUfull)
  have hdZ : ContDiffOn ℝ (J+1 : ℕ) (fderiv ℝ Z) O :=
    hZ.1.fderiv_of_isOpen hO (by norm_num [Nat.cast_add, add_assoc])
  have hH : ContDiffOn ℝ J H O := hdZ.fderiv_of_isOpen hO (by simp)
  have hread : ContDiffOn ℝ J (post Δ) O :=
    ((ContinuousLinearMap.compL ℝ D V W).contDiff.comp_contDiffOn hD.1).clm_comp hH
  have hdelta : JetBudget J nativeScale O S (post Δ) ((2:ℝ)^J*D_C*K) := by
    have hcost : 0 ≤ (2:ℝ)^J*D_C*K :=
      mul_nonneg (mul_nonneg (by positivity) hD.2.1) hZ.2.1
    refine ⟨hread, NativeRadialTensorJets.vector_tensor_jet_bound J O S hO hSO
      (post Δ) hread _ hcost ?_⟩
    intro v w hv hw
    have hslot := hessian_slot_jets J O S hO hSO Z v w hv hw K hZ.2.1 hZ.1
      (fun j hj x hx => by simpa [nativeScale] using hZ.2.2 (j+2) (by omega) x hx)
    have heval : ‖ContinuousLinearMap.id ℝ (V →L[ℝ] W)‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro F
      simp
    exact (JetBudget.bilinear hO hSO (ContinuousLinearMap.id ℝ (V →L[ℝ] W))
      heval hD hslot).2
  have href : JetBudget J nativeScale O S (fun x => μ⁻¹ • post L₀ x)
      (B*‖u₀‖/(2*C^2) + 3*((2:ℝ)^J)^2*A*B*(t*Q)/(2*C)) :=
    CriticalEmbedding.ThirdBatch07.strong_donor_hessian_reference_jets
      J O S hO hSO μ C t A B Q hμ hC b U L₀ u₀ hb hU hdU hL₀ hrow
  have heq : (fun x => μ⁻¹ • post L₁ x) =
      (fun x => μ⁻¹ • post L₀ x) + post Δ := by
    funext x
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    change μ⁻¹ • L₁ x (H x v w) =
      μ⁻¹ • L₀ x (H x v w) + μ⁻¹ • (L₁ x (H x v w) - L₀ x (H x v w))
    rw [smul_sub]
    abel
  change JetBudget J nativeScale O S (fun x => μ⁻¹ • post L₁ x) _
  rw [heq]
  apply JetBudget.le (JetBudget.add hO hSO href hdelta)
  apply le_of_eq
  have hk : 0 < μ / (2*C) := div_pos hμ (mul_pos (by norm_num) hC)
  simp only [K, k, P, abs_of_pos hk, pow_add]
  ring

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
