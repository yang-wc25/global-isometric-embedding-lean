import CriticalEmbedding.ThirdBatch09.SmoothedComparisonHessianJets

noncomputable section
open Set Metric Bundle Manifold IsManifold GlobalEmbedding.Paper
open scoped ContDiff Topology
namespace CriticalEmbedding.ThirdBatch09
open Convergence Convergence.Smoothing Installation Installation.NativeAccelerationJets
open Correction.Phase1

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)

private abbrev refinedHessianInnerSeminorm (d : ℕ) :
    SeminormedAddCommGroup (E d →L[ℝ] E (criticalDim d)) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
    (E := E d) (F := E (criticalDim d))

attribute [local instance 2200] refinedHessianInnerSeminorm

private abbrev refinedHessianOuterSeminorm (d : ℕ) :
    SeminormedAddCommGroup (E d →L[ℝ] (E d →L[ℝ] E (criticalDim d))) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
    (E := E d) (F := E d →L[ℝ] E (criticalDim d))

attribute [local instance 2200] refinedHessianOuterSeminorm

theorem exists_smoothed_comparison_refined_hessian_jets
    (M₀ J L : ℕ) (P T : ℝ) (hP : 0 ≤ P) (hT : 0 ≤ T) :
    ∃ K : ℝ, 0 < K ∧ ∀ B : ℝ, 0 ≤ B →
      ∀ (s : {r : ℝ // 0 < r}) (μ b τ : ℝ), 0 < μ → 0 < b → b ≤ 1 →
        0 < τ → 2*b ≤ τ →
      ∀ (ι : Type*) [Fintype ι] (part : SmoothPartitionOfUnity ι IM M univ)
        (e : ι → OpenPartialHomeomorph M X), (∀ i, e i ∈ maximalAtlas IM ∞ M) →
        part.IsSubordinate (fun i ↦ (e i).source) →
      ∀ θ : ι → X → ℝ, (∀ i, ContDiff ℝ ∞ (θ i)) → (∀ i, HasCompactSupport (θ i)) →
        (∀ i, tsupport (θ i) ⊆ (e i).target) →
        (∀ i, ∀ x ∈ tsupport (part i), EqOn (θ i) (fun _ ↦ 1) (ball (e i x) τ)) →
      ∀ F W : M → Y, ContMDiff IM IY ∞ W →
        (∀ i, ∀ k ≤ 3, ∀ z ∈ atlasTaylorWindow part e i τ,
          ‖iteratedFDeriv ℝ k (W ∘ (e i).symm) z‖ ≤ B) →
      ∀ (D : SymmetricTensorSection (I := IM) (M := M)) (d : OpenPartialHomeomorph M X),
        d ∈ maximalAtlas IM ∞ M → ∀ (c : X) (O : Set X), IsOpen O →
      let ob := nativeChart d c s
      O ⊆ ob.target → (∀ y ∈ O, (part.fintsupport (ob.symm y)).card ≤ L) →
        (∀ y ∈ O, ∀ i ∈ part.fintsupport (ob.symm y), ∀ k ≤ J+2,
          ‖iteratedFDeriv ℝ k ((part i) ∘ ob.symm) y‖ ≤ P) →
        (∀ y ∈ O, ∀ i ∈ part.fintsupport (ob.symm y), ∀ k, 1 ≤ k → k ≤ J+2 →
          ‖iteratedFDeriv ℝ k ((e i) ∘ ob.symm) y‖ ≤ T^k) →
      let pair := smoothedCorrectionPair M₀ b part e θ W D
      let Fbar : M → Y := fun x ↦ F x + ((s : ℝ)*μ) • pair.1 x
      let f := nativePosition (F ∘ (d.symm : X → M)) c s
      let fbar := nativePosition (Fbar ∘ (d.symm : X → M)) c s
      let u : X → Y := μ⁻¹ • (fbar - f)
      ∀ j ≤ J, ∀ y ∈ O,
        b ^ (j-1) * ‖iteratedFDeriv ℝ j (ShapeResponse.rawHessian u) y‖ ≤ K * B
    := by
  classical
  obtain ⟨K₀, hK₀, low⟩ :=
    exists_smoothed_comparison_hessian_jetBudget (n := n) (M := M) M₀ 0 L P T hP hT
  let gain (k : ℕ) := atlasJetCost L P T (3+k) *
    kernelJetBudget MeasureTheory.volume (smoothingKernel n M₀) k
  let extra := (Finset.range J).sum fun k => max 0 (gain k)
  let K := 1 + K₀ + extra
  have hextra : 0 ≤ extra := Finset.sum_nonneg fun k _ => le_max_left _ _
  have hK : 0 < K := by dsimp only [K]; linarith
  have hlow : K₀ ≤ K := by dsimp only [K]; linarith
  have hgain (k : ℕ) (hkJ : k < J) : gain k ≤ K := by
    have h := Finset.single_le_sum (f := fun i => max 0 (gain i))
      (fun i _ => le_max_left _ _) (Finset.mem_range.mpr hkJ)
    change max 0 (gain k) ≤ extra at h
    dsimp only [K]
    linarith [le_max_right (0 : ℝ) (gain k)]
  refine ⟨K, hK, ?_⟩
  intro B hB s μ b τ hμ hb hb₁ hτ hbτ ι inst part e he hpart θ hθ hc hs hplateau
    F W hW hraw D d hd c O hO ob hsub hcard hp ht pair Fbar f fbar u
  let w := pair.1 ∘ (ob.symm : X → M)
  have hob : ob ∈ maximalAtlas IM ∞ M := nativeChart_mem_maximalAtlas hd c s
  have hk := smoothingKernel_spec n M₀
  have hsmooth : ContMDiff IM IY ∞ pair.1 := by
    change ContMDiff IM IY ∞ (chartSmoothing MeasureTheory.volume
      (GlobalEmbedding.Offline.scaledMomentKernel b (smoothingKernel n M₀)) part e θ W)
    exact chartSmoothing_contMDiff MeasureTheory.volume
      ((GlobalEmbedding.Offline.scaledMomentKernel_contDiff hk.1 b).continuous.locallyIntegrable)
      part he hpart hθ hc hs hW
  have hw : ContDiffOn ℝ ∞ w O := by
    intro y hy
    exact (((hsmooth (ob.symm y)).comp y
      (contMDiffAt_symm_of_mem_maximalAtlas hob (hsub hy))).contDiffAt).contDiffWithinAt
  have same : fbar = f + μ • (w - fun _ => w 0) := by
    funext z
    change (s : ℝ)⁻¹ • ((F (d.symm (c + (s : ℝ) • z)) +
        ((s : ℝ)*μ) • pair.1 (d.symm (c + (s : ℝ) • z))) -
      (F (d.symm c) + ((s : ℝ)*μ) • pair.1 (d.symm c))) =
      (s : ℝ)⁻¹ • (F (d.symm (c + (s : ℝ) • z)) - F (d.symm c)) +
        μ • (pair.1 (d.symm (c + (s : ℝ) • z)) - pair.1 (d.symm (c + (s : ℝ) • (0 : X))))
    rw [smul_zero, add_zero, add_sub_add_comm, smul_add, ← smul_sub, smul_smul,
      ← mul_assoc, inv_mul_cancel₀ s.property.ne', one_mul]
  have huEq : u = w - fun _ => w 0 := by
    change μ⁻¹ • (fbar - f) = _
    rw [same, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hμ.ne', one_smul]
  have hjet (j : ℕ) (y : X) (hy : y ∈ O) :
      ‖iteratedFDeriv ℝ j (ShapeResponse.rawHessian u) y‖ = ‖iteratedFDeriv ℝ (j+2) w y‖ := by
    change ‖iteratedFDeriv ℝ j (fderiv ℝ (fderiv ℝ u)) y‖ = _
    rw [norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
    change ‖iteratedFDeriv ℝ (j+2) u y‖ = _
    rw [huEq, iteratedFDeriv_sub_apply ((hw.contDiffAt (hO.mem_nhds hy)).of_le (by simp)) contDiffAt_const,
      iteratedFDeriv_const_of_ne (by omega : j+2 ≠ 0) (w 0), Pi.zero_apply, sub_zero]
  obtain ⟨hU, hV, _, _, hone, hmem, _, hsegment⟩ :=
    atlasTaylorWindow_spec part e θ hτ hs hplateau
  intro j hj y hy
  cases j with
  | zero =>
    have hbase : JetBudget 0 (⟨b, hb⟩ : {r : ℝ // 0 < r}) O O
        (ShapeResponse.rawHessian u) (K₀ * B) :=
      low B hB s ⟨b, hb⟩ μ b τ hμ hb hb₁ le_rfl hτ hbτ ι part e he hpart
        θ hθ hc hs hplateau F W hW hraw D d hd c O hO hsub hcard
        (fun z hz i hi k hk => hp z hz i hi k (by omega))
        (fun z hz i hi k hk₁ hk => ht z hz i hi k hk₁ (by omega))
    have hz : ‖iteratedFDeriv ℝ 0 (ShapeResponse.rawHessian u) y‖ ≤ K₀ * B := by
      simpa only [pow_zero, one_mul] using hbase.2.2 0 le_rfl y hy
    simpa only [Nat.zero_sub, pow_zero, one_mul] using
      hz.trans (mul_le_mul_of_nonneg_right hlow hB)
  | succ k =>
    have hg := chartSmoothing_displacement_high_gain part e he hpart θ hθ hc hs ob hob (hsub hy)
      k L hP hT (hcard y hy)
      (fun i hi l hl => hp y hy i hi l (by omega))
      (fun i hi l hl₁ hl => ht y hy i hi l hl₁ (by omega))
      (fun i => atlasTaylorWindow part e i (τ/2)) (fun i => atlasTaylorWindow part e i τ)
      hU hV (fun i hi => hmem i (ob.symm y) ((part.mem_fintsupport_iff _ i).mp hi))
      (fun i _ => hone i) MeasureTheory.volume hk.1 hk.2.1 hb hb₁
      (fun i _ z hz v hv => by
        simpa only [one_smul] using
          hsegment (smoothingKernel n M₀) hk.2.2.1 b hb hbτ i z hz v hv (1 : ℝ) ⟨zero_le_one, le_rfl⟩)
      W hW hB (fun i _ => hraw i)
    have hlarge : ‖iteratedFDeriv ℝ (3+k) w y‖ ≤ gain k * (B * (b⁻¹)^k) := hg
    have horder : k+1+2 = 3+k := by omega
    have hcancel : b^k * (b⁻¹)^k = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hb.ne', one_pow]
    rw [hjet (k+1) y hy, horder]
    change b^k * ‖iteratedFDeriv ℝ (3+k) w y‖ ≤ K * B
    calc
      _ ≤ b^k * (gain k * (B * (b⁻¹)^k)) :=
        mul_le_mul_of_nonneg_left hlarge (pow_nonneg hb.le _)
      _ = (b^k * (b⁻¹)^k) * (gain k * B) := by ring
      _ = gain k * B := by rw [hcancel, one_mul]
      _ ≤ K * B := mul_le_mul_of_nonneg_right (hgain k (by omega)) hB

end CriticalEmbedding.ThirdBatch09
end
