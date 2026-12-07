import CriticalEmbedding.Convergence.SmoothedCorrectionPair
import CriticalEmbedding.Convergence.Smoothing.AtlasTaylorWindows
import CriticalEmbedding.Convergence.Smoothing.MaximalChartTensorApproximation
import CriticalEmbedding.Convergence.Smoothing.UniformMomentCosts

/-! Both Taylor remainders of the actual correction-input pair. The native
cover is fixed once; the common order price is booked before the widths. -/

noncomputable section
open Manifold Bundle IsManifold Set Function MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology

namespace CriticalEmbedding.Convergence
open Correction.Phase1 Smoothing Installation

local instance (priority := 2100) jointMomentFormNorm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  inferInstanceAs (SeminormedAddCommGroup (V →L[ℝ] (V →L[ℝ] ℝ)))

variable {d : ℕ} {N ι : Type*} [TopologicalSpace N] [ChartedSpace (E d) N]
  [IsManifold 𝓘(ℝ,E d) ∞ N] [Fintype ι]
local notation "X" => E d
local notation "Y" => E (criticalDim d)

/-- Both moment inequalities for these actual two outputs, with one positive
price for every later input, width and derivative order in the block. -/
def CoupledMomentBounds (e : ι → OpenPartialHomeomorph N X)
    (part : SmoothPartitionOfUnity ι 𝓘(ℝ,X) N univ) (θ : ι → X → ℝ) (ρ : ℝ) : Prop :=
  ∀ (m O : ℕ) (P J BD BW : ℝ), 0 ≤ P → 0 ≤ J → 0 ≤ BD → 0 ≤ BW →
        ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
        ∀ (h u v μ : ℝ), 0 < h → h ≤ η → 0 < u → u ≤ 1 → 0 ≤ v →
        ∀ (g : ContMDiffRiemannianMetric 𝓘(ℝ,X) ∞ X (TangentSpace 𝓘(ℝ,X) : N → Type _))
          (F W : N → Y), ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ F → ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ W →
        ∀ D : SymmetricTensorSection (I := 𝓘(ℝ,X)) (M := N),
          (∀ x, (μ^2)⁻¹ • originalResidual g F x = h • D.val x) →
          (∀ i, ∀ y ∈ atlasTaylorWindow part e i ρ, u^m * ‖iteratedFDeriv ℝ m (chartTensorField (e i) D.val) y‖ ≤ BD) →
          (∀ i, ∀ y ∈ atlasTaylorWindow part e i ρ, u^m * ‖iteratedFDeriv ℝ (m+3) (W ∘ (e i).symm) y‖ ≤ BW) →
        ∀ (ob : OpenPartialHomeomorph N X), ob ∈ maximalAtlas 𝓘(ℝ,X) ∞ N → ∀ z ∈ ob.target,
          (part.fintsupport (ob.symm z)).card ≤ O →
          (∀ i ∈ part.fintsupport (ob.symm z), ∀ a ≤ m+1, ‖iteratedFDeriv ℝ a ((part i) ∘ ob.symm) z‖ ≤ P) →
          (∀ i ∈ part.fintsupport (ob.symm z), ∀ a, 1 ≤ a → a ≤ m+1 →
            ‖iteratedFDeriv ℝ a ((e i) ∘ ob.symm) z‖ ≤ J^a) →
        let pair := smoothedCorrectionPair m (u*h^ε) part e θ W D
        ∀ k ≤ m,
          (v^k * ‖iteratedFDeriv ℝ k (chartTensorField ob (D.val - pair.2.val)) z‖ ≤
            C * (v/u)^k * h^(ε * ((m-k : ℕ) : ℝ))) ∧
          (∀ p q : X, v^k * ‖iteratedFDeriv ℝ k (chartBilinCoefficient ob (D.val - pair.2.val) p q) z‖ ≤
            C * (v/u)^k * h^(ε * ((m-k : ℕ) : ℝ)) * ‖p‖ * ‖q‖) ∧
          v^k * ‖iteratedFDeriv ℝ (k+1) ((W - pair.1) ∘ (ob.symm : X → N)) z‖ ≤
            C * u^2 * (v/u)^k * h^(ε * ((m+2-k : ℕ) : ℝ))

/-- This explicit buffer allowance depends only on the common radius and
the block exponent. In particular its value does not depend on a native
recentring, dilation, input map, or a choice of a moment-bound witness. -/
def coupledMomentWidth (ρ ε : ℝ) : ℝ := min 1 ((ρ / 2) ^ ε⁻¹)

theorem coupledMomentWidth_spec {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) :
    0 < coupledMomentWidth ρ ε ∧ coupledMomentWidth ρ ε ≤ 1 ∧
      ∀ h u : ℝ, 0 < h → h ≤ coupledMomentWidth ρ ε → 0 < u → u ≤ 1 →
        0 < u * h ^ ε ∧ u * h ^ ε ≤ 1 ∧ 2 * (u * h ^ ε) ≤ ρ := by
  refine ⟨lt_min zero_lt_one (Real.rpow_pos_of_pos (half_pos hρ) _), min_le_left _ _, ?_⟩
  intro h u hh hsmall hu hu1
  have hp := Real.rpow_pos_of_pos hh ε
  have outer : h ^ ε ≤ ρ / 2 := by
    have bound := Real.rpow_le_rpow hh.le (hsmall.trans (min_le_right _ _)) hε.le
    rwa [Real.rpow_inv_rpow (half_pos hρ).le hε.ne'] at bound
  have unit : h ^ ε ≤ 1 := Real.rpow_le_one hh.le (hsmall.trans (min_le_left _ _)) hε.le
  have width : u * h ^ ε ≤ h ^ ε := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hu1 hp.le
  exact ⟨mul_pos hu hp, width.trans unit, by linarith⟩

/-- The common numerical price and width are explicit. The estimate applies
to every atlas having the stated geometric prices, so no later choice of
coordinates can change the entrance allowance. -/
theorem smoothedCorrectionPair_joint_moments_explicit
    (e : ι → OpenPartialHomeomorph N X) (he : ∀ i, e i ∈ maximalAtlas 𝓘(ℝ,X) ∞ N)
    (part : SmoothPartitionOfUnity ι 𝓘(ℝ,X) N univ) (hdom : part.IsSubordinate (fun i => (e i).source))
    (θ : ι → X → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hθ : ∀ i, ContDiff ℝ ∞ (θ i) ∧ HasCompactSupport (θ i) ∧ tsupport (θ i) ⊆ (e i).target)
    (hplateau : ∀ i, ∀ x ∈ tsupport (part i), EqOn (θ i) (fun _ => 1) (Metric.ball (e i x) ρ))
    (m O : ℕ) (P J BD BW : ℝ) (hP : 0 ≤ P) (hJ : 0 ≤ J) (hBD : 0 ≤ BD) (hBW : 0 ≤ BW)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ (h u v μ : ℝ), 0 < h → h ≤ coupledMomentWidth ρ ε → 0 < u → u ≤ 1 → 0 ≤ v →
    ∀ (g : ContMDiffRiemannianMetric 𝓘(ℝ,X) ∞ X (TangentSpace 𝓘(ℝ,X) : N → Type _))
      (F W : N → Y), ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ F → ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ W →
    ∀ D : SymmetricTensorSection (I := 𝓘(ℝ,X)) (M := N),
      (∀ x, (μ^2)⁻¹ • originalResidual g F x = h • D.val x) →
      (∀ i, ∀ y ∈ atlasTaylorWindow part e i ρ,
        u^m * ‖iteratedFDeriv ℝ m (chartTensorField (e i) D.val) y‖ ≤ BD) →
      (∀ i, ∀ y ∈ atlasTaylorWindow part e i ρ,
        u^m * ‖iteratedFDeriv ℝ (m+3) (W ∘ (e i).symm) y‖ ≤ BW) →
    ∀ (ob : OpenPartialHomeomorph N X), ob ∈ maximalAtlas 𝓘(ℝ,X) ∞ N → ∀ z ∈ ob.target,
      (part.fintsupport (ob.symm z)).card ≤ O →
      (∀ i ∈ part.fintsupport (ob.symm z), ∀ a ≤ m+1,
        ‖iteratedFDeriv ℝ a ((part i) ∘ ob.symm) z‖ ≤ P) →
      (∀ i ∈ part.fintsupport (ob.symm z), ∀ a, 1 ≤ a → a ≤ m+1 →
        ‖iteratedFDeriv ℝ a ((e i) ∘ ob.symm) z‖ ≤ J^a) →
    let pair := smoothedCorrectionPair m (u*h^ε) part e θ W D
    ∀ k ≤ m,
      (v^k * ‖iteratedFDeriv ℝ k (chartTensorField ob (D.val - pair.2.val)) z‖ ≤
        uniformMomentCost m O P J BD BW * (v/u)^k * h^(ε * ((m-k : ℕ) : ℝ))) ∧
      (∀ p q : X, v^k * ‖iteratedFDeriv ℝ k (chartBilinCoefficient ob (D.val - pair.2.val) p q) z‖ ≤
        uniformMomentCost m O P J BD BW * (v/u)^k * h^(ε * ((m-k : ℕ) : ℝ)) * ‖p‖ * ‖q‖) ∧
      v^k * ‖iteratedFDeriv ℝ (k+1) ((W - pair.1) ∘ (ob.symm : X → N)) z‖ ≤
        uniformMomentCost m O P J BD BW * u^2 * (v/u)^k * h^(ε * ((m+2-k : ℕ) : ℝ)) := by
  obtain ⟨hU,hV,hUV,htarget,hone,hmem,hball,hseg⟩ :=
    atlasTaylorWindow_spec part e θ hρ (fun i => (hθ i).2.2) hplateau
  have hsmall := (coupledMomentWidth_spec hρ hε).2.2
  intro h u v μ hh hη' hu hu1 hv g F W hF hW D hdef hsrcD hsrcW ob hob z hz hO hpart htrans
    pair k hk
  let b := u*h^ε
  let U i := atlasTaylorWindow part e i (ρ/2)
  let V i := atlasTaylorWindow part e i ρ
  let D₀ := continuousTensorSection D.val
  let S := maximalChartTensorSmoothing volume (scaledMomentKernel b (smoothingKernel d m)) part e θ D₀
  obtain ⟨hb,hb1,hbr⟩ := hsmall h u hh hη' hu hu1
  have hVchart i : V i ⊆ (e i).target := subset_closure.trans (htarget i)
  have hactive i (hi : i ∈ part.fintsupport (ob.symm z)) : ob.symm z ∈ tsupport (part i) :=
    (part.mem_fintsupport_iff _ i).mp hi
  have hball' i (hi : i ∈ part.fintsupport (ob.symm z)) :
      Metric.ball (e i (ob.symm z)) (2*b) ⊆ V i := hball i _ (hactive i hi) _ hbr
  have hD := incoming_tensor_total_contMDiff g F hF hh.ne' D hdef
  have hraw i y (hy : y ∈ V i) :
      u^m * ‖iteratedFDeriv ℝ m (maximalTensorCoordinates (e i) D₀) y‖ ≤ BD := by
    rw [← chartTensorField_eq_maximalCoordinates]
    exact hsrcD i y hy
  have H := maximalChartTensorSmoothing_weighted_mom1 m k hk hb hb1 u v h ε hu hv hh rfl
    part e he hdom θ (fun i => (hθ i).1) (fun i => (hθ i).2.1) (fun i => (hθ i).2.2)
    D₀ hD ob hob hz O hBD hP hJ hO U V hU hV hUV hVchart (fun i hi => hmem i _ (hactive i hi))
    (hseg _ (smoothingKernel_spec d m).2.2.1 b hb hbr) hone hraw
    (fun i hi a ha => hpart i hi a (by omega)) (fun i hi a ha hak => htrans i hi a ha (by omega))
  have G := chartSmoothing_weighted_mom2 d m k hk part e he hdom θ (fun i => (hθ i).1)
    (fun i => (hθ i).2.1) (fun i => (hθ i).2.2) W hW ob hob hz hb hb1 hu hv hh rfl
    O hP hBW hJ hO (fun i hi a ha => hpart i hi a (by omega))
    (fun i hi a ha hak => htrans i hi a ha (by omega))
    (fun i hi => (hball' i hi).trans (hVchart i)) (fun i hi => (hone i).mono (hball' i hi))
    (fun i hi y hy => hsrcW i y (hball' i hi hy))
  have cd := tensor_moment_cost_le_uniform m O k hk hP hJ hBD hBW
  have cw := displacement_moment_cost_le_uniform m O k hk hP hJ hBD hBW
  have hratio : 0 ≤ (v/u)^k := pow_nonneg (div_nonneg hv hu.le) _
  have td := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cd hratio)
    (Real.rpow_nonneg hh.le (ε*((m-k:ℕ):ℝ)))
  have tw := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right cw (sq_nonneg u)) hratio)
    (Real.rpow_nonneg hh.le (ε*((m+2-k:ℕ):ℝ)))
  have sign : chartTensorField ob (D.val - pair.2.val) =
      -(maximalTensorCoordinates ob S - maximalTensorCoordinates ob D₀) := by
    funext y
    ext p q
    exact (neg_sub _ _).symm
  refine ⟨?_, ?_, G.trans tw⟩
  · rw [sign, iteratedFDeriv_neg_apply, norm_neg]
    exact H.1.trans td
  · intro p q
    exact (H.2 p q).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right td (norm_nonneg p)) (norm_nonneg q))

/-- A previously chosen chart partition and cutoffs deliver the actual joint
bounds. The entire geometry is fixed before the order or amplitude. -/
theorem smoothedCorrectionPair_joint_moments_of_cutoffs
    (e : ι → OpenPartialHomeomorph N X) (he : ∀ i, e i ∈ maximalAtlas 𝓘(ℝ,X) ∞ N)
    (part : SmoothPartitionOfUnity ι 𝓘(ℝ,X) N univ) (hdom : part.IsSubordinate (fun i => (e i).source))
    (θ : ι → X → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hθ : ∀ i, ContDiff ℝ ∞ (θ i) ∧ HasCompactSupport (θ i) ∧ tsupport (θ i) ⊆ (e i).target)
    (hplateau : ∀ i, ∀ x ∈ tsupport (part i), EqOn (θ i) (fun _ => 1) (Metric.ball (e i x) ρ)) :
    CoupledMomentBounds e part θ ρ := by
  intro m O P J BD BW hP hJ hBD hBW
  refine ⟨uniformMomentCost m O P J BD BW, uniformMomentCost_pos m O hP hJ hBD hBW, ?_⟩
  intro ε hε
  exact ⟨coupledMomentWidth ρ ε, (coupledMomentWidth_spec hρ hε).1,
    (coupledMomentWidth_spec hρ hε).2.1,
    smoothedCorrectionPair_joint_moments_explicit e he part hdom θ hρ hθ hplateau
      m O P J BD BW hP hJ hBD hBW ε hε⟩

/-- Choose one partition, its cutoffs and a positive radius from the given
finite cover. These same choices deliver both estimates on all later data. -/
theorem exists_smoothedCorrectionPair_joint_moments [CompactSpace N] [T2Space N]
    (e : ι → OpenPartialHomeomorph N X) (he : ∀ i, e i ∈ maximalAtlas 𝓘(ℝ,X) ∞ N)
    (cover : ι → Set N) (hc : ∀ i, IsOpen (cover i)) (hall : univ ⊆ ⋃ i, cover i)
    (hsub : ∀ i, cover i ⊆ (e i).source) :
    ∃ (part : SmoothPartitionOfUnity ι 𝓘(ℝ,X) N univ) (θ : ι → X → ℝ) (ρ : ℝ),
      part.IsSubordinate cover ∧ 0 < ρ ∧
      (∀ i, ContDiff ℝ ∞ (θ i) ∧ HasCompactSupport (θ i) ∧ tsupport (θ i) ⊆ (e i).target ∧
        ∀ y, θ i y ∈ Icc (0:ℝ) 1) ∧ CoupledMomentBounds e part θ ρ := by
  obtain ⟨part, θ, ρ, hpart, hρ, hθ⟩ := exists_finite_chart_buffers e cover hc hall hsub
  refine ⟨part, θ, ρ, hpart, hρ, fun i => ⟨(hθ i).1,(hθ i).2.1,(hθ i).2.2.1,(hθ i).2.2.2.1⟩, ?_⟩
  exact smoothedCorrectionPair_joint_moments_of_cutoffs e he part (fun i => (hpart i).trans (hsub i)) θ hρ
    (fun i => ⟨(hθ i).1,(hθ i).2.1,(hθ i).2.2.1⟩) (fun i => (hθ i).2.2.2.2)

#print axioms jointMomentFormNorm
#print axioms CoupledMomentBounds
#print axioms coupledMomentWidth_spec
#print axioms smoothedCorrectionPair_joint_moments_explicit
#print axioms smoothedCorrectionPair_joint_moments_of_cutoffs
#print axioms exists_smoothedCorrectionPair_joint_moments

end CriticalEmbedding.Convergence

