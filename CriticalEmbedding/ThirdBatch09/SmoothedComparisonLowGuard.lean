import CriticalEmbedding.Convergence.SmoothedCorrectionPair
import CriticalEmbedding.Convergence.Smoothing.AtlasTaylorWindows
import CriticalEmbedding.Convergence.Smoothing.NativeChartTransitions
import CriticalEmbedding.Convergence.Smoothing.ChartBounds
import CriticalEmbedding.Installation.FirstJetClass
import CriticalEmbedding.Installation.PolarGap

noncomputable section
open Set Metric Bundle Manifold IsManifold GlobalEmbedding.Paper
open scoped ContDiff Topology
namespace CriticalEmbedding.ThirdBatch09
open Convergence Convergence.Smoothing Installation Installation.FirstJetClass Installation.PolarGap
open Correction.Phase1

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)

theorem exists_uniform_smoothed_comparison_first_jet_guard
    (L : ℕ) (P T B₀ a₀ B₂ δ₀ : ℝ) (hP : 0 ≤ P) (hT : 0 ≤ T) (ha₀ : 0 < a₀)
    (hδ₀ : 0 < δ₀) (hδ : δ₀ ≤ a₀ / 12) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ (M₀ : ℕ) (s : {r : ℝ // 0 < r}) (μ : ℝ), 0 < μ → μ ≤ 1 →
      ∀ (b τ : ℝ), 0 < b → 0 < τ → 2*b ≤ τ →
      ∀ (ι : Type*) [Fintype ι] (part : SmoothPartitionOfUnity ι IM M univ)
        (e : ι → OpenPartialHomeomorph M X), (∀ i, e i ∈ maximalAtlas IM ∞ M) →
        part.IsSubordinate (fun i ↦ (e i).source) →
      ∀ θ : ι → X → ℝ, (∀ i, ContDiff ℝ ∞ (θ i)) → (∀ i, HasCompactSupport (θ i)) →
        (∀ i, tsupport (θ i) ⊆ (e i).target) →
        (∀ i, ∀ x ∈ tsupport (part i), EqOn (θ i) (fun _ ↦ 1) (ball (e i x) τ)) →
      ∀ (F W : M → Y), ContMDiff IM IY ∞ F → ContMDiff IM IY ∞ W →
        (∀ i, ∀ j ≤ 3, ∀ z ∈ atlasTaylorWindow part e i τ,
          ‖iteratedFDeriv ℝ j (W ∘ (e i).symm) z‖ ≤ ρ) →
      ∀ (D : SymmetricTensorSection (I := IM) (M := M)) (d : OpenPartialHomeomorph M X),
        d ∈ maximalAtlas IM ∞ M → ∀ c y : X,
      let q := nativeChart d c s
      let active := part.fintsupport (q.symm y)
      y ∈ q.target → active.card ≤ L →
        (∀ i ∈ active, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j ((part i) ∘ q.symm) y‖ ≤ P) →
        (∀ i ∈ active, ∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j ((e i) ∘ q.symm) y‖ ≤ T^j) →
      let f := nativePosition (F ∘ (d.symm : X → M)) c s
      let A := fderiv ℝ f y
      A ∈ firstJets B₀ a₀ → ‖iteratedFDeriv ℝ 2 f y‖ ≤ B₂ →
      let pair := smoothedCorrectionPair M₀ b part e θ W D
      let Fbar : M → Y := fun x ↦ F x + ((s : ℝ)*μ) • pair.1 x
      let fbar := nativePosition (Fbar ∘ (d.symm : X → M)) c s
      let Abar := fderiv ℝ fbar y
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        ‖iteratedFDeriv ℝ j fbar y - iteratedFDeriv ℝ j f y‖ ≤ μ * δ₀) ∧
        ‖Abar - A‖ ≤ μ * δ₀ ∧
        Abar ∈ firstJets (B₀ + δ₀) (a₀ - δ₀) ∧
        ‖iteratedFDeriv ℝ 2 fbar y‖ ≤ B₂ + δ₀ ∧
        ‖(firstJetNormal Abar).starProjection - (firstJetNormal A).starProjection‖ ≤ (μ * δ₀) * (3 / a₀) := by
  let H := atlasC3Cost L P T
  let ρ := min 1 (δ₀ / (1 + |H|))
  have hden : 0 < 1 + |H| := by positivity
  have hρ : 0 < ρ := lt_min zero_lt_one (div_pos hδ₀ hden)
  have hcost : H * ρ ≤ δ₀ := by
    calc
      H * ρ ≤ (1 + |H|) * ρ :=
        mul_le_mul_of_nonneg_right (by linarith [le_abs_self H]) hρ.le
      _ = ρ * (1 + |H|) := mul_comm _ _
      _ ≤ δ₀ := (le_div_iff₀ hden).mp (min_le_right _ _)
  refine ⟨ρ, hρ, min_le_left _ _, ?_⟩
  intro M₀ s μ hμ hμ1 b τ hb hτ hbτ ι _ part e he hpart θ hθ hc hsupp
    hplateau F W hF hW hraw D d hd c y q active hy hcard hp ht f A hA hf₂ pair Fbar fbar Abar
  let w := pair.1 ∘ (q.symm : X → M)
  have hq : q ∈ maximalAtlas IM ∞ M := nativeChart_mem_maximalAtlas hd c s
  have hk := smoothingKernel_spec n M₀
  obtain ⟨_, _, _, _, hθone, _, hball, _⟩ :=
    atlasTaylorWindow_spec part e θ hτ hsupp hplateau
  have hinside (i : ι) (hi : i ∈ active) :
      ball (e i (q.symm y)) (2*b) ⊆ atlasTaylorWindow part e i τ :=
    hball i (q.symm y) ((part.mem_fintsupport_iff _ i).mp hi) b hbτ
  have hwjet (j : ℕ) (hj : j ≤ 3) : ‖iteratedFDeriv ℝ j w y‖ ≤ δ₀ := by
    exact (chartSmoothing_native_C3_le MeasureTheory.volume hk.1 hk.2.1 hk.2.2.1
      (smoothingKernel_L1_le_two n M₀) part e he hpart θ hθ hc hsupp W hW q hq
      hy hj hb L hP hρ.le hT hcard hp ht
      (fun i hi z hz => hθone i (hinside i hi hz))
      (fun i hi j hj z hz => hraw i j hj z (hinside i hi hz))).trans hcost
  have hwSmooth : ContMDiff IM IY ∞ pair.1 := by
    change ContMDiff IM IY ∞ (chartSmoothing MeasureTheory.volume
      (GlobalEmbedding.Offline.scaledMomentKernel b (smoothingKernel n M₀)) part e θ W)
    exact chartSmoothing_contMDiff MeasureTheory.volume
      ((GlobalEmbedding.Offline.scaledMomentKernel_contDiff hk.1 b).continuous.locallyIntegrable)
      part he hpart hθ hc hsupp hW
  have reg (v : M → Y) (hv : ContMDiff IM IY ∞ v) :
      ContDiffAt ℝ ∞ (v ∘ (q.symm : X → M)) y :=
    ((hv (q.symm y)).comp y (contMDiffAt_symm_of_mem_maximalAtlas hq hy)).contDiffAt
  have hw : ContDiffAt ℝ ∞ w y := reg pair.1 hwSmooth
  have hf : ContDiffAt ℝ ∞ f y := by
    change ContDiffAt ℝ ∞ (fun z => (s : ℝ)⁻¹ •
      ((F ∘ (q.symm : X → M)) z - F (d.symm c))) y
    exact ((reg F hF).sub contDiffAt_const).const_smul _
  have same : fbar = f + μ • (w - fun _ => w 0) := by
    funext z
    change (s : ℝ)⁻¹ • ((F (d.symm (c + (s : ℝ) • z)) +
        ((s : ℝ)*μ) • pair.1 (d.symm (c + (s : ℝ) • z))) -
      (F (d.symm c) + ((s : ℝ)*μ) • pair.1 (d.symm c))) =
      (s : ℝ)⁻¹ • (F (d.symm (c + (s : ℝ) • z)) - F (d.symm c)) +
        μ • (pair.1 (d.symm (c + (s : ℝ) • z)) - pair.1 (d.symm (c + (s : ℝ) • (0 : X))))
    rw [smul_zero, add_zero, add_sub_add_comm, smul_add, ← smul_sub, smul_smul,
      ← mul_assoc, inv_mul_cancel₀ s.property.ne', one_mul]
  have hdiff (j : ℕ) (hj : 1 ≤ j) (hj₃ : j ≤ 3) :
      ‖iteratedFDeriv ℝ j fbar y - iteratedFDeriv ℝ j f y‖ ≤ μ * δ₀ := by
    have hfj : ContDiffAt ℝ j f y := hf.of_le (by simp)
    have hwj : ContDiffAt ℝ j w y := hw.of_le (by simp)
    have hwsub : ContDiffAt ℝ j (w - fun _ => w 0) y := hwj.sub contDiffAt_const
    have hscaled : ContDiffAt ℝ j (μ • (w - fun _ => w 0)) y := hwsub.const_smul μ
    rw [same, iteratedFDeriv_add_apply hfj hscaled,
      iteratedFDeriv_const_smul_apply hwsub, iteratedFDeriv_sub_apply hwj contDiffAt_const,
      iteratedFDeriv_const_of_ne (by omega : j ≠ 0) (w 0), Pi.zero_apply, sub_zero,
      add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hμ]
    exact mul_le_mul_of_nonneg_left (hwjet j hj₃) hμ.le
  let V := fderiv ℝ w y
  have hV : ‖V‖ ≤ δ₀ := by simpa only [V, norm_iteratedFDeriv_one] using hwjet 1 (by omega)
  have hframe : Abar = A + μ • V := by
    change fderiv ℝ fbar y = fderiv ℝ f y + μ • fderiv ℝ w y
    rw [same]
    exact ((hf.differentiableAt (by simp)).hasFDerivAt.add
      (((hw.differentiableAt (by simp)).hasFDerivAt.sub_const (w 0)).const_smul μ)).fderiv
  have hinc : ‖Abar - A‖ ≤ μ * δ₀ := by
    rw [hframe, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hμ]
    exact mul_le_mul_of_nonneg_left hV hμ.le
  have hμδ : μ * δ₀ ≤ δ₀ := mul_le_of_le_one_left hδ₀.le hμ1
  have hpert : ‖A - Abar‖ ≤ δ₀ := (norm_sub_rev A Abar).le.trans (hinc.trans hμδ)
  refine ⟨hdiff, hinc, mem_firstJets_of_perturbation hA hpert, ?_, ?_⟩
  · calc
      ‖iteratedFDeriv ℝ 2 fbar y‖ ≤
          ‖iteratedFDeriv ℝ 2 fbar y - iteratedFDeriv ℝ 2 f y‖ +
            ‖iteratedFDeriv ℝ 2 f y‖ := norm_le_norm_sub_add _ _
      _ ≤ μ * δ₀ + B₂ := add_le_add (hdiff 2 (by omega) (by omega)) hf₂
      _ ≤ B₂ + δ₀ := by linarith only [hμδ]
  · rw [hframe]
    have hstep := mul_le_mul_of_nonneg_left hV hμ.le
    exact (normal_projection_gap A V a₀ μ ha₀ hμ.le hA.2 (by linarith only [hstep, hμδ, hδ, ha₀])).trans
      (mul_le_mul_of_nonneg_right hstep (by positivity))

end CriticalEmbedding.ThirdBatch09
end
