import CriticalEmbedding.ThirdBatch09.RefinedSmoothedComparisonHessianJets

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

theorem exists_smoothed_comparison_weighted_gradient_jets
    (M₀ J L : ℕ) (P T : ℝ) (hP : 0 ≤ P) (hT : 0 ≤ T) :
    ∃ K : ℝ, 0 < K ∧ ∀ B : ℝ, 0 ≤ B →
      ∀ (s σ : {r : ℝ // 0 < r}) (μ b τ : ℝ), 0 < μ → 0 < b → b ≤ 1 →
        (∀ k ≤ J, (σ : ℝ) ^ (k+1) ≤ b ^ (k-1)) → 0 < τ → 2*b ≤ τ →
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
      ContDiffOn ℝ ∞ (fderiv ℝ u) O ∧
        JetBudget (J+1) σ O O (fderiv ℝ u) (K * B)
    := by
  classical
  obtain ⟨KH, hKH, hHessian⟩ :=
    exists_smoothed_comparison_refined_hessian_jets (n := n) (M := M) M₀ J L P T hP hT
  let C : ℝ := 2 * (L : ℝ) * P * (1 + T)
  let K := max KH C
  have hK : 0 < K := hKH.trans_le (le_max_left _ _)
  refine ⟨K, hK, ?_⟩
  intro B hB s σ μ b τ hμ hb hb₁ hweight hτ hbτ ι inst part e he hpart θ hθ hc hs hplateau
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
  have hu : ContDiffOn ℝ ∞ u O := by
    rw [huEq]
    exact hw.sub contDiffOn_const
  have hdu : ContDiffOn ℝ ∞ (fderiv ℝ u) O := hu.fderiv_of_isOpen hO (m := ∞) (by simp)
  refine ⟨hdu, hdu.of_le (by simp), mul_nonneg hK.le hB, ?_⟩
  intro i hi y hy
  cases i with
  | zero =>
    have hjet : ‖iteratedFDeriv ℝ 0 (fderiv ℝ u) y‖ = ‖iteratedFDeriv ℝ 1 w y‖ := by
      rw [norm_iteratedFDeriv_fderiv, huEq,
        iteratedFDeriv_sub_apply ((hw.contDiffAt (hO.mem_nhds hy)).of_le (by simp)) contDiffAt_const,
        iteratedFDeriv_const_of_ne (by decide : (1 : ℕ) ≠ 0) (w 0), Pi.zero_apply, sub_zero]
    obtain ⟨_, _, _, _, hone, _, hball, _⟩ := atlasTaylorWindow_spec part e θ hτ hs hplateau
    have inside (i : ι) (hi : i ∈ part.fintsupport (ob.symm y)) :
        ball (e i (ob.symm y)) (2*b) ⊆ atlasTaylorWindow part e i τ :=
      hball i (ob.symm y) ((part.mem_fintsupport_iff _ i).mp hi) b hbτ
    have hl := chartSmoothing_native_jet_le MeasureTheory.volume hk.1 hk.2.1 hk.2.2.1
      (smoothingKernel_L1_le_two n M₀) part e he hpart θ hθ hc hs W hW ob hob (hsub hy)
      1 hb hB (fun i hi k hk₁ => hp y hy i hi k (by omega))
      (fun i hi k hk₁ hk => ht y hy i hi k hk₁ (by omega))
      (fun i hi z hz => hone i (inside i hi hz))
      (fun i hi k hk₁ z hz => hraw i k (by omega) z (inside i hi hz))
    have hsum : (∑ i ∈ Finset.range (1+1), ((1 : ℕ).choose i : ℝ) * P *
        (((1-i).factorial : ℝ) * (2*B) * T^(1-i))) = 2 * P * (1+T) * B := by
      norm_num [Finset.sum_range_succ] <;> ring
    rw [hsum] at hl
    have hcard' : ((part.fintsupport (ob.symm y)).card : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast hcard y hy
    rw [pow_zero, one_mul, hjet]
    calc
      _ ≤ ((part.fintsupport (ob.symm y)).card : ℝ) * (2 * P * (1+T) * B) := hl
      _ ≤ (L : ℝ) * (2 * P * (1+T) * B) := mul_le_mul_of_nonneg_right hcard' (by positivity)
      _ = C * B := by dsimp only [C]; ring
      _ ≤ K * B := mul_le_mul_of_nonneg_right (le_max_right _ _) hB
  | succ k =>
    have hkJ : k ≤ J := by omega
    letI : SeminormedAddCommGroup (X →L[ℝ] Y) :=
      ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := X) (F := Y)
    letI : SeminormedAddCommGroup (X →L[ℝ] (X →L[ℝ] Y)) :=
      ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := X) (F := X →L[ℝ] Y)
    have hh := hHessian B hB s μ b τ hμ hb hb₁ hτ hbτ ι part e he hpart θ hθ hc hs
      hplateau F W hW hraw D d hd c O hO hsub hcard hp ht k hkJ y hy
    have hshift : ‖iteratedFDeriv ℝ (k+1) (fderiv ℝ u) y‖ =
        ‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian u) y‖ := by
      simp only [ShapeResponse.rawHessian, norm_iteratedFDeriv_fderiv]
    rw [hshift]
    calc
      _ ≤ b^(k-1) * ‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian u) y‖ :=
        mul_le_mul_of_nonneg_right (hweight k hkJ) (norm_nonneg _)
      _ ≤ KH * B := hh
      _ ≤ K * B := mul_le_mul_of_nonneg_right (le_max_left _ _) hB

end CriticalEmbedding.ThirdBatch09
end
