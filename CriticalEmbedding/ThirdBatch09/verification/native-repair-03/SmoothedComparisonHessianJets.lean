import CriticalEmbedding.Convergence.SmoothedCorrectionPair
import CriticalEmbedding.Convergence.Smoothing.AtlasTaylorWindows
import CriticalEmbedding.Convergence.Smoothing.NativeChartTransitions
import CriticalEmbedding.Convergence.Smoothing.ChartDisplacementGain
import CriticalEmbedding.Installation.NativeAccelerationJets
import CriticalEmbedding.Installation.ShapeResponse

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

theorem exists_smoothed_comparison_hessian_jetBudget
    (M₀ J L : ℕ) (P T : ℝ) (hP : 0 ≤ P) (hT : 0 ≤ T) :
    ∃ K : ℝ, 0 < K ∧ ∀ B : ℝ, 0 ≤ B →
      ∀ (s σ : {r : ℝ // 0 < r}) (μ b τ : ℝ), 0 < μ → 0 < b → b ≤ 1 →
        (σ : ℝ) ≤ b → 0 < τ → 2*b ≤ τ →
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
      JetBudget J σ O O (ShapeResponse.rawHessian u) (K * B) := by
  classical
  let lowTerm (i : ℕ) := ((2 : ℕ).choose i : ℝ) * P * (((2-i).factorial : ℝ) * 2 * T^(2-i))
  let low := (L : ℝ) * (Finset.range 3).sum lowTerm
  let gain (j : ℕ) := atlasJetCost L P T (j+2) *
    kernelJetBudget MeasureTheory.volume (smoothingKernel n M₀) (j-1)
  let extra := (Finset.range (J+1)).sum fun j => max 0 (gain j)
  let K := 1 + max 0 low + extra
  have hextra : 0 ≤ extra := Finset.sum_nonneg fun j _ => le_max_left _ _
  have hK : 0 < K := by dsimp only [K]; linarith [le_max_left (0 : ℝ) low]
  have hlow : low ≤ K := by dsimp only [K]; linarith [le_max_right (0 : ℝ) low]
  have hgain (j : ℕ) (hj : j ≤ J) : gain j ≤ K := by
    have h := Finset.single_le_sum (f := fun i => max 0 (gain i))
      (fun i _ => le_max_left _ _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    change max 0 (gain j) ≤ extra at h
    dsimp only [K]
    linarith [le_max_right (0 : ℝ) (gain j), le_max_left (0 : ℝ) low]
  refine ⟨K, hK, ?_⟩
  intro B hB s σ μ b τ hμ hb hb₁ hσ hτ hbτ ι inst part e he hpart θ hθ hc hs hplateau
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
  have hHess : ContDiffOn ℝ ∞ (ShapeResponse.rawHessian u) O :=
    (hu.fderiv_of_isOpen hO (m := ∞) (by simp)).fderiv_of_isOpen hO (by simp)
  letI : SeminormedAddCommGroup (X →L[ℝ] Y) :=
    ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := X) (F := Y)
  letI : SeminormedAddCommGroup (X →L[ℝ] (X →L[ℝ] Y)) :=
    ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := X) (F := X →L[ℝ] Y)
  have hjet (j : ℕ) (y : X) (hy : y ∈ O) :
      ‖iteratedFDeriv ℝ j (ShapeResponse.rawHessian u) y‖ = ‖iteratedFDeriv ℝ (j+2) w y‖ := by
    change ‖iteratedFDeriv ℝ j (fderiv ℝ (fderiv ℝ u)) y‖ = _
    rw [norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
    change ‖iteratedFDeriv ℝ (j+2) u y‖ = _
    rw [huEq, iteratedFDeriv_sub_apply ((hw.contDiffAt (hO.mem_nhds hy)).of_le (by simp)) contDiffAt_const,
      iteratedFDeriv_const_of_ne (by omega : j+2 ≠ 0) (w 0), Pi.zero_apply, sub_zero]
  obtain ⟨hU, hV, _, _, hone, hmem, hball, hsegment⟩ :=
    atlasTaylorWindow_spec part e θ hτ hs hplateau
  have hsum : (∑ i ∈ Finset.range 3, ((2 : ℕ).choose i : ℝ) * P *
      (((2-i).factorial : ℝ) * (2*B) * T^(2-i))) = (Finset.range 3).sum lowTerm * B := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hlowJet (y : X) (hy : y ∈ O) : ‖iteratedFDeriv ℝ 2 w y‖ ≤ K*B := by
    have inside (i : ι) (hi : i ∈ part.fintsupport (ob.symm y)) :
        ball (e i (ob.symm y)) (2*b) ⊆ atlasTaylorWindow part e i τ :=
      hball i (ob.symm y) ((part.mem_fintsupport_iff _ i).mp hi) b hbτ
    have hl := chartSmoothing_native_jet_le MeasureTheory.volume hk.1 hk.2.1 hk.2.2.1
      (smoothingKernel_L1_le_two n M₀) part e he hpart θ hθ hc hs W hW ob hob (hsub hy)
      2 hb hB (fun i hi k hk₂ => hp y hy i hi k (by omega))
      (fun i hi k hk₁ hk₂ => ht y hy i hi k hk₁ (by omega))
      (fun i hi z hz => hone i (inside i hi hz))
      (fun i hi k hk₂ z hz => hraw i k (by omega) z (inside i hi hz))
    apply hl.trans
    rw [hsum, ← mul_assoc]
    have hcard' : ((part.fintsupport (ob.symm y)).card : ℝ) ≤ L := by exact_mod_cast hcard y hy
    have hnon : 0 ≤ (Finset.range 3).sum lowTerm := Finset.sum_nonneg fun i _ => by
      positivity
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hcard' hnon).trans hlow) hB
  refine ⟨hHess.of_le (by simp), mul_nonneg hK.le hB, ?_⟩
  intro j hj y hy
  rw [hjet j y hy]
  cases j with
  | zero => simpa only [pow_zero, one_mul] using hlowJet y hy
  | succ k =>
    have horder : 3+k = k+1+2 := by omega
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
    rw [horder] at hg
    have hlarge : ‖iteratedFDeriv ℝ (k+1+2) w y‖ ≤ gain (k+1) * (B * (b⁻¹)^k) := by
      dsimp only [gain]
      rw [show k+1-1 = k by omega]
      exact hg
    have hweight : (σ : ℝ)^(k+1) * (b⁻¹)^k ≤ 1 := calc
      _ ≤ b^(k+1) * (b⁻¹)^k :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ σ.property.le hσ _)
          (pow_nonneg (inv_nonneg.mpr hb.le) _)
      _ = b := by
        rw [pow_succ', mul_assoc, ← mul_pow, mul_inv_cancel₀ hb.ne', one_pow, mul_one]
      _ ≤ 1 := hb₁
    calc
      _ ≤ (σ : ℝ)^(k+1) * (gain (k+1) * (B * (b⁻¹)^k)) :=
        mul_le_mul_of_nonneg_left hlarge (pow_nonneg σ.property.le _)
      _ ≤ (σ : ℝ)^(k+1) * (K * (B * (b⁻¹)^k)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hgain (k+1) hj)
          (mul_nonneg hB (pow_nonneg (inv_nonneg.mpr hb.le) _))) (pow_nonneg σ.property.le _)
      _ = ((σ : ℝ)^(k+1) * (b⁻¹)^k) * (K*B) := by ring
      _ ≤ K*B := mul_le_of_le_one_left (mul_nonneg hK.le hB) hweight

end CriticalEmbedding.ThirdBatch09
end
