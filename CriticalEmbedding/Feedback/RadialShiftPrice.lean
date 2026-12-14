import CriticalEmbedding.Convergence.PhysicalComparisonFirstArray
import CriticalEmbedding.Installation.ShapeResponse

/-!
# The normalized displacement Hessian at a smaller material width

The constant on the three unweighted derivatives depends only on the
atlas. The selected smoothing and observation orders enter a second
price. That price is paid once by the ratio of the material width to
the smoothing width, for every derivative above the unweighted ones.
The measured displacement is formed from the actual coupled smoothing.
-/

noncomputable section

open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped ContDiff Topology
namespace CriticalEmbedding.Convergence
open Installation Correction.Phase1 Smoothing

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

abbrev radialShiftLinearSeminorm (d q : ℕ) :
    SeminormedAddCommGroup (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂:=RingHom.id ℝ)
    (E:=CriticalEmbedding.E d) (F:=CriticalEmbedding.E q)

attribute [local instance 2300] radialShiftLinearSeminorm

abbrev radialShiftSecondSeminorm (d q : ℕ) :
    SeminormedAddCommGroup
      (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂:=RingHom.id ℝ)
    (E:=CriticalEmbedding.E d) (F:=CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q)

attribute [local instance 2300] radialShiftSecondSeminorm

variable {n : ℕ} {M idx : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [Fintype idx]

local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,Model)
local notation "IY" => 𝓘(ℝ,Target)
local notation "Pos" => {u : ℝ // 0 < u}

private theorem smaller_shift_price {b d gain C K R V : ℝ} {j : ℕ}
    (hb : 0 < b) (hd : 0 ≤ d) (hg : 0 ≤ gain) (one : gain ≤ 1)
    (fit : d ≤ gain*b) (hc : 1 ≤ C) (paid : gain*K ≤ 1)
    (hr : 0 ≤ R) (hv : 0 ≤ V) (high : 1 ≤ j) (estimate : b^j*V ≤ K*R) :
    d^j * V ≤ C * R := by
  have positive := pow_nonneg hb.le j
  calc
    _ ≤ (gain*b)^j * V := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd fit j) hv
    _ = gain^j * (b^j*V) := by rw [mul_pow,mul_assoc]
    _ ≤ gain*(K*R) := mul_le_mul (pow_le_of_le_one hg one (show j ≠ 0 by omega)) estimate
      (mul_nonneg positive hv) hg
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (paid.trans hc) hr

/-- The common scale cancels before taking any absolute value. The
origin may lie outside the observed set, so the centering constant is
removed only after the first derivative. -/
theorem divided_smoothed_jet
    (ag : BufferedScalarAtlas idx n M) (c : idx → Model) (s : Pos)
    (m : ℕ) {b μ : ℝ} (hb : 0 < b) (hμ : 0 < μ) (F W : M → Target)
    (hW : ContMDiff IM IY ∞ W) (demand : SymmetricTensorSection (I:=IM) (M:=M))
    (i : idx) (z : Model) (hz : z ∈ ag.observationSet c s i) :
    let pair := smoothedCorrectionPair m ((s:ℝ)*b) ag.part ag.chart ag.cutoff W demand
    let Fbar := installedPosition F pair.1 ((s:ℝ)*μ)
    let f := nativePosition (F ∘ ((ag.chart i).symm : Model → M)) (c i) s
    let fbar := nativePosition (Fbar ∘ ((ag.chart i).symm : Model → M)) (c i) s
    let u := μ⁻¹ • (fbar - f)
    ∀ j : ℕ, 1 ≤ j → iteratedFDeriv ℝ j u z =
      iteratedFDeriv ℝ j (ag.smoothMap c s m b W ∘ (ag.nativeCharts c s i).symm) z := by
  intro pair Fbar f fbar u j hj
  let e := ag.nativeCharts c s i
  let moved := ag.smoothMap c s m b W
  let v := moved ∘ (e.symm : Model → M)
  have smooth := ag.smoothMap_contMDiff c s m b hW
  have regular : ContDiffAt ℝ j v z :=
    (((smooth _).comp z (contMDiffAt_symm_of_mem_maximalAtlas
      (nativeChart_mem_maximalAtlas (ag.smoothChart i) (c i) s)
      (nativeOuterCutoff_support_in_chart (ag.supportCutoff i) (c i) s hz))).contDiffAt).of_le
      (by simp)
  have same : pair.1 = moved := (ag.smoothMap_eq_physical c s m hb W).symm
  have centered : u = v - fun _ ↦ v 0 := by
    change μ⁻¹ • (nativePosition (installedPosition F pair.1 ((s:ℝ)*μ) ∘
      ((ag.chart i).symm : Model → M)) (c i) s -
      nativePosition (F ∘ ((ag.chart i).symm : Model → M)) (c i) s) = _
    rw [same]
    funext y
    change μ⁻¹ • ((s:ℝ)⁻¹ • ((F (e.symm y)+((s:ℝ)*μ) • moved (e.symm y))-
      (F ((ag.chart i).symm (c i))+((s:ℝ)*μ) • moved ((ag.chart i).symm (c i))))-
      (s:ℝ)⁻¹ • (F (e.symm y)-F ((ag.chart i).symm (c i)))) = moved (e.symm y)-moved (e.symm (0:Model))
    have origin : e.symm (0:Model) = (ag.chart i).symm (c i) := by
      change (ag.chart i).symm (c i+(s:ℝ) • (0:Model)) = _
      rw [smul_zero,add_zero]
    rw [origin,add_sub_add_comm,smul_add,add_sub_cancel_left,← smul_sub,smul_smul,smul_smul]
    have cancel : (μ⁻¹*(s:ℝ)⁻¹)*((s:ℝ)*μ) = 1 := by field_simp [hμ.ne', s.property.ne']
    rw [cancel,one_smul]
  rw [centered,iteratedFDeriv_sub_apply regular contDiffAt_const,
    iteratedFDeriv_const_of_ne (by omega : j ≠ 0) (v 0),Pi.zero_apply,sub_zero]

/-- C is independent of the kernel order, sampled order and all
subsequent choices. Only K depends on the two finite orders. -/
theorem exists_radial_shift_price (ag : BufferedScalarAtlas idx n M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m N : ℕ, ∃ K : ℝ, 0 ≤ K ∧
    ∀ (c : idx → Model) (s : Pos), (s:ℝ) ≤ 1 →
    ∀ b d gain μ : ℝ, 0 < b → b ≤ 1 → 2*b ≤ ag.radius → 0 < d →
      0 ≤ gain → gain ≤ 1 → d ≤ gain*b → gain*K ≤ 1 → 0 < μ →
    ∀ (F W : M → Target) (hW : ContMDiff IM IY ∞ W)
      (demand : SymmetricTensorSection (I:=IM) (M:=M)) (i : idx),
    let pair := smoothedCorrectionPair m ((s:ℝ)*b) ag.part ag.chart ag.cutoff W demand
    let Fbar := installedPosition F pair.1 ((s:ℝ)*μ)
    let f := nativePosition (F ∘ ((ag.chart i).symm : Model → M)) (c i) s
    let fbar := nativePosition (Fbar ∘ ((ag.chart i).symm : Model → M)) (c i) s
    let u := μ⁻¹ • (fbar - f)
    let amount := C * ‖ag.lowPosition c s W hW‖
    ∀ z ∈ ag.observationSet c s i,
      (‖fderiv ℝ u z‖ ≤ amount ∧ ‖ShapeResponse.rawHessian u z‖ ≤ amount ∧
        ‖fderiv ℝ (ShapeResponse.rawHessian u) z‖ ≤ amount) ∧
      ∀ k ≤ N, d^(k-1) * ‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian u) z‖ ≤ amount := by
  obtain ⟨base,positive,low⟩ := ag.exists_lowPosition_smoothing_bound (F:=Target)
  let C := max 1 base
  have hc : 1 ≤ C := le_max_left _ _
  refine ⟨C,hc,?_⟩
  intro m N
  obtain ⟨K,hK,high⟩ := exists_smoothed_displacement_first_array_gain ag m (N+1)
  refine ⟨K,hK,?_⟩
  intro c s hs b d gain μ hb hb₁ room hd hg hg₁ fit paid hμ F W hW demand i
    pair Fbar f fbar u amount z hz
  have jets := divided_smoothed_jet ag c s m hb hμ F W hW demand i z hz
  have price := low c s hs m b hb room W hW
  have lowTable := (ag.lowPosition_norm_le_iff c s _ _
    (mul_nonneg positive.le (norm_nonneg _))).mp price
  have small (j : ℕ) (start : 1 ≤ j) (limit : j ≤ 3) :
      ‖iteratedFDeriv ℝ j u z‖ ≤ amount := by
    rw [show iteratedFDeriv ℝ j u z =
      iteratedFDeriv ℝ j (ag.smoothMap c s m b W ∘ (ag.nativeCharts c s i).symm) z from jets j start]
    exact (lowTable i j limit z hz).trans (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (norm_nonneg _))
  have bounds := ShapeResponse.raw_jet_norms u z
  have first : ‖fderiv ℝ u z‖ ≤ amount := by
    simpa only [norm_iteratedFDeriv_one] using small 1 le_rfl (by omega)
  have second := bounds.1.le.trans (small 2 (by omega) (by omega))
  have third := bounds.2.le.trans (small 3 (by omega) le_rfl)
  refine ⟨⟨first,second,third⟩,?_⟩
  intro k hk
  cases k with
  | zero => simpa only [Nat.zero_sub,pow_zero,one_mul,norm_iteratedFDeriv_zero] using second
  | succ j =>
    have same : ‖iteratedFDeriv ℝ (j+1) (ShapeResponse.rawHessian u) z‖ =
        ‖iteratedFDeriv ℝ (j+3) (ag.smoothMap c s m b W ∘ (ag.nativeCharts c s i).symm) z‖ := by
      simp only [ShapeResponse.rawHessian,norm_iteratedFDeriv_fderiv]
      exact congrArg (fun v ↦ ‖v‖) (jets (j+3) (by omega))
    rw [Nat.succ_sub_one]
    by_cases early : j = 0
    · subst j
      rw [pow_zero,one_mul]
      change ‖iteratedFDeriv ℝ 1 (ShapeResponse.rawHessian u) z‖ ≤ amount
      rw [norm_iteratedFDeriv_one]
      exact third
    rw [same]
    have real := high c s hs b hb hb₁ room W hW (j+2) (by omega) (by omega) i z hz
    rw [Nat.add_sub_cancel] at real
    exact smaller_shift_price hb hd.le hg hg₁ fit hc paid (norm_nonneg _) (norm_nonneg _)
      (by omega : 1 ≤ j) real

#print axioms divided_smoothed_jet
#print axioms exists_radial_shift_price

end CriticalEmbedding.Convergence
end
