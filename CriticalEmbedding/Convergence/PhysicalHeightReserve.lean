import CriticalEmbedding.Convergence.PhysicalLowNeighbourhood
import CriticalEmbedding.Endpoint.FiniteAtlasHeightBudget
import CriticalEmbedding.Endpoint.InstalledHeight
import CriticalEmbedding.Endpoint.PathHeight

/-!
# The physical height reserve from the actual material displacement

The dimensionless native position `W` gives the physical increment
`(s*μ) • W`. The same increment is `μ • Wph` when the physical
representative is `Wph = s • W`. The exact norm identity records
this change of units in every derivative, including the value. The finite material atlas prices the auxiliary intrinsic
derivative before the spatial scale, and the same bound applies to the
physical smoothing at width `s*b` (TeX 3457–3462 and 3702–3714).
-/

noncomputable section
open Function Set Metric Filter Manifold IsManifold Bundle
open scoped ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Convergence.Smoothing.BufferedScalarAtlas

variable {n N a : ℕ} {M ι : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype ι]
local notation "X" => E n
local notation "V" => E N
local notation "IM" => 𝓘(ℝ,X)
local notation "IV" => 𝓘(ℝ,V)

variable (A : BufferedScalarAtlas ι n M)

/-- The value and every derivative of the displacement scale in the
ambient vector space, independently of the material chart origin. -/
theorem lowPosition_const_smul (c : ι → X) (s : {r : ℝ // 0 < r}) (a : ℝ)
    (W : M → V) (hW : ContMDiff IM IV ∞ W) (hU : ContMDiff IM IV ∞ (a • W)) :
    A.lowPosition c s (a • W) hU = a • A.lowPosition c s W hW := by
  funext i k
  apply BoundedContinuousFunction.ext
  intro z
  change A.lowPosition c s (a • W) _ i k z = a • (A.lowPosition c s W _ i k z)
  rw [A.lowPosition_apply,A.lowPosition_apply]
  let ob := A.nativeCharts c s i
  have ht : z.val ∈ ob.target := nativeOuterCutoff_support_in_chart (A.supportCutoff i) (c i) s z.property
  have reg : ContDiffAt ℝ ∞ (W ∘ (ob.symm : X → M)) z.val :=
    ((hW (ob.symm z.val)).comp z.val (contMDiffAt_symm_of_mem_maximalAtlas
      (nativeChart_mem_maximalAtlas (A.smoothChart i) (c i) s) ht)).contDiffAt
  change iteratedFDeriv ℝ k.val (a • (W ∘ (ob.symm : X → M))) z.val = _
  rw [iteratedFDeriv_const_smul_apply (reg.of_le (by simp))]

/-- Remove only the output amplitude. The preferred material coordinate
still uses the same source dilation `s` and centers `c`. -/
def normalizedHeightLow (c : ι → X) (s : {r : ℝ // 0 < r}) (W : M → V)
    (hW : ContMDiff IM IV ∞ W) : A.JetSpace c s 0 3 V :=
  A.lowPosition c s ((s : ℝ)⁻¹ • W)
    ((show ContDiff ℝ ∞ (fun v : V => (s : ℝ)⁻¹ • v) from contDiff_id.const_smul _).contMDiff.comp hW)

theorem norm_normalizedHeightLow (c : ι → X) (s : {r : ℝ // 0 < r}) (W : M → V)
    (hW : ContMDiff IM IV ∞ W) :
    ‖A.normalizedHeightLow c s W hW‖ = ‖A.lowPosition c s W hW‖ / (s : ℝ) := by
  let Row (k : Fin 4) := ContinuousMultilinearMap ℝ (fun _ : Fin (k.val+0) => X) V
  let Cell (i : ι) (k : Fin 4) := BoundedContinuousFunction (A.observationSet c s i) (Row k)
  letI rowSpace (k : Fin 4) : NormedSpace ℝ (Row k) := ContinuousMultilinearMap.normedSpace'
  letI cellSpace (i : ι) (k : Fin 4) : NormedSpace ℝ (Cell i k) := BoundedContinuousFunction.instNormedSpace
  letI chartSpace (i : ι) : NormedSpace ℝ ((k : Fin 4) → Cell i k) := Pi.normedSpace
  letI jetSpace : NormedSpace ℝ (A.JetSpace c s 0 3 V) :=
    Pi.normedSpace (E := fun i => (k : Fin 4) → Cell i k)
  letI : NormSMulClass ℝ (A.JetSpace c s 0 3 V) := by
    with_unfolding_all
      exact @NormedSpace.toNormSMulClass ℝ (A.JetSpace c s 0 3 V) _ _ jetSpace
  have hscaled : ContMDiff IM IV ∞ ((s : ℝ)⁻¹ • W) :=
    (show ContDiff ℝ ∞ (fun v : V => (s : ℝ)⁻¹ • v) from contDiff_id.const_smul _).contMDiff.comp hW
  unfold normalizedHeightLow
  rw [A.lowPosition_const_smul c s (s : ℝ)⁻¹ W hW hscaled, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr s.property.le)]
  ring

/-- The physical increment and its amplitude-normalized representation
agree as functions on the manifold, without a chart-support restriction. -/
theorem physical_height_normalization (s : {r : ℝ // 0 < r}) (μ : ℝ) (W : M → V) :
    μ • W = ((s : ℝ)*μ) • ((s : ℝ)⁻¹ • W) := by
  rw [smul_smul, mul_comm (s : ℝ) μ, mul_assoc, mul_inv_cancel₀ s.property.ne', mul_one]

/-- A single price works for all normalized low positions, including both
the raw state and any smooth physical smoothed comparison substituted for it.
The finite-atlas consumer is supplied with actual material germs throughout
each preferred chart's open target. -/
theorem exists_lowPosition_height_price [CompactSpace M] (auxiliary : Reference.Draft.Metric n M) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    ∃ C : ℝ, 0 < C ∧ ∀ (c : ι → X) (s : {r : ℝ // 0 < r}), (s : ℝ) ≤ 1 →
      ∀ (μ : ℝ), 0 ≤ μ → ∀ (W : M → V) (hW : ContMDiff IM IV ∞ W),
      let t := ‖A.lowPosition c s W hW‖
      let U := ((s : ℝ)*μ) • W
      ∀ x, ‖U x‖ ≤ C*(((s : ℝ)*μ)*t) ∧ ‖mfderiv IM IV U x‖ ≤ C*(μ*t) ∧
        ∀ v : TangentSpace IM x, ‖mfderiv IM IV U x v‖ₑ ≤ ENNReal.ofReal (C*(μ*t))*‖v‖ₑ := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  let O (x : M) := (chartAt X x).target
  obtain ⟨C,hC,price⟩ := Endpoint.exists_finite_atlas_native_price auxiliary N A.chart A.smoothChart
    (fun i => tsupport (A.part i)) (fun i => isClosed_tsupport _) A.subordinate
    O (fun x => (chartAt X x).open_target) (fun x => (chartAt X x).map_source (mem_chart_source X x))
    (fun _ => 1) (fun _ => 1)
  refine ⟨C,hC,?_⟩
  intro c s hs μ hμ W hW t U
  have ht : 0 ≤ t := norm_nonneg _
  have low := (A.lowPosition_norm_le_iff c s W hW ht).mp (le_refl t)
  apply price U (s : ℝ) μ t s.property hμ ht
  intro x z hz
  let back := ((extChartAt IM x).symm : X → M)
  let p := back z
  obtain ⟨i,hi⟩ := A.part.exists_pos_of_mem (mem_univ p)
  have hK : p ∈ tsupport (A.part i) := subset_tsupport (A.part i) hi.ne'
  let ob := A.nativeCharts c s i
  let y := ob p
  have hcoord : (s : ℝ)⁻¹ • ((A.chart i) p - c i) = y :=
    (nativeChart_apply (A.chart i) (c i) s p).symm
  have hsrc : p ∈ ob.source := A.subordinate i hK
  have hwindow : y ∈ atlasTaylorWindow A.part (A.nativeCharts c s) i A.radius := by
    refine mem_thickening_iff.mpr ⟨y,⟨p,hK,rfl⟩,?_⟩
    simpa only [dist_self] using A.radius_pos
  have hy := A.native_window_subset_cutoff c s hs i (subset_closure hwindow)
  let u := W ∘ (ob.symm : X → M)
  have hreg : ContDiffAt ℝ ∞ u y :=
    ((hW (ob.symm y)).comp y (contMDiffAt_symm_of_mem_maximalAtlas
      (nativeChart_mem_maximalAtlas (A.smoothChart i) (c i) s) (ob.map_source hsrc))).contDiffAt
  refine ⟨i,u,c i,hK,?_,hreg.differentiableAt (by simp),?_,?_⟩
  · have hc : ContinuousAt back z := (chartAt X x).symm.continuousOn.continuousAt
      ((chartAt X x).open_target.mem_nhds hz)
    filter_upwards [hc.preimage_mem_nhds (ob.open_source.mem_nhds hsrc)] with z' hz'
    change ((s : ℝ)*μ) • W (back z') = ((s : ℝ)*μ) • W (ob.symm (ob (back z')))
    rw [ob.left_inv hz']
  · change ‖u ((s : ℝ)⁻¹ • ((A.chart i) p - c i))‖ ≤ 1*t
    rw [hcoord,one_mul]
    simpa only [u,ob,norm_iteratedFDeriv_zero] using low i 0 (by omega) y hy
  · change ‖fderiv ℝ u ((s : ℝ)⁻¹ • ((A.chart i) p - c i))‖ ≤ 1*t
    rw [hcoord,one_mul]
    simpa only [u,ob,norm_iteratedFDeriv_one] using low i 1 (by omega) y hy

/-- A common low radius preserves the chord and separation margins of both
actual placements. We measure the discrepancy from the same reference
by the given linear height projection and its operator norm. -/
theorem exists_raw_smoothed_height_reserve [CompactSpace M] [RegularSpace M]
    (auxiliary : Reference.Draft.Metric n M) (project : V →L[ℝ] E a)
    {cb db : ℝ} (hcb : 0 < cb) (hdb : 0 < db) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    let d := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ (c : ι → X) (s : {r : ℝ // 0 < r}), (s : ℝ) ≤ 1 →
      ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 → ∀ (m : ℕ) (b : ℝ), 0 < b → 2*b ≤ A.radius →
      ∀ F W : M → V, ∀ hW : ContMDiff IM IV ∞ W,
        Reference.Draft.heightMargins (project ∘ F) d cb db → ‖A.lowPosition c s W hW‖ ≤ ρ →
        let good := fun U : M → V => Reference.Draft.heightMargins
          (fun x => project (F x + ((s : ℝ)*μ) • U x)) d (cb/2) (db/2)
        good W ∧ good (A.smoothMap c s m b W) := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle X (TangentSpace IM : M → Type _) :=
    ⟨⟨auxiliary.inner, auxiliary.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let d := fun x y : M => (riemannianEDist IM x y).toReal
  obtain ⟨C,hC,price⟩ := A.exists_lowPosition_height_price (N := N) auxiliary
  let K := max 1 (‖project‖*C)
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left ..)
  let target := min (cb/2) (db/4) / K
  have htarget : 0 < target := div_pos (lt_min (by positivity) (by positivity)) hK
  obtain ⟨ρ,hρ,hρ1,low⟩ := A.exists_common_lowPosition_radius (F := V) htarget
  refine ⟨ρ,hρ,hρ1,?_⟩
  intro c s hs μ hμ hμ1 m b hb hbr F W hW href hlow good
  have hl := low c s hs m b hb hbr W hW hlow
  have preserve (U : M → V) (hU : ContMDiff IM IV ∞ U) (small : ‖A.lowPosition c s U hU‖ < target) : good U := by
    let t := ‖A.lowPosition c s U hU‖
    have ht : 0 ≤ t := norm_nonneg _
    have paid : K*t ≤ min (cb/2) (db/4) := by
      change t < min (cb/2) (db/4) / K at small
      rw [mul_comm K t]
      exact (le_div_iff₀ hK).mp small.le
    let move := ((s : ℝ)*μ) • U
    have hmove : ContMDiff IM IV 1 move :=
      ((show ContDiff ℝ ∞ (fun v : V => ((s : ℝ)*μ) • v) from contDiff_id.const_smul _).contMDiff.comp hU).of_le (by simp)
    let L : ℝ≥0 := ⟨C*(μ*t),mul_nonneg hC.le (mul_nonneg hμ ht)⟩
    have hder (x : M) (v : TangentSpace IM x) :
        ‖mfderiv IM IV move x v‖ₑ ≤ (L : ℝ≥0∞)*‖v‖ₑ := by
      have hv := (price c s hs μ hμ U hU x).2.2 v
      change ‖mfderiv IM IV move x v‖ₑ ≤ ENNReal.ofReal (L : ℝ)*‖v‖ₑ at hv
      simpa only [ENNReal.ofReal_coe_nnreal] using hv
    have hand : μ*t ≤ t := by simpa using mul_le_mul_of_nonneg_right hμ1 ht
    have hvhand : ((s : ℝ)*μ)*t ≤ t := by
      rw [mul_assoc]
      exact (show (s : ℝ)*(μ*t) ≤ μ*t by simpa using mul_le_mul_of_nonneg_right hs (mul_nonneg hμ ht)).trans hand
    have projectCost : ‖project‖*(C*t) ≤ min (cb/2) (db/4) := by
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (le_max_right ..) ht).trans paid
    let H := fun x => project (F x + move x)
    have diff (x : M) : H x - (project ∘ F) x = project (move x) := by
      dsimp only [H,Function.comp_apply]
      rw [map_add,add_sub_cancel_left]
    have val (x : M) : ‖H x - (project ∘ F) x‖ ≤ db/4 := by
      rw [diff]
      exact (project.le_opNorm _).trans ((mul_le_mul_of_nonneg_left
        ((price c s hs μ hμ U hU x).1.trans (mul_le_mul_of_nonneg_left hvhand hC.le)) (norm_nonneg _)).trans
        (projectCost.trans (min_le_right ..)))
    have chord (x y : M) (hy : y ∈ connectedComponent x) :
        ‖(H x - (project ∘ F) x) - (H y - (project ∘ F) y)‖ ≤ (cb/2)*d x y := by
      rw [diff,diff,← map_sub]
      have hpath := Endpoint.norm_sub_le_of_height_derivative move hmove hder hy
      have hcoef : ‖project‖*(L : ℝ) ≤ cb/2 :=
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hand hC.le) (norm_nonneg project)).trans
          (projectCost.trans (min_le_left ..))
      calc
        _ ≤ ‖project‖*‖move x - move y‖ := project.le_opNorm _
        _ ≤ ‖project‖*((L : ℝ)*d x y) := mul_le_mul_of_nonneg_left hpath (norm_nonneg _)
        _ = (‖project‖*(L : ℝ))*d x y := (mul_assoc ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hcoef ENNReal.toReal_nonneg
    have margins := Endpoint.heightMargins_of_perturbation (project ∘ F) H d href
      (show cb/2 < cb by linarith) (show 2*(db/4) < db by linarith) chord val
    change Reference.Draft.heightMargins H d (cb/2) (db/2)
    rwa [show cb-cb/2 = cb/2 by ring,show db-2*(db/4) = db/2 by ring] at margins
  exact ⟨preserve W hW hl.1, preserve _ (A.smoothMap_contMDiff c s m b hW) hl.2⟩

#print axioms norm_normalizedHeightLow
#print axioms exists_lowPosition_height_price
#print axioms exists_raw_smoothed_height_reserve

end CriticalEmbedding.Convergence.Smoothing.BufferedScalarAtlas
end
