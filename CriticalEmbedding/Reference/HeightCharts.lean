import CriticalEmbedding.Reference.InterfaceDraft
import CriticalEmbedding.Reference.Checks.Inventory
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# Lower chord bounds for a height
For the near-diagonal argument at TeX 224–231 and 327–333, the chart estimate
must hold for every pair of points in one neighborhood. The compactness
argument uses the clopen set of pairs in the same component to obtain both
physical height reserves for the initial map with its prescribed source metric.
-/

noncomputable section
open Filter Set Topology
open scoped NNReal

namespace CriticalEmbedding.Reference

/-- A C¹ Euclidean chart map with injective derivative at its center controls
the distances of every pair in one neighborhood of the center. -/
theorem exists_chart_antilipschitz_of_injective_fderiv
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {b : X → Y} {x : X}
    (hb : ContDiffAt ℝ 1 b x) (hinj : Function.Injective (fderiv ℝ b x)) :
    ∃ U ∈ 𝓝 x, ∃ K : ℝ≥0, 0 < K ∧ AntilipschitzWith K (U.domRestrict b) := by
  let A := fderiv ℝ b x
  obtain ⟨K, hK, hA⟩ := A.toLinearMap.injective_iff_antilipschitz.mp hinj
  let c : ℝ≥0 := K⁻¹ / 2
  have hc : 0 < c := half_pos (inv_pos.mpr hK)
  have hsmall : c < K⁻¹ := half_lt_self (inv_pos.mpr hK)
  obtain ⟨U, hU, herr⟩ := (hb.hasStrictFDerivAt one_ne_zero).approximates_deriv_on_nhds
    (Or.inr hc)
  have hlinear : AntilipschitzWith K (fun z : U ↦ A z.val) := hA.domRestrict U
  have hsum := hlinear.add_lipschitzWith herr.lipschitzWith_sub hsmall
  refine ⟨U, hU, (K⁻¹ - c)⁻¹, inv_pos.mpr (tsub_pos_iff_lt.mpr hsmall), ?_⟩
  have heq : (fun z : U ↦ A z.val + (b z - A z.val)) = U.domRestrict b := by
    funext z
    change A z.val + (b z - A z.val) = b z
    rw [add_comm, sub_add_cancel]
  exact heq ▸ hsum

private theorem uniform_chord_factor {P : Type*} [TopologicalSpace P] [CompactSpace P]
    (sourceChord heightChord : P → ℝ) (hheight : ∀ z, 0 ≤ heightChord z)
    (hlocal : ∀ z : P, ∃ K : ℝ≥0, {w | sourceChord w ≤ (K : ℝ) * heightChord w} ∈ 𝓝 z) :
    ∃ K : ℝ≥0, 0 < K ∧ ∀ z, sourceChord z ≤ (K : ℝ) * heightChord z := by
  classical
  choose K hK using hlocal
  let good (z : P) := {w | sourceChord w ≤ (K z : ℝ) * heightChord w}
  obtain ⟨t, ht⟩ := finite_cover_nhds (U := good) hK
  let B : ℝ≥0 := max 1 (t.sup K)
  refine ⟨B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro z
  have hmem : z ∈ ⋃ p ∈ t, good p := ht.symm ▸ Set.mem_univ _
  obtain ⟨p, hp, hbound⟩ := Set.mem_iUnion₂.mp hmem
  have hKB : K p ≤ B := (Finset.le_sup hp).trans (le_max_right _ _)
  exact hbound.trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hKB) (hheight z))

/-- The lower chord constants on neighborhoods of a continuous injective
height glue to one lower chord constant on a compact metric source. This
works also on the empty space and uses no finite bound on chart count. -/
theorem exists_antilipschitz_of_compact_local_chords
    {M Y : Type*} [MetricSpace M] [CompactSpace M] [MetricSpace Y] {b : M → Y}
    (hb : Continuous b) (hinj : Function.Injective b)
    (hlocal : ∀ x : M, ∃ U ∈ 𝓝 x, ∃ K : ℝ≥0, AntilipschitzWith K (U.domRestrict b)) :
    ∃ K : ℝ≥0, 0 < K ∧ AntilipschitzWith K b := by
  classical
  let good (K : ℝ≥0) : Set (M × M) :=
    {z | dist z.1 z.2 ≤ (K : ℝ) * dist (b z.1) (b z.2)}
  have nearPair (z : M × M) : ∃ K : ℝ≥0, good K ∈ 𝓝 z := by
    obtain ⟨x, y⟩ := z
    by_cases hxy : x = y
    · subst y
      obtain ⟨U, hU, K, hK⟩ := hlocal x
      refine ⟨K, Filter.mem_of_superset (prod_mem_nhds hU hU) ?_⟩
      rintro ⟨v, w⟩ ⟨hv, hw⟩
      exact hK.le_mul_dist ⟨v, hv⟩ ⟨w, hw⟩
    · have hpos : 0 < dist (b x) (b y) := dist_pos.mpr (hinj.ne hxy)
      obtain ⟨k, hk⟩ := exists_nat_gt (dist x y / dist (b x) (b y))
      have hstrict : dist x y < (k : ℝ) * dist (b x) (b y) := (div_lt_iff₀ hpos).mp hk
      have hopen : IsOpen {z : M × M | dist z.1 z.2 < (k : ℝ) * dist (b z.1) (b z.2)} :=
        isOpen_lt (continuous_fst.dist continuous_snd)
          (continuous_const.mul ((hb.comp continuous_fst).dist (hb.comp continuous_snd)))
      refine ⟨k, Filter.mem_of_superset (hopen.mem_nhds hstrict) ?_⟩
      intro z hz
      change dist z.1 z.2 < (k : ℝ) * dist (b z.1) (b z.2) at hz
      exact hz.le
  obtain ⟨K, hK, h⟩ := uniform_chord_factor (fun z : M × M ↦ dist z.1 z.2)
    (fun z ↦ dist (b z.1) (b z.2)) (fun _ ↦ dist_nonneg) nearPair
  exact ⟨K, hK, AntilipschitzWith.of_le_mul_dist fun x y ↦ h (x, y)⟩


section Intrinsic

open Bundle Manifold MeasureTheory Metric ModelWithCorners
open scoped Bundle ContDiff ENNReal Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

set_option backward.isDefEq.respectTransparency false in
/-- Both endpoints may vary in the same chart neighborhood. Pulling back
their common coordinate segment gives a uniform upper bound for intrinsic
distance, including in a manifold where distances across components are infinite.

The segment-length estimate adapts the proof of
`eventually_riemannianEDist_le_edist_extChartAt`, Mathlib
`Geometry/Manifold/Riemannian/Basic.lean` (Sébastien Gouëzel, 2025, Apache-2.0).
The point chosen to center the chart need not be either endpoint. -/
theorem exists_intrinsic_edist_le_chart_edist (x : M) :
    ∃ C : ℝ≥0, 0 < C ∧ ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U,
      riemannianEDist I y z ≤ C * edist (extChartAt I x y) (extChartAt I x z) := by
  obtain ⟨C, hC, hbound⟩ := eventually_enorm_mfderivWithin_symm_extChartAt_lt I x
  obtain ⟨r, hr, hball⟩ : ∃ r > 0,
      ball (extChartAt I x x) r ∩ range I ⊆ (extChartAt I x).target ∩
        {v | ‖mfderiv[range I] (extChartAt I x).symm v‖ₑ < C} :=
    mem_nhdsWithin_iff.1 (inter_mem (extChartAt_target_mem_nhdsWithin x) hbound)
  let B := ball (extChartAt I x x) r ∩ range I
  have hpre : (extChartAt I x) ⁻¹' B ∈ 𝓝 x := by
    apply extChartAt_preimage_mem_nhds_of_mem_nhdsWithin (by simp)
    dsimp [B]
    rw [inter_comm]
    exact inter_mem_nhdsWithin _ (ball_mem_nhds _ hr)
  refine ⟨C, hC, (extChartAt I x) ⁻¹' B ∩ (chartAt H x).source,
    inter_mem hpre (chart_source_mem_nhds H x), ?_⟩
  rintro y ⟨hy, hys⟩ z ⟨hz, hzs⟩
  let line := ContinuousAffineMap.lineMap (R := ℝ) (extChartAt I x y) (extChartAt I x z)
  let path := (extChartAt I x).symm ∘ line
  have hseg : Icc 0 1 ⊆ ⇑line ⁻¹' ((extChartAt I x).target ∩
        {v | ‖mfderiv[range I] (extChartAt I x).symm v‖ₑ < C}) := by
    simp only [← image_subset_iff, ContinuousAffineMap.coe_lineMap_eq,
      ← segment_eq_image_lineMap, line]
    exact (((convex_ball _ _).inter I.convex_range).segment_subset hy hz).trans hball
  simp only [preimage_inter, subset_inter_iff] at hseg
  have hline : CMDiff[Icc 0 1] 1 line := by
    apply ContMDiff.contMDiffOn
    rw [contMDiff_iff_contDiff]
    exact ContinuousAffineMap.contDiff _
  have hlength : riemannianEDist I y z ≤ pathELength I path 0 1 := by
    apply riemannianEDist_le_pathELength _ _ _ zero_le_one
    · exact (contMDiffOn_extChartAt_symm x).comp hline hseg.1
    · simp [path, line, ContinuousAffineMap.coe_lineMap_eq, hys]
    · simp [path, line, ContinuousAffineMap.coe_lineMap_eq, hzs]
  apply hlength.trans
  rw [← lintegral_fderiv_lineMap_eq_edist, pathELength_eq_lintegral_mfderivWithin_Icc,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply setLIntegral_mono' measurableSet_Icc
  intro t ht
  have chain : mfderiv[Icc 0 1] path t =
      (mfderiv[range I] (extChartAt I x).symm (line t)) ∘L
        (mfderiv[Icc 0 1] line t) := by
    apply mfderivWithin_comp
    · exact mdifferentiableWithinAt_extChartAt_symm (hseg.1 ht)
    · exact hline.mdifferentiableOn one_ne_zero t ht
    · exact hseg.1.trans (preimage_mono (extChartAt_target_subset_range x))
    · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
      exact uniqueDiffOn_Icc zero_lt_one t ht
  have applied : mfderiv[Icc 0 1] path t 1 =
      (mfderiv[range I] (extChartAt I x).symm (line t)) (mfderiv[Icc 0 1] line t 1) :=
    congrArg (fun D ↦ D (1 : ℝ)) chain
  rw [applied]
  apply (ContinuousLinearMap.le_opENorm _ _).trans
  gcongr
  · exact (hseg.2 ht).le
  · simp only [mfderivWithin_eq_fderivWithin]
    exact le_of_eq rfl

end Intrinsic

section Height

open Bundle Manifold Metric
open scoped Bundle ContDiff ENNReal Manifold

variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  [RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : M → Type _)]

/-- An immersed height controls the actual intrinsic distance between any
two source points in one neighborhood. Only the derivative at the center
must be injective. -/
theorem exists_local_intrinsic_height_chord
    {b : M → F} (hb : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 b) (x : M)
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) b x)) :
    ∃ C : ℝ≥0, 0 < C ∧ ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U,
      riemannianEDist 𝓘(ℝ, E) y z ≤ C * edist (b y) (b z) := by
  let e := chartAt E x
  have hx : x ∈ e.source := mem_chart_source E x
  have ht : e x ∈ e.target := e.map_source hx
  have hs : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 e.symm (e x) :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (x := x)).contMDiffAt (e.open_target.mem_nhds ht)
  have hchart : ContDiffAt ℝ 1 (b ∘ e.symm) (e x) :=
    ((hb _).comp _ hs).contDiffAt
  have hinv := (mdifferentiable_chart (I := 𝓘(ℝ, E)) x).symm.mfderiv_injective ht
  have hcomp : Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (b ∘ e.symm) (e x)) := by
    rw [mfderiv_comp _ ((hb _).mdifferentiableAt one_ne_zero) (hs.mdifferentiableAt one_ne_zero)]
    have hinj' : Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) b (e.symm (e x))) := by
      rwa [e.left_inv hx]
    exact hinj'.comp hinv
  have hdinj : Function.Injective (fderiv ℝ (b ∘ e.symm) (e x)) := by
    simpa only [mfderiv_eq_fderiv, ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
      EquivLike.comp_injective, EquivLike.injective_comp] using hcomp
  obtain ⟨W, hW, K, hK, hanti⟩ := exists_chart_antilipschitz_of_injective_fderiv hchart hdinj
  obtain ⟨D, hD, V, hV, hintr⟩ := exists_intrinsic_edist_le_chart_edist 𝓘(ℝ, E) x
  have hpre : e ⁻¹' W ∈ 𝓝 x := (e.continuousAt hx).preimage_mem_nhds hW
  refine ⟨D * K, mul_pos hD hK, V ∩ (e ⁻¹' W ∩ e.source),
    inter_mem hV (inter_mem hpre (e.open_source.mem_nhds hx)), ?_⟩
  rintro y ⟨hy, hyW, hys⟩ z ⟨hz, hzW, hzs⟩
  have hlow := hanti (⟨e y, hyW⟩ : W) (⟨e z, hzW⟩ : W)
  change edist (e y) (e z) ≤ K * edist (b (e.symm (e y))) (b (e.symm (e z))) at hlow
  rw [e.left_inv hys, e.left_inv hzs] at hlow
  calc
    riemannianEDist 𝓘(ℝ, E) y z ≤ D * edist (e y) (e z) := hintr y hy z hz
    _ ≤ D * (K * edist (b y) (b z)) := by gcongr
    _ = (D * K : ℝ≥0) * edist (b y) (b z) := by rw [ENNReal.coe_mul, mul_assoc]

end Height

section CompactHeight

open Bundle Manifold
open scoped Bundle ContDiff ENNReal Manifold

/-- On a compact source equipped with its finite intrinsic metric, a C¹
injective immersion has a global lower chord bound. A compact component with
its intrinsic metric is the intended application (TeX 224–228). -/
theorem exists_intrinsic_height_chord_of_compact
    {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MetricSpace M] [CompactSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _)]
    [IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : M → Type _)]
    [IsRiemannianManifold 𝓘(ℝ, E) M] {b : M → F}
    (hb : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 b) (hi : Function.Injective b)
    (hd : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) b x)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y, c * dist x y ≤ ‖b x - b y‖ := by
  obtain ⟨K, hK, hglobal⟩ := exists_antilipschitz_of_compact_local_chords hb.continuous hi (by
    intro x
    obtain ⟨C, _, U, hU, hbound⟩ := exists_local_intrinsic_height_chord hb x (hd x)
    refine ⟨U, hU, C, ?_⟩
    intro y z
    change edist y.val z.val ≤ C * edist (b y.val) (b z.val)
    rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E))]
    exact hbound y.val y.property z.val z.property)
  refine ⟨(K : ℝ)⁻¹, inv_pos.mpr (NNReal.coe_pos.mpr hK), ?_⟩
  intro x y
  simpa only [NNReal.coe_inv, dist_eq_norm] using hglobal.mul_le_dist x y

end CompactHeight

section CompactComponents

open Bundle Manifold Metric
open scoped Bundle ContDiff ENNReal Manifold

/-- The prescribed smooth source metric defines the distance on each component.
A compact Hausdorff manifold and one smooth injective immersion admit both
height reserves, including for empty and disconnected sources (TeX 223–231).
The constants apply to the supplied height map itself. -/
theorem exists_heightMargins_of_injective_immersion
    {n a : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (g : Draft.Metric n M) (b : M → E a)
    (hb : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E a) 1 b) (hi : Function.Injective b)
    (hd : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E a) b x)) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ cb db : ℝ, Draft.heightMargins b
      (fun x y ↦ (riemannianEDist 𝓘(ℝ, E n) x y).toReal) cb db := by
  classical
  let I := 𝓘(ℝ, E n)
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (E n) (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let : EMetricSpace M := .ofRiemannianMetric I M
  have hedist (x y : M) : edist x y = riemannianEDist I x y := rfl
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (E n) M
  let same : Set (M × M) := {z | ConnectedComponents.mk z.2 = ConnectedComponents.mk z.1}
  have hsame : IsClopen same :=
    (isClopen_discrete (Set.diagonal (ConnectedComponents M))).preimage
      ((ConnectedComponents.continuous_coe.comp continuous_snd).prodMk
       (ConnectedComponents.continuous_coe.comp continuous_fst))
  let : CompactSpace same := isCompact_iff_compactSpace.mp hsame.isClosed.isCompact
  have hfinite (x y : M) (hy : y ∈ connectedComponent x) : edist x y ≠ ⊤ := by
    have hc : IsClopen (Metric.eball x ⊤) := ⟨Metric.isClosed_eball_top, Metric.isOpen_eball⟩
    have hball := hc.connectedComponent_subset (Metric.mem_eball_self (by simp)) hy
    simpa only [← edist_comm y x] using (show edist y x < ⊤ from hball).ne
  let d (z : same) := (edist z.val.1 z.val.2).toReal
  let obs (z : M × M) := dist (b z.1) (b z.2)
  have hobs : Continuous obs := (hb.continuous.comp continuous_fst).dist
    (hb.continuous.comp continuous_snd)
  have hfst : Continuous (fun z : same ↦ z.val.1) := continuous_fst.comp continuous_subtype_val
  have hsnd : Continuous (fun z : same ↦ z.val.2) := continuous_snd.comp continuous_subtype_val
  have hdcont : Continuous d := continuous_iff_continuousAt.mpr fun z ↦
    (ENNReal.continuousAt_toReal (hfinite _ _ (ConnectedComponents.coe_eq_coe'.mp z.property))).comp_of_eq
      (hfst.edist hsnd).continuousAt rfl
  have hlocal (z : same) : ∃ K : ℝ≥0, {w : same | d w ≤ (K : ℝ) * obs w.val} ∈ 𝓝 z := by
    by_cases heq : z.val.1 = z.val.2
    · obtain ⟨C, _, U, hU, hchord⟩ := exists_local_intrinsic_height_chord hb z.val.1 (hd _)
      have hU' : U ∈ 𝓝 z.val.2 := heq ▸ hU
      refine ⟨C, ?_⟩
      filter_upwards [hfst.continuousAt.preimage_mem_nhds hU,
        hsnd.continuousAt.preimage_mem_nhds hU'] with w hw₁ hw₂
      have hbound := hchord w.val.1 hw₁ w.val.2 hw₂
      have hfin : (C : ℝ≥0∞) * edist (b w.val.1) (b w.val.2) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.coe_ne_top (edist_ne_top _ _)
      change (edist w.val.1 w.val.2).toReal ≤ (C : ℝ) * dist (b w.val.1) (b w.val.2)
      rw [hedist]
      simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, ← dist_edist] using
        ENNReal.toReal_mono hfin hbound
    · have hpos : 0 < obs z.val := dist_pos.mpr (hi.ne heq)
      obtain ⟨k, hk⟩ := exists_nat_gt (d z / obs z.val)
      have hlt := (div_lt_iff₀ hpos).mp hk
      have ho : IsOpen {w : same | d w < (k : ℝ) * obs w.val} :=
        isOpen_lt hdcont (continuous_const.mul (hobs.comp continuous_subtype_val))
      refine ⟨k, Filter.mem_of_superset (ho.mem_nhds hlt) ?_⟩
      exact fun w hw ↦ (show d w < (k : ℝ) * obs w.val from hw).le
  obtain ⟨K, hK, hbound⟩ := uniform_chord_factor d (fun z ↦ obs z.val)
    (fun _ ↦ dist_nonneg) hlocal
  obtain ⟨db, hdb, hsep⟩ : ∃ db : ℝ, 0 < db ∧ ∀ z ∈ sameᶜ, db ≤ obs z := by
    rcases sameᶜ.eq_empty_or_nonempty with he | hne
    · exact ⟨1, zero_lt_one, by simp [he]⟩
    · obtain ⟨z, hz, hmin⟩ := hsame.compl.isClosed.isCompact.exists_isMinOn hne hobs.continuousOn
      have hne' : z.1 ≠ z.2 := fun heq ↦ hz (show ConnectedComponents.mk z.2 =
        ConnectedComponents.mk z.1 by rw [heq])
      exact ⟨obs z, dist_pos.mpr (hi.ne hne'), fun w hw ↦ hmin hw⟩
  have hK' : (0 : ℝ) < K := NNReal.coe_pos.mpr hK
  refine ⟨(K : ℝ)⁻¹, db, inv_pos.mpr hK', hdb, ?_, ?_, ?_⟩
  · intro x y hy hxy
    change 0 < (edist x y).toReal
    exact ENNReal.toReal_pos (fun h ↦ hxy (eq_of_edist_eq_zero h)) (hfinite x y hy)
  · intro x y hy
    have h := hbound ⟨(x, y), ConnectedComponents.coe_eq_coe'.mpr hy⟩
    change (K : ℝ)⁻¹ * d ⟨(x, y), ConnectedComponents.coe_eq_coe'.mpr hy⟩ ≤ ‖b x - b y‖
    calc
      _ ≤ (K : ℝ)⁻¹ * ((K : ℝ) * dist (b x) (b y)) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hK'.le)
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hK'.ne', one_mul, dist_eq_norm]
  · intro x y hy
    simpa only [obs, dist_eq_norm] using hsep (x, y) (fun h ↦ hy (ConnectedComponents.coe_eq_coe'.mp h))

/-- Scaling the actual height and putting it in orthogonal vertical coordinates
transports both margins with the same positive scale. -/
theorem heightMargins_scaled_isometry {a q : ℕ} {M : Type*} [TopologicalSpace M]
    {b : M → E a} {d : M → M → ℝ} {cb db δ : ℝ}
    (hm : Draft.heightMargins b d cb db) (hδ : 0 < δ) (j : E a →ₗᵢ[ℝ] E q) :
    Draft.heightMargins (fun x ↦ j (δ • b x)) d (δ * cb) (δ * db) := by
  rcases hm with ⟨hcb, hdb, hpos, hchord, hsep⟩
  have hnorm (x y : M) : ‖j (δ • b x) - j (δ • b y)‖ = δ * ‖b x - b y‖ := by
    rw [← map_sub, ← smul_sub, j.norm_map, norm_smul, Real.norm_of_nonneg hδ.le]
  refine ⟨mul_pos hδ hcb, mul_pos hδ hdb, hpos, ?_, ?_⟩
  · intro x y hy
    rw [hnorm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hchord x y hy) hδ.le
  · intro x y hy
    rw [hnorm]
    exact mul_le_mul_of_nonneg_left (hsep x y hy) hδ.le

/-- The isometric inclusion that places a vector in the first `a` of the
`q` vertical coordinates and sets every other coordinate to zero. -/
def verticalHeightInclusion {a q : ℕ} (h : a ≤ q) : E a →ₗᵢ[ℝ] E q := by
  let L : E a →ₗ[ℝ] E q :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun k : Fin q ↦ if hk : k.val < a then x ⟨k.val, hk⟩ else 0)
      map_add' := by
        intro x y
        ext k
        by_cases hk : k.val < a <;> simp [hk]
      map_smul' := by
        intro c x
        ext k
        by_cases hk : k.val < a <;> simp [hk] }
  let B := EuclideanSpace.basisFun (Fin a) ℝ
  let B' := EuclideanSpace.basisFun (Fin q) ℝ
  have hcols (i : Fin a) : L (B.toBasis i) = B' (Fin.castLE h i) := by
    ext k
    by_cases hk : k.val < a
    · simp [L, B, B', hk, PiLp.single_apply, Fin.ext_iff]
    · have hne : k ≠ Fin.castLE h i := fun he ↦ hk (he ▸ i.isLt)
      simp [L, B, B', hk, hne, PiLp.single_apply]
  refine L.isometryOfOrthonormal (v := B.toBasis) B.orthonormal ?_
  have heq : L ∘ B.toBasis = B' ∘ Fin.castLE h := funext hcols
  rw [heq]
  exact B'.orthonormal.comp _ (Fin.castLEEmb h).injective

theorem verticalHeightInclusion_apply {a q : ℕ} (h : a ≤ q) (v : E a) (i : Fin q) :
    verticalHeightInclusion h v i = if hi : i.val < a then v ⟨i.val, hi⟩ else 0 := rfl

/-- In the manuscript's preliminary dimension range the prescribed source
metric and a given height immersion yield the margins for its actual scaled
and padded vertical component. The choice of `δ` may come from the metric
reserve. -/
theorem exists_scaled_vertical_heightMargins {n : ℕ} (hn : 7 ≤ n)
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (g : Draft.Metric n M) (b : M → E (2*n+1))
    (hb : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n+1)) 1 b) (hi : Function.Injective b)
    (hd : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n+1)) b x))
    {δ : ℝ} (hδ : 0 < δ) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    let hq : 2*n+1 ≤ (n-2)*(n-1)/2 := (Phase1Check.reference_inventory n hn).2.2.1
    ∃ cb db : ℝ, Draft.heightMargins (fun x ↦ verticalHeightInclusion hq (δ • b x))
      (fun x y ↦ (riemannianEDist 𝓘(ℝ, E n) x y).toReal) cb db := by
  obtain ⟨cb, db, hm⟩ := exists_heightMargins_of_injective_immersion g b hb hi hd
  exact ⟨δ * cb, δ * db, heightMargins_scaled_isometry hm hδ _⟩

end CompactComponents

end CriticalEmbedding.Reference
