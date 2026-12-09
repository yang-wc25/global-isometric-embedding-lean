import CriticalEmbedding.Reference.H2Approximation
import CriticalEmbedding.Reference.HeightPathControl
import CriticalEmbedding.Reference.NormalGraphBounds
import CriticalEmbedding.Reference.ReferenceSeed
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Simultaneous finite-order height reserves on actual buffered charts

The local expressions below are the given manifold map composed with the
actual inverse chart. Their derivatives are used only on compact subsets of
the chart target. No smooth extension outside that target is assumed.
-/

noncomputable section
open Manifold Set Topology
open scoped ContDiff

namespace CriticalEmbedding.Reference

theorem contDiffOn_height_in_chart {n q : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    {b : M → E q} (hb : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E q) ∞ b) (c : M) :
    ContDiffOn ℝ ∞ (b ∘ (extChartAt 𝓘(ℝ, E n) c).symm)
      (extChartAt 𝓘(ℝ, E n) c).target :=
  (hb.comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn

/-- Smoothness gives actual finite derivative bounds on a compact buffer of
the inverse chart; no global smoothness of the inverse-chart extension is used. -/
theorem exists_compact_chart_jet_bound {n q i : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    {b : M → E q} (hb : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E q) ∞ b) (c : M)
    {K : Set (E n)} (hK : IsCompact K) (hsub : K ⊆ (extChartAt 𝓘(ℝ, E n) c).target) :
    ∃ B : ℝ, 0 < B ∧ ∀ x ∈ K,
      ‖iteratedFDeriv ℝ i (b ∘ (extChartAt 𝓘(ℝ, E n) c).symm) x‖ ≤ B := by
  have hc : ContinuousOn (iteratedFDeriv ℝ i (b ∘ (extChartAt 𝓘(ℝ, E n) c).symm)) K :=
    (ContinuousOn.continuousOn_iteratedFDeriv (contDiffOn_height_in_chart hb c)
      (isOpen_extChartAt_target c) (by simp)).mono hsub
  obtain ⟨B, hB, hbound⟩ := (hK.image_of_continuousOn hc).isBounded.exists_pos_norm_le
  exact ⟨B, hB, fun x hx => hbound _ ⟨x, hx, rfl⟩⟩

/-- One finite bound covers every buffer and every order through r. The
family of buffers is allowed to be empty, as on an empty source. -/
theorem exists_finite_chart_jet_bound {n q r : ℕ} {M ι : Type*} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype ι]
    {b : M → E q} (hb : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E q) ∞ b)
    (c : ι → M) (K : ι → Set (E n)) (hK : ∀ i, IsCompact (K i))
    (hsub : ∀ i, K i ⊆ (extChartAt 𝓘(ℝ, E n) (c i)).target) :
    ∃ B : ℝ, 0 < B ∧ ∀ i : ι, ∀ j : ℕ, j ≤ r → ∀ x ∈ K i,
      ‖iteratedFDeriv ℝ j (b ∘ (extChartAt 𝓘(ℝ, E n) (c i)).symm) x‖ ≤ B := by
  classical
  have hex (ij : ι × Fin (r+1)) : ∃ B : ℝ, 0 < B ∧ ∀ x ∈ K ij.1,
      ‖iteratedFDeriv ℝ ij.2.val (b ∘ (extChartAt 𝓘(ℝ, E n) (c ij.1)).symm) x‖ ≤ B :=
    exists_compact_chart_jet_bound hb (c ij.1) (hK ij.1) (hsub ij.1)
  choose B hB hbound using hex
  let C := ∑ ij : ι × Fin (r+1), B ij
  have hC : 0 ≤ C := Finset.sum_nonneg (fun ij _ => (hB ij).le)
  refine ⟨1 + C, by linarith, ?_⟩
  intro i j hj x hx
  have hsum : B (i, ⟨j, Nat.lt_succ_of_le hj⟩) ≤ C :=
    Finset.single_le_sum (fun ij _ => (hB ij).le) (Finset.mem_univ _)
  exact (hbound (i, ⟨j, Nat.lt_succ_of_le hj⟩) x hx).trans (by linarith)

/-- Once the smooth graph and its scale are fixed, all finite grades have
finite bounds on the given chart buffers. The order is quantified after the
map and scale: no new reference is selected for a higher grade. -/
theorem fixed_referenceGraph_has_all_finite_chart_bounds {n m q : ℕ} {M ι : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype ι]
    {u : M → E m} {b : M → E q}
    (hu : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E m) ∞ u)
    (hb : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E q) ∞ b) (δ : ℝ)
    (c : ι → M) (K : ι → Set (E n)) (hK : ∀ i, IsCompact (K i))
    (hsub : ∀ i, K i ⊆ (extChartAt 𝓘(ℝ, E n) (c i)).target) :
    ∀ r : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ i : ι, ∀ j : ℕ, j ≤ r → ∀ x ∈ K i,
      ‖iteratedFDeriv ℝ j (referenceGraph u b δ ∘
        (extChartAt 𝓘(ℝ, E n) (c i)).symm) x‖ ≤ B := by
  intro r
  exact exists_finite_chart_jet_bound (r := r) (contMDiff_referenceGraph hu hb δ) c K hK hsub

/-- The same positive scale controls all actual chart expressions of the
height correction at every requested grade and stays below a metric cap. -/
theorem exists_height_scale_for_finite_charts {n m q r : ℕ} {M ι : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype ι]
    (u : M → E m) {b : M → E q}
    (hb : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E q) ∞ b)
    (c : ι → M) (K : ι → Set (E n)) (hK : ∀ i, IsCompact (K i))
    (hsub : ∀ i, K i ⊆ (extChartAt 𝓘(ℝ, E n) (c i)).target)
    {δ₀ ε : ℝ} (hδ₀ : 0 < δ₀) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ ∀ i : ι, ∀ j : ℕ, j ≤ r → ∀ x ∈ K i,
      ‖iteratedFDeriv ℝ j ((referenceGraph u b δ - referenceGraph u b 0) ∘
        (extChartAt 𝓘(ℝ, E n) (c i)).symm) x‖ < ε := by
  obtain ⟨B, hB, hbound⟩ := exists_finite_chart_jet_bound (r := r) hb c K hK hsub
  let δ := min δ₀ (ε / (2 * B))
  have hδ : 0 < δ := lt_min hδ₀ (div_pos hε (mul_pos (by norm_num) hB))
  have hsmall : δ * B ≤ ε / 2 := by
    calc
      δ * B ≤ (ε / (2 * B)) * B := mul_le_mul_of_nonneg_right (min_le_right _ _) hB.le
      _ = ε / 2 := by field_simp
  refine ⟨δ, hδ, min_le_left _ _, ?_⟩
  intro i j hj x hx
  have hbj : ContDiffAt ℝ j (b ∘ (extChartAt 𝓘(ℝ, E n) (c i)).symm) x :=
    ((contDiffOn_height_in_chart hb (c i)).contDiffAt
      ((isOpen_extChartAt_target (c i)).mem_nhds (hsub i hx))).of_le (by simp)
  change ‖iteratedFDeriv ℝ j
    (referenceGraph (u ∘ (extChartAt 𝓘(ℝ, E n) (c i)).symm)
      (b ∘ (extChartAt 𝓘(ℝ, E n) (c i)).symm) δ -
     referenceGraph (u ∘ (extChartAt 𝓘(ℝ, E n) (c i)).symm)
      (b ∘ (extChartAt 𝓘(ℝ, E n) (c i)).symm) 0) x‖ < ε
  rw [norm_iteratedFDeriv_referenceGraph_sub_zero_height _ hbj, abs_of_pos hδ]
  have hbudget := mul_le_mul_of_nonneg_left (hbound i j hj x hx) hδ.le
  linarith

/-- A joint construction: the same scale supplies an actual positive metric
and every requested finite chart reserve. These are not two independent
existence witnesses. -/
theorem exists_height_metric_with_finite_chart_reserves {n m q r : ℕ} {M ι : Type*}
    [TopologicalSpace M] [CompactSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype ι] (g : Draft.Metric n M)
    (u : M → E m) (b : M → E q) (hb : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E q) ∞ b)
    (c : ι → M) (K : ι → Set (E n)) (hK : ∀ i, IsCompact (K i))
    (hsub : ∀ i, K i ⊆ (extChartAt 𝓘(ℝ, E n) (c i)).target) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ g' : Draft.Metric n M,
      (∀ x v w, g'.inner x v w = g.inner x v w -
        δ^2 * GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) b x v w) ∧
      (∀ x v, (1/2 : ℝ) * g.inner x v v ≤ g'.inner x v v) ∧
      ∀ i : ι, ∀ j : ℕ, j ≤ r → ∀ x ∈ K i,
        ‖iteratedFDeriv ℝ j ((referenceGraph u b δ - referenceGraph u b 0) ∘
          (extChartAt 𝓘(ℝ, E n) (c i)).symm) x‖ < ε := by
  obtain ⟨δ₀, hδ₀, hcap⟩ := exists_height_metric_scale_cap g b hb
  obtain ⟨δ, hδ, hle, hjet⟩ := exists_height_scale_for_finite_charts (r := r) u hb c K hK hsub hδ₀ hε
  obtain ⟨g', hfield, hreserve⟩ := hcap δ hδ hle
  exact ⟨δ, hδ, g', hfield, hreserve, hjet⟩

section NormalPairSurgery

open Filter Metric Function
open scoped Topology ContDiff BigOperators

/-- The actual material derivative in the fixed model of a tangent space. -/
def stableMaterialDerivative {n q : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    (b : M → E q) (x : M) : E n →ₗ[ℝ] E q :=
  (mvfderiv 𝓘(ℝ,E n) b x).toLinearMap.comp (tangentSpaceCastModel 𝓘(ℝ,E n) x).symm.toLinearMap

/-- The signed determinant of the tangent columns, the residual section
columns, and the distinguished unit normal, in that order. -/
def stableNormalZeroDet {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    (b S N : M → E (2*n+1)) (x : M) : ℝ :=
  stableNormalBlockDet (stableMaterialDerivative b x) (stableMaterialDerivative S x) (N x)

private theorem tube_material_change {n : ℕ} {V M : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] (tube : OpenPartialHomeomorph V M) (hsrc : tube.source = univ)
    (ht : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E n) ∞ tube)
    (hti : ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,V) ∞ tube.symm tube.target)
    (e : E n ≃L[ℝ] V) (z : V) :
    ∃ C : E n ≃L[ℝ] E n, ∀ {q : ℕ} (h : M → E q), ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E q) ∞ h →
      (fderiv ℝ (h ∘ tube) z).toLinearMap.comp e.toLinearMap =
        (stableMaterialDerivative h (tube z)).comp C.toLinearMap := by
  let J := 𝓘(ℝ,V)
  let I₀ := 𝓘(ℝ,E n)
  let A := NormedSpace.fromTangentSpace (𝕜 := ℝ) z
  let B := tangentSpaceCastModel I₀ (tube z)
  have hz : z ∈ tube.source := hsrc.symm ▸ mem_univ z
  have hdiff : tube.MDifferentiable J I₀ :=
    ⟨ht.contMDiffOn.mdifferentiableOn (by simp),hti.mdifferentiableOn (by simp)⟩
  let T := hdiff.mfderiv hz
  let C := ((e.trans A.symm).trans T).trans B
  refine ⟨C,?_⟩
  intro q h hh
  have he : (fderiv ℝ (h ∘ tube) z).comp A.toContinuousLinearMap =
      (mvfderiv I₀ h (tube z)).comp (mfderiv J I₀ tube z) := calc
    _ = mvfderiv J (h ∘ tube) z := mvfderiv_eq_fderiv.symm
    _ = _ := mvfderiv_comp z (hh.mdifferentiable (by simp) _) (ht.mdifferentiable (by simp) _)
  apply LinearMap.ext
  intro v
  have hv := DFunLike.congr_fun he (A.symm (e v))
  change fderiv ℝ (h ∘ tube) z (A (A.symm (e v))) =
    mvfderiv I₀ h (tube z) (T (A.symm (e v))) at hv
  change fderiv ℝ (h ∘ tube) z (e v) =
    mvfderiv I₀ h (tube z) (B.symm (B (T (A.symm (e v)))))
  simpa only [A.apply_symm_apply,B.symm_apply_apply] using hv

theorem stableNormalZeroDet_in_tube {n : ℕ} {V M : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] (b S N : M → E (2*n+1))
    (hb : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) ∞ b)
    (hS : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) ∞ S)
    (tube : OpenPartialHomeomorph V M) (hsrc : tube.source = univ)
    (ht : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E n) ∞ tube)
    (hti : ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,V) ∞ tube.symm tube.target)
    (e : E n ≃L[ℝ] V) (z : V) :
    ∃ a : ℝ, 0 < a ∧ stableNormalBlockDet
      ((fderiv ℝ (b ∘ tube) z).toLinearMap.comp e.toLinearMap)
      ((fderiv ℝ (S ∘ tube) z).toLinearMap.comp e.toLinearMap) (N (tube z)) =
      stableNormalZeroDet b S N (tube z) * a := by
  obtain ⟨C,hC⟩ := tube_material_change tube hsrc ht hti e z
  refine ⟨(LinearMap.det C.toLinearMap)^2,sq_pos_of_ne_zero C.toLinearEquiv.isUnit_det'.ne_zero,?_⟩
  simp only [hC b hb,hC S hS,stableNormalBlockDet_materialBasis,stableNormalZeroDet]

private theorem norm_sq_le_normalTubeRadiusSq {r : ℕ} (z : ℝ × E r) :
    ‖z‖^2 ≤ normalTubeRadiusSq z := by
  change (max ‖z.1‖ ‖z.2‖)^2 ≤ z.1^2 + ‖z.2‖^2
  rcases le_total ‖z.1‖ ‖z.2‖ with h | h
  · rw [max_eq_right h]
    linarith [sq_nonneg z.1]
  · rw [max_eq_left h,Real.norm_eq_abs,sq_abs]
    linarith [sq_nonneg ‖z.2‖]

/-- Remove two specified zeros using the actual Jacobians in their common
normal frame. Near each remaining zero the new and old sections agree. -/
theorem cancel_normal_pair_in_given_tube
    {n m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] (hn : 2 < n)
    (K : M → Submodule ℝ (E m)) (s : M → E m) (hs : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E m) ∞ s)
    (hsK : ∀ z, s z ∈ K z) {x y : M} (hx : s x = 0) (hy : s y = 0)
    (tube : OpenPartialHomeomorph (ℝ × E (n-1)) M) (hsrc : tube.source = univ)
    (ht : ContMDiff 𝓘(ℝ,ℝ × E (n-1)) 𝓘(ℝ,E n) ∞ tube)
    (hti : ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,ℝ × E (n-1)) ∞ tube.symm tube.target)
    (hL : tube ((-1/2:ℝ),0) = x) (hR : tube ((1/2:ℝ),0) = y)
    (honly : ∀ a ∈ tube.target, s a = 0 → a = x ∨ a = y)
    (B : Fin n → (ℝ × E (n-1)) → E m)
    (hBs : ∀ j, ContDiffOn ℝ ∞ (B j) (ball 0 5))
    (hB : ∀ z ∈ ball (0:ℝ × E (n-1)) 5,
      ∃ e : OrthonormalBasis (Fin n) ℝ (K (tube z)), ∀ j, (e j : E m) = B j z)
    (f : (ℝ × E (n-1)) → E n) (hf : ContDiff ℝ ∞ f)
    (hread : ∀ z, ‖z‖ ≤ 3 → (∀ j, f z j = inner ℝ (B j z) (s (tube z))) ∧
      (f z = 0 ↔ s (tube z) = 0))
    (JL JR : (ℝ × E (n-1)) ≃L[ℝ] E n)
    (dL : HasFDerivAt f JL.toContinuousLinearMap ((-1/2:ℝ),0))
    (dR : HasFDerivAt f JR.toContinuousLinearMap ((1/2:ℝ),0))
    (hop : LinearMap.det (JL.symm.trans JR).toLinearMap < 0) :
    ∃ s' : M → E m, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E m) ∞ s' ∧ (∀ p, s' p ∈ K p) ∧
      (∀ p, s' p = 0 ↔ s p = 0 ∧ p ≠ x ∧ p ≠ y) ∧
      (∀ p, s' p = 0 → s' =ᶠ[𝓝 p] s) ∧
      ∀ p ∉ tube '' closedBall 0 2, s' p = s p := by
  classical
  let T := ℝ × E (n-1)
  let l : T := ((-1/2:ℝ),0)
  let r : T := ((1/2:ℝ),0)
  have hsrc' (z : T) : z ∈ tube.source := hsrc.symm ▸ mem_univ z
  have hrad (z : T) (h : z = l ∨ z = r) : normalTubeRadiusSq z = 1/4 := by
    rcases h with rfl | rfl <;> norm_num [l,r,normalTubeRadiusSq]
  have hnorm (z : T) (h : normalTubeRadiusSq z ≤ 4) : ‖z‖ ≤ 3 := by
    nlinarith [norm_sq_le_normalTubeRadiusSq z,norm_nonneg z]
  have hcenter (z : T) (h : ‖z‖ ≤ 3) (hz : f z = 0) : z = l ∨ z = r := by
    rcases honly (tube z) (tube.map_source (hsrc' z)) ((hread z h).2.mp hz) with hz | hz
    · exact Or.inl (tube.injOn (hsrc' _) (hsrc' _) (hz.trans hL.symm))
    · exact Or.inr (tube.injOn (hsrc' _) (hsrc' _) (hz.trans hR.symm))
  have hl : ‖l‖ ≤ 2 := by
    change max ‖(-1/2:ℝ)‖ ‖(0 : E (n-1))‖ ≤ 2
    rw [max_le_iff]
    constructor <;> norm_num [Real.norm_eq_abs]
  have hr : ‖r‖ ≤ 2 := by
    change max ‖(1/2:ℝ)‖ ‖(0 : E (n-1))‖ ≤ 2
    rw [max_le_iff]
    constructor <;> norm_num [Real.norm_eq_abs]
  have htl : tube l = x := hL
  have htr : tube r = y := hR
  have hzl : f l = 0 := (hread _ (hl.trans (by norm_num))).2.mpr (htl.symm ▸ hx)
  have hzr : f r = 0 := (hread _ (hr.trans (by norm_num))).2.mpr (htr.symm ▸ hy)
  obtain ⟨g,hg,hgext,hgz⟩ := cancelOppositeJacobianPair_inTube hn f hf
    (fun z h ↦ hcenter z (hnorm z (h.trans (by norm_num))))
    (fun z hlo hhi hz ↦ by have he := hrad z (hcenter z (hnorm z hhi) hz); linarith)
    hzl hzr JL JR dL dR hop
  have hsub : ball (0:T) 3 ⊆ ball 0 5 := ball_subset_ball (by norm_num)
  have hgagree (z : T) (hz : z ∈ ball (0:T) 3) (ho : 2 ≤ dist z 0) :
      ∀ j, g z j = inner ℝ (B j z) (s (tube z)) := by
    rw [dist_zero_right] at ho
    have h4 : 4 ≤ normalTubeRadiusSq z := by nlinarith [norm_sq_le_normalTubeRadiusSq z]
    rw [hgext h4]
    have hz3 : ‖z‖ < 3 := by simpa only [Metric.mem_ball,dist_zero_right] using hz
    exact (hread z hz3.le).1
  obtain ⟨s',hs',hmem,hfar,hform⟩ := exists_subbundle_section_after_tube_replacement K s hs hsK
    tube hsrc ht hti 0 (show (2:ℝ) < 3 by norm_num) B (fun j ↦ (hBs j).mono hsub)
    (fun z hz ↦ hB z (hsub hz)) g hg.contDiffOn hgagree
  let D := tube '' closedBall (0:T) 2
  have hclosed : IsClosed D := ((isCompact_closedBall (0:T) 2).image ht.continuous).isClosed
  have hxD : x ∈ D := ⟨l,by simpa [Metric.mem_closedBall,dist_zero_right] using hl,hL⟩
  have hyD : y ∈ D := ⟨r,by simpa [Metric.mem_closedBall,dist_zero_right] using hr,hR⟩
  have hremaining (p : M) (hp : p ∈ D) : s' p ≠ 0 := by
    obtain ⟨z,hz,rfl⟩ := hp
    have hz2 : ‖z‖ ≤ 2 := by simpa [Metric.mem_closedBall,dist_zero_right] using hz
    have hz3 : z ∈ ball (0:T) 3 := closedBall_subset_ball (by norm_num) hz
    intro hp'
    obtain ⟨h4,hf0⟩ := (hgz z).mp ((hform z hz3).2.mp hp')
    have he := hrad z (hcenter z (hz2.trans (by norm_num)) hf0)
    linarith
  refine ⟨s',hs',hmem,?_,?_,hfar⟩
  · intro p
    by_cases hp : p ∈ D
    · refine ⟨fun h ↦ (hremaining p hp h).elim,?_⟩
      rintro ⟨h,hx',hy'⟩
      obtain ⟨z,hz,he⟩ := hp
      exact ((honly p (he ▸ tube.map_source (hsrc' z)) h).elim hx' hy').elim
    · rw [hfar p hp]
      exact ⟨fun h ↦ ⟨h,fun e ↦ hp (e.symm ▸ hxD),fun e ↦ hp (e.symm ▸ hyD)⟩,fun h ↦ h.1⟩
  · intro p hp
    have ho : p ∉ D := fun h ↦ hremaining p h hp
    filter_upwards [hclosed.isOpen_compl.mem_nhds ho] with a ha
    exact hfar a ha

private theorem opposite_normals_give_opposite_tube_jacobians
    {n : ℕ} {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    (b S N : M → E (2*n+1)) (hb : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) ∞ b)
    (hS : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) ∞ S)
    (hi : ∀ x, Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) b x))
    (hN : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) ∞ N)
    (hnormal : ∀ x, N x ∈ GlobalEmbedding.Paper.normalSpace (I := 𝓘(ℝ,E n)) b x)
    (hunit : ∀ x, ‖N x‖ = 1)
    (tube : OpenPartialHomeomorph V M) (hsrc : tube.source = univ)
    (ht : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E n) ∞ tube)
    (hti : ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,V) ∞ tube.symm tube.target)
    (e : E n ≃L[ℝ] V) (B : Fin n → V → E (2*n+1))
    (hBs : ∀ j, ContDiffOn ℝ ∞ (B j) (ball 0 5))
    (hB : ∀ z ∈ ball (0:V) 5, ∃ A : OrthonormalBasis (Fin n) ℝ (residualNormalSpace b N (tube z)),
      ∀ j, (A j : E (2*n+1)) = B j z)
    {l r : V} (hl : l ∈ ball (0:V) 5) (hr : r ∈ ball (0:V) 5)
    (JL JR : V ≃L[ℝ] E n)
    (hL : ∀ v, fderiv ℝ (S ∘ tube) l v = ∑ j, JL v j • B j l)
    (hR : ∀ v, fderiv ℝ (S ∘ tube) r v = ∑ j, JR v j • B j r)
    (hop : stableNormalZeroDet b S N (tube l) * stableNormalZeroDet b S N (tube r) < 0) :
    LinearMap.det (JL.symm.trans JR).toLinearMap < 0 := by
  classical
  let T (z : V) := (fderiv ℝ (b ∘ tube) z).toLinearMap.comp e.toLinearMap
  let A (z : V) : E n →ₗ[ℝ] E (2*n+1) :=
    ∑ j, ((EuclideanSpace.proj j : E n →L[ℝ] ℝ).smulRight (B j z)).toLinearMap
  have ha (z : V) (v : E n) : A z v = ∑ j, v j • B j z := by
    simp [A,LinearMap.sum_apply]
  let U := ball (0:V) 5
  have hTcont (v : E n) : ContinuousOn (fun z ↦ T z v) U :=
    (((hb.comp ht).contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
  have hAcont (v : E n) : ContinuousOn (fun z ↦ A z v) U := by
    simp_rw [ha]
    have each (j : Fin n) : ContDiffOn ℝ ∞ (fun z : V ↦ v j • B j z) U :=
      (show ContDiffOn ℝ ∞ (fun _ : V ↦ v j) U from contDiffOn_const).smul (hBs j)
    exact (ContDiffOn.sum (fun j _ ↦ each j)).continuousOn
  have hdet := stableNormalBlockDet_continuousOn T A (N ∘ tube) hTcont hAcont
    (hN.continuous.comp ht.continuous).continuousOn
  have hNZ (z : V) (hz : z ∈ U) : stableNormalBlockDet (T z) (A z) (N (tube z)) ≠ 0 := by
    obtain ⟨C,hC⟩ := tube_material_change tube hsrc ht hti e z
    have hEq : T z = (stableMaterialDerivative b (tube z)).comp C.toLinearMap := hC b hb
    let cast := (tangentSpaceCastModel 𝓘(ℝ,E n) (tube z)).symm
    let db := mvfderiv 𝓘(ℝ,E n) b (tube z)
    have hdb : Injective db :=
      (NormedSpace.fromTangentSpace (b (tube z))).injective.comp (hi _)
    have ti : Injective (T z) := by rw [hEq]; exact (hdb.comp cast.injective).comp C.injective
    have tm (u : E n) : T z u ∈ db.toLinearMap.range := by
      rw [hEq]
      exact ⟨cast (C u),rfl⟩
    obtain ⟨ob,hob⟩ := hB z hz
    have hval (v : E n) : A z v = (ob.repr.symm v : E (2*n+1)) := by
      rw [ha,← ob.sum_repr_symm]
      simp [Submodule.coe_sum,hob]
    have ai : Injective (A z) := by
      intro u v h
      apply ob.repr.symm.injective
      apply Subtype.ext
      simpa only [← hval] using h
    have am (v : E n) : A z v ∈ residualNormalSpace b N (tube z) := by
      rw [hval]
      exact (ob.repr.symm v).property
    apply stableNormalBlockDet_frame_ne_zero _ _ _ ti ai (hunit _)
    · intro u v
      exact (am v).1 (T z u) (tm u)
    · intro u
      exact hnormal _ (T z u) (tm u)
    · intro v
      exact (Submodule.mem_orthogonal' _ _).mp (am v).2 _ (Submodule.mem_span_singleton_self _)
  have hframe := stableNormalFrame_same_sign (convex_ball (0:V) 5).isPreconnected hl hr hdet hNZ
  obtain ⟨a,ha',hcl⟩ := stableNormalZeroDet_in_tube b S N hb hS tube hsrc ht hti e l
  obtain ⟨c,hc,hcr⟩ := stableNormalZeroDet_in_tube b S N hb hS tube hsrc ht hti e r
  have heL : (fderiv ℝ (S ∘ tube) l).toLinearMap.comp e.toLinearMap =
      (A l).comp (e.trans JL).toLinearMap := by
    apply LinearMap.ext
    intro v
    exact (hL (e v)).trans (ha l (JL (e v))).symm
  have heR : (fderiv ℝ (S ∘ tube) r).toLinearMap.comp e.toLinearMap =
      (A r).comp (e.trans JR).toLinearMap := by
    apply LinearMap.ext
    intro v
    exact (hR (e v)).trans (ha r (JR (e v))).symm
  apply opposite_tubeJacobian_of_stable_indices e (T l) (A l) (T r) (A r)
    (N (tube l)) (N (tube r)) JL JR hframe
  rw [← heL,← heR]
  change stableNormalBlockDet _ _ _ * stableNormalBlockDet _ _ _ < 0
  rw [hcl,hcr]
  convert mul_neg_of_neg_of_pos hop (mul_pos ha' hc) using 1 <;> ring

/-- Cancel two distinct transverse zeros of opposite stable determinant on
one connected component. The chart, its normal frame, both regular
Jacobians, and the replacement section are all constructed for these points.
Every remaining zero retains the original section on a neighborhood. -/
theorem cancel_residual_normal_zero_pair
    {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] (hn : 2 < n)
    (b S N : M → E (2*n+1))
    (hb : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) ∞ b)
    (hi : ∀ x, Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) b x))
    (hN : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) ∞ N)
    (hnormal : ∀ x, N x ∈ GlobalEmbedding.Paper.normalSpace (I := 𝓘(ℝ,E n)) b x)
    (hunit : ∀ x, ‖N x‖ = 1)
    (hS : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) ∞ S)
    (hmem : ∀ p, S p ∈ residualNormalSpace b N p)
    (hreg : ∀ p, S p = 0 → (mvfderiv 𝓘(ℝ,E n) S p).toLinearMap.range = residualNormalSpace b N p)
    (hfin : {p | S p = 0}.Finite) {x y : M} (hx : S x = 0) (hy : S y = 0)
    (hne : x ≠ y) (hxy : y ∈ connectedComponent x)
    (hop : stableNormalZeroDet b S N x * stableNormalZeroDet b S N y < 0) :
    ∃ S' : M → E (2*n+1), ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) ∞ S' ∧
      (∀ p, S' p ∈ residualNormalSpace b N p) ∧
      (∀ p, S' p = 0 ↔ S p = 0 ∧ p ≠ x ∧ p ≠ y) ∧
      ∀ p, S' p = 0 → S' =ᶠ[𝓝 p] S := by
  classical
  let K := residualNormalSpace b N
  let Z : Set M := {p | S p = 0 ∧ p ≠ x ∧ p ≠ y}
  have hZ : Z.Finite := hfin.subset fun _ h ↦ h.1
  obtain ⟨t,hsrc,ha,hl,hr,ht,hti⟩ := exists_centered_smooth_tube_avoiding_finite
    (show 2 ≤ n by omega) Z hZ (fun h ↦ h.2.1 rfl) (fun h ↦ h.2.2 rfl) hne hxy
  let V := ℝ × E (n-1)
  let l : V := ((-1/2:ℝ),0)
  let r : V := ((1/2:ℝ),0)
  have hdim : Module.finrank ℝ V = n := by
    change Module.finrank ℝ (ℝ × E (n-1)) = n
    rw [Module.finrank_prod,Module.finrank_self,finrank_euclideanSpace_fin]
    omega
  let e : E n ≃L[ℝ] V := ContinuousLinearEquiv.ofFinrankEq (by simpa using hdim.symm)
  have h₅ (z : V) (hz : ‖z‖ < 3) : z ∈ ball (0:V) 5 := by
    rw [Metric.mem_ball,dist_zero_right]
    linarith
  have hl3 : ‖l‖ < 3 := by
    change max ‖(-1/2:ℝ)‖ ‖(0 : E (n-1))‖ < 3
    rw [max_lt_iff]
    constructor <;> norm_num [Real.norm_eq_abs]
  have hr3 : ‖r‖ < 3 := by
    change max ‖(1/2:ℝ)‖ ‖(0 : E (n-1))‖ < 3
    rw [max_lt_iff]
    constructor <;> norm_num [Real.norm_eq_abs]
  have only (a : M) (ha' : a ∈ t.target) (hz : S a = 0) : a = x ∨ a = y := by
    by_contra bad
    push_neg at bad
    exact ha ha' ⟨hz,bad.1,bad.2⟩
  obtain ⟨B,hBs,hB⟩ := exists_residual_normal_basis_on_tube_ball b N hb hi hN hnormal hunit
    t ht (0:V) (show (0:ℝ) < 5 by norm_num)
  obtain ⟨f,hf,hread⟩ := exists_smooth_subbundle_coordinates_on_tube K S hS hmem t ht B hBs hB
  have jac (z : V) (hz : ‖z‖ < 3) (h0 : S (t z) = 0) :
      ∃ J : V ≃L[ℝ] E n, HasFDerivAt f J.toContinuousLinearMap z ∧
        ∀ v, fderiv ℝ (S ∘ t) z v = ∑ j, J v j • B j z := by
    obtain ⟨ob,hob⟩ := hB z (h₅ z hz)
    have hnear : ∀ᶠ w in 𝓝 z, ∀ j, f w j = inner ℝ (B j w) (S (t w)) := by
      filter_upwards [continuous_norm.continuousAt.eventually_lt_const hz] with w hw
      exact (hread w hw.le).1
    obtain ⟨hbi,hjet⟩ := subbundle_coordinates_jet_at_zero K S hS t hsrc ht hti hdim
      B f hf z (fun j ↦ (hBs j).contDiffAt (isOpen_ball.mem_nhds (h₅ z hz)))
      ob hob hnear h0 (hreg _ h0)
    let J := (LinearEquiv.ofBijective (fderiv ℝ f z).toLinearMap hbi).toContinuousLinearEquiv
    exact ⟨J,((hf.differentiable (by simp)) z).hasFDerivAt,hjet⟩
  have htl : t l = x := hl
  have htr : t r = y := hr
  obtain ⟨JL,dL,hJL⟩ := jac l hl3 (htl.symm ▸ hx)
  obtain ⟨JR,dR,hJR⟩ := jac r hr3 (htr.symm ▸ hy)
  have hop' := opposite_normals_give_opposite_tube_jacobians b S N hb hS hi hN hnormal hunit
    t hsrc ht hti e B hBs hB (h₅ l hl3) (h₅ r hr3) JL JR hJL hJR
    (by rwa [htl,htr])
  obtain ⟨S',hs',hm,hzeros,hgerms,_⟩ := cancel_normal_pair_in_given_tube hn K S hS hmem hx hy
    t hsrc ht hti hl hr only B hBs hB f hf hread JL JR dL dR hop'
  exact ⟨S',hs',hm,hzeros,hgerms⟩

theorem normal_section_jet_of_eventuallyEq
    {n m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    {s t : M → E m} {x : M} (h : s =ᶠ[𝓝 x] t) :
    mvfderiv 𝓘(ℝ,E n) s x = mvfderiv 𝓘(ℝ,E n) t x := by
  apply ContinuousLinearMap.ext
  intro v
  exact congrArg (fun L : TangentSpace 𝓘(ℝ,E n) x →L[ℝ] TangentSpace 𝓘(ℝ,E m) (s x) ↦
    NormedSpace.fromTangentSpace (𝕜 := ℝ) (s x) (L v))
    (h.mfderiv_eq (I := 𝓘(ℝ,E n)) (I' := 𝓘(ℝ,E m)))

theorem stableNormalZeroDet_of_eventuallyEq
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    (b N : M → E (2*n+1)) {s t : M → E (2*n+1)} {x : M} (h : s =ᶠ[𝓝 x] t) :
    stableNormalZeroDet b s N x = stableNormalZeroDet b t N x := by
  simp only [stableNormalZeroDet,stableMaterialDerivative,normal_section_jet_of_eventuallyEq h]

end NormalPairSurgery

end CriticalEmbedding.Reference
