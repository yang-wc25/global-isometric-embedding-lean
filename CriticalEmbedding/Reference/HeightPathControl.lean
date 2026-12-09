import CriticalEmbedding.Reference.HeightStability
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# From differential control of a height to its intrinsic chord bound

The reference and convergence arguments at lines 327–336 and 3688–3715
measure a perturbation in the given tangent metric. We bound its variation
on each smooth path by the integral of its actual manifold derivative, then
take the infimum of lengths in the same metric.
-/

noncomputable section
open Set Filter Bundle Manifold MeasureTheory Topology
open scoped Bundle Manifold ContDiff ENNReal NNReal

namespace CriticalEmbedding.Reference

section Intrinsic

variable {n a : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _)]

attribute [local instance] Measure.Subtype.measureSpace

set_option backward.isDefEq.respectTransparency false in
/-- The Euclidean distance between the images of the endpoints is bounded by
the integral of the source speed times the uniform derivative bound. -/
theorem height_edist_le_path_integral {f : M → E a} (hf : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E a) 1 f) {C : ℝ≥0}
    (hD : ∀ x, ‖mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E a) f x‖ₑ ≤ C) {x y : M} (γ : Path x y)
    (hγ : ContMDiff (𝓡∂ 1) 𝓘(ℝ, E n) 1 γ) :
    edist (f x) (f y) ≤ C * ∫⁻ t, ‖mfderiv (𝓡∂ 1) 𝓘(ℝ, E n) γ t 1‖ₑ := by
  let δ : Path (f x) (f y) := γ.map hf.continuous
  have hδ : ContMDiff (𝓡∂ 1) 𝓘(ℝ, E a) 1 δ := hf.comp hγ
  calc
    edist (f x) (f y) = riemannianEDist 𝓘(ℝ, E a) (f x) (f y) :=
      IsRiemannianManifold.out _ _
    _ ≤ ∫⁻ t, ‖mfderiv (𝓡∂ 1) 𝓘(ℝ, E a) δ t 1‖ₑ := by
      rw [riemannianEDist]
      exact biInf_le _ hδ
    _ ≤ _ := by
      rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      apply lintegral_mono
      intro t
      change ‖mfderiv (𝓡∂ 1) 𝓘(ℝ, E a) (f ∘ γ) t 1‖ₑ ≤ _
      rw [mfderiv_comp t (hf.mdifferentiable one_ne_zero _) (hγ.mdifferentiable one_ne_zero _)]
      exact ((mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E a) f (γ t)).le_opENorm _).trans
        (mul_le_mul' (hD (γ t)) (le_refl ‖mfderiv (𝓡∂ 1) 𝓘(ℝ, E n) γ t 1‖ₑ))

/-- A strictly positive derivative budget gives a global extended-distance
bound, also across components at infinite intrinsic distance. -/
theorem height_edist_le_intrinsic_of_pos {f : M → E a} (hf : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E a) 1 f) {C : ℝ≥0}
    (hC : 0 < C) (hD : ∀ x, ‖mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E a) f x‖ₑ ≤ C) (x y : M) :
    edist (f x) (f y) ≤ C * riemannianEDist 𝓘(ℝ, E n) x y := by
  have hc : (C : ℝ≥0∞) ≠ 0 := by exact_mod_cast hC.ne'
  simp only [riemannianEDist, ENNReal.mul_iInf_of_ne hc ENNReal.coe_ne_top, le_iInf_iff]
  exact fun γ hγ => height_edist_le_path_integral hf hD γ hγ

/-- At finite intrinsic distance the same estimate includes a zero derivative
budget. In that case an existing smooth path identifies the endpoint values. -/
theorem height_edist_le_intrinsic_of_finite {f : M → E a} (hf : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E a) 1 f) {C : ℝ≥0}
    (hD : ∀ x, ‖mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E a) f x‖ₑ ≤ C) {x y : M}
    (hfinite : riemannianEDist 𝓘(ℝ, E n) x y ≠ ⊤) :
    edist (f x) (f y) ≤ C * riemannianEDist 𝓘(ℝ, E n) x y := by
  rcases eq_or_lt_of_le (show 0 ≤ C from zero_le) with hC | hC
  · subst C
    have hex := lt_top_iff_ne_top.mpr hfinite
    simp only [riemannianEDist, iInf_lt_iff] at hex
    obtain ⟨γ, hγ, _⟩ := hex
    simpa using height_edist_le_path_integral hf hD γ hγ
  · exact height_edist_le_intrinsic_of_pos hf hC hD x y

end Intrinsic

section Prescribed

variable {n a : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) (∞ : ℕ∞ω) M]

/-- On a connected component use the real intrinsic distance of the specified
metric `g`. The hypothesis is on the true Riemannian operator norm of `df`. -/
theorem height_norm_sub_le_intrinsic (g : Draft.Metric n M) {f : M → E a}
    (hf : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E a) 1 f) (C : ℝ≥0) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    (∀ x, ‖mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E a) f x‖ ≤ (C : ℝ)) →
      ∀ x y, y ∈ connectedComponent x →
        ‖f x - f y‖ ≤ (C : ℝ) * (riemannianEDist 𝓘(ℝ, E n) x y).toReal := by
  let I := 𝓘(ℝ, E n)
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (E n) (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : EMetricSpace M := .ofRiemannianMetric I M
  intro hD x y hxy
  have hfinite : riemannianEDist I x y ≠ ⊤ := by
    change edist x y ≠ ⊤
    have hc : IsClopen (Metric.eball x ⊤) := ⟨Metric.isClosed_eball_top, Metric.isOpen_eball⟩
    have hy := hc.connectedComponent_subset (Metric.mem_eball_self (by simp)) hxy
    simpa only [edist_comm y x] using (show edist y x < ⊤ from hy).ne
  have he (z : M) : ‖mfderiv I 𝓘(ℝ, E a) f z‖ₑ ≤ (C : ℝ≥0∞) := by
    exact ENNReal.coe_le_coe.mpr (show ‖mfderiv I 𝓘(ℝ, E a) f z‖₊ ≤ C from hD z)
  have h := height_edist_le_intrinsic_of_finite hf he hfinite
  simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, ← dist_edist, dist_eq_norm] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfinite) h

/-- Spend a derivative budget on the actual perturbation of a certified height
in exactly the distance of the given metric. -/
theorem heightMargins_add_of_mfderiv_bound (g : Draft.Metric n M) {b e : M → E a}
    (he : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E a) 1 e) (C : ℝ≥0) {cb db η : ℝ}
    (hL : (C : ℝ) < cb) (hη : 2 * η < db) (hval : ∀ x, ‖e x‖ ≤ η) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    let d := fun x y : M => (riemannianEDist 𝓘(ℝ, E n) x y).toReal
    (∀ x, ‖mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E a) e x‖ ≤ (C : ℝ)) →
      Draft.heightMargins b d cb db →
        Draft.heightMargins (fun x => b x + e x) d (cb - C) (db - 2 * η) := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro d hD hb
  exact heightMargins_add hb hL hη (height_norm_sub_le_intrinsic g he C hD) hval

/-- Use the derivative bounds of successive physical height increments.
The application only needs pointwise convergence of the full maps and the
summable value and derivative budgets. -/
theorem retained_height_of_converging_maps_of_mfderiv_bound
    (g : Draft.Metric n M) {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {P : ℕ → M → Y} {F : M → Y} (hF : Continuous F) (readout : Y → E a) (hreadout : Continuous readout)
    (hu : ∀ x, Tendsto (fun j => P j x) atTop (𝓝 (F x)))
    (lip : ℕ → ℝ≥0) {val : ℕ → ℝ} {cb db L η : ℝ}
    (hlipSum : HasSum (fun j => (lip j : ℝ)) L) (hvalSum : HasSum val η)
    (hL : L < cb) (hη : 2 * η < db)
    (hreg : ∀ j, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E a) 1 (fun x => readout (P (j+1) x) - readout (P j x)))
    (hval : ∀ j x, ‖readout (P (j+1) x) - readout (P j x)‖ ≤ val j) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    let d := fun x y : M => (riemannianEDist 𝓘(ℝ, E n) x y).toReal
    (∀ j x, ‖mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E a) (fun y => readout (P (j+1) y) - readout (P j y)) x‖ ≤
      (lip j : ℝ)) →
    Draft.heightMargins (fun x => readout (P 0 x)) d cb db →
      Draft.heightMargins (fun x => readout (F x)) d (cb-L) (db-2*η) ∧ IsClosedEmbedding F := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro d hD hb
  apply retained_height_of_converging_maps hF readout hreadout hu hb hlipSum hvalSum hL hη _ hval
  exact fun j => height_norm_sub_le_intrinsic g (hreg j) (lip j) (hD j)

end Prescribed

section AvoidFinite

open Metric Function

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]

/-- Every chart around a prescribed point contains a coordinate ball whose
complement of a finite set is path connected and dense in the ball. -/
private theorem punctured_chart_neighborhood (hn : 2 ≤ n)
    (S : Set M) (hS : S.Finite) (z : M) :
    ∃ U : Set M, IsOpen U ∧ z ∈ U ∧ IsPathConnected (U \ S) ∧
      U ⊆ closure (U \ S) := by
  classical
  let e := chartAt (E n) z
  have hz : z ∈ e.source := mem_chart_source _ _
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds (e.map_source hz))
  let b := OpenPartialHomeomorph.univBall (E := E n) (e z) r
  have hb : b.target ⊆ e.target := by
    simpa only [b, OpenPartialHomeomorph.univBall_target _ hr] using hball
  let c := b.trans e.symm
  have hfull (v : E n) : v ∈ c.source := by
    have hv : v ∈ b.source := by simp [b]
    exact ⟨hv,hb (b.map_source hv)⟩
  have hc0 : c 0 = z := by
    change e.symm (OpenPartialHomeomorph.univBall (e z) r 0) = z
    rw [OpenPartialHomeomorph.univBall_apply_zero, e.left_inv hz]
  have hfull' : c.source = univ := eq_univ_of_forall hfull
  have hc : Continuous c := continuousOn_univ.mp (hfull' ▸ c.continuousOn)
  have hci : Injective c := fun x y he ↦ c.injOn (hfull x) (hfull y) he
  let T := c ⁻¹' S
  have hT : T.Finite := hS.preimage hci.injOn
  have hdim : 1 < Module.rank ℝ (E n) := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast (show 1 < Module.finrank ℝ (E n) by rw [finrank_euclideanSpace_fin]; omega)
  letI : Nontrivial (E n) := (rank_pos_iff_nontrivial (R := ℝ)).mp (zero_lt_one.trans hdim)
  have him : c '' Tᶜ = c.target \ S := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨c.map_source (hfull v),hv⟩
    · rintro ⟨hx,hs⟩
      refine ⟨c.symm x,?_,c.right_inv hx⟩
      intro h
      change c (c.symm x) ∈ S at h
      exact hs (by rwa [c.right_inv hx] at h)
  refine ⟨c.target,c.open_target,hc0 ▸ c.map_source (hfull 0),?_,?_⟩
  · rw [← him]
    exact (hT.countable.isPathConnected_compl_of_one_lt_rank hdim).image hc
  · rw [← him]
    intro x hx
    apply image_closure_subset_closure_image hc
    exact ⟨c.symm x,(hT.countable.dense_compl ℝ) (c.symm x),c.right_inv hx⟩

/-- Given two points of the same component and a finite set of other
specified points, there is a path between the two that misses the entire set. -/
theorem joinedIn_compl_finite_of_mem_connectedComponent (hn : 2 ≤ n)
    (S : Set M) (hS : S.Finite) {x y : M} (hx : x ∉ S) (hy : y ∉ S)
    (hxy : y ∈ connectedComponent x) : JoinedIn Sᶜ x y := by
  classical
  let A : Set M := {z | JoinedIn Sᶜ x z}
  have hxA : x ∈ A := JoinedIn.refl hx
  have hnear (z : M) (hz : z ∈ closure A) :
      ∃ U : Set M, IsOpen U ∧ z ∈ U ∧ U ⊆ closure A ∧ U \ S ⊆ A := by
    obtain ⟨U,hU,hzU,hp,hd⟩ := punctured_chart_neighborhood hn S hS z
    obtain ⟨a,haU,ha⟩ := mem_closure_iff.mp hz U hU hzU
    have ha' : JoinedIn Sᶜ x a := ha
    have hu : U \ S ⊆ A := by
      intro w hw
      exact ha'.trans ((hp.joinedIn a ⟨haU,ha'.target_mem⟩ w hw).mono fun _ h ↦ h.2)
    exact ⟨U,hU,hzU,hd.trans (closure_mono hu),hu⟩
  have hcl : IsClopen (closure A) := by
    refine ⟨isClosed_closure,isOpen_iff_mem_nhds.mpr ?_⟩
    intro z hz
    obtain ⟨U,hU,hzU,hsub,_⟩ := hnear z hz
    exact mem_of_superset (hU.mem_nhds hzU) hsub
  have hyA := hcl.connectedComponent_subset (subset_closure hxA) hxy
  obtain ⟨U,_,hyU,_,hsub⟩ := hnear y hyA
  exact hsub ⟨hyU,hy⟩

/-- The endpoints lie in one smooth chart with full Euclidean coordinate
domain, whose entire image avoids the prescribed set. -/
def commonAvoidingChart (S : Set M) (x y : M) : Prop :=
  ∃ c : OpenPartialHomeomorph (E n) M, c.source = univ ∧ c.target ⊆ Sᶜ ∧
    x ∈ c.target ∧ y ∈ c.target ∧
    ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ c ∧
    ContMDiffOn 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ c.symm c.target

private theorem eventually_commonAvoidingChart [IsManifold 𝓘(ℝ, E n) ∞ M]
    (S : Set M) (ho : IsOpen Sᶜ) (z : M) (hzS : z ∉ S) :
    ∀ᶠ y in 𝓝 z, commonAvoidingChart (n := n) S z y := by
  let e := chartAt (E n) z
  have hz : z ∈ e.source := mem_chart_source _ _
  have hopen : IsOpen (e.target ∩ e.symm ⁻¹' Sᶜ) :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target ho
  have hez : e z ∈ e.target ∩ e.symm ⁻¹' Sᶜ := ⟨e.map_source hz,by
    change e.symm (e z) ∉ S
    rwa [e.left_inv hz]⟩
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hez)
  let b := OpenPartialHomeomorph.univBall (E := E n) (e z) r
  have hb (v : E n) : b v ∈ ball (e z) r := by
    rw [← OpenPartialHomeomorph.univBall_target (e z) hr]
    exact b.map_source (by simp [b])
  let c := b.trans e.symm
  have hfull (v : E n) : v ∈ c.source := ⟨by simp [b],(hball (hb v)).1⟩
  have hc0 : c 0 = z := by
    change e.symm (OpenPartialHomeomorph.univBall (e z) r 0) = z
    rw [OpenPartialHomeomorph.univBall_apply_zero, e.left_inv hz]
  have htt (w : M) (hw : w ∈ c.target) : w ∉ S := by
    have h := (hball (hb (c.symm w))).2
    change c (c.symm w) ∉ S at h
    rwa [c.right_inv hw] at h
  have hsm : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ c := by
    intro v
    have hbsm : ContDiff ℝ ∞ b := OpenPartialHomeomorph.contDiff_univBall
    exact ((contMDiffOn_chart_symm (I := 𝓘(ℝ, E n)) (x := z)).contMDiffAt
      (e.open_target.mem_nhds (hball (hb v)).1)).comp v (hbsm.contMDiff v)
  have hinv : ContMDiffOn 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ c.symm c.target := by
    intro w hw
    have h1 : w ∈ e.source := hw.1
    have h2 : e w ∈ ball (e z) r := by
      rw [← OpenPartialHomeomorph.univBall_target (e z) hr]
      exact hw.2
    have hbs : ContDiffOn ℝ ∞ b.symm (ball (e z) r) :=
      OpenPartialHomeomorph.contDiffOn_univBall_symm
    exact (((hbs.contDiffAt (isOpen_ball.mem_nhds h2)).contMDiffAt).comp w
      ((contMDiffOn_chart (I := 𝓘(ℝ, E n)) (x := z)).contMDiffAt
        (e.open_source.mem_nhds h1))).contMDiffWithinAt
  have hzV : z ∈ c.target := hc0 ▸ c.map_source (hfull 0)
  filter_upwards [c.open_target.mem_nhds hzV] with w hw
  exact ⟨c,eq_univ_of_forall hfull,fun _ ht ↦ htt _ ht,hzV,hw,hsm,hinv⟩

/-- A genuine finite chain of obstacle-free smooth coordinate balls joins
the two specified points. Each successive pair lies in a single ball. -/
theorem finite_avoiding_chart_chain_of_mem_connectedComponent
    [T2Space M] [IsManifold 𝓘(ℝ, E n) ∞ M] (hn : 2 ≤ n)
    (S : Set M) (hS : S.Finite) {x y : M} (hx : x ∉ S) (hy : y ∉ S)
    (hxy : y ∈ connectedComponent x) :
    Relation.ReflTransGen (commonAvoidingChart (n := n) S) x y := by
  let edge := commonAvoidingChart (n := n) S
  let A : Set ↥(Sᶜ) := {w | Relation.ReflTransGen edge x w.val}
  have symmEdge {a b : M} (h : edge a b) : edge b a := by
    obtain ⟨c,hf,hc,ha,hb,hs,hi⟩ := h
    exact ⟨c,hf,hc,hb,ha,hs,hi⟩
  have hloc (w : ↥(Sᶜ)) : ∀ᶠ v : ↥(Sᶜ) in 𝓝 w, edge w.val v.val :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds
      (eventually_commonAvoidingChart (n := n) S hS.isClosed.isOpen_compl w.val w.property)
  have hcl : IsClopen A := by
    constructor
    · apply isOpen_compl_iff.mp
      refine isOpen_iff_mem_nhds.mpr ?_
      intro w hw
      filter_upwards [hloc w] with v h
      exact fun hav ↦ hw (Relation.ReflTransGen.tail hav (symmEdge h))
    · refine isOpen_iff_mem_nhds.mpr ?_
      intro w hw
      filter_upwards [hloc w] with v h
      exact Relation.ReflTransGen.tail hw h
  have j := (joinedIn_compl_finite_of_mem_connectedComponent hn S hS hx hy hxy).joined_subtype
  exact hcl.connectedComponent_subset (x := (⟨x,hx⟩ : ↥(Sᶜ))) Relation.ReflTransGen.refl
    (pathComponent_subset_component _ j)

/-- Straighten the segment joining two distinct points in one member of the
chain. Its entire product neighborhood is smooth in both directions and
avoids the prescribed set. The two endpoints have parameters zero and one
on the central axis, and the transverse factor has dimension `n - 1`. -/
theorem exists_smooth_tube_of_commonAvoidingChart
    {S : Set M} {x y : M} (hxy : x ≠ y) (h : commonAvoidingChart (n := n) S x y) :
    ∃ (W : Submodule ℝ (E n)) (tube : OpenPartialHomeomorph (ℝ × W) M),
      Module.finrank ℝ W + 1 = n ∧ tube.source = univ ∧ tube.target ⊆ Sᶜ ∧
      tube (0,0) = x ∧ tube (1,0) = y ∧
      ContMDiff 𝓘(ℝ, ℝ × W) 𝓘(ℝ, E n) ∞ tube ∧
      ContMDiffOn 𝓘(ℝ, E n) 𝓘(ℝ, ℝ × W) ∞ tube.symm tube.target := by
  classical
  obtain ⟨c,hfull,havoid,hx,hy,hc,hci⟩ := h
  let a := c.symm x
  let v := c.symm y - a
  have hv : v ≠ 0 := fun hz ↦ hxy ((c.symm.injOn hy hx (sub_eq_zero.mp hz)).symm)
  obtain ⟨φ,hφ⟩ := SeparatingDual.exists_eq_one (R := ℝ) hv
  let W := φ.ker
  let L : (ℝ × W) →L[ℝ] E n :=
    (ContinuousLinearMap.fst ℝ ℝ W).smulRight v +
      W.subtypeL.comp (ContinuousLinearMap.snd ℝ ℝ W)
  have hφL (z : ℝ × W) : φ (L z) = z.1 := by
    change φ (z.1 • v + z.2.val) = _
    have hzero : φ z.2.val = 0 := z.2.property
    rw [map_add,map_smul,hφ,hzero,add_zero]
    simp
  have hbi : Injective L := by
    rintro ⟨t,w⟩ ⟨s,w'⟩ he
    have hts : t = s :=
      (hφL (t,w)).symm.trans ((congrArg φ he).trans (hφL (s,w')))
    subst s
    have hww : w = w' := Subtype.ext (add_left_cancel
      (show t • v + w.val = t • v + w'.val from he))
    exact congrArg (Prod.mk t) hww
  have hbs : Surjective L := by
    intro u
    have hker : u - φ u • v ∈ W := by
      change φ (u - φ u • v) = 0
      simp [map_sub,map_smul,hφ]
    refine ⟨(φ u,⟨_,hker⟩),?_⟩
    change φ u • v + (u - φ u • v) = u
    abel
  let l : (ℝ × W) ≃L[ℝ] E n :=
    (LinearEquiv.ofBijective L.toLinearMap ⟨hbi,hbs⟩).toContinuousLinearEquiv
  let t := l.toHomeomorph.trans (Homeomorph.addLeft a)
  let tube := t.toOpenPartialHomeomorph.trans c
  have hsrc : tube.source = univ := by
    change (t.toOpenPartialHomeomorph.trans c).source = univ
    rw [OpenPartialHomeomorph.trans_source,hfull]
    simp
  have htgt : tube.target = c.target := by
    change (t.toOpenPartialHomeomorph.trans c).target = c.target
    rw [OpenPartialHomeomorph.trans_target]
    simp
  have hdim := l.toLinearEquiv.finrank_eq
  have hdim' : 1 + Module.finrank ℝ W = n := by simpa [Module.finrank_prod] using hdim
  refine ⟨W,tube,by omega,hsrc,by rwa [htgt],?_,?_,?_,?_⟩
  · change c (a + L 0) = x
    rw [map_zero,add_zero]
    exact c.right_inv hx
  · change c (a + ((1 : ℝ) • v + (0 : E n))) = y
    have he : a + v = c.symm y := by dsimp [v]; abel
    rw [one_smul,add_zero,he,c.right_inv hy]
  · exact hc.comp (contMDiff_const.add l.toContinuousLinearMap.contMDiff)
  · rw [htgt]
    exact (l.symm.toContinuousLinearMap.contMDiff.comp (contMDiff_const.add contMDiff_id)).comp_contMDiffOn hci

/-- A small translation at a prescribed point extends to a diffeomorphism
which equals the identity off a compact set. The derivative remains injective
because the perturbation has Lipschitz constant strictly below one. -/
private theorem eventually_euclidean_compact_move (a : E n) :
    ∀ᶠ b in 𝓝 a, ∃ d : E n ≃ₘ^∞⟮𝓘(ℝ,E n),𝓘(ℝ,E n)⟯ E n,
      d a = b ∧ ∃ K : Set (E n), IsCompact K ∧ ∀ z ∉ K, d z = z := by
  classical
  let η : ContDiffBump a := ⟨1,2,by norm_num,by norm_num⟩
  have hη : ContDiff ℝ ∞ η := η.contDiff
  obtain ⟨C,hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport η.hasCompactSupport hη (by simp)
  have hnear : ∀ᶠ b in 𝓝 a, C * ‖b - a‖₊ < 1 := by
    apply (isOpen_lt (continuous_const.mul ((continuous_id.sub continuous_const).nnnorm))
      continuous_const).mem_nhds
    simp
  filter_upwards [hnear] with b hb
  let w := b - a
  let k : ℝ≥0 := C * ‖w‖₊
  let g := fun z : E n ↦ η z • w
  let f := fun z : E n ↦ z + g z
  have hgl : LipschitzWith k g := by
    rw [lipschitzWith_iff_norm_sub_le]
    intro x y
    change ‖η x • w - η y • w‖ ≤ ((C : ℝ) * ‖w‖) * ‖x - y‖
    rw [← sub_smul,norm_smul]
    calc
      ‖η x - η y‖ * ‖w‖ ≤ ((C : ℝ) * ‖x - y‖) * ‖w‖ :=
        mul_le_mul_of_nonneg_right ((lipschitzWith_iff_norm_sub_le.mp hC) x y) (norm_nonneg _)
      _ = _ := by ring
  let l := ContinuousLinearEquiv.refl ℝ (E n)
  have hap : ApproximatesLinearOn f (l : E n →L[ℝ] E n) univ k := by
    intro x _ y _
    change ‖f x - f y - l (x - y)‖ ≤ (k : ℝ) * ‖x - y‖
    have he : f x - f y - l (x - y) = g x - g y := by change (x + g x) - (y + g y) - (x - y) = _; abel
    rw [he]
    exact (lipschitzWith_iff_norm_sub_le.mp hgl) x y
  have hk : k < 1 := hb
  have hthreshold : Subsingleton (E n) ∨ k < ‖(l.symm : E n →L[ℝ] E n)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial (E n) with hs | hn
    · exact Or.inl hs
    · letI := hn
      right
      change k < ‖ContinuousLinearMap.id ℝ (E n)‖₊⁻¹
      simpa using hk
  let h := ApproximatesLinearOn.toHomeomorph (f' := l) f hap hthreshold
  have hgs : ContDiff ℝ ∞ g := hη.smul contDiff_const
  have hfs : ContDiff ℝ ∞ f := contDiff_id.add hgs
  let Df := fun z ↦ ContinuousLinearMap.id ℝ (E n) + fderiv ℝ g z
  have hd (z : E n) : HasFDerivAt f (Df z) z :=
    (hasFDerivAt_id z).add ((hgs.differentiable (by simp)) z).hasFDerivAt
  have hi (z : E n) : Injective (Df z) := by
    apply (Df z).toLinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro v hv
    by_contra hv0
    have he : (fderiv ℝ g z) v = -v := by
      change v + (fderiv ℝ g z) v = 0 at hv
      calc
        (fderiv ℝ g z) v = -v + (v + (fderiv ℝ g z) v) := by abel
        _ = -v := by rw [hv,add_zero]
    have hbd := (fderiv ℝ g z).le_opNorm v
    rw [he,norm_neg] at hbd
    have hk' : (k : ℝ) < 1 := by exact_mod_cast hk
    have hder := norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (x₀ := z) hgl
    have hpos := norm_pos_iff.mpr hv0
    nlinarith [mul_le_mul_of_nonneg_right hder hpos.le]
  let e := fun z ↦ (LinearEquiv.ofInjectiveEndo (Df z).toLinearMap (hi z)).toContinuousLinearEquiv
  have hhs : ContDiff ℝ ∞ (h.symm : E n → E n) :=
    h.contDiff_symm (f₀' := e) (fun z ↦ hd z) hfs
  let d : E n ≃ₘ^∞⟮𝓘(ℝ,E n),𝓘(ℝ,E n)⟯ E n :=
    { toEquiv := h.toEquiv, contMDiff_toFun := hfs.contMDiff, contMDiff_invFun := hhs.contMDiff }
  refine ⟨d,?_,closedBall a η.rOut,isCompact_closedBall _ _,?_⟩
  · change a + η a • (b - a) = b
    rw [η.one_of_mem_closedBall (mem_closedBall_self η.rIn_pos.le),one_smul]
    abel
  · intro z hz
    change z + η z • w = z
    rw [η.zero_of_le_dist (lt_of_not_ge (show ¬ dist z a ≤ η.rOut from hz)).le,
      zero_smul,add_zero]

/-- Transfer a compactly supported coordinate diffeomorphism across a full
chart and extend by the identity across the complement of the chart. -/
private theorem lift_compact_coordinate_move [T2Space M]
    (c : OpenPartialHomeomorph (E n) M) (hfull : c.source = univ)
    (hc : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E n) ∞ c)
    (hci : ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,E n) ∞ c.symm c.target)
    (d : E n ≃ₘ^∞⟮𝓘(ℝ,E n),𝓘(ℝ,E n)⟯ E n) (K : Set (E n))
    (hK : IsCompact K) (hd : ∀ z ∉ K, d z = z) :
    ∃ D : M ≃ₘ^∞⟮𝓘(ℝ,E n),𝓘(ℝ,E n)⟯ M,
      (∀ z ∈ c.target, D z = c (d (c.symm z))) ∧ (∀ z ∉ c.target, D z = z) := by
  classical
  let extend := fun (e : E n ≃ₘ^∞⟮𝓘(ℝ,E n),𝓘(ℝ,E n)⟯ E n) (z : M) ↦
    if z ∈ c.target then c (e (c.symm z)) else z
  have hsrc (v : E n) : v ∈ c.source := hfull.symm ▸ mem_univ v
  have hinv (e : E n ≃ₘ^∞⟮𝓘(ℝ,E n),𝓘(ℝ,E n)⟯ E n) (z : M) :
      extend e.symm (extend e z) = z := by
    by_cases hz : z ∈ c.target
    · simp only [extend,if_pos hz,if_pos (c.map_source (hsrc _)),
        c.left_inv (hsrc _),Diffeomorph.symm_apply_apply,c.right_inv hz]
    · simp [extend,hz]
  have hsm (e : E n ≃ₘ^∞⟮𝓘(ℝ,E n),𝓘(ℝ,E n)⟯ E n) (he : ∀ z ∉ K, e z = z) :
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E n) ∞ (extend e) := by
    intro z
    by_cases hz : z ∈ c.target
    · apply ((hc.comp e.contMDiff).contMDiffAt.comp z (hci.contMDiffAt (c.open_target.mem_nhds hz))).congr_of_eventuallyEq
      filter_upwards [c.open_target.mem_nhds hz] with q hq
      simp [extend,hq]
    · have hclosed : IsClosed (c '' K) := (hK.image hc.continuous).isClosed
      have hzc : z ∈ (c '' K)ᶜ := fun ⟨v,_,hv⟩ ↦ hz (hv ▸ c.map_source (hsrc v))
      apply contMDiffAt_id.congr_of_eventuallyEq
      filter_upwards [hclosed.isOpen_compl.mem_nhds hzc] with q hq
      by_cases hqt : q ∈ c.target
      · have hqK : c.symm q ∉ K := fun h ↦ hq ⟨_,h,c.right_inv hqt⟩
        simp [extend,hqt,he _ hqK,c.right_inv hqt]
      · simp [extend,hqt]
  have hdi (z : E n) (hz : z ∉ K) : d.symm z = z := by
    exact (congrArg d.symm (hd z hz).symm).trans (d.symm_apply_apply z)
  let D : M ≃ₘ^∞⟮𝓘(ℝ,E n),𝓘(ℝ,E n)⟯ M :=
    { toFun := extend d, invFun := extend d.symm
      left_inv := hinv d, right_inv := hinv d.symm
      contMDiff_toFun := hsm d hd, contMDiff_invFun := hsm d.symm hdi }
  exact ⟨D, fun z hz ↦ if_pos hz,fun z hz ↦ if_neg hz⟩

private theorem eventually_diffeomorph_moving_point [T2Space M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    (S : Set M) (hS : IsClosed S) (x : M) (hx : x ∉ S) :
    ∀ᶠ y in 𝓝 x, ∃ d : M ≃ₘ^∞⟮𝓘(ℝ,E n),𝓘(ℝ,E n)⟯ M, d x = y ∧ ∀ z ∈ S, d z = z := by
  obtain ⟨c,hfull,havoid,hxt,_,hc,hci⟩ :=
    (eventually_commonAvoidingChart (n := n) S hS.isOpen_compl x hx).self_of_nhds
  have hloc := (hci.contMDiffAt (c.open_target.mem_nhds hxt)).continuousAt.preimage_mem_nhds
    (eventually_euclidean_compact_move (c.symm x))
  filter_upwards [hloc,c.open_target.mem_nhds hxt] with y hy hyt
  obtain ⟨d,hmove,K,hK,hfix⟩ := hy
  obtain ⟨D,hin,hout⟩ := lift_compact_coordinate_move c hfull hc hci d K hK hfix
  refine ⟨D,?_,fun z hz ↦ hout z (fun h ↦ havoid h hz)⟩
  rw [hin x hxt,hmove,c.right_inv hyt]

/-- A global diffeomorphism moves a prescribed point to another point of
its connected component while fixing all the finite obstacles pointwise. -/
theorem exists_diffeomorph_moving_point_fixing_finite [T2Space M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    (hn : 2 ≤ n) (S : Set M) (hS : S.Finite) {x y : M}
    (hx : x ∉ S) (hy : y ∉ S) (hxy : y ∈ connectedComponent x) :
    ∃ d : M ≃ₘ^∞⟮𝓘(ℝ,E n),𝓘(ℝ,E n)⟯ M, d x = y ∧ ∀ z ∈ S, d z = z := by
  classical
  let A : Set ↥(Sᶜ) := {q | ∃ d : M ≃ₘ^∞⟮𝓘(ℝ,E n),𝓘(ℝ,E n)⟯ M,
    d x = q.val ∧ ∀ z ∈ S, d z = z}
  have hloc (q : ↥(Sᶜ)) :
      ∀ᶠ p : ↥(Sᶜ) in 𝓝 q, ∃ d : M ≃ₘ^∞⟮𝓘(ℝ,E n),𝓘(ℝ,E n)⟯ M,
        d q.val = p.val ∧ ∀ z ∈ S, d z = z :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds
      (eventually_diffeomorph_moving_point S hS.isClosed q.val q.property)
  have hcl : IsClopen A := by
    constructor
    · apply isOpen_compl_iff.mp
      refine isOpen_iff_mem_nhds.mpr ?_
      intro q hq
      filter_upwards [hloc q] with p hp
      obtain ⟨d,hm,hf⟩ := hp
      rintro ⟨e,he,hg⟩
      apply hq
      refine ⟨e.trans d.symm,?_,?_⟩
      · change d.symm (e x) = q.val
        rw [he,← hm,d.symm_apply_apply]
      · intro z hz
        change d.symm (e z) = z
        rw [hg z hz]
        exact (congrArg d.symm (hf z hz).symm).trans (d.symm_apply_apply z)
    · refine isOpen_iff_mem_nhds.mpr ?_
      intro q hq
      obtain ⟨e,he,hg⟩ := hq
      filter_upwards [hloc q] with p hp
      obtain ⟨d,hm,hf⟩ := hp
      refine ⟨e.trans d,?_,?_⟩
      · change d (e x) = p.val
        rwa [he]
      · intro z hz
        change d (e z) = z
        rw [hg z hz,hf z hz]
  have hxA : (⟨x,hx⟩ : ↥(Sᶜ)) ∈ A := ⟨Diffeomorph.refl _ _ _,rfl,fun _ _ ↦ rfl⟩
  have j := (joinedIn_compl_finite_of_mem_connectedComponent hn S hS hx hy hxy).joined_subtype
  exact hcl.connectedComponent_subset hxA (pathComponent_subset_component _ j)

/-- Two distinct points of one component lie in a single smooth chart
containing both points and avoiding the finite forbidden set everywhere. -/
theorem commonAvoidingChart_of_mem_connectedComponent [T2Space M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    (hn : 2 ≤ n) (S : Set M) (hS : S.Finite) {x y : M}
    (hx : x ∉ S) (hy : y ∉ S) (hne : x ≠ y) (hxy : y ∈ connectedComponent x) :
    commonAvoidingChart (n := n) S x y := by
  classical
  obtain ⟨c,hfull,havoid,hxt,_,hc,hci⟩ :=
    (eventually_commonAvoidingChart (n := n) S hS.isClosed.isOpen_compl x hx).self_of_nhds
  have hd : 0 < Module.finrank ℝ (E n) := by simpa using (show 0 < n by omega)
  letI : Nontrivial (E n) := Module.finrank_pos_iff.mp hd
  obtain ⟨a,ha⟩ := exists_ne (c.symm x)
  let q := c a
  have hqa : a ∈ c.source := hfull.symm ▸ mem_univ _
  have hqt : q ∈ c.target := c.map_source hqa
  have hqx : q ≠ x := by
    intro he
    apply ha
    rw [← he,c.left_inv hqa]
  have hj : Joined x q := by
    rw [← c.right_inv hxt]
    exact (PathConnectedSpace.joined (c.symm x) a).map hc.continuous
  have hqcomp : q ∈ connectedComponent x := pathComponent_subset_component _ hj
  obtain ⟨d,hm,hfix⟩ := exists_diffeomorph_moving_point_fixing_finite hn (insert x S) (hS.insert x)
    (show q ∉ insert x S from fun h ↦ (mem_insert_iff.mp h).elim hqx (havoid hqt))
    (show y ∉ insert x S from fun h ↦ (mem_insert_iff.mp h).elim hne.symm hy)
    (show y ∈ connectedComponent q by rwa [← connectedComponent_eq hqcomp])
  let t := c.trans d.toHomeomorph.toOpenPartialHomeomorph
  have hsrc : t.source = univ := by simp [t,OpenPartialHomeomorph.trans_source,hfull]
  have ht (z : M) : z ∈ t.target ↔ d.symm z ∈ c.target := by
    change (z ∈ univ ∧ d.symm z ∈ c.target) ↔ _
    simp
  have hfi (z : M) (hz : z ∈ insert x S) : d.symm z = z := by
    exact (congrArg d.symm (hfix z hz).symm).trans (d.symm_apply_apply z)
  refine ⟨t,hsrc,?_,?_,?_,d.contMDiff.comp hc,?_⟩
  · intro z hz hzS
    have h := (ht z).mp hz
    rw [hfi z (mem_insert_of_mem x hzS)] at h
    exact havoid h hzS
  · apply (ht x).mpr
    rwa [hfi x (mem_insert x S)]
  · apply (ht y).mpr
    rwa [← hm,d.symm_apply_apply]
  · exact hci.comp d.symm.contMDiff.contMDiffOn (fun z hz ↦ (ht z).mp hz)

/-- A smooth tube through the two actual prescribed points of one component.
The central axis runs from the first point at zero to the second at one.
The entire tube misses all the other points in the prescribed finite set. -/
theorem exists_smooth_tube_avoiding_finite_of_mem_connectedComponent
    [T2Space M] [IsManifold 𝓘(ℝ,E n) ∞ M] (hn : 2 ≤ n) (S : Set M) (hS : S.Finite)
    {x y : M} (hx : x ∉ S) (hy : y ∉ S) (hne : x ≠ y) (hxy : y ∈ connectedComponent x) :
    ∃ (W : Submodule ℝ (E n)) (tube : OpenPartialHomeomorph (ℝ × W) M),
      Module.finrank ℝ W + 1 = n ∧ tube.source = univ ∧ tube.target ⊆ Sᶜ ∧
      tube (0,0) = x ∧ tube (1,0) = y ∧
      ContMDiff 𝓘(ℝ,ℝ × W) 𝓘(ℝ,E n) ∞ tube ∧
      ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,ℝ × W) ∞ tube.symm tube.target :=
  exists_smooth_tube_of_commonAvoidingChart hne
    (commonAvoidingChart_of_mem_connectedComponent hn S hS hx hy hne hxy)

/-- Coordinates of the cancellation disk, with the two actual marked points
at the centers of its left and right half disks. -/
theorem exists_centered_smooth_tube_avoiding_finite
    [T2Space M] [IsManifold 𝓘(ℝ,E n) ∞ M] (hn : 2 ≤ n) (S : Set M) (hS : S.Finite)
    {x y : M} (hx : x ∉ S) (hy : y ∉ S) (hne : x ≠ y) (hxy : y ∈ connectedComponent x) :
    ∃ tube : OpenPartialHomeomorph (ℝ × E (n-1)) M,
      tube.source = univ ∧ tube.target ⊆ Sᶜ ∧
      tube ((-1/2:ℝ),0) = x ∧ tube ((1/2:ℝ),0) = y ∧
      ContMDiff 𝓘(ℝ,ℝ × E (n-1)) 𝓘(ℝ,E n) ∞ tube ∧
      ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,ℝ × E (n-1)) ∞ tube.symm tube.target := by
  obtain ⟨W,t,hd,hfull,ha,h₀,h₁,ht,hti⟩ :=
    exists_smooth_tube_avoiding_finite_of_mem_connectedComponent hn S hS hx hy hne hxy
  let e : E (n-1) ≃L[ℝ] W := ContinuousLinearEquiv.ofFinrankEq (by
    rw [finrank_euclideanSpace_fin]
    omega)
  let L := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr e
  let h := L.toHomeomorph.trans (Homeomorph.addLeft ((1/2:ℝ), (0:W)))
  let tube := h.toOpenPartialHomeomorph.trans t
  have hsrc : tube.source = univ := by
    rw [show tube.source = h.toOpenPartialHomeomorph.source ∩ h ⁻¹' t.source from rfl,hfull]
    simp
  have htgt : tube.target = t.target := by
    rw [show tube.target = t.target ∩ t.symm ⁻¹' h.toOpenPartialHomeomorph.target from rfl]
    simp
  refine ⟨tube,hsrc,by rwa [htgt],?_,?_,?_,?_⟩
  · change t ((1/2:ℝ) + (-1/2), (0:W) + e 0) = x
    rw [show (1/2:ℝ) + (-1/2) = 0 by norm_num,map_zero,add_zero]
    exact h₀
  · change t ((1/2:ℝ) + 1/2, (0:W) + e 0) = y
    norm_num
    exact h₁
  · exact ht.comp (contMDiff_const.add L.toContinuousLinearMap.contMDiff)
  · rw [htgt]
    exact (L.symm.toContinuousLinearMap.contMDiff.comp (contMDiff_const.add contMDiff_id)).comp_contMDiffOn hti

end AvoidFinite

end CriticalEmbedding.Reference
