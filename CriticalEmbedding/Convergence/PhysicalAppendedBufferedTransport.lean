import CriticalEmbedding.Convergence.PhysicalAppendedBufferedCenter

/-! Freeze the cross-owner chart at the nominated station center.  The
observer-to-first arrow is still taken at the physical observation point.
All estimates are on the original common chart windows, never on an
enlarged noncompact chart or on the whole manifold. -/
noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology NNReal
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Endpoint Installation Correction.Phase1 Correction.IntegerCarriers
open Convergence Convergence.Smoothing Convergence.FreshRegister MeasureTheory
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 8000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M L : Type*} [Fintype L] [DecidableEq L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Site" => MixedPhysicalSite Key L n M
local notation "Weight" => MixedPhysicalWeight Key n M
local notation "Row" => Key →₀ ℤ
open Metric
open CriticalEmbedding.NewBatch09

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private theorem buffered_chart_inverse
    (ob own : OpenPartialHomeomorph M Model)
    (hb : ob ∈ IsManifold.maximalAtlas IM ∞ M) (ho : own ∈ IsManifold.maximalAtlas IM ∞ M)
    (z : Model) (hz : z ∈ ob.target) (hx : ob.symm z ∈ own.source) :
    let f : Model → Model := (own : M → Model) ∘ (ob.symm : Model → M)
    let g : Model → Model := (ob : M → Model) ∘ (own.symm : Model → M)
    (fderiv ℝ f z).comp (fderiv ℝ g (f z)) = ContinuousLinearMap.id ℝ Model := by
  intro f g
  let U := ob.target ∩ (ob.symm : Model → M) ⁻¹' own.source
  let V := own.target ∩ (own.symm : Model → M) ⁻¹' ob.source
  have hU : IsOpen U := ob.isOpen_inter_preimage_symm own.open_source
  have hV : IsOpen V := own.isOpen_inter_preimage_symm ob.open_source
  have inside : f z ∈ V := by
    refine ⟨own.map_source hx,?_⟩
    change own.symm (own (ob.symm z)) ∈ ob.source
    rw [own.left_inv hx]
    exact ob.map_target hz
  have gf : g (f z) = z := by
    change ob (own.symm (own (ob.symm z))) = z
    rw [own.left_inv hx,ob.right_inv hz]
  have smoothF : ContDiffOn ℝ ∞ f U := maximalTransition_contDiffOn ho hb
  have smoothG : ContDiffOn ℝ ∞ g V := maximalTransition_contDiffOn hb ho
  have df := (smoothF.contDiffAt (hU.mem_nhds (show z ∈ U from ⟨hz,hx⟩))).differentiableAt (by simp)
  have dg := (smoothG.contDiffAt (hV.mem_nhds inside)).differentiableAt (by simp)
  have pair : f ∘ g =ᶠ[𝓝 (f z)] id := by
    filter_upwards [hV.mem_nhds inside] with b h
    change own (ob.symm (ob (own.symm b))) = b
    rw [ob.left_inv h.2,own.right_inv h.1]
  have chain := fderiv_comp (f z) (show DifferentiableAt ℝ f (g (f z)) by simpa only [gf] using df) dg
  rw [gf] at chain
  exact chain.symm.trans (pair.fderiv_eq.trans (by simp only [fderiv_id]))

private theorem buffered_dual_iso (J K : Model →L[ℝ] Model)
    (right : J.comp K = ContinuousLinearMap.id ℝ Model)
    (left : K.comp J = ContinuousLinearMap.id ℝ Model)
    (B : ℝ) (hp : 0 ≤ B) (fj : ‖J‖ ≤ B) (fk : ‖K‖ ≤ B) :
    ∃ E₀ : StrongDual ℝ Model ≃L[ℝ] StrongDual ℝ Model,
      (∀ u, E₀ u = u.comp J) ∧ (∀ u, E₀.symm u = u.comp K) ∧
      ‖E₀.toContinuousLinearMap‖ ≤ B ∧ ‖E₀.symm.toContinuousLinearMap‖ ≤ B := by
  have r (x : Model) : J (K x) = x := congrArg (fun f : Model →L[ℝ] Model => f x) right
  have l (x : Model) : K (J x) = x := congrArg (fun f : Model →L[ℝ] Model => f x) left
  let E₀ : StrongDual ℝ Model ≃L[ℝ] StrongDual ℝ Model :=
    { toFun := fun u => u.comp J
      invFun := fun u => u.comp K
      left_inv := fun u => by ext x; change u (J (K x)) = u x; rw [r]
      right_inv := fun u => by ext x; change u (K (J x)) = u x; rw [l]
      map_add' := by intro u v; ext x; rfl
      map_smul' := by intro a u; ext x; rfl
      continuous_toFun := continuous_id.clm_comp continuous_const
      continuous_invFun := continuous_id.clm_comp continuous_const }
  refine ⟨E₀,fun u => rfl,fun u => rfl,?_,?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ hp
    intro u
    exact (ContinuousLinearMap.opNorm_comp_le u J).trans
      ((mul_le_mul_of_nonneg_left fj (norm_nonneg u)).trans_eq (mul_comm _ _))
  · apply ContinuousLinearMap.opNorm_le_bound _ hp
    intro u
    exact (ContinuousLinearMap.opNorm_comp_le u K).trans
      ((mul_le_mul_of_nonneg_left fk (norm_nonneg u)).trans_eq (mul_comm _ _))

/-- The chart comparison accepts two different support widths.  Only the
first center moves; its entire segment is paid in both source rooms. -/
theorem buffered_chart_price (atlas : BufferedScalarAtlas L n M) (window : L → Set M)
    (closed : ∀ i, IsClosed (window i)) (inside : ∀ i, window i ⊆ (atlas.chart i).source) :
    ∃ δ A B : ℝ, 0 < δ ∧ 1 ≤ A ∧ 1 ≤ B ∧
      ∀ (c : L → Model) (s : Pos), (s:ℝ) ≤ 1 →
      ∀ o i j : L,
      let ob := atlas.nativeCharts c s o
      let first := atlas.nativeCharts c s i
      let other := atlas.nativeCharts c s j
      ∀ z ∈ atlas.observationSet c s o, z ∈ ob.target →
      let p := ob.symm z
      let x := first p
      let y := other p
      p ∈ window i → p ∈ window j →
      ∀ (center : Model) (R : ℝ), dist x center ≤ R → (s:ℝ)*R ≤ δ →
      (∀ q ∈ closedBall x R, q ∈ first.target ∧ first.symm q ∈ window i) →
      (∀ q ∈ closedBall y (A*R), other.symm q ∈ window j) →
      let a := (first : M → Model) ∘ (ob.symm : Model → M)
      let b := (other : M → Model) ∘ (ob.symm : Model → M)
      let g := (other : M → Model) ∘ (first.symm : Model → M)
      let inv := (first : M → Model) ∘ (other.symm : Model → M)
      let back := (ob : M → Model) ∘ (first.symm : Model → M)
      let A₁ := fderiv ℝ a z
      let K₁ := fderiv ℝ back x
      let J := fderiv ℝ g center
      let K₂ := fderiv ℝ inv (g center)
      let direct := fderiv ℝ b z
      A₁.comp K₁ = ContinuousLinearMap.id ℝ Model ∧
      ‖A₁‖ ≤ B ∧ ‖K₁‖ ≤ B ∧ ‖J‖ ≤ B ∧ ‖direct‖ ≤ B ∧
      dist direct (J.comp A₁) ≤ B^3*R ∧
      ∃ E₀ : StrongDual ℝ Model ≃L[ℝ] StrongDual ℝ Model,
        (∀ u, E₀ u = u.comp J) ∧ (∀ u, E₀.symm u = u.comp K₂) ∧
        ‖E₀.toContinuousLinearMap‖ ≤ B ∧ ‖E₀.symm.toContinuousLinearMap‖ ≤ B := by
  obtain ⟨δ,dt,A,ap,near₀⟩ := buffered_chart_near atlas window closed inside
  let cores (l : L) := atlas.observationBody l ∪ window l
  have compact (l : L) : IsCompact (cores l) :=
    (atlas.compact_observationBody l).union (closed l).isCompact
  have sub (l : L) : cores l ⊆ (atlas.chart l).source :=
    union_subset (atlas.observationBody_subset_source l) (inside l)
  let K := fun j i => (atlas.chart i) '' (cores j ∩ cores i)
  have fixed (j i : L) : IsCompact (K j i) :=
    ((compact j).isClosed.inter (compact i).isClosed).isCompact.image_of_continuousOn
      ((atlas.chart i).continuousOn.mono (inter_subset_right.trans (sub i)))
  have into (j i : L) : K j i ⊆ (atlas.chart i).target ∩ (atlas.chart i).symm ⁻¹' (atlas.chart j).source := by
    rintro _ ⟨x,⟨hx,hi⟩,rfl⟩
    refine ⟨(atlas.chart i).map_source (sub i hi),?_⟩
    rw [mem_preimage,(atlas.chart i).left_inv (sub i hi)]
    exact sub j hx
  obtain ⟨B,bp,serve⟩ := exists_finite_nativeTransition_power_bound atlas.chart
    atlas.smoothChart K fixed into 2
  have jets (j i : L) (c : L → Model) (s : Pos) (hs : (s:ℝ) ≤ 1)
      (m : ℕ) (lo : 1 ≤ m) (hi : m ≤ 2)
      (z : Model) (hz : z ∈ (atlas.nativeCharts c s i).target)
      (hit : (atlas.nativeCharts c s i).symm z ∈ cores j ∩ cores i) :
      ‖iteratedFDeriv ℝ m ((atlas.nativeCharts c s j : M → Model) ∘
        ((atlas.nativeCharts c s i).symm : Model → M)) z‖ ≤ B^m := by
    refine serve j i (c j) (c i) s hs m lo hi z ⟨_,hit,?_⟩
    have idy := (atlas.nativeCharts c s i).right_inv hz
    change (s:ℝ)⁻¹ • (atlas.chart i ((atlas.nativeCharts c s i).symm z)-c i) = z at idy
    have price := congrArg (fun u : Model => (s:ℝ) • u) idy
    change (s:ℝ) • ((s:ℝ)⁻¹ • _) = _ at price
    rw [smul_inv_smul₀ s.property.ne'] at price
    exact (sub_eq_iff_eq_add.mp price).trans (add_comm _ _)
  refine ⟨δ,A,B,dt,ap,bp,?_⟩
  intro c s small o i j ob first other z seen target p x y pi₀ pj₀ center R gap collar one two
    a b g inv back A₁ K₁ J K₂ direct
  have hA : 0 ≤ A := zero_le_one.trans ap
  have hB : 0 ≤ B := zero_le_one.trans bp
  have hR : 0 ≤ R := dist_nonneg.trans gap
  have hp : p ∈ first.source := inside i pi₀
  have nativeCut : c o+(s:ℝ) • z ∈ tsupport (atlas.cutoff o) := by
    change z ∈ tsupport (atlas.nativeCutoffs c s o) at seen
    rwa [nativeOuterCutoff_tsupport] at seen
  have observed : p ∈ cores o := Or.inl ⟨_,nativeCut,rfl⟩
  have f₀ : p ∈ cores i := Or.inr pi₀
  have f₁ : p ∈ cores j := Or.inr pj₀
  have xinv : first.symm x = p := first.left_inv hp
  have max₀ : ob ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (atlas.smoothChart o) (c o) s
  have max₁ : first ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (atlas.smoothChart i) (c i) s
  have max₂ : other ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (atlas.smoothChart j) (c j) s
  have da : ‖A₁‖ ≤ B := by
    have est := jets i o c s small 1 le_rfl (by decide) z target ⟨f₀,observed⟩
    simpa only [norm_iteratedFDeriv_one,pow_one] using est
  have db : ‖direct‖ ≤ B := by
    have est := jets j o c s small 1 le_rfl (by decide) z target ⟨f₁,observed⟩
    simpa only [norm_iteratedFDeriv_one,pow_one] using est
  have dk : ‖K₁‖ ≤ B := by
    have op : first.symm x ∈ cores o ∩ cores i := by rw [xinv]; exact ⟨observed,f₀⟩
    have est := jets o i c s small 1 le_rfl (by decide) x (first.map_source hp) op
    simpa only [norm_iteratedFDeriv_one,pow_one] using est
  let Ω := first.target ∩ (first.symm : Model → M) ⁻¹' other.source
  have op : IsOpen Ω := first.isOpen_inter_preimage_symm other.open_source
  have paid (q : Model) (hq : q ∈ closedBall x R) :
      q ∈ Ω ∧ first.symm q ∈ cores j ∩ cores i := by
    obtain ⟨t,atFirst⟩ := one q hq
    have d : dist (first (first.symm q)) (first p) ≤ R := by
      rw [first.right_inv t]
      exact mem_closedBall.mp hq
    obtain ⟨good,move⟩ := near₀ c s i j p p (first.symm q) pj₀ pi₀
      (first.map_target t) hp (by simpa only [dist_self,mul_zero] using dt.le)
      ((mul_le_mul_of_nonneg_left d s.property.le).trans collar)
    have atSecond := two (other (first.symm q))
      (mem_closedBall.mpr (move.trans (mul_le_mul_of_nonneg_left d hA)))
    rw [other.left_inv good] at atSecond
    exact ⟨⟨t,good⟩,Or.inr atSecond,Or.inr atFirst⟩
  have xc : x ∈ closedBall x R := mem_closedBall_self hR
  have cc : center ∈ closedBall x R := mem_closedBall.mpr ((dist_comm _ _).trans_le gap)
  obtain ⟨⟨ct,src⟩,atCenter⟩ := paid center cc
  have dj : ‖J‖ ≤ B := by
    have est := jets j i c s small 1 le_rfl (by decide) center ct atCenter
    simpa only [norm_iteratedFDeriv_one,pow_one] using est
  have invCenter : other.symm (g center) = first.symm center := other.left_inv src
  have targetCenter : g center ∈ other.target := other.map_source src
  have d₂ : ‖K₂‖ ≤ B := by
    have hit : other.symm (g center) ∈ cores i ∩ cores j := by
      rw [invCenter]
      exact ⟨atCenter.2,atCenter.1⟩
    have est := jets i j c s small 1 le_rfl (by decide) (g center) targetCenter hit
    simpa only [norm_iteratedFDeriv_one,pow_one] using est
  have right : J.comp K₂ = ContinuousLinearMap.id ℝ Model :=
    buffered_chart_inverse first other max₁ max₂ center ct src
  have left : K₂.comp J = ContinuousLinearMap.id ℝ Model := by
    have back₀ : inv (g center) = center :=
      (congrArg (fun p => first p) invCenter).trans (first.right_inv ct)
    have seen₀ : other.symm (g center) ∈ first.source := by rw [invCenter]; exact first.map_target ct
    have rev : K₂.comp (fderiv ℝ g (inv (g center))) = ContinuousLinearMap.id ℝ Model :=
      buffered_chart_inverse other first max₂ max₁ (g center) targetCenter seen₀
    rwa [back₀] at rev
  refine ⟨buffered_chart_inverse ob first max₀ max₁ z target hp,da,dk,dj,db,?_,
    buffered_dual_iso J K₂ right left B hB dj d₂⟩
  have smooth : ContDiffOn ℝ ∞ g Ω := maximalTransition_contDiffOn max₂ max₁
  have ds := smooth.fderiv_of_isOpen op (m:=∞) (by simp)
  have hess (q : Model) (hq : q ∈ closedBall x R) : ‖fderiv ℝ (fderiv ℝ g) q‖ ≤ B^2 := by
    obtain ⟨live,hit⟩ := paid q hq
    have bound := jets j i c s small 2 (by decide) le_rfl q live.1 hit
    rw [←norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact bound
  have cv : Convex ℝ (closedBall x R) := convex_closedBall _ _
  have move := cv.norm_image_sub_le_of_norm_fderiv_le
    (fun q hq => (ds.contDiffAt (op.mem_nhds (paid q hq).1)).differentiableAt (by simp)) hess cc xc
  have difference : ‖fderiv ℝ g x-J‖ ≤ B^2 * R :=
    move.trans (mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using gap) (sq_nonneg B))
  let U := ob.target ∩ (ob.symm : Model → M) ⁻¹' first.source
  have opened : IsOpen U := ob.isOpen_inter_preimage_symm first.open_source
  have reg : ContDiffOn ℝ ∞ a U := maximalTransition_contDiffOn max₁ max₀
  have agree : b =ᶠ[𝓝 z] g ∘ a := by
    filter_upwards [opened.mem_nhds (show z ∈ U from ⟨target,hp⟩)] with t ht
    change other (ob.symm t) = other (first.symm (first (ob.symm t)))
    rw [first.left_inv ht.2]
  have chain : direct = (fderiv ℝ g x).comp A₁ := agree.fderiv_eq.trans
    (fderiv_comp z ((smooth.contDiffAt (op.mem_nhds (paid x xc).1)).differentiableAt (by simp))
      ((reg.contDiffAt (opened.mem_nhds (show z ∈ U from ⟨target,hp⟩))).differentiableAt (by simp)))
  rw [dist_eq_norm,chain]
  have equal : (fderiv ℝ g x).comp A₁ - J.comp A₁ = (fderiv ℝ g x - J).comp A₁ := by
    ext v
    rfl
  rw [equal]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul difference da (norm_nonneg _) (by positivity)).trans_eq (by ring))
#print axioms buffered_chart_price

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
