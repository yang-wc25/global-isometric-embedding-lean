import CriticalEmbedding.Convergence.PhysicalMaterialCenterReadings

/-! # One comparison for the receiving ball and its palette

Use the compact overlap argument of the charged atlas comparison
at both ends of the receiver. Only the letter must be in the owner
window. A different point of the mask supplies the observation
window, so the price also covers open palette sectors.
-/

noncomputable section
open Set Function Filter Metric Manifold IsManifold GlobalEmbedding.Offline
open scoped Classical ContDiff Topology BigOperators
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Convergence.Smoothing
variable {n : ℕ} {M L : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype L] [CompactSpace M] [T2Space M]
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)

theorem history_chart_overlap_price
    (ob own:OpenPartialHomeomorph M Model)
    (ho:ob∈maximalAtlas IM ∞ M) (hs:own∈maximalAtlas IM ∞ M)
    (O S₀:Set M) (co:IsCompact O) (cs:IsCompact S₀) (io:O⊆ob.source) (isrc:S₀⊆own.source) :
    ∃δ>0,∃A:ℝ,1≤A ∧ ∀p∈S₀,∀x∈O,∀y∈ob.source,p∈ob.source →
      dist (ob x) (ob p)≤δ → dist (ob y) (ob p)≤δ →
      y∈own.source ∧ dist (own y) (own p)≤A*dist (ob y) (ob p) := by
  let V:=ob '' O
  have vc:IsCompact V:=co.image_of_continuousOn (ob.continuousOn.mono io)
  have vi:V⊆ob.target:=by rintro _ ⟨x,hx,rfl⟩;exact ob.map_source (io hx)
  obtain ⟨u,up,uIn⟩:=vc.exists_cthickening_subset_open ob.open_target vi
  let W:=Metric.cthickening u V
  have wc:IsCompact W:=vc.cthickening
  let foot:=ob.symm '' W
  have fc:IsCompact foot:=wc.image_of_continuousOn (ob.symm.continuousOn.mono uIn)
  have fi:foot⊆ob.source:=by rintro _ ⟨z,hz,rfl⟩;exact ob.map_target (uIn hz)
  let overlap:=ob '' (S₀∩foot)
  have k:IsCompact overlap:=(cs.inter_right fc.isClosed).image_of_continuousOn
    (ob.continuousOn.mono (inter_subset_right.trans fi))
  let Ω:=ob.target∩(ob.symm:Model→M) ⁻¹' own.source
  have opened:IsOpen Ω:=ob.isOpen_inter_preimage_symm own.open_source
  have contained:overlap⊆Ω:=by
    rintro _ ⟨p,hp,rfl⟩
    have good:=fi hp.2
    refine ⟨ob.map_source good,?_⟩
    change ob.symm (ob p) ∈ own.source
    rw [ob.left_inv good]
    exact isrc hp.1
  obtain ⟨t,tp,tIn⟩:=k.exists_cthickening_subset_open opened contained
  let tube:=Metric.cthickening t overlap
  have tc:IsCompact tube:=k.cthickening
  let g:Model→Model:=(own:M→Model) ∘ (ob.symm:Model→M)
  have smooth:ContDiffOn ℝ ∞ g Ω:=maximalTransition_contDiffOn hs ho
  obtain ⟨C,_,bound⟩:=GlobalEmbedding.Initialization.exists_compact_smooth_derivative_bounds
    tc opened tIn g smooth
  refine ⟨min u t,lt_min up tp,max 1 (C 1),le_max_left _ _,?_⟩
  intro p hp x hx y yobs pobs originClose close
  have pt:ob p∈W:=Metric.mem_cthickening_of_dist_le _ _ _ _ (Set.mem_image_of_mem ob hx)
    (by rw [dist_comm];exact originClose.trans (min_le_left _ _))
  have pfoot:p∈foot:=⟨ob p,pt,ob.left_inv pobs⟩
  have pin:ob p∈overlap:=Set.mem_image_of_mem ob ⟨hp,pfoot⟩
  have ball:Metric.closedBall (ob p) t⊆tube:=
    fun z hz=>Metric.mem_cthickening_of_dist_le _ _ _ _ pin (Metric.mem_closedBall.mp hz)
  have yball:ob y∈Metric.closedBall (ob p) t:=Metric.mem_closedBall.mpr (close.trans (min_le_right _ _))
  have access:ob.symm (ob y)∈own.source:=(tIn (ball yball)).2
  have grad (z:Model) (hz:z∈Metric.closedBall (ob p) t) : ‖fderiv ℝ g z‖≤max 1 (C 1):=by
    have h₁:=bound 1 z (ball hz)
    rw [norm_iteratedFDeriv_one] at h₁
    exact h₁.trans (le_max_right _ _)
  have variation:=(convex_closedBall (ob p) t).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz=>(smooth.contDiffAt (opened.mem_nhds (tIn (ball hz)))).differentiableAt (by simp))
    grad (Metric.mem_closedBall_self tp.le) yball
  exact ⟨by simpa only [ob.left_inv yobs] using access,
    by simpa only [dist_eq_norm,g,Function.comp_apply,ob.left_inv yobs,ob.left_inv pobs] using variation⟩

theorem history_chart_comparison
    (atlas:BufferedScalarAtlas L n M) (windows:MixedPriceGeometry atlas) :
    ∃ δ > (0:ℝ), ∃ A : ℝ, 1 ≤ A ∧
    ∀ (site : MixedPhysicalSite (ℕ⊕ℕ) L n M), site.atlas = atlas → site.window = windows.window →
    ∀ (o i : L) (p x y : M),
    let ob := site.chart o
    let own := site.chart i
    p ∈ site.window i → x ∈ site.window o → y ∈ ob.source → p ∈ ob.source →
    (site.scale:ℝ)*dist (ob x) (ob p) ≤ δ →
    (site.scale:ℝ)*dist (ob y) (ob p) ≤ δ →
    y ∈ own.source ∧ dist (own y) (own p) ≤ A*dist (ob y) (ob p) := by
  classical
  choose tol htol fee hfee paid using fun (o i:L)=>history_chart_overlap_price
    (atlas.chart o) (atlas.chart i) (atlas.smoothChart o) (atlas.smoothChart i)
    (windows.window o) (windows.window i) (windows.closed o).isCompact
    (windows.closed i).isCompact (windows.inside o) (windows.inside i)
  have all:∀ᶠ t in 𝓝[>] (0:ℝ),∀o i:L,t<tol o i:=
    eventually_all.mpr (fun o=>eventually_all.mpr (fun i=>(eventually_lt_nhds (htol o i)).filter_mono nhdsWithin_le_nhds))
  have positive:∀ᶠ t in 𝓝[>] (0:ℝ),0<t:=self_mem_nhdsWithin
  obtain ⟨δ,dp,smaller⟩:=(positive.and all).exists
  let A:=1+∑o:L,∑i:L,fee o i
  have nn (o i:L):0≤fee o i:=(by norm_num : (0:ℝ)≤1).trans (hfee o i)
  have pos (o:L):0≤∑i:L,fee o i:=Finset.sum_nonneg fun i _=>nn o i
  have size (o i:L):fee o i≤A:=by
    have h₁:=Finset.single_le_sum (s:=Finset.univ) (f:=fun j:L=>fee o j) (fun j _=>nn o j) (Finset.mem_univ i)
    have h₂:=Finset.single_le_sum (s:=Finset.univ) (f:=fun j:L=>∑k:L,fee j k) (fun j _=>pos j) (Finset.mem_univ o)
    dsimp only [A]; linarith
  refine ⟨δ,dp,A,le_add_of_nonneg_right (Finset.sum_nonneg (fun o _=>pos o)),?_⟩
  intro site eq aligned o i p x y ob own hp hx yobs pobs originClose close
  subst atlas
  rw [aligned] at hp hx
  let s := site.scale
  let centers := site.center
  have resc (j:L) (y:M) : dist (site.atlas.chart j y) (site.atlas.chart j p)=
      (s:ℝ)*dist (site.atlas.nativeCharts centers s j y) (site.atlas.nativeCharts centers s j p):=by
    change dist _ _=(s:ℝ)*dist ((s:ℝ)⁻¹ • (site.atlas.chart j y-centers j)) ((s:ℝ)⁻¹ • (site.atlas.chart j p-centers j))
    have subEq:(site.atlas.chart j y-centers j)-(site.atlas.chart j p-centers j)=site.atlas.chart j y-site.atlas.chart j p:=by abel
    rw [dist_eq_norm,dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr s.property),
      subEq,←mul_assoc,mul_inv_cancel₀ s.property.ne',one_mul]
  have closeBase:dist (site.atlas.chart o y) (site.atlas.chart o p)≤tol o i:=
    (resc o y).trans_le (close.trans (smaller o i).le)
  have originBase:dist (site.atlas.chart o x) (site.atlas.chart o p)≤tol o i:=
    (resc o x).trans_le (originClose.trans (smaller o i).le)
  obtain ⟨good,move⟩:=paid o i p hp x hx y yobs pobs originBase closeBase
  refine ⟨good,le_of_not_gt (fun bad=>?_ )⟩
  apply not_le_of_gt (mul_lt_mul_of_pos_left bad s.property)
  calc
    (s:ℝ)*dist (own y) (own p)=dist (site.atlas.chart i y) (site.atlas.chart i p):=(resc i y).symm
    _≤fee o i*dist (site.atlas.chart o y) (site.atlas.chart o p):=move
    _≤A*((s:ℝ)*dist (ob y) (ob p)):=
      mul_le_mul (size o i) (resc o y).le dist_nonneg (zero_le_one.trans ((hfee o i).trans (size o i)))
    _=(s:ℝ)*(A*dist (ob y) (ob p)):=by ring


#print axioms history_chart_overlap_price
#print axioms history_chart_comparison

end CriticalEmbedding.Feedback.PhysicalBand
