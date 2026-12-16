import CriticalEmbedding.Convergence.PhysicalSpatialQuarticAssembly
import CriticalEmbedding.Convergence.PhysicalFixedMomentPrimary
import CriticalEmbedding.Convergence.Smoothing.MaximalChartTensorBounds
import CriticalEmbedding.Endpoint.MeanFourierAssembly

/-! The phase and wavelength registers and the original two-chart
comparison depend only on the fixed material geometry. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Filter Manifold IsManifold Convergence Convergence.Smoothing Endpoint
open scoped Classical ContDiff Topology NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable {n : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
variable {site : MixedPhysicalSite (ℕ⊕ℕ) L n M}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)

/-- Extend the phases of the selected physical letters, preserving the supplied
phases on every unused label. -/
def chargedPhaseRegister {k:ℕ} (src : Fin k → FixedGaussianMaterial site)
    (other : (ℕ⊕ℕ)→M→ℝ) : (ℕ⊕ℕ)→M→ℝ
  | .inl j => if h:j<k then (src ⟨j,h⟩).extension.phase else other (.inl j)
  | .inr j => other (.inr j)

def chargedWaveRegister (k:ℕ) (d:ℝ) (other:(ℕ⊕ℕ)→ℝ) : (ℕ⊕ℕ)→ℝ
  | .inl j => if j<k then d^2 else other (.inl j)
  | .inr j => other (.inr j)

/-- Keep the paid wavelength of each charged address, rather than using
one band's wavelength on the combined register. -/
def chargedSlotWaveRegister {k:ℕ} (src : Fin k → FixedGaussianMaterial site)
    (other:(ℕ⊕ℕ)→ℝ) : (ℕ⊕ℕ)→ℝ
  | .inl j => if h:j<k then ((src ⟨j,h⟩).width:ℝ)^2 else other (.inl j)
  | .inr j => other (.inr j)

@[simp] theorem chargedSlotWaveRegister_at {k:ℕ} (src : Fin k → FixedGaussianMaterial site)
    (other:(ℕ⊕ℕ)→ℝ) (j:Fin k) :
    chargedSlotWaveRegister src other (.inl j.val)=((src j).width:ℝ)^2 := by
  simp only [chargedSlotWaveRegister,dif_pos j.isLt]

/-- The native signed return uses the doubled harmonic at width
`sqrt (2)*d`; its phase is the owner germ of the *original* singleton
at wavelength `d^2`. This uses the selected material covector and body,
not a separately elected phase. -/
theorem charged_slot_phase_germ {k:ℕ} (src : Fin k → FixedGaussianMaterial site)
    (other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ) (j:Fin k)
    (b:{x:ℝ//0<x}) (square:(b:ℝ)^2=2*((src j).width:ℝ)^2)
    {y:Model} (hy:y∈(src j).body) :
    let e := (src j).chart
    let φ := fun l x ↦ chargedPhaseRegister src other l (e.symm x)
    let wave := chargedSlotWaveRegister src later
    materialIntegerPhase (Finsupp.single (.inl j.val : ℕ⊕ℕ) (1:ℤ)) φ wave
      =ᶠ[𝓝 y] materialIntegerPhase (Finsupp.single () (2:ℤ))
        (fun _ x ↦ (src j).frequency (x-(src j).center)) (fun _ ↦ (b:ℝ)^2) := by
  intro e φ wave
  have hp := (src j).registered_double_affine hy
  filter_upwards [hp] with x hx
  change (src j).extension.phase (e.symm x)=(src j).frequency (x-(src j).center) at hx
  have phase : φ (.inl j.val) x = (src j).frequency (x-(src j).center) := by
    simpa only [φ,chargedPhaseRegister,dif_pos j.isLt] using hx
  have clock : wave (.inl j.val) = ((src j).width:ℝ)^2 := chargedSlotWaveRegister_at src later j
  have scale : (2:ℝ)*(src j).frequency (x-(src j).center)/(b:ℝ)^2 =
      (src j).frequency (x-(src j).center)/((src j).width:ℝ)^2 := by
    have hn : ((src j).width:ℝ) ≠ 0 := (src j).width.property.ne'
    rw [square]
    field_simp [hn] <;> ring
  unfold materialIntegerPhase
  rw [congrFun (Correction.IntegerCarriers.integer_carrier_product_eq_exp
      (Finsupp.single (.inl j.val : ℕ⊕ℕ) (1:ℤ)) φ wave) x,
    congrFun (Correction.IntegerCarriers.integer_carrier_product_eq_exp (Finsupp.single () (2:ℤ))
      (fun _ x ↦ (src j).frequency (x-(src j).center)) (fun _ ↦ (b:ℝ)^2)) x]
  simp [phase,clock,scale]

/-- Uniform first-order comparison on the original compact chart footprints.
Only one endpoint is required to lie in the source footprint.  The other endpoint
lies in the observer footprint, so both ends can approach its boundary. -/
private theorem charged_base_chart_comparison
    (ob own:OpenPartialHomeomorph M Model)
    (ho:ob∈maximalAtlas IM ∞ M) (hs:own∈maximalAtlas IM ∞ M)
    (O S₀:Set M) (co:IsCompact O) (cs:IsCompact S₀) (io:O⊆ob.source) (isrc:S₀⊆own.source) :
    ∃δ>0,∃A:ℝ,1≤A ∧ ∀p∈S₀,∀x∈O,∀y∈ob.source,p∈ob.source →
      _root_.Dist.dist (ob x) (ob p)≤δ → _root_.Dist.dist (ob y) (ob p)≤δ →
      y∈own.source ∧ _root_.Dist.dist (own y) (own p)≤A*_root_.Dist.dist (ob y) (ob p) := by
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
    exact ⟨ob.map_source good,by simpa only [Set.mem_preimage,ob.left_inv good] using isrc hp.1⟩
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

def ChargedAtlasComparison (atlas:BufferedScalarAtlas L n M) (windows:MixedPriceGeometry atlas) (δ A:ℝ) : Prop :=
  ∀(centers:L→Model) (s:{v:ℝ//0<v}) (o i:L) (p y:M),
      let ob:=atlas.nativeCharts centers s o
      let own:=atlas.nativeCharts centers s i
      p∈windows.window i → y∈windows.window o → p∈ob.source →
      (s:ℝ)*_root_.Dist.dist (ob y) (ob p)≤δ →
      y∈own.source ∧ _root_.Dist.dist (own y) (own p)≤A*_root_.Dist.dist (ob y) (ob p)

def ChargedAtlasComparisonNear (atlas:BufferedScalarAtlas L n M) (windows:MixedPriceGeometry atlas) (δ A:ℝ) : Prop :=
  ∀(centers:L→Model) (s:{v:ℝ//0<v}) (o i:L) (p x y:M),
      let ob:=atlas.nativeCharts centers s o
      let own:=atlas.nativeCharts centers s i
      p∈windows.window i → x∈windows.window o → y∈ob.source → p∈ob.source →
      (s:ℝ)*_root_.Dist.dist (ob x) (ob p)≤δ →
      (s:ℝ)*_root_.Dist.dist (ob y) (ob p)≤δ →
      y∈own.source ∧ _root_.Dist.dist (own y) (own p)≤A*_root_.Dist.dist (ob y) (ob p)

/-- The collar and the comparison constant precede all chart centers and dilations,
all later Gaussian rooms, the lattice mesh, and the angular marks. -/
theorem original_charged_chart_displacement_near
    (atlas:BufferedScalarAtlas L n M) (windows:MixedPriceGeometry atlas) :
    ∃δ>0,∃A:ℝ,1≤A ∧ ChargedAtlasComparisonNear atlas windows δ A := by
  classical
  choose tol htol fee hfee paid using fun (o i:L)=>charged_base_chart_comparison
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
  intro centers s o i p x y ob own hp hx yobs pobs originClose close
  have resc (j:L) (y:M) : _root_.Dist.dist (atlas.chart j y) (atlas.chart j p)=
      (s:ℝ)*_root_.Dist.dist (atlas.nativeCharts centers s j y) (atlas.nativeCharts centers s j p):=by
    change _root_.Dist.dist _ _=(s:ℝ)*_root_.Dist.dist ((s:ℝ)⁻¹ • (atlas.chart j y-centers j)) ((s:ℝ)⁻¹ • (atlas.chart j p-centers j))
    have subEq:(atlas.chart j y-centers j)-(atlas.chart j p-centers j)=atlas.chart j y-atlas.chart j p:=by abel
    rw [dist_eq_norm,dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr s.property),
      subEq,←mul_assoc,mul_inv_cancel₀ s.property.ne',one_mul]
  have closeBase:_root_.Dist.dist (atlas.chart o y) (atlas.chart o p)≤tol o i:=
    (resc o y).trans_le (close.trans (smaller o i).le)
  have originBase:_root_.Dist.dist (atlas.chart o x) (atlas.chart o p)≤tol o i:=
    (resc o x).trans_le (originClose.trans (smaller o i).le)
  obtain ⟨good,move⟩:=paid o i p hp x hx y yobs pobs originBase closeBase
  refine ⟨good,le_of_not_gt (fun bad=>?_ )⟩
  apply not_le_of_gt (mul_lt_mul_of_pos_left bad s.property)
  calc
    (s:ℝ)*_root_.Dist.dist (own y) (own p)=_root_.Dist.dist (atlas.chart i y) (atlas.chart i p):=(resc i y).symm
    _≤fee o i*_root_.Dist.dist (atlas.chart o y) (atlas.chart o p):=move
    _≤A*((s:ℝ)*_root_.Dist.dist (ob y) (ob p)):=by rw [←resc o y]; exact mul_le_mul_of_nonneg_right (size o i) dist_nonneg
    _=(s:ℝ)*(A*_root_.Dist.dist (ob y) (ob p)):=by ring

theorem original_charged_chart_displacement
    (atlas:BufferedScalarAtlas L n M) (windows:MixedPriceGeometry atlas) :
    ∃δ>0,∃A:ℝ,1≤A ∧ ChargedAtlasComparison atlas windows δ A := by
  obtain ⟨δ,positive,A,one,paid⟩:=original_charged_chart_displacement_near atlas windows
  refine ⟨δ,positive,A,one,?_⟩
  intro centers s o i p y ob own hp hy pobs close
  exact paid centers s o i p y y hp hy (windows.inside o hy) pobs close close

#print axioms chargedPhaseRegister
#print axioms chargedWaveRegister
#print axioms charged_slot_phase_germ
#print axioms original_charged_chart_displacement_near
#print axioms original_charged_chart_displacement
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
