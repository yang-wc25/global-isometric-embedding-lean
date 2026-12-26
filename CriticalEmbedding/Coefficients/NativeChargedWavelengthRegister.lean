import CriticalEmbedding.Coefficients.NativeChargedPhaseObservation

/-!
# Charged Buffered Closed-Ball Support & Wavelength Registers

Extracted cleanly from `NativeSmoothedShapeElection.lean` (`section ReachedPhysicalCoefficients`),
with zero dependence on `NativeMeasuredSmoothedShape`, `NativePurchasedShapeHistory`, or
`OriginalTerminalTemplates`, preserving exact namespaces and public signatures.
-/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Set Function Filter Bundle Manifold Matrix MeasureTheory Module Metric GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal ENNReal Matrix.Norms.Elementwise

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.GaussianPrimary
  _root_.CriticalEmbedding.Convergence _root_.CriticalEmbedding.Convergence.Smoothing
  _root_.CriticalEmbedding.Correction.Phase1
  GlobalEmbedding.Offline GlobalEmbedding.Upgrade _root_.CriticalEmbedding.Installation
  _root_.CriticalEmbedding.Installation.PolarGap
  _root_.CriticalEmbedding.Installation.NativeAccelerationJets
  _root_.CriticalEmbedding.Installation.DonorGramJets
  _root_.CriticalEmbedding.NewBatch01 _root_.CriticalEmbedding.NewBatch06
  _root_.CriticalEmbedding.NewBatch09
  _root_.CriticalEmbedding.SignedPencils.P04
open IsManifold
open scoped NativeRadialOperators

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _

private local instance nativeMark_borel (k : ℕ) : BorelSpace (NativeMarkSource 96 k) := by
  unfold NativeMarkSource CriticalEmbedding.Coefficients.Continuation.RectPivotData
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [CompactSpace M]
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "PacketTarget" => CriticalEmbedding.E (criticalDim n)

section ReachedPhysicalCoefficients

variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M→L}
  {tensor : S≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {metric : S≃L[ℝ] StrongDual ℝ S} {H : L→Type*}
  {law : ∀ i,H i→∀ k,Measure (NativeMarkSource 96 k)} {body : ∀ i,H i→∀ k,Set (NativeMarkSource 96 k)} {r : ℝ}
  (R : ∀ x:M,OriginalSpatialSiteRoom (h:=h) site (owner x) tensor metric (law (owner x)) (body (owner x)) r x)
  (E₀ : ReachedGaussianPartition R)

section ChargedPhaseObservation

variable {U : MixedPhysicalWeight (ℕ⊕ℕ) n M} {layoutSite : MixedPhysicalSite (ℕ⊕ℕ) L n M}
    {cover : MixedPrimaryCover layoutSite U} {src : Fin U.weight.count → FixedGaussianMaterial site}
    {geometry : Fin U.weight.count → L × CriticalEmbedding.E n × StrongDual ℝ (CriticalEmbedding.E n)}

/-- The compact observer footprint anchors the chart transition for every point
of the closed solving ball, including points outside the partition support. -/
theorem ReachedGaussianPartition.charged_buffered_closed_ball_support_anchor [DecidableEq L]
    {U:MixedPhysicalWeight (ℕ⊕ℕ) n M} (phase:(ℕ⊕ℕ)→M→ℝ) (wave:(ℕ⊕ℕ)→ℝ)
    (cover:MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (src:Fin U.weight.count→FixedGaussianMaterial site) (geometry:Fin U.weight.count→L×Model×StrongDual ℝ Model)
    (room:Fin U.weight.count→↥E₀.labels) (layout:E₀.ChargedBufferedLayout R cover src geometry room)
    (w:{t:ℝ//0<t}) (bumps:E₀.PhysicalBumps R w) (wide:∀i:↥E₀.labels,8*(w:ℝ)≤E₀.width i.val)
    (δ A:ℝ) (hA:1≤A) (compare:ChargedAtlasComparisonNear site.atlas ⟨site.window,site.closed,site.inside⟩ δ A)
    (carried:∀o:L,tsupport (site.atlas.part o)⊆site.window o)
    (origins:L→Model) (b:{t:ℝ//0<t}) (o:L) (idx:Fin n→ℤ)
    (collar:(site.scale:ℝ)*((2*(n+1:ℝ))*(b:ℝ))≤δ)
    (mesh:A*((2*(n+1:ℝ))*(b:ℝ))≤4*(w:ℝ))
    (a:Fin U.weight.count) (hit:∃y∈nativeGridPaletteWindow site origins b o idx,
      (site.chart o).symm y∈(site.chart (cover.source a)).symm '' cover.body a)
    (liveCell:(physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty)
    (observation:2*materialGridRadius n b≤site.atlas.radius)
    (z:Model) (inBall:z∈Metric.closedBall (nativeGridCenter (origins o) b idx) (materialGridRadius n b)) :
    let obs:=site.chart o
    let material:=src a
    obs.symm z∈material.chart.source ∧ material.chart (obs.symm z)∈material.body ∧
      (material.extension.phase ∘ (obs.symm:Model→M) =ᶠ[𝓝 z]
        fun y=>(geometry a).2.2 ((site.chart (geometry a).1) (obs.symm y)-(geometry a).2.1)) ∧
      ∃v∈cover.body a,dist (material.chart (obs.symm z)) v≤A*((2*(n+1:ℝ))*(b:ℝ)) := by
  intro obs material
  obtain ⟨y,seen,active⟩:=hit
  let i:=room a
  let own:=site.chart (owner i.val)
  obtain ⟨source,full,supported⟩:=layout.2 a
  obtain ⟨ge,matched,cov,frequency,inMaterial⟩:=layout.1 a
  have hitAt:obs.symm y∈tsupport (E₀.amplitude R i):=by
    apply supported
    simpa only [FixedGaussianMaterial.chart,matched] using active
  obtain ⟨hw,_,inside,_,_,supports,_⟩:=bumps
  have jetHit:obs.symm y∈tsupport (materialPhysicalBump own (R i.val).center w):=by
    rw [←supports i,←materialSquareAmplitude_tsupport E₀.amplitudeBase i];exact hitAt
  obtain ⟨ownSource,inFour⟩:=materialPhysicalBump_support_read own (R i.val).center w
    ((inside i).trans inter_subset_right) jetHit
  have inRoom:own (obs.symm y)∈(R i.val).active:=(inside i (Metric.mem_closedBall.mpr inFour)).1
  have inOwn:obs.symm y∈site.window (owner i.val):=by
    have core:own.symm (own (obs.symm y))∈site.window (owner i.val):=
      (interior_subset ((R i.val).source (subset_closure inRoom))).2
    rwa [own.left_inv ownSource] at core
  obtain ⟨u,hu⟩:=liveCell
  have marked:=((nativeGridPaletteWindow_spec site origins b o idx).2.2 hu)
  have insideBall:=physicalGrid_closedBall_observed site origins b o idx ⟨u,hu⟩ observation
  have visible:z∈obs.target:=nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ (insideBall inBall)
  have inObserver:obs.symm u∈site.window o:=by
    obtain ⟨x,hx,ex⟩:=hu
    have core:=physicalGridMask_tsupport site.atlas site.center site.scale origins b o idx hx
    rw [←ex,obs.left_inv (site.atlas.subordinate o core)]
    exact carried o core
  have anchor:dist u y≤(2*(n+1:ℝ))*(b:ℝ):=
    original_charged_palette_diameter site origins b o idx marked seen
  have lower : Real.sqrt (n:ℝ)≤n := by
    have sq: (n:ℝ)≤(n:ℝ)^2 := by
      rcases Nat.eq_zero_or_pos n with zero|positive
      · simp [zero]
      · have one : 1≤(n:ℝ) := by exact_mod_cast positive
        nlinarith only [mul_nonneg (Nat.cast_nonneg n : 0≤(n:ℝ)) (sub_nonneg.mpr one)]
    exact (Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg n,sq⟩)
  have d:dist z y≤(2*(n+1:ℝ))*(b:ℝ):=by
    let center:=nativeGridCenter (origins o) b idx
    have fromZ:dist z center≤(n+1:ℝ)*(b:ℝ):=
      (Metric.mem_closedBall.mp inBall).trans (mul_le_mul_of_nonneg_right (add_le_add lower le_rfl) b.property.le)
    have fromY:=original_charged_palette_center_radius site origins b o idx seen
    calc
      dist z y ≤ dist z center+dist center y:=dist_triangle _ _ _
      _ ≤ (n+1:ℝ)*(b:ℝ)+(n+1:ℝ)*(b:ℝ):=add_le_add fromZ (by rwa [dist_comm center y])
      _ = _ := by ring
  have step₀:(site.scale:ℝ)*dist (obs (obs.symm z)) (obs (obs.symm y))≤δ:=by
    rw [obs.right_inv visible,obs.right_inv seen.1]
    exact (mul_le_mul_of_nonneg_left d site.scale.property.le).trans collar
  have step₁:(site.scale:ℝ)*dist (obs (obs.symm u)) (obs (obs.symm y))≤δ:=by
    rw [obs.right_inv marked.1,obs.right_inv seen.1]
    exact (mul_le_mul_of_nonneg_left anchor site.scale.property.le).trans collar
  obtain ⟨reach,jump⟩:=compare site.center site.scale o (owner i.val) (obs.symm y) (obs.symm u) (obs.symm z)
    inOwn inObserver (obs.map_target visible) (obs.map_target seen.1) step₁ step₀
  have ownerJump:dist (own (obs.symm z)) (own (obs.symm y))≤A*((2*(n+1:ℝ))*(b:ℝ)):=by
    have q:dist (own (obs.symm z)) (own (obs.symm y))≤A*dist z y:=by
      have hobs : site.atlas.nativeCharts site.center site.scale o = obs := rfl
      have hown : site.atlas.nativeCharts site.center site.scale (owner i.val) = own := rfl
      rw [hobs, hown, obs.right_inv visible, obs.right_inv seen.1] at jump
      exact jump
    exact q.trans (mul_le_mul_of_nonneg_left d (zero_le_one.trans hA))
  have jump₁:=ownerJump.trans mesh
  have inEight:dist (own (obs.symm z)) (R i.val).center≤E₀.width i.val:=by
    have tri:=dist_triangle (own (obs.symm z)) (own (obs.symm y)) (R i.val).center
    exact (show dist (own (obs.symm z)) (R i.val).center≤8*(w:ℝ) by linarith).trans (wide i)
  have live:obs.symm z∈material.chart.source:=by simpa only [material,FixedGaussianMaterial.chart,source,own] using reach
  have inBody:material.chart (obs.symm z)∈material.body:=by
    rw [show material.body=Metric.closedBall (R i.val).center (E₀.width i.val) from full]
    apply Metric.mem_closedBall.mpr
    simpa only [material,FixedGaussianMaterial.chart,source,own] using inEight
  obtain ⟨v,hv,back⟩:=active
  have chartAt:material.chart (obs.symm y)=v:=by
    have touch:material.chart.symm v=obs.symm y:=by
      simpa only [material,FixedGaussianMaterial.chart,matched] using back
    rw [←touch,material.chart.right_inv (material.target (inMaterial hv))]
  refine ⟨live,inBody,?_,v,hv,?_⟩
  · have germ:=(material.extension.observed_germ obs visible live inBody).symm
    change material.extension.phase ∘ (obs.symm:Model→M) =ᶠ[𝓝 z]
      fun y=>material.frequency (material.chart (obs.symm y)-material.center) at germ
    simpa only [material,FixedGaussianMaterial.chart,matched,ge,cov,frequency] using germ
  · rw [←chartAt]
    simpa only [material,FixedGaussianMaterial.chart,source,own] using ownerJump

theorem ReachedGaussianPartition.charged_buffered_closed_ball_letter [DecidableEq L]
    {U:MixedPhysicalWeight (ℕ⊕ℕ) n M} (phase:(ℕ⊕ℕ)→M→ℝ) (wave:(ℕ⊕ℕ)→ℝ)
    (cover:MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (src:Fin U.weight.count→FixedGaussianMaterial site) (geometry:Fin U.weight.count→L×Model×StrongDual ℝ Model)
    (room:Fin U.weight.count→↥E₀.labels) (layout:E₀.ChargedBufferedLayout R cover src geometry room)
    (w:{t:ℝ//0<t}) (bumps:E₀.PhysicalBumps R w) (wide:∀i:↥E₀.labels,8*(w:ℝ)≤E₀.width i.val)
    (δ A:ℝ) (hA:1≤A) (compare:ChargedAtlasComparisonNear site.atlas ⟨site.window,site.closed,site.inside⟩ δ A)
    (carried:∀o:L,tsupport (site.atlas.part o)⊆site.window o)
    (origins:L→Model) (b:{t:ℝ//0<t}) (o:L) (idx:Fin n→ℤ)
    (collar:(site.scale:ℝ)*((2*(n+1:ℝ))*(b:ℝ))≤δ)
    (mesh:A*((2*(n+1:ℝ))*(b:ℝ))≤4*(w:ℝ))
    (a:Fin U.weight.count) (hit:∃y∈nativeGridPaletteWindow site origins b o idx,
      (site.chart o).symm y∈(site.chart (cover.source a)).symm '' cover.body a)
    (liveCell:(physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty)
    (observation:2*materialGridRadius n b≤site.atlas.radius)
    (z:Model) (inBall:z∈Metric.closedBall (nativeGridCenter (origins o) b idx) (materialGridRadius n b)) :
    let obs:=site.chart o
    let material:=src a
    obs.symm z∈material.chart.source ∧ material.chart (obs.symm z)∈material.body ∧
      material.extension.phase ∘ (obs.symm:Model→M) =ᶠ[𝓝 z]
        fun y=>(geometry a).2.2 ((site.chart (geometry a).1) (obs.symm y)-(geometry a).2.1) := by
  have anchor:=E₀.charged_buffered_closed_ball_support_anchor R phase wave cover src geometry room layout
    w bumps wide δ A hA compare carried origins b o idx collar mesh a hit liveCell observation z inBall
  exact ⟨anchor.1,anchor.2.1,anchor.2.2.1⟩

/-- One actual palette letter supplies an open observer domain for the full
solving ball. Its image lies in that letter's original elected Haar room. -/
theorem ReachedGaussianPartition.charged_buffered_grid_material_domain [DecidableEq L]
    {U:MixedPhysicalWeight (ℕ⊕ℕ) n M} (phase:(ℕ⊕ℕ)→M→ℝ) (wave:(ℕ⊕ℕ)→ℝ)
    (cover:MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (src:Fin U.weight.count→FixedGaussianMaterial site) (geometry:Fin U.weight.count→L×Model×StrongDual ℝ Model)
    (room:Fin U.weight.count→↥E₀.labels) (layout:E₀.ChargedBufferedLayout R cover src geometry room)
    (w:{t:ℝ//0<t}) (bumps:E₀.PhysicalBumps R w) (wide:∀i:↥E₀.labels,8*(w:ℝ)≤E₀.width i.val)
    (δ A:ℝ) (hA:1≤A) (compare:ChargedAtlasComparisonNear site.atlas ⟨site.window,site.closed,site.inside⟩ δ A)
    (carried:∀o:L,tsupport (site.atlas.part o)⊆site.window o)
    (origins:L→Model) (b:{t:ℝ//0<t}) (o:L) (idx:Fin n→ℤ)
    (collar:(site.scale:ℝ)*((2*(n+1:ℝ))*(b:ℝ))≤δ)
    (mesh:A*((2*(n+1:ℝ))*(b:ℝ))≤4*(w:ℝ))
    (a:Fin U.weight.count) (hit:∃y∈nativeGridPaletteWindow site origins b o idx,
      (site.chart o).symm y∈(site.chart (cover.source a)).symm '' cover.body a)
    (liveCell:(physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty)
    (observation:2*materialGridRadius n b≤site.atlas.radius) :
    let ob:=site.chart o
    let i:=room a
    let own:=site.chart (owner i.val)
    let back:Model→Model:=(own:M→Model) ∘ (ob.symm:Model→M)
    let Z:=Metric.closedBall (nativeGridCenter (origins o) b idx) (materialGridRadius n b)
    ∃ O:Set Model, IsOpen O ∧ Z⊆O ∧ O⊆ob.target∩(ob.symm:Model→M) ⁻¹' own.source ∧
      MapsTo back O (R i.val).active ∧ MapsTo back O (R i.val).packet.window ∧
      MapsTo back O (R i.val).normal.domain ∧ ∀z∈Z,ob.symm z∈site.window (owner i.val) := by
  intro ob i own back Z
  let V:=ob.target∩(ob.symm:Model→M) ⁻¹' own.source
  let O:=V∩back ⁻¹' (R i.val).active
  have hv:IsOpen V:=ob.isOpen_inter_preimage_symm own.open_source
  have smooth:ContDiffOn ℝ ∞ back V:=maximalTransition_contDiffOn
    (original_mixed_chart_maximal (site:=site) _) (original_mixed_chart_maximal (site:=site) _)
  have reach (z:Model) (hz:z∈Z) : z∈O := by
    have seen:=physicalGrid_closedBall_observed site origins b o idx liveCell observation hz
    have visible:z∈ob.target:=nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ seen
    obtain ⟨ins,body,_⟩:=E₀.charged_buffered_closed_ball_letter R phase wave cover src geometry room layout
      w bumps wide δ A hA compare carried origins b o idx collar mesh a hit liveCell observation z hz
    obtain ⟨source,full,_⟩:=layout.2 a
    have sourceAt:ob.symm z∈own.source:=by
      simpa only [FixedGaussianMaterial.chart,source,i,own] using ins
    have mapped:back z∈Metric.closedBall (R i.val).center (E₀.width i.val):=by
      simpa only [FixedGaussianMaterial.chart,source,full,i,own,back,Function.comp_apply] using body
    exact ⟨⟨visible,sourceAt⟩,((E₀.buffer i.val).2 mapped).1⟩
  have within:MapsTo back O (R i.val).active:=fun _ hz=>hz.2
  refine ⟨O,smooth.continuousOn.isOpen_inter_preimage hv Metric.isOpen_ball,(fun z hz=>reach z hz),
    inter_subset_left,within,(fun z hz=>(R i.val).subset (within hz)),(fun z hz=>
    (R i.val).packet.inDomain ((R i.val).subset (within hz))),?_⟩
  intro z hz
  have h:=reach z hz
  have sourceAt:ob.symm z∈own.source:=h.1.2
  have wh:own.symm (back z)∈site.window (owner i.val):=
    (interior_subset ((R i.val).source (subset_closure (within h)))).2
  simpa only [back,Function.comp_apply,own.left_inv sourceAt] using wh


theorem ReachedGaussianPartition.charged_buffered_closed_ball_lattice_distance [DecidableEq L]
    {U:MixedPhysicalWeight (ℕ⊕ℕ) n M} (phase:(ℕ⊕ℕ)→M→ℝ) (wave:(ℕ⊕ℕ)→ℝ)
    (cover:MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (src:Fin U.weight.count→FixedGaussianMaterial site) (geometry:Fin U.weight.count→L×Model×StrongDual ℝ Model)
    (room:Fin U.weight.count→↥E₀.labels) (layout:E₀.ChargedBufferedLayout R cover src geometry room)
    (w:{t:ℝ//0<t}) (bumps:E₀.PhysicalBumps R w) (wide:∀i:↥E₀.labels,8*(w:ℝ)≤E₀.width i.val)
    (δ A:ℝ) (hA:1≤A) (compare:ChargedAtlasComparisonNear site.atlas ⟨site.window,site.closed,site.inside⟩ δ A)
    (carried:∀o:L,tsupport (site.atlas.part o)⊆site.window o)
    (origins:L→Model) (b:{t:ℝ//0<t}) (o:L) (idx:Fin n→ℤ)
    (collar:(site.scale:ℝ)*((2*(n+1:ℝ))*(b:ℝ))≤δ)
    (mesh:A*((2*(n+1:ℝ))*(b:ℝ))≤4*(w:ℝ))
    (a:Fin U.weight.count) (hit:∃y∈nativeGridPaletteWindow site origins b o idx,
      (site.chart o).symm y∈(site.chart (cover.source a)).symm '' cover.body a)
    (liveCell:(physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty)
    (observation:2*materialGridRadius n b≤site.atlas.radius)
    (z:Model) (inBall:z∈Metric.closedBall (nativeGridCenter (origins o) b idx) (materialGridRadius n b))
    (radius:ℝ) (bodyRadius:cover.body a⊆closedBall (src a).center radius) :
    dist ((src a).chart ((site.chart o).symm z)) (src a).center≤
      A*((2*(n+1:ℝ))*(b:ℝ))+radius := by
  have paid:=E₀.charged_buffered_closed_ball_support_anchor R phase wave cover src geometry room layout
    w bumps wide δ A hA compare carried origins b o idx collar mesh a hit liveCell observation z inBall
  obtain ⟨u,hu,close⟩:=paid.2.2.2
  exact (dist_triangle _ u _).trans (add_le_add close (Metric.mem_closedBall.mp (bodyRadius hu)))

/-- The original material phase on the full solving ball has the same center
covector and the derivative prices of its elected chart on every active letter. -/
theorem ReachedGaussianPartition.charged_closed_ball_phase_jets [DecidableEq L]
    {U:MixedPhysicalWeight (ℕ⊕ℕ) n M} (src:Fin U.weight.count→FixedGaussianMaterial site)
    (geometry:Fin U.weight.count→L×Model×StrongDual ℝ Model) (room:Fin U.weight.count→↥E₀.labels)
    (other:(ℕ⊕ℕ)→M→ℝ) (waves:(ℕ⊕ℕ)→ℝ)
    (cover:MixedPrimaryCover (site.withMaterialPhases (chargedPhaseRegister src other) waves) U)
    (layout:E₀.ChargedBufferedLayout R cover src geometry room)
    (named:∀a,U.label a=Finsupp.single (Sum.inl a.val) 1)
    (w:{t:ℝ//0<t}) (bumps:E₀.PhysicalBumps R w) (wide:∀i:↥E₀.labels,8*(w:ℝ)≤E₀.width i.val)
    (δ A:ℝ) (hA:1≤A) (compare:ChargedAtlasComparisonNear site.atlas ⟨site.window,site.closed,site.inside⟩ δ A)
    (carried:∀o:L,tsupport (site.atlas.part o)⊆site.window o)
    (origins:L→Model) (b:{t:ℝ//0<t}) (o:L) (idx:Fin n→ℤ)
    (collar:(site.scale:ℝ)*((2*(n+1:ℝ))*(b:ℝ))≤δ)
    (mesh:A*((2*(n+1:ℝ))*(b:ℝ))≤4*(w:ℝ)) (degree N:ℕ) (m:(ℕ⊕ℕ)→₀ℤ)
    (liveCell:(physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty)
    (observation:2*materialGridRadius n b≤site.atlas.radius)
    (value:ℝ) (bounded:∀a,‖(geometry a).2.2‖≤value) :
    let installed:=site.withMaterialPhases (chargedPhaseRegister src other) waves
    let obs:=site.chart o
    let O:=nativeGridPaletteWindow site origins b o idx
    let palette:=fourierCellPrimaryPalette installed U cover o O
    let c:=nativeGridCenter (origins o) b idx
    let T:=site.atlas.integerPacketTransitionCost site.window site.closed site.inside N
    let ξ:=fun z=>chargedObservedFrequency site.chart geometry other obs z
    m∈integerPrimaryWords palette degree → ∀l∈m.support,
      ContDiffOn ℝ ∞ (installed.phase o l) obs.target ∧ ∀z∈Metric.closedBall c (materialGridRadius n b),
        fderiv ℝ (installed.phase o l) z=ξ z l ∧
        ∀k,1≤k→ k≤N+1→‖iteratedFDeriv ℝ k (installed.phase o l) z‖≤value*T^k := by
  classical
  intro installed obs O palette c T ξ admissible l hl
  have alphabet:∀a, cover.primary a=Sum.inl a.val:=by
    intro a
    by_contra different
    rcases cover.label a with pos|neg
    · have eqn:=congrArg (fun f:(ℕ⊕ℕ)→₀ℤ=>f (Sum.inl a.val)) ((named a).symm.trans pos)
      simp [Finsupp.single_apply,different,Ne.symm different] at eqn
    · have eqn:=congrArg (fun f:(ℕ⊕ℕ)→₀ℤ=>f (Sum.inl a.val)) ((named a).symm.trans neg)
      simp [Finsupp.single_apply,different,Ne.symm different] at eqn
  have listed:= (integerPrimaryWords_support_mass admissible).1 hl
  change l∈((Finset.univ : Finset (Fin U.weight.count)).filter (fun a=>
    ∃y∈O,obs.symm y∈(installed.chart (cover.source a)).symm '' cover.body a)).image cover.primary at listed
  obtain ⟨a,ha,eqn⟩:=Finset.mem_image.mp listed
  rw [alphabet] at eqn
  subst l
  have phaseSmooth:ContDiffOn ℝ ∞ (installed.phase o (.inl a.val)) obs.target :=by
    intro z hz
    change ContDiffWithinAt ℝ ∞ (chargedPhaseRegister src other (.inl a.val) ∘ (obs.symm:Model→M)) obs.target z
    simp only [chargedPhaseRegister,dif_pos a.isLt]
    exact ((((src a).extension.smooth _).comp z (contMDiffAt_symm_of_mem_maximalAtlas
      (original_mixed_chart_maximal (site:=site) o) hz)).contDiffAt).contDiffWithinAt
  refine ⟨phaseSmooth,?_⟩
  intro z hz
  have seen: z∈site.obs o:=physicalGrid_closedBall_observed site origins b o idx liveCell observation hz
  have visible : z∈obs.target:=nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ seen
  obtain ⟨inSource,inBody,germ⟩:=E₀.charged_buffered_closed_ball_letter R (chargedPhaseRegister src other)
    waves cover src geometry room layout w bumps wide δ A hA compare carried origins b o idx collar mesh
    a (Finset.mem_filter.mp ha).2 liveCell observation z hz
  let own:=site.chart (geometry a).1
  let g:Model→Model:=(own:M→Model) ∘ (obs.symm:Model→M)
  have good:obs.symm z∈own.source:=by
    simpa only [FixedGaussianMaterial.chart,(layout.1 a).2.1,(layout.1 a).1,own] using inSource
  have opened:=obs.isOpen_inter_preimage_symm own.open_source
  have smooth:ContDiffOn ℝ ∞ g (obs.target∩(obs.symm:Model→M) ⁻¹' own.source):=
    maximalTransition_contDiffOn (original_mixed_chart_maximal (site:=site) _) (original_mixed_chart_maximal (site:=site) _)
  have diff:=(smooth.contDiffAt (opened.mem_nhds ⟨visible,good⟩)).differentiableAt (by simp)
  have char:installed.phase o (.inl a.val)=ᶠ[𝓝 z]
      fun y=>(geometry a).2.2 (own (obs.symm y)-(geometry a).2.1):=by
    change chargedPhaseRegister src other (.inl a.val) ∘ (obs.symm:Model→M) =ᶠ[𝓝 z] _
    simpa only [chargedPhaseRegister,dif_pos a.isLt,own] using germ
  have grad:=char.fderiv_eq.trans (((geometry a).2.2).hasFDerivAt.comp z
    (diff.hasFDerivAt.sub_const (geometry a).2.1)).fderiv
  refine ⟨by simpa only [ξ,chargedObservedFrequency,dif_pos a.isLt,g,own] using grad,?_⟩
  have active: obs.symm z∈(src a).chart.symm '' (src a).body:=
    ⟨(src a).chart (obs.symm z),inBody,(src a).chart.left_inv inSource⟩
  have price:=layout.1.phase_price_of_source_body other a o z seen active N
  intro k positive allowed
  exact (price.2 k positive allowed).trans (mul_le_mul_of_nonneg_right (bounded a)
    (pow_nonneg (zero_le_one.trans (site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside N).1) _))

/-- The complete second derivative under an actual change of native chart.
The second summand is tangent to the image of the map. -/
private theorem material_chart_second_rule
    (F:M→CriticalEmbedding.E (criticalDim n))
    (reg:ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ F)
    (ob own:OpenPartialHomeomorph M Model)
    (hb:ob∈IsManifold.maximalAtlas IM ∞ M) (ho:own∈IsManifold.maximalAtlas IM ∞ M)
    (z:Model) (hz:z∈ob.target) (hx:ob.symm z∈own.source) :
    let f:=F ∘ (ob.symm:Model→M)
    let g:=F ∘ (own.symm:Model→M)
    let back:Model→Model:=(own:M→Model) ∘ (ob.symm:Model→M)
    let A:=fderiv ℝ back z
    fderiv ℝ f z=(fderiv ℝ g (back z)).comp A ∧
    ∀ u v:Model, fderiv ℝ (fderiv ℝ f) z u v=
      fderiv ℝ g (back z) (fderiv ℝ (fderiv ℝ back) z u v)+
      fderiv ℝ (fderiv ℝ g) (back z) (A u) (A v) := by
  intro f g back A
  let O:=ob.target∩(ob.symm:Model→M) ⁻¹' own.source
  have op:IsOpen O:=ob.isOpen_inter_preimage_symm own.open_source
  have atZ:z∈O:=⟨hz,hx⟩
  have sg:ContDiffOn ℝ ∞ g own.target:=(reg.comp_contMDiffOn
    (contMDiffOn_symm_of_mem_maximalAtlas ho)).contDiffOn
  have sb:ContDiffOn ℝ ∞ back O:=maximalTransition_contDiffOn ho hb
  have backIn:MapsTo back O own.target:=fun _ hy=>own.map_source hy.2
  have agree:EqOn f (g ∘ back) O:=by
    intro y hy
    change F (ob.symm y)=F (own.symm (own (ob.symm y)))
    rw [own.left_inv hy.2]
  have df:EqOn (fderiv ℝ f) (fun y=>(fderiv ℝ g (back y)).comp (fderiv ℝ back y)) O:=by
    intro y hy
    have inTarget:=own.open_target.mem_nhds (backIn hy)
    have dg:=(sg.contDiffAt inTarget).differentiableAt (by simp)
    have db:=(sb.contDiffAt (op.mem_nhds hy)).differentiableAt (by simp)
    exact ((agree.eventuallyEq_of_mem (op.mem_nhds hy)).fderiv_eq).trans (fderiv_comp y dg db)
  have dg:=((sg.fderiv_of_isOpen own.open_target (m:=∞) (by simp)).contDiffAt
    (own.open_target.mem_nhds (backIn atZ))).differentiableAt (by simp)
  have db:=((sb.fderiv_of_isOpen op (m:=∞) (by simp)).contDiffAt
    (op.mem_nhds atZ)).differentiableAt (by simp)
  have chain:=(dg.hasFDerivAt.comp z ((sb.contDiffAt (op.mem_nhds atZ)).differentiableAt
    (by simp)).hasFDerivAt).clm_comp db.hasFDerivAt
  refine ⟨df atZ,?_⟩
  intro u v
  exact congrArg (fun K:Model→L[ℝ]Model→L[ℝ]CriticalEmbedding.E (criticalDim n)=>K u v)
    (((df.eventuallyEq_of_mem (op.mem_nhds atZ)).fderiv_eq).trans chain.fderiv)

/-- At the same physical point the vertical acceleration of the transition
drops out of the normal projection. The two tangent slots use its actual
derivative. -/
theorem material_chart_normal_second
    (F:M→CriticalEmbedding.E (criticalDim n))
    (reg:ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ F)
    (ob own:OpenPartialHomeomorph M Model)
    (hb:ob∈IsManifold.maximalAtlas IM ∞ M) (ho:own∈IsManifold.maximalAtlas IM ∞ M)
    (z:Model) (hz:z∈ob.target) (hx:ob.symm z∈own.source) :
    let f:=F ∘ (ob.symm:Model→M)
    let g:=F ∘ (own.symm:Model→M)
    let back:Model→Model:=(own:M→Model) ∘ (ob.symm:Model→M)
    let A:=fderiv ℝ back z
    firstJetNormal (fderiv ℝ f z)=firstJetNormal (fderiv ℝ g (back z)) ∧
    ∀ u v:Model,nativeSecondFormArray f z u v=nativeSecondFormArray g (back z) (A u) (A v) := by
  intro f g back A
  have forward:=material_chart_second_rule F reg ob own hb ho z hz hx
  have reverse:=material_chart_second_rule F reg own ob ho hb (back z) (own.map_source hx)
    (show own.symm (back z)∈ob.source by
      rw [show own.symm (back z)=ob.symm z from own.left_inv hx]
      exact ob.map_target hz)
  let inv:Model→Model:=(ob:M→Model) ∘ (own.symm:Model→M)
  have center:inv (back z)=z:=by
    change ob (own.symm (own (ob.symm z)))=z
    rw [own.left_inv hx,ob.right_inv hz]
  have rwBack:fderiv ℝ g (back z)=(fderiv ℝ f z).comp (fderiv ℝ inv (back z)):=by
    simpa only [center] using (show fderiv ℝ g (back z)=
      (fderiv ℝ f (inv (back z))).comp (fderiv ℝ inv (back z)) from reverse.1)
  have rwF:fderiv ℝ f z=(fderiv ℝ g (back z)).comp A:=forward.1
  have ranges:(fderiv ℝ f z).range=(fderiv ℝ g (back z)).range:=by
    apply le_antisymm
    · rintro _ ⟨a,rfl⟩
      exact ⟨A a,(congrArg (fun K:Model→L[ℝ]CriticalEmbedding.E (criticalDim n)=>K a) rwF).symm⟩
    · rintro _ ⟨a,rfl⟩
      exact ⟨fderiv ℝ inv (back z) a,
        (congrArg (fun K:Model→L[ℝ]CriticalEmbedding.E (criticalDim n)=>K a) rwBack).symm⟩
  have normal:firstJetNormal (fderiv ℝ f z)=firstJetNormal (fderiv ℝ g (back z)):=by
    unfold firstJetNormal
    rw [ranges]
  refine ⟨normal,?_⟩
  intro u v
  have hproj_sub : ∀ (K₁ K₂ : Submodule ℝ PacketTarget) (_ : K₁ = K₂) (w : PacketTarget),
      K₁.starProjection w = K₂.starProjection w := by
    intro K₁ K₂ hK w; subst hK; rfl
  have hproj : ∀ w, (firstJetNormal (fderiv ℝ f z)).starProjection w =
      (firstJetNormal (fderiv ℝ g (back z))).starProjection w := hproj_sub _ _ normal
  change (firstJetNormal (fderiv ℝ f z)).starProjection (fderiv ℝ (fderiv ℝ f) z u v)=_
  rw [hproj,forward.2 u v,map_add]
  have tangent (a:Model):
      (firstJetNormal (fderiv ℝ g (back z))).starProjection (fderiv ℝ g (back z) a)=0:=by
    change ((fderiv ℝ g (back z)).range)ᗮ.starProjection _=_
    rw [Submodule.starProjection_orthogonal_val,
      Submodule.starProjection_eq_self_iff.mpr (show fderiv ℝ g (back z) a∈
        (fderiv ℝ g (back z)).range from ⟨a,rfl⟩),sub_self]
  rw [tangent,zero_add]
  rfl

/-- At a common material point both full normal frames span the normal to
the same immersion. Consequently their stresses have the same kernel after
transport of both tensor slots, even if the two chosen frames differ. -/
theorem material_normal_row_kernel_at_common_point
    {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {h:ℕ} (F:M→CriticalEmbedding.E (criticalDim n))
    (reg:ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ F) (σ:ℝ)
    (ob own:OpenPartialHomeomorph M Model)
    (hb:ob∈IsManifold.maximalAtlas IM ∞ M) (ho:own∈IsManifold.maximalAtlas IM ∞ M)
    (B:NormalMeanChart H h F ob σ) (C:NormalMeanChart H h F own σ)
    (z:Model) (inB:z∈B.domain) (xOwn:ob.symm z∈own.source)
    (inC:own (ob.symm z)∈C.domain)
    (dim:finrank ℝ (CriticalEmbedding.E (criticalDim n))=finrank ℝ Model+finrank ℝ (CriticalEmbedding.E h))
    (imm:Injective (fderiv ℝ (F ∘ (ob.symm:Model→M)) z)) :
    let back:Model→Model:=(own:M→Model) ∘ (ob.symm:Model→M)
    let t:=back z
    let transfer:=meanObserverStressMap B.stress C.stress (fderiv ℝ back z)
    (B.frame z).range=(C.frame t).range ∧
    (∀ a b:CriticalEmbedding.E h,B.frame z a=C.frame t b →
      (InnerProductSpace.toDual ℝ (CriticalEmbedding.E h) a).comp (B.row z)=
        ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E h) b).comp (C.row t)).comp transfer) ∧
    ∀ Q:H,Q∈(B.row z).ker ↔ transfer Q∈(C.row t).ker := by
  intro back t transfer
  let f:=F ∘ (ob.symm:Model→M)
  let g:=F ∘ (own.symm:Model→M)
  let N:=firstJetNormal (fderiv ℝ f z)
  have form:=material_chart_normal_second F reg ob own hb ho z (B.inside inB) xOwn
  have sameN:N=firstJetNormal (fderiv ℝ g t):=form.1
  have nd:finrank ℝ N=finrank ℝ (CriticalEmbedding.E h):=by
    have sum:=(fderiv ℝ f z).range.finrank_add_finrank_orthogonal
    change finrank ℝ (fderiv ℝ f z).range + finrank ℝ N=finrank ℝ (CriticalEmbedding.E (criticalDim n)) at sum
    rw [LinearMap.finrank_range_of_inj (f:=(fderiv ℝ f z).toLinearMap) imm,dim] at sum
    exact Nat.add_left_cancel sum
  have imageB:(B.frame z).range=N:=by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨a,rfl⟩
      exact B.normal z inB a
    · exact (nd.trans (LinearMap.finrank_range_of_inj (f:=(B.frame z).toLinearMap)
        (physical_mean_frame_injective (N:=B) (hy:=inB))).symm).le
  have imageC:(C.frame t).range=N:=by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨b,rfl⟩
      rw [sameN]
      exact C.normal t inC b
    · exact (nd.trans (LinearMap.finrank_range_of_inj (f:=(C.frame t).toLinearMap)
        (physical_mean_frame_injective (N:=C) (hy:=inC))).symm).le
  have image: (B.frame z).range=(C.frame t).range:=imageB.trans imageC.symm
  have reads (a b:CriticalEmbedding.E h) (agree:B.frame z a=C.frame t b):
      (InnerProductSpace.toDual ℝ (CriticalEmbedding.E h) a).comp (B.row z)=
        ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E h) b).comp (C.row t)).comp transfer:=by
    apply mean_stress_read_ext B.stress
    intro u v
    simp only [ContinuousLinearMap.comp_apply, transfer]
    rw [mean_observer_stress_product,B.shape z inB u v,C.shape t inC]
    change inner ℝ a (σ⁻¹ • (B.frame z).adjoint (nativeSecondFormArray f z u v))=
      inner ℝ b (σ⁻¹ • (C.frame t).adjoint (nativeSecondFormArray g t (fderiv ℝ back z u) (fderiv ℝ back z v)))
    rw [real_inner_smul_right,real_inner_smul_right,(B.frame z).adjoint_inner_right,
      (C.frame t).adjoint_inner_right,agree,form.2 u v]
  refine ⟨image,reads,?_⟩
  intro Q
  change B.row z Q=0 ↔ C.row t (transfer Q)=0
  constructor
  · intro zeroB
    apply ext_inner_left ℝ
    intro b
    obtain ⟨a,ha⟩:C.frame t b∈(B.frame z).range:=image.ge ⟨b,rfl⟩
    have val:=congrArg (fun L:StrongDual ℝ H=>L Q) (reads a b ha)
    change inner ℝ a (B.row z Q)=inner ℝ b (C.row t (transfer Q)) at val
    simpa only [zeroB,inner_zero_right] using val.symm
  · intro zeroC
    apply ext_inner_left ℝ
    intro a
    obtain ⟨b,hb'⟩:B.frame z a∈(C.frame t).range:=image.le ⟨a,rfl⟩
    have val:=congrArg (fun L:StrongDual ℝ H=>L Q) (reads a b hb'.symm)
    change inner ℝ a (B.row z Q)=inner ℝ b (C.row t (transfer Q)) at val
    simpa only [zeroC,inner_zero_right] using val


/-- Simultaneous transport of the stress and both covector arguments of the
actual pencil. The entries are tested on the entire symmetric square. -/
theorem material_mixed_covector_at_common_point
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (obs own : H ≃ₗ[ℝ] SymmetricSquare Model) (back : Model →L[ℝ] Model)
    (ξ β : StrongDual ℝ Model) :
    (mixedStressCovector own ξ β).comp (meanObserverStressMap obs own back) =
      mixedStressCovector obs (ξ.comp back) (β.comp back) := by
  apply mean_stress_read_ext obs
  intro u v
  rw [ContinuousLinearMap.comp_apply, mean_observer_stress_product]
  simp only [mixedStressCovector_apply, LinearEquiv.apply_symm_apply,
    contractionKernelCovectorEval_apply, contractionKernelQuotientMap_product,
    ContinuousLinearMap.comp_apply, map_smul, map_add, smul_eq_mul]
  rfl

/-- The registered determinant is unchanged when the same kernel rows
and the full dual basis are expressed through the actual chart derivative. -/
theorem material_registered_pencil_transported
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {J : Type*} [Fintype J] [DecidableEq J]
    (obs own : H ≃ₗ[ℝ] SymmetricSquare Model) (back : Model →L[ℝ] Model)
    (β : J → StrongDual ℝ Model) (rows : J → H) (ξ : StrongDual ℝ Model) :
    nativeRegisteredPencilMatrix own β (fun i ↦ meanObserverStressMap obs own back (rows i)) ξ =
      nativeRegisteredPencilMatrix obs (fun l ↦ (β l).comp back) rows (ξ.comp back) := by
  ext i l
  exact DFunLike.congr_fun (material_mixed_covector_at_common_point obs own back ξ (β l)) (rows i)

/- Build the carrier on the full lattice ball using its selected real covectors.
The center logarithmic derivative agrees exactly with the nominal signed sum.
The determinant is tested on the chosen physical row and its kernel basis. -/
/-- The signed relation uses the original wavelength of every surviving
letter. Bounding the perturbation at every retained node therefore costs
the integer word's total absolute multiplicity. -/
theorem material_word_reference_difference {Key:Type*} [DecidableEq Key]
    (m:Key→₀ℤ) (degree:ℕ) (weight:ℝ) (wavelength:Key→ℝ)
    (frozen reference:Key→StrongDual ℝ Model) (osc:ℝ)
    (positive:0<weight) (fastest:∀l∈m.support,weight≤wavelength l)
    (mass:(∑l∈m.support,|(m l:ℝ)|)≤degree) (nonnegative:0≤osc)
    (move:∀l∈m.support,‖frozen l-reference l‖≤osc) :
    ‖(∑l∈m.support,((m l:ℝ)*(weight/wavelength l)) • frozen l)-
       (∑l∈m.support,((m l:ℝ)*(weight/wavelength l)) • reference l)‖≤degree*osc := by
  rw [←Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    ∑l∈m.support,‖((m l:ℝ)*(weight/wavelength l)) • frozen l-
        ((m l:ℝ)*(weight/wavelength l)) • reference l‖ ≤ ∑l∈m.support,|(m l:ℝ)| *osc:=by
      apply Finset.sum_le_sum
      intro l hl
      have pos:=positive.trans_le (fastest l hl)
      have ratio:weight/wavelength l≤1:=(div_le_one pos).mpr (fastest l hl)
      rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (div_nonneg positive.le pos.le)]
      exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) ratio) (move l hl) (norm_nonneg _) (abs_nonneg _)
    _=(∑l∈m.support,|(m l:ℝ)|)*osc:=(Finset.sum_mul ..).symm
    _≤_:=(mul_le_mul_of_nonneg_right mass nonnegative)

/-- Read the determinant on the continued ordinary sheet at the common reference point,
while the actual registered phases keep their original, frozen material centers. -/
theorem ReachedGaussianPartition.charged_material_grid_source_at_reference {q₁:ℕ} {F₁ BIdx:Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [Fintype BIdx] [DecidableEq BIdx] [DecidableEq L]
    {U:MixedPhysicalWeight (ℕ⊕ℕ) n M} (src:Fin U.weight.count→FixedGaussianMaterial site)
    (geometry:Fin U.weight.count→L×Model×StrongDual ℝ Model) (room:Fin U.weight.count→↥E₀.labels)
    (other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ) (d:ℝ)
    (cover:MixedPrimaryCover (site.withMaterialPhases (chargedPhaseRegister src other)
      (chargedWaveRegister U.weight.count d later)) U)
    (layout:E₀.ChargedBufferedLayout R cover src geometry room)
    (named:∀a,U.label a=Finsupp.single (Sum.inl a.val) 1)
    (w:{t:ℝ//0<t}) (bumps:E₀.PhysicalBumps R w) (wide:∀i:↥E₀.labels,8*(w:ℝ)≤E₀.width i.val)
    (δ A:ℝ) (hA:1≤A) (compare:ChargedAtlasComparisonNear site.atlas ⟨site.window,site.closed,site.inside⟩ δ A)
    (carried:∀o:L,tsupport (site.atlas.part o)⊆site.window o)
    (origins:L→Model) (b:{t:ℝ//0<t}) (o:L) (idx:Fin n→ℤ)
    (collar:(site.scale:ℝ)*((2*(n+1:ℝ))*(b:ℝ))≤δ)
    (mesh:A*((2*(n+1:ℝ))*(b:ℝ))≤4*(w:ℝ)) (degree N:ℕ) (m:(ℕ⊕ℕ)→₀ℤ)
    (liveCell:(physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty)
    (observation:2*materialGridRadius n b≤site.atlas.radius)
    (value:ℝ) (valueNonnegative:0≤value) (bounded:∀a,‖(geometry a).2.2‖≤value)
    (dual:Module.Basis BIdx ℝ (StrongDual ℝ Model)) (basis:Module.Basis BIdx ℝ F₁)
    (rates:MixedInverseRates) (cost:MaterialGridKernelCosts) (orderPositive:1≤N)
    (exponent Δ:ℝ) (domain:Set Model) (frame:Model→CriticalEmbedding.E q₁→L[ℝ] PacketTarget)
    (strength:Model→CriticalEmbedding.E q₁→L[ℝ] CriticalEmbedding.E q₁) :
    let waves:=chargedWaveRegister U.weight.count d later
    let installed:=site.withMaterialPhases (chargedPhaseRegister src other) waves
    let obs:=site.chart o
    let palette:=fourierCellPrimaryPalette installed U cover o (nativeGridPaletteWindow site origins b o idx)
    let c:=nativeGridCenter (origins o) b idx
    let rad:=materialGridRadius n b
    let ball:=Metric.closedBall c rad
    let T:ℝ:=site.atlas.integerPacketTransitionCost site.window site.closed site.inside N
    let weight:=site.amplitude^exponent
    let ell:=Real.sqrt weight
    let map₀:=site.G ∘ (obs.symm:Model→M)
    let row:=physicalMaterialShapeRow tensor site.slope map₀ frame strength c
    let ξ:=chargedObservedFrequency site.chart geometry other obs c
    let nominal:=∑l∈m.support,((m l:ℝ)*(weight/waves l)) • ξ l
    m∈integerPrimaryWords palette degree →
    IsOpen domain → ball⊆domain → domain⊆obs.target →
    ell≤1 → ell≤Δ → weight≤d^2 →
    value*T≤rates.phase → value*T^2≤cost.hessian → value*T^(N+1)≤rates.phaseJet →
    (degree:ℝ)*(value*T)+1≤cost.angles →
    ‖nominal‖≤(degree:ℝ)*(value*T) ∧
    ∀(reference:StrongDual ℝ Model), ‖reference‖≤(degree:ℝ)*(value*T) →
    ‖nominal-reference‖≤(cost.spectralFraction tensor dual basis rates:ℝ)*Δ →
    ∀e:row.ker ≃ₗᵢ[ℝ] F₁, 2*Δ≤|(materialGridCenterMatrix tensor dual basis row e reference).det| →
    (∀z∈ball,(∑l:Fin q₁,‖iteratedFDeriv ℝ 1
      (normalizedNormalShapeRow site.slope map₀ (physicalShapeColumns frame strength l)) z‖)≤cost.rowSlope) →
    PhysicalSourceRowGeometry tensor site.slope map₀ frame strength domain ball ell (Δ/2) N rates.immersion
      rates.position (2*(rates.shapeJet:ℝ)) rates.rightInverse rates.frame rates.strength →
    (materialGridCenterCarrier installed o m exponent c=Complex.ofRealCLM.comp nominal) ∧
      ∃source:MaterialGridCarrierSource installed tensor dual basis rates cost N o m c rad exponent Δ,
        source.nominal=reference ∧ source.frame=frame ∧ source.strength=strength ∧
          source.domain=domain ∧ HEq source.referenceBasis e := by
  classical
  intro waves installed obs palette c rad ball T weight ell map₀ row ξ nominal admitted opened inside target
    small fits chosenBand first second higher angles
  have alphabet:∀a, cover.primary a=Sum.inl a.val:=by
    intro a
    by_contra different
    rcases cover.label a with pos|neg
    · have eqn:=congrArg (fun f:(ℕ⊕ℕ)→₀ℤ=>f (Sum.inl a.val)) ((named a).symm.trans pos)
      simp [Finsupp.single_apply,different,Ne.symm different] at eqn
    · have eqn:=congrArg (fun f:(ℕ⊕ℕ)→₀ℤ=>f (Sum.inl a.val)) ((named a).symm.trans neg)
      simp [Finsupp.single_apply,different,Ne.symm different] at eqn
  have fastest(l:ℕ⊕ℕ)(hl:l∈m.support):weight≤waves l:=by
    have listed:= (integerPrimaryWords_support_mass admitted).1 hl
    change l∈((Finset.univ : Finset (Fin U.weight.count)).filter (fun a=>
      ∃y∈nativeGridPaletteWindow site origins b o idx,obs.symm y∈(installed.chart (cover.source a)).symm '' cover.body a)).image cover.primary at listed
    obtain ⟨a,ha,eqn⟩:=Finset.mem_image.mp listed
    rw [alphabet] at eqn
    subst l
    simpa only [waves,chargedWaveRegister,if_pos a.isLt] using chosenBand
  have jets:=E₀.charged_closed_ball_phase_jets R src geometry room other waves cover layout named w bumps wide
    δ A hA compare carried origins b o idx collar mesh degree N m liveCell observation value bounded admitted
  have center:c∈ball:=Metric.mem_closedBall_self (materialGridRadius_pos n b).le
  have one:1≤T:=(site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside N).1
  have nonnegativeT:0≤T:=zero_le_one.trans one
  have posWeight:0<weight:=Real.rpow_pos_of_pos site.positive _
  have firstJet (l:ℕ⊕ℕ) (hl:l∈m.support) (z:Model) (hz:z∈ball) :
      ‖fderiv ℝ (installed.phase o l) z‖≤value*T:=by
    have bound:=((jets l hl).2 z hz).2 1 le_rfl (by omega)
    simpa only [norm_iteratedFDeriv_one,pow_one] using bound
  have carrier:=materialGridCenterCarrier_eq installed o m exponent c fastest (fun l hl=>
    (((jets l hl).1.contDiffAt (obs.open_target.mem_nhds (target (inside center)))).of_le (by simp)))
  have identity:materialGridCenterCarrier installed o m exponent c=Complex.ofRealCLM.comp nominal:=by
    rw [carrier]
    apply congrArg (fun a:StrongDual ℝ Model=>Complex.ofRealCLM.comp a)
    apply Finset.sum_congr rfl
    intro l hl
    exact congrArg (fun v:StrongDual ℝ Model=>((m l:ℝ)*(weight/waves l)) • v) ((jets l hl).2 c center).1
  have normNominal:‖nominal‖≤(degree:ℝ)*(value*T):=by
    apply (norm_sum_le _ _).trans
    calc
      ∑l∈m.support,‖((m l:ℝ)*(weight/waves l)) • ξ l‖ ≤ ∑l∈m.support,|(m l:ℝ)| *(value*T):=by
        apply Finset.sum_le_sum
        intro l hl
        have positive:=posWeight.trans_le (fastest l hl)
        have ratio:=((div_le_one positive).mpr (fastest l hl))
        have cov:‖ξ l‖≤value*T:=by
          have h1 := ((jets l hl).2 c center).1
          dsimp only at h1
          change ‖chargedObservedFrequency site.chart geometry other (site.chart o) c l‖≤value*T
          rw [←h1]
          exact firstJet l hl c center
        rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (div_nonneg posWeight.le positive.le)]
        exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) ratio) cov (norm_nonneg _) (abs_nonneg _)
      _=(∑l∈m.support,|(m l:ℝ)|)*(value*T):=(Finset.sum_mul ..).symm
      _≤_:=mul_le_mul_of_nonneg_right (integerPrimaryWords_support_mass admitted).2
        (mul_nonneg valueNonnegative nonnegativeT)
  refine ⟨normNominal,?_⟩
  intro reference refNorm paidMove e gap rowFee sourceGeometry
  have complexBound (v:StrongDual ℝ Model):‖Complex.ofRealCLM.comp v‖≤‖v‖:=by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro z
    simpa only [ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,Complex.norm_real] using v.le_opNorm z
  refine ⟨identity,⟨
    { domain:=domain,openDomain:=opened,readingDomain:=inside,frame:=frame,strength:=strength,
      referenceBasis:=e,nominal:=reference,angleBound:=(add_le_add ((complexBound _).trans refNorm) le_rfl).trans angles,
      centerCost:=?_,spectrum:=gap,fastest:=fastest,
      phaseSmooth:=fun l hl=>(jets l hl).1.mono target,
      phaseFirst:=fun z hz l hl=>(firstJet l hl z hz).trans first,
      hessian:=?_,phaseJets:=?_,rowSlope:=rowFee,material:=sourceGeometry },rfl,rfl,rfl,rfl,HEq.rfl⟩⟩
  · rw [identity,dist_eq_norm]
    have eqn:Complex.ofRealCLM.comp nominal-Complex.ofRealCLM.comp reference=Complex.ofRealCLM.comp (nominal-reference):=by
      ext z
      exact (map_sub Complex.ofRealCLM (nominal z) (reference z)).symm
    rw [eqn]
    exact (complexBound _).trans paidMove
  · intro z hz l hl
    exact (((jets l hl).2 z hz).2 2 (by omega) (by omega)).trans second
  · intro k pos leN z hz l hl
    have cap:‖iteratedFDeriv ℝ (k+1) (installed.phase o l) z‖≤value*T^(N+1):=
      (((jets l hl).2 z hz).2 (k+1) (by omega) (by omega)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one (by omega)) valueNonnegative)
    have width:ell^k≤Δ:=(by
      simpa only [pow_one] using
        pow_le_pow_of_le_one (Real.sqrt_nonneg _) small pos : ell^k≤ell).trans fits
    exact (mul_le_mul width (cap.trans higher) (norm_nonneg _) ((Real.sqrt_nonneg _).trans fits)).trans_eq
      (mul_comm Δ _)


/-- A registered primary index keeps its own wavelength. Later indices
continue to use the supplied register. -/
def chargedWavelengthRegister {k:ℕ} (primary:Fin k→ℝ) (later:(ℕ⊕ℕ)→ℝ) : (ℕ⊕ℕ)→ℝ
  | .inl j => if hj:j<k then primary ⟨j,hj⟩ else later (.inl j)
  | .inr j => later (.inr j)

def chargedBandAt {k:ℕ} (fine:Fin k→Bool) : ℕ⊕ℕ→Bool
  | .inl j => if hj:j<k then fine ⟨j,hj⟩ else false
  | .inr _ => false

/-- The fastest wavelength of a genuine word is determined on its
support. Both primal wavelengths stay attached to their original labels. -/
theorem charged_registered_word_band {site:MixedPhysicalSite (ℕ⊕ℕ) L n M}
    {U:MixedPhysicalWeight (ℕ⊕ℕ) n M} (cover:MixedPrimaryCover site U)
    (named:∀a,U.label a=Finsupp.single (Sum.inl a.val) 1) (o:L) (O:Set Model)
    (degree:ℕ) (m:(ℕ⊕ℕ)→₀ℤ) (fine:Fin U.weight.count→Bool) (later:(ℕ⊕ℕ)→ℝ)
    {h e β:ℝ} (hp:0<h) (small:h≤1) (βnn:0≤β)
    (admitted:m∈integerPrimaryWords (fourierCellPrimaryPalette site U cover o O) degree) :
    let band:=chargedBandAt fine
    let exponent:=if ∃l∈m.support,band l=true then e+2*β else e
    let wave:=chargedWavelengthRegister (fun a=>if fine a then h^(e+2*β) else h^e) later
    (exponent=e ∨ exponent=e+2*β) ∧
      (∀a:Fin U.weight.count,wave (.inl a.val)=(if fine a then h^(e+2*β) else h^e)) ∧
      ∀l∈m.support,h^exponent≤wave l ∧ h^(2*β)≤|(m l:ℝ)*(h^exponent/wave l)| := by
  classical
  intro band exponent wave
  have expBand:exponent=e ∨ exponent=e+2*β:=by
    by_cases h:∃l∈m.support,band l=true
    · exact Or.inr (if_pos h)
    · exact Or.inl (if_neg h)
  have atLabel (a:Fin U.weight.count):wave (.inl a.val)=(if fine a then h^(e+2*β) else h^e):=by
    simp only [wave,chargedWavelengthRegister,dif_pos a.isLt]
  refine ⟨expBand,atLabel,?_⟩
  have alphabet:∀a, cover.primary a=Sum.inl a.val:=by
    intro a
    by_contra different
    rcases cover.label a with pos|neg
    · have eqn:=congrArg (fun f:(ℕ⊕ℕ)→₀ℤ=>f (Sum.inl a.val)) ((named a).symm.trans pos)
      simp [Finsupp.single_apply,different,Ne.symm different] at eqn
    · have eqn:=congrArg (fun f:(ℕ⊕ℕ)→₀ℤ=>f (Sum.inl a.val)) ((named a).symm.trans neg)
      simp [Finsupp.single_apply,different,Ne.symm different] at eqn
  intro l hl
  have listed:=(integerPrimaryWords_support_mass admitted).1 hl
  change l∈((Finset.univ : Finset (Fin U.weight.count)).filter (fun a=>
    ∃y∈O,(site.chart o).symm y∈(site.chart (cover.source a)).symm '' cover.body a)).image cover.primary at listed
  obtain ⟨a,_,eqn⟩:=Finset.mem_image.mp listed
  rw [alphabet] at eqn
  subst l
  have bandRead:band (.inl a.val)=fine a:=by simp only [band,chargedBandAt,dif_pos a.isLt]
  have integral:1≤|(m (.inl a.val):ℝ)|:=by
    have nz:=Finsupp.mem_support_iff.mp hl
    rcases lt_or_gt_of_ne nz with neg|pos
    · rw [abs_of_neg (by exact_mod_cast neg)]
      exact_mod_cast (show 1≤ -(m (.inl a.val)) by omega)
    · rw [abs_of_pos (by exact_mod_cast pos)]
      exact_mod_cast (show 1≤m (.inl a.val) by omega)
  have fraction:=Real.rpow_le_one hp.le small (mul_nonneg (by norm_num:0≤(2:ℝ)) βnn)
  have equalCase (x:ℝ):h^x≤h^x ∧ h^(2*β)≤|(m (.inl a.val):ℝ)*(h^x/h^x)|:=by
    rw [div_self (Real.rpow_pos_of_pos hp x).ne',mul_one]
    exact ⟨le_rfl,fraction.trans integral⟩
  rw [atLabel]
  cases ha:fine a with
  | true =>
    have has:∃l∈m.support,band l=true:=⟨_,hl,bandRead.trans ha⟩
    have hexp : exponent = e + 2 * β := if_pos has
    simp only [ite_true]
    rw [hexp]
    exact equalCase (e+2*β)
  | false =>
    by_cases has:∃l∈m.support,band l=true
    · have ratio:h^(e+2*β)/h^e=h^(2*β):=by
        rw [Real.rpow_add hp]; field_simp [(Real.rpow_pos_of_pos hp e).ne']
      change h^exponent≤h^e ∧ h^(2*β)≤|(m (.inl a.val):ℝ)*(h^exponent/h^e)|
      dsimp only [exponent]
      rw [if_pos has,ratio,abs_mul,abs_of_nonneg (Real.rpow_nonneg hp.le _)]
      exact ⟨Real.rpow_le_rpow_of_exponent_ge hp small (by linarith only [βnn]),
        le_mul_of_one_le_left (Real.rpow_nonneg hp.le _) integral⟩
    · have hexp : exponent = e := if_neg has
      simp only [Bool.false_eq_true, ite_false]
      rw [hexp]
      exact equalCase e


/-- The finite register of two actual band layouts has one wavelength per
label. Flattening the pair of finite layouts does not change either
physical width, including at coincident spatial lattice points. -/
theorem charged_wave_on_band_layouts (Labels:Fin 2→Type*) [∀t,Fintype (Labels t)]
    (d:Fin 2→ℝ) (later:(ℕ⊕ℕ)→ℝ) {h e β:ℝ}
    (width₀:(d 0)^2=h^e) (width₁:(d 1)^2=h^(e+2*β)) :
    let enum:=Fintype.equivFin (Σt:Fin 2,Labels t)
    let fine:=fun k:Fin (Fintype.card (Σt:Fin 2,Labels t))=>decide ((enum.symm k).1=1)
    let waves:=chargedWavelengthRegister (fun k=>(d (enum.symm k).1)^2) later
    waves=chargedWavelengthRegister (fun k=>if fine k then h^(e+2*β) else h^e) later ∧
      ∀(t:Fin 2) (p:Labels t),waves (.inl (enum ⟨t,p⟩).val)=(d t)^2 := by
  classical
  intro enum fine waves
  constructor
  · have same (k:Fin (Fintype.card (Σt:Fin 2,Labels t))) :
        (d (enum.symm k).1)^2=(if fine k then h^(e+2*β) else h^e):=by
      have casesAt:(enum.symm k).1=0 ∨ (enum.symm k).1=1:=by
        have ht:((enum.symm k).1).val<2:=((enum.symm k).1).isLt
        omega
      rcases casesAt with htag|htag
      · simpa [fine,htag] using width₀
      · simpa [fine,htag] using width₁
    exact congrArg (fun f=>chargedWavelengthRegister f later) (funext same)
  · intro t p
    simp only [waves,chargedWavelengthRegister,dif_pos (enum ⟨t,p⟩).isLt,enum.symm_apply_apply]


/-- Exact carrier readout for separately registered physical wavelengths. -/
theorem ReachedGaussianPartition.charged_material_grid_source_with_wavelengths {q₁:ℕ} {F₁ BIdx:Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [Fintype BIdx] [DecidableEq BIdx] [DecidableEq L]
    {U:MixedPhysicalWeight (ℕ⊕ℕ) n M} (src:Fin U.weight.count→FixedGaussianMaterial site)
    (geometry:Fin U.weight.count→L×Model×StrongDual ℝ Model) (room:Fin U.weight.count→↥E₀.labels)
    (other:(ℕ⊕ℕ)→M→ℝ) (waves:(ℕ⊕ℕ)→ℝ)
    (cover:MixedPrimaryCover (site.withMaterialPhases (chargedPhaseRegister src other)
      waves) U)
    (layout:E₀.ChargedBufferedLayout R cover src geometry room)
    (named:∀a,U.label a=Finsupp.single (Sum.inl a.val) 1)
    (w:{t:ℝ//0<t}) (bumps:E₀.PhysicalBumps R w) (wide:∀i:↥E₀.labels,8*(w:ℝ)≤E₀.width i.val)
    (δ A:ℝ) (hA:1≤A) (compare:ChargedAtlasComparisonNear site.atlas ⟨site.window,site.closed,site.inside⟩ δ A)
    (carried:∀o:L,tsupport (site.atlas.part o)⊆site.window o)
    (origins:L→Model) (b:{t:ℝ//0<t}) (o:L) (idx:Fin n→ℤ)
    (collar:(site.scale:ℝ)*((2*(n+1:ℝ))*(b:ℝ))≤δ)
    (mesh:A*((2*(n+1:ℝ))*(b:ℝ))≤4*(w:ℝ)) (degree N:ℕ) (m:(ℕ⊕ℕ)→₀ℤ)
    (liveCell:(physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty)
    (observation:2*materialGridRadius n b≤site.atlas.radius)
    (value:ℝ) (valueNonnegative:0≤value) (bounded:∀a,‖(geometry a).2.2‖≤value)
    (dual:Module.Basis BIdx ℝ (StrongDual ℝ Model)) (basis:Module.Basis BIdx ℝ F₁)
    (rates:MixedInverseRates) (cost:MaterialGridKernelCosts) (orderPositive:1≤N)
    (exponent Δ:ℝ) (domain:Set Model) (frame:Model→CriticalEmbedding.E q₁→L[ℝ] PacketTarget)
    (strength:Model→CriticalEmbedding.E q₁→L[ℝ] CriticalEmbedding.E q₁) :
    let installed:=site.withMaterialPhases (chargedPhaseRegister src other) waves
    let obs:=site.chart o
    let palette:=fourierCellPrimaryPalette installed U cover o (nativeGridPaletteWindow site origins b o idx)
    let c:=nativeGridCenter (origins o) b idx
    let rad:=materialGridRadius n b
    let ball:=Metric.closedBall c rad
    let T:ℝ:=site.atlas.integerPacketTransitionCost site.window site.closed site.inside N
    let weight:=site.amplitude^exponent
    let ell:=Real.sqrt weight
    let map₀:=site.G ∘ (obs.symm:Model→M)
    let row:=physicalMaterialShapeRow tensor site.slope map₀ frame strength c
    let ξ:=chargedObservedFrequency site.chart geometry other obs c
    let nominal:=∑l∈m.support,((m l:ℝ)*(weight/waves l)) • ξ l
    m∈integerPrimaryWords palette degree →
    IsOpen domain → ball⊆domain → domain⊆obs.target →
    ell≤1 → ell≤Δ → (∀l∈m.support,weight≤waves l) →
    value*T≤rates.phase → value*T^2≤cost.hessian → value*T^(N+1)≤rates.phaseJet →
    (degree:ℝ)*(value*T)+1≤cost.angles →
    ‖nominal‖≤(degree:ℝ)*(value*T) ∧
    ∀(reference:StrongDual ℝ Model), ‖reference‖≤(degree:ℝ)*(value*T) →
    ‖nominal-reference‖≤(cost.spectralFraction tensor dual basis rates:ℝ)*Δ →
    ∀e:row.ker ≃ₗᵢ[ℝ] F₁, 2*Δ≤|(materialGridCenterMatrix tensor dual basis row e reference).det| →
    (∀z∈ball,(∑l:Fin q₁,‖iteratedFDeriv ℝ 1
      (normalizedNormalShapeRow site.slope map₀ (physicalShapeColumns frame strength l)) z‖)≤cost.rowSlope) →
    PhysicalSourceRowGeometry tensor site.slope map₀ frame strength domain ball ell (Δ/2) N rates.immersion
      rates.position (2*(rates.shapeJet:ℝ)) rates.rightInverse rates.frame rates.strength →
    (materialGridCenterCarrier installed o m exponent c=Complex.ofRealCLM.comp nominal) ∧
      ∃source:MaterialGridCarrierSource installed tensor dual basis rates cost N o m c rad exponent Δ,
        source.nominal=reference ∧ source.frame=frame ∧ source.strength=strength ∧
          source.domain=domain ∧ HEq source.referenceBasis e := by
  classical
  intro installed obs palette c rad ball T weight ell map₀ row ξ nominal admitted opened inside target
    small fits fastest first second higher angles
  have jets:=E₀.charged_closed_ball_phase_jets R src geometry room other waves cover layout named w bumps wide
    δ A hA compare carried origins b o idx collar mesh degree N m liveCell observation value bounded admitted
  have center:c∈ball:=Metric.mem_closedBall_self (materialGridRadius_pos n b).le
  have one:1≤T:=(site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside N).1
  have nonnegativeT:0≤T:=zero_le_one.trans one
  have posWeight:0<weight:=Real.rpow_pos_of_pos site.positive _
  have firstJet (l:ℕ⊕ℕ) (hl:l∈m.support) (z:Model) (hz:z∈ball) :
      ‖fderiv ℝ (installed.phase o l) z‖≤value*T:=by
    have bound:=((jets l hl).2 z hz).2 1 le_rfl (by omega)
    simpa only [norm_iteratedFDeriv_one,pow_one] using bound
  have carrier:=materialGridCenterCarrier_eq installed o m exponent c fastest (fun l hl=>
    (((jets l hl).1.contDiffAt (obs.open_target.mem_nhds (target (inside center)))).of_le (by simp)))
  have identity:materialGridCenterCarrier installed o m exponent c=Complex.ofRealCLM.comp nominal:=by
    rw [carrier]
    apply congrArg (fun a:StrongDual ℝ Model=>Complex.ofRealCLM.comp a)
    apply Finset.sum_congr rfl
    intro l hl
    exact congrArg (fun v:StrongDual ℝ Model=>((m l:ℝ)*(weight/waves l)) • v) ((jets l hl).2 c center).1
  have normNominal:‖nominal‖≤(degree:ℝ)*(value*T):=by
    apply (norm_sum_le _ _).trans
    calc
      ∑l∈m.support,‖((m l:ℝ)*(weight/waves l)) • ξ l‖ ≤ ∑l∈m.support,|(m l:ℝ)| *(value*T):=by
        apply Finset.sum_le_sum
        intro l hl
        have positive:=posWeight.trans_le (fastest l hl)
        have ratio:=((div_le_one positive).mpr (fastest l hl))
        have cov:‖ξ l‖≤value*T:=by
          have h1 := ((jets l hl).2 c center).1
          dsimp only at h1
          change ‖chargedObservedFrequency site.chart geometry other (site.chart o) c l‖≤value*T
          rw [←h1]
          exact firstJet l hl c center
        rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (div_nonneg posWeight.le positive.le)]
        exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) ratio) cov (norm_nonneg _) (abs_nonneg _)
      _=(∑l∈m.support,|(m l:ℝ)|)*(value*T):=(Finset.sum_mul ..).symm
      _≤_:=mul_le_mul_of_nonneg_right (integerPrimaryWords_support_mass admitted).2
        (mul_nonneg valueNonnegative nonnegativeT)
  refine ⟨normNominal,?_⟩
  intro reference refNorm paidMove e gap rowFee sourceGeometry
  have complexBound (v:StrongDual ℝ Model):‖Complex.ofRealCLM.comp v‖≤‖v‖:=by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro z
    simpa only [ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,Complex.norm_real] using v.le_opNorm z
  refine ⟨identity,⟨
    { domain:=domain,openDomain:=opened,readingDomain:=inside,frame:=frame,strength:=strength,
      referenceBasis:=e,nominal:=reference,angleBound:=(add_le_add ((complexBound _).trans refNorm) le_rfl).trans angles,
      centerCost:=?_,spectrum:=gap,fastest:=fastest,
      phaseSmooth:=fun l hl=>(jets l hl).1.mono target,
      phaseFirst:=fun z hz l hl=>(firstJet l hl z hz).trans first,
      hessian:=?_,phaseJets:=?_,rowSlope:=rowFee,material:=sourceGeometry },rfl,rfl,rfl,rfl,HEq.rfl⟩⟩
  · rw [identity,dist_eq_norm]
    have eqn:Complex.ofRealCLM.comp nominal-Complex.ofRealCLM.comp reference=Complex.ofRealCLM.comp (nominal-reference):=by
      ext z
      exact (map_sub Complex.ofRealCLM (nominal z) (reference z)).symm
    rw [eqn]
    exact (complexBound _).trans paidMove
  · intro z hz l hl
    exact (((jets l hl).2 z hz).2 2 (by omega) (by omega)).trans second
  · intro k pos leN z hz l hl
    have cap:‖iteratedFDeriv ℝ (k+1) (installed.phase o l) z‖≤value*T^(N+1):=
      (((jets l hl).2 z hz).2 (k+1) (by omega) (by omega)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one (by omega)) valueNonnegative)
    have width:ell^k≤Δ:=(by
      simpa only [pow_one] using
        pow_le_pow_of_le_one (Real.sqrt_nonneg _) small pos : ell^k≤ell).trans fits
    exact (mul_le_mul width (cap.trans higher) (norm_nonneg _) ((Real.sqrt_nonneg _).trans fits)).trans_eq
      (mul_comm Δ _)

theorem ReachedGaussianPartition.charged_material_grid_source {q₁:ℕ} {F₁ BIdx:Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [Fintype BIdx] [DecidableEq BIdx] [DecidableEq L]
    {U:MixedPhysicalWeight (ℕ⊕ℕ) n M} (src:Fin U.weight.count→FixedGaussianMaterial site)
    (geometry:Fin U.weight.count→L×Model×StrongDual ℝ Model) (room:Fin U.weight.count→↥E₀.labels)
    (other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ) (d:ℝ)
    (cover:MixedPrimaryCover (site.withMaterialPhases (chargedPhaseRegister src other)
      (chargedWaveRegister U.weight.count d later)) U)
    (layout:E₀.ChargedBufferedLayout R cover src geometry room)
    (named:∀a,U.label a=Finsupp.single (Sum.inl a.val) 1)
    (w:{t:ℝ//0<t}) (bumps:E₀.PhysicalBumps R w) (wide:∀i:↥E₀.labels,8*(w:ℝ)≤E₀.width i.val)
    (δ A:ℝ) (hA:1≤A) (compare:ChargedAtlasComparisonNear site.atlas ⟨site.window,site.closed,site.inside⟩ δ A)
    (carried:∀o:L,tsupport (site.atlas.part o)⊆site.window o)
    (origins:L→Model) (b:{t:ℝ//0<t}) (o:L) (idx:Fin n→ℤ)
    (collar:(site.scale:ℝ)*((2*(n+1:ℝ))*(b:ℝ))≤δ)
    (mesh:A*((2*(n+1:ℝ))*(b:ℝ))≤4*(w:ℝ)) (degree N:ℕ) (m:(ℕ⊕ℕ)→₀ℤ)
    (liveCell:(physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty)
    (observation:2*materialGridRadius n b≤site.atlas.radius)
    (value:ℝ) (valueNonnegative:0≤value) (bounded:∀a,‖(geometry a).2.2‖≤value)
    (dual:Module.Basis BIdx ℝ (StrongDual ℝ Model)) (basis:Module.Basis BIdx ℝ F₁)
    (rates:MixedInverseRates) (cost:MaterialGridKernelCosts) (orderPositive:1≤N)
    (exponent Δ:ℝ) (domain:Set Model) (frame:Model→CriticalEmbedding.E q₁→L[ℝ] PacketTarget)
    (strength:Model→CriticalEmbedding.E q₁→L[ℝ] CriticalEmbedding.E q₁) :
    let waves:=chargedWaveRegister U.weight.count d later
    let installed:=site.withMaterialPhases (chargedPhaseRegister src other) waves
    let obs:=site.chart o
    let palette:=fourierCellPrimaryPalette installed U cover o (nativeGridPaletteWindow site origins b o idx)
    let c:=nativeGridCenter (origins o) b idx
    let rad:=materialGridRadius n b
    let ball:=Metric.closedBall c rad
    let T:ℝ:=site.atlas.integerPacketTransitionCost site.window site.closed site.inside N
    let weight:=site.amplitude^exponent
    let ell:=Real.sqrt weight
    let map₀:=site.G ∘ (obs.symm:Model→M)
    let row:=physicalMaterialShapeRow tensor site.slope map₀ frame strength c
    let ξ:=chargedObservedFrequency site.chart geometry other obs c
    let nominal:=∑l∈m.support,((m l:ℝ)*(weight/waves l)) • ξ l
    m∈integerPrimaryWords palette degree →
    IsOpen domain → ball⊆domain → domain⊆obs.target →
    ell≤1 → ell≤Δ → weight≤d^2 →
    value*T≤rates.phase → value*T^2≤cost.hessian → value*T^(N+1)≤rates.phaseJet →
    (degree:ℝ)*(value*T)+1≤cost.angles →
    ∀e:row.ker ≃ₗᵢ[ℝ] F₁, 2*Δ≤|(materialGridCenterMatrix tensor dual basis row e nominal).det| →
    (∀z∈ball,(∑l:Fin q₁,‖iteratedFDeriv ℝ 1
      (normalizedNormalShapeRow site.slope map₀ (physicalShapeColumns frame strength l)) z‖)≤cost.rowSlope) →
    PhysicalSourceRowGeometry tensor site.slope map₀ frame strength domain ball ell (Δ/2) N rates.immersion
      rates.position (2*(rates.shapeJet:ℝ)) rates.rightInverse rates.frame rates.strength →
    (materialGridCenterCarrier installed o m exponent c=Complex.ofRealCLM.comp nominal) ∧
      ∃source:MaterialGridCarrierSource installed tensor dual basis rates cost N o m c rad exponent Δ,
        source.nominal=nominal ∧ source.frame=frame ∧ source.strength=strength ∧
          source.domain=domain ∧ HEq source.referenceBasis e := by
  intro waves installed obs palette c rad ball T weight ell map₀ row ξ nominal admitted opened inside target
    small fits chosenBand first second higher angles e gap rowFee sourceGeometry
  have tested:=E₀.charged_material_grid_source_at_reference R src geometry room other later d cover layout named
    w bumps wide δ A hA compare carried origins b o idx collar mesh degree N m liveCell observation
    value valueNonnegative bounded dual basis rates cost orderPositive exponent Δ domain frame strength
    admitted opened inside target small fits chosenBand first second higher angles
  apply tested.2 nominal tested.1 _ e gap rowFee sourceGeometry
  rw [sub_self,norm_zero]
  exact mul_nonneg (cost.spectralFraction tensor dual basis rates).property.le ((Real.sqrt_nonneg _).trans fits)

theorem ReachedGaussianPartition.charged_material_grid_source_on_coarse_mesh {q₁:ℕ} {F₁ BIdx:Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [Fintype BIdx] [DecidableEq BIdx] [DecidableEq L]
    {U:MixedPhysicalWeight (ℕ⊕ℕ) n M} (src:Fin U.weight.count→FixedGaussianMaterial site)
    (geometry:Fin U.weight.count→L×Model×StrongDual ℝ Model) (room:Fin U.weight.count→↥E₀.labels)
    (other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ) (d:ℝ)
    (cover:MixedPrimaryCover (site.withMaterialPhases (chargedPhaseRegister src other)
      (chargedWaveRegister U.weight.count d later)) U)
    (layout:E₀.ChargedBufferedLayout R cover src geometry room)
    (named:∀a,U.label a=Finsupp.single (Sum.inl a.val) 1)
    (w:{t:ℝ//0<t}) (bumps:E₀.PhysicalBumps R w) (wide:∀i:↥E₀.labels,8*(w:ℝ)≤E₀.width i.val)
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage) (spectral detPrice:{s:ℝ//0<s})
    (paid:OriginalChargedRadialMeshAt site.atlas ⟨site.window,site.closed,site.inside⟩ par spectral detPrice site.amplitude site.positive)
    (width:(w:ℝ)=33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)
    (carried:∀o:L,tsupport (site.atlas.part o)⊆site.window o)
    (origins:L→Model) (b:{t:ℝ//0<t}) (o:L) (idx:Fin n→ℤ)
    (spacing:(b:ℝ)=Real.sqrt (site.amplitude^blockExponent stage)) (degree N:ℕ) (m:(ℕ⊕ℕ)→₀ℤ)
    (liveCell:(physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty)
    (value:ℝ) (valueNonnegative:0≤value) (bounded:∀a,‖(geometry a).2.2‖≤value)
    (dual:Module.Basis BIdx ℝ (StrongDual ℝ Model)) (basis:Module.Basis BIdx ℝ F₁)
    (rates:MixedInverseRates) (cost:MaterialGridKernelCosts) (orderPositive:1≤N)
    (exponent Δ:ℝ) (domain:Set Model) (frame:Model→CriticalEmbedding.E q₁→L[ℝ] PacketTarget)
    (strength:Model→CriticalEmbedding.E q₁→L[ℝ] CriticalEmbedding.E q₁) :
    let waves:=chargedWaveRegister U.weight.count d later
    let installed:=site.withMaterialPhases (chargedPhaseRegister src other) waves
    let obs:=site.chart o
    let palette:=fourierCellPrimaryPalette installed U cover o (nativeGridPaletteWindow site origins b o idx)
    let c:=nativeGridCenter (origins o) b idx
    let rad:=materialGridRadius n b
    let ball:=Metric.closedBall c rad
    let T:ℝ:=site.atlas.integerPacketTransitionCost site.window site.closed site.inside N
    let weight:=site.amplitude^exponent
    let ell:=Real.sqrt weight
    let map₀:=site.G ∘ (obs.symm:Model→M)
    let row:=physicalMaterialShapeRow tensor site.slope map₀ frame strength c
    let ξ:=chargedObservedFrequency site.chart geometry other obs c
    let nominal:=∑l∈m.support,((m l:ℝ)*(weight/waves l)) • ξ l
    m∈integerPrimaryWords palette degree →
    IsOpen domain → ball⊆domain → domain⊆obs.target →
    ell≤1 → ell≤Δ → weight≤d^2 →
    value*T≤rates.phase → value*T^2≤cost.hessian → value*T^(N+1)≤rates.phaseJet →
    (degree:ℝ)*(value*T)+1≤cost.angles →
    ∀e:row.ker ≃ₗᵢ[ℝ] F₁, 2*Δ≤|(materialGridCenterMatrix tensor dual basis row e nominal).det| →
    (∀z∈ball,(∑l:Fin q₁,‖iteratedFDeriv ℝ 1
      (normalizedNormalShapeRow site.slope map₀ (physicalShapeColumns frame strength l)) z‖)≤cost.rowSlope) →
    PhysicalSourceRowGeometry tensor site.slope map₀ frame strength domain ball ell (Δ/2) N rates.immersion
      rates.position (2*(rates.shapeJet:ℝ)) rates.rightInverse rates.frame rates.strength →
    (materialGridCenterCarrier installed o m exponent c=Complex.ofRealCLM.comp nominal) ∧
      ∃source:MaterialGridCarrierSource installed tensor dual basis rates cost N o m c rad exponent Δ,
        source.nominal=nominal ∧ source.frame=frame ∧ source.strength=strength ∧
          source.domain=domain ∧ HEq source.referenceBasis e := by
  let windows:MixedPriceGeometry site.atlas:=⟨site.window,site.closed,site.inside⟩
  let compare:=original_charged_chart_displacement_near site.atlas windows
  let δ₀:=compare.choose
  let A₀:=compare.choose_spec.2.choose
  have size:(2*(n+1:ℝ))*(b:ℝ)≤δ₀:=by rw [spacing]; exact paid.2.1
  have collar:(site.scale:ℝ)*((2*(n+1:ℝ))*(b:ℝ))≤δ₀:=
    (mul_le_of_le_one_left (mul_nonneg (mul_nonneg zero_le_two (by positivity)) b.property.le) site.smallScale).trans size
  have mesh:A₀*((2*(n+1:ℝ))*(b:ℝ))≤4*(w:ℝ):=by
    rw [spacing,width]
    exact paid.2.2.1
  have obs:2*materialGridRadius n b≤site.atlas.radius:=by
    change 2*((Real.sqrt (n:ℝ)+1)*(b:ℝ))≤_
    rw [spacing]
    exact paid.2.2.2.1
  exact E₀.charged_material_grid_source R src geometry room other later d cover layout named w bumps wide
    δ₀ A₀ compare.choose_spec.2.choose_spec.1 compare.choose_spec.2.choose_spec.2 carried origins
    b o idx collar mesh degree N m liveCell obs value valueNonnegative bounded dual basis rates cost
    orderPositive exponent Δ domain frame strength

end ChargedPhaseObservation
end ReachedPhysicalCoefficients

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
