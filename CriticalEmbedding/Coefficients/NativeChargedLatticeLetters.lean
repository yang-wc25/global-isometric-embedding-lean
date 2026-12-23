import CriticalEmbedding.Coefficients.NativeChargedLatticeCarrier
import CriticalEmbedding.Coefficients.NativeChargedVelocityWindow

/-!
# Charged Lattice Letters & Reference Entries

Extracted cleanly from `NativeSmoothedShapeElection.lean` (`section ReachedPhysicalCoefficients`),
with zero dependence on `NativeMeasuredSmoothedShape`, `NativePurchasedShapeHistory`, or
`OriginalTerminalTemplates`, preserving exact namespaces and public signatures.
-/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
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
open scoped NativeRadialOperators
open IsManifold

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance nativeMark_borel (k : ℕ) : BorelSpace (NativeMarkSource 96 k) := by
  unfold NativeMarkSource CriticalEmbedding.Coefficients.Continuation.RectPivotData
  infer_instance

private local instance nativeMark_haar (k : ℕ) :
    (volume : Measure (NativeMarkSource 96 k)).IsAddHaarMeasure :=
  nativeMark_volume_haar k

private local instance nativeRadialLaw_volume_haar (k : ℕ) :
    (nativeRadialLaw (volume : Measure (NativeMarkSource 96 k))).IsAddHaarMeasure :=
  nativeRadialLaw_haar _

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [CompactSpace M]
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Target" => CriticalEmbedding.E (criticalDim n)

section ReachedPhysicalCoefficients

variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M→L}
  {tensor : S≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {metric : S≃L[ℝ] StrongDual ℝ S} {H : L→Type*}
  {law : ∀ i,H i→∀ k,Measure (NativeMarkSource 96 k)} {body : ∀ i,H i→∀ k,Set (NativeMarkSource 96 k)} {r : ℝ}
  (R : ∀ x:M,OriginalSpatialSiteRoom (h:=h) site (owner x) tensor metric (law (owner x)) (body (owner x)) r x)
  (E₀ : ReachedGaussianPartition R)

section FixedSiteMomentPacket

variable (R₀:∀xm:M,OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner xm)) site (owner xm) tensor metric
    (constMarkLaw H (owner xm)) (constMarkBody H (owner xm)) r xm)
    (E₁:ReachedGaussianPartition R₀)
variable (Rᵣ:∀xm:M,OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner xm)) site (owner xm) tensor metric
    (constRadialLaw H (owner xm)) (constRadialBody H (owner xm)) r xm)
    (Eᵣ:ReachedGaussianPartition Rᵣ)

/-- At an occupied cell the footprint gives two distinct distances.
One is to the center of the flight room and the other is to the
registered lattice point. -/
structure ChargedLatticeLetterAt (site : MixedPhysicalSite (ℕ⊕ℕ) L n M)
    (i:L) (roomCenter latticeCenter:Model) (w step cut:ℝ) (p:M) : Prop where
  ownerWindow : p∈site.window i
  centerTarget : latticeCenter∈(site.chart i).target
  toRoom : dist (site.chart i p) roomCenter≤step+4*w
  toLattice : dist (site.chart i p) latticeCenter≤step+cut

theorem ReachedGaussianPartition.charged_lattice_letter_at [DecidableEq L]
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
    (cut:ℝ) (smallBody:cover.body a⊆Metric.closedBall (src a).center cut)
    (atCenter:(src a).center∈Metric.closedBall (R (room a).val).center (E₀.width (room a).val)) :
    ChargedLatticeLetterAt site (owner (room a).val) (R (room a).val).center (src a).center
      (w:ℝ) (A*((2*(n+1:ℝ))*(b:ℝ))) cut ((site.chart o).symm z) := by
  let i:=room a
  let own:=site.chart (owner i.val)
  let p:=(site.chart o).symm z
  obtain ⟨srcEq,bodyEq,supported⟩:=layout.2 a
  have anchor:=E₀.charged_buffered_closed_ball_support_anchor R phase wave cover src geometry room layout
    w bumps wide δ A hA compare carried origins b o idx collar mesh a hit liveCell observation z inBall
  have visible:p∈own.source:=by simpa only [p,i,own,FixedGaussianMaterial.chart,srcEq] using anchor.1
  have inRoom:own p∈Metric.closedBall (R i.val).center (E₀.width i.val):=by
    simpa only [p,i,own,bodyEq,FixedGaussianMaterial.chart,srcEq] using anchor.2.1
  have window:p∈site.window (owner i.val):=by
    have h:= (interior_subset ((R i.val).source (subset_closure (((E₀.buffer i.val).2 inRoom).1)))).2
    change own.symm (own p)∈site.window (owner i.val) at h
    rwa [own.left_inv visible] at h
  have centerTarget:(src a).center∈own.target:=((E₀.buffer i.val).2 atCenter).2
  obtain ⟨v,hv,nearPoint⟩:=anchor.2.2.2
  have step:dist (own p) v≤A*((2*(n+1:ℝ))*(b:ℝ)):=by
    simpa only [own,p,i,FixedGaussianMaterial.chart,srcEq] using nearPoint
  have vTarget:v∈own.target:=by
    have access:=(src a).target ((layout.1 a).2.2.2.2 hv)
    simpa only [own,i,FixedGaussianMaterial.chart,srcEq] using access
  have support:own.symm v∈tsupport (E₀.amplitude R i):=by
    apply supported
    exact ⟨v,hv,by simp only [own,i,FixedGaussianMaterial.chart,srcEq]⟩
  obtain ⟨_,_,inner,_,_,supports,_⟩:=bumps
  have used:own.symm v∈tsupport (materialPhysicalBump own (R i.val).center w):=by
    rw [←supports i,←materialSquareAmplitude_tsupport E₀.amplitudeBase i]
    exact support
  have four:=(materialPhysicalBump_support_read own (R i.val).center w
    ((inner i).trans inter_subset_right) used).2
  rw [own.right_inv vTarget] at four
  exact ⟨window,centerTarget,(dist_triangle (own p) v _).trans (add_le_add step four),
    (dist_triangle (own p) v _).trans (add_le_add step (Metric.mem_closedBall.mp (smallBody hv)))⟩

/-- Choose the first label's physical lattice point once, independently of
the observing cell. Each other letter which meets that cell can be evaluated
there in its own original chart. -/
theorem ChargedLatticeLetterAt.common_reference
    {site:MixedPhysicalSite (ℕ⊕ℕ) L n M} {p:M} {i j:L} {y₁ y₂ c₁ c₂:Model}
    {w t₁ t₂ cut₁ cut₂ δ A:ℝ} (first:ChargedLatticeLetterAt site i y₁ c₁ w t₁ cut₁ p)
    (second:ChargedLatticeLetterAt site j y₂ c₂ w t₂ cut₂ p)
    (hA:0≤A) (compare:ChargedAtlasComparisonNear site.atlas ⟨site.window,site.closed,site.inside⟩ δ A)
    (collar:(site.scale:ℝ)*(t₁+cut₁)≤δ) (fit:A*(t₁+cut₁)+t₂≤4*w) :
    let ref:=(site.chart i).symm c₁
    ref∈(site.chart j).source ∧ (site.chart j) ref∈Metric.closedBall y₂ (8*w) ∧
      dist ((site.chart j) ref) ((site.chart j) p)≤A*(t₁+cut₁) ∧
      dist ((site.chart j) ref) c₂≤A*(t₁+cut₁)+t₂+cut₂ := by
  intro ref
  let ob:=site.chart i
  let own:=site.chart j
  have pSource:p∈ob.source:=site.inside i first.ownerWindow
  have refSource:ref∈ob.source:=ob.map_target first.centerTarget
  have pin:ob ref=c₁:=ob.right_inv first.centerTarget
  have d:dist (ob ref) (ob p)≤t₁+cut₁:=by rw [pin,dist_comm]; exact first.toLattice
  have nonneg:0≤t₁+cut₁:=(dist_nonneg : 0≤dist (ob p) c₁).trans first.toLattice
  have δnonneg:0≤δ:=(mul_nonneg site.scale.property.le nonneg).trans collar
  have same:(site.scale:ℝ)*dist (ob p) (ob p)≤δ:=by simpa only [dist_self,mul_zero] using δnonneg
  obtain ⟨visible,jump⟩:=compare site.center site.scale i j p p ref second.ownerWindow
    first.ownerWindow refSource pSource same ((mul_le_mul_of_nonneg_left d site.scale.property.le).trans collar)
  have moved:dist (own ref) (own p)≤A*(t₁+cut₁):=jump.trans (mul_le_mul_of_nonneg_left d hA)
  have toRoom:dist (own ref) y₂≤A*(t₁+cut₁)+(t₂+4*w):=
    (dist_triangle _ (own p) _).trans (add_le_add moved second.toRoom)
  have toCenter:dist (own ref) c₂≤A*(t₁+cut₁)+(t₂+cut₂):=
    (dist_triangle _ (own p) _).trans (add_le_add moved second.toLattice)
  exact ⟨visible,Metric.mem_closedBall.mpr (by linarith only [toRoom,fit]),moved,
    by simpa only [add_assoc] using toCenter⟩

theorem ReachedGaussianPartition.charged_lattice_reference_window
    {p:M} {i:L} {j:↥E₀.labels} {y c₁ c₂:Model} {w t₁ t₂ cut₁ cut₂ δ A:ℝ}
    (first:ChargedLatticeLetterAt site i y c₁ w t₁ cut₁ p)
    (second:ChargedLatticeLetterAt site (owner j.val) (R j.val).center c₂ w t₂ cut₂ p)
    (hA:0≤A) (compare:ChargedAtlasComparisonNear site.atlas ⟨site.window,site.closed,site.inside⟩ δ A)
    (collar:(site.scale:ℝ)*(t₁+cut₁)≤δ) (fit:A*(t₁+cut₁)+t₂≤4*w) (wide:8*w≤E₀.width j.val) :
    let ref:=(site.chart i).symm c₁
    let y₀:=(site.chart (owner j.val)) ref
    ref∈(site.chart (owner j.val)).source ∧
      y₀∈Metric.closedBall (R j.val).center (E₀.width j.val) ∧
      y₀∈(R j.val).active ∧ y₀∈(R j.val).packet.window ∧ y₀∈(R j.val).normal.domain ∧
      dist y₀ c₂≤A*(t₁+cut₁)+t₂+cut₂ := by
  intro ref y₀
  obtain ⟨visible,inner,_,motion⟩:=first.common_reference second hA compare collar fit
  have hK:y₀∈Metric.closedBall (R j.val).center (E₀.width j.val):=Metric.closedBall_subset_closedBall wide inner
  have active:=((E₀.buffer j.val).2 hK).1
  have inWindow:=(R j.val).subset active
  exact ⟨visible,hK,active,inWindow,(R j.val).packet.inDomain inWindow,motion⟩


/-- The two finite-atlas bounds used by the reference calculation are chosen
before the chart origins, scale, occupied solving cell and Gaussian labels. -/
def chargedReferenceJacobianPrice {L₁:Type*} [Fintype L₁]
    (atlas:BufferedScalarAtlas L₁ n M) (windows:MixedPriceGeometry atlas) : ℝ :=
  max (measured_grid_transition_jets atlas windows 0).choose
    (compact_material_native_transition_price atlas.chart atlas.smoothChart windows.window
      (fun i=>(windows.closed i).isCompact) windows.inside 2).choose

/-- Freeze the change between the two owners at the first registered center.
The observer-to-first-owner map is evaluated at its actual point. The Hessian
of the change between owners is paid along the segment inside both original
material windows. -/
theorem ReachedGaussianPartition.charged_reference_jacobians
    (o:L) (z:Model) (seen:z∈site.obs o)
    (i j:↥E₀.labels) {c₁ c₂:Model} {w t₁ t₂ cut₁ cut₂ δ A:ℝ}
    (first:ChargedLatticeLetterAt site (owner i.val) (R i.val).center c₁ w t₁ cut₁
      ((site.chart o).symm z))
    (second:ChargedLatticeLetterAt site (owner j.val) (R j.val).center c₂ w t₂ cut₂
      ((site.chart o).symm z))
    (center:c₁∈Metric.closedBall (R i.val).center (E₀.width i.val))
    (wide:∀k:↥E₀.labels,8*w≤E₀.width k.val) (step:t₁≤4*w)
    (hA:0≤A) (compare:ChargedAtlasComparisonNear site.atlas ⟨site.window,site.closed,site.inside⟩ δ A)
    (collar:(site.scale:ℝ)*(t₁+cut₁)≤δ) (fit:A*(t₁+cut₁)+t₂≤4*w) :
    let B:=chargedReferenceJacobianPrice site.atlas ⟨site.window,site.closed,site.inside⟩
    let ob:=site.chart o
    let e₁:=site.chart (owner i.val)
    let e₂:=site.chart (owner j.val)
    let firstLeg:Model→Model:=(e₁:M→Model) ∘ (ob.symm:Model→M)
    let cross:Model→Model:=(e₂:M→Model) ∘ (e₁.symm:Model→M)
    let direct:Model→Model:=(e₂:M→Model) ∘ (ob.symm:Model→M)
    let C:=fderiv ℝ direct z
    let Z:=(fderiv ℝ cross c₁).comp (fderiv ℝ firstLeg z)
    1≤B ∧ ‖C‖≤B ∧ ‖C-Z‖≤B^3*(t₁+cut₁) ∧
      ∀ξ η:StrongDual ℝ Model,‖ξ.comp C-η.comp Z‖≤
        ‖ξ-η‖*B+‖η‖*(B^3*(t₁+cut₁)) := by
  intro B ob e₁ e₂ firstLeg cross direct C Z
  let windows:MixedPriceGeometry site.atlas:=⟨site.window,site.closed,site.inside⟩
  let survey:=measured_grid_transition_jets site.atlas windows 0
  let ownerJets:=compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart
    windows.window (fun k=>(windows.closed k).isCompact) windows.inside 2
  have b₁:survey.choose≤B:=le_max_left _ _
  have b₂:ownerJets.choose≤B:=le_max_right _ _
  have bpos:1≤B:=survey.choose_spec.1.trans b₁
  let p:=ob.symm z
  let x:=e₁ p
  have hz:z∈ob.target:=nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ seen
  have ps₁:p∈e₁.source:=site.inside _ first.ownerWindow
  have maxOb:=original_mixed_chart_maximal (site:=site) o
  have max₁:=original_mixed_chart_maximal (site:=site) (owner i.val)
  have max₂:=original_mixed_chart_maximal (site:=site) (owner j.val)
  have fcost:‖fderiv ℝ firstLeg z‖≤B:=by
    have q:=survey.choose_spec.2 site.center site.scale site.smallScale o (owner i.val)
      z seen hz first.ownerWindow
    exact (by simpa only [norm_iteratedFDeriv_one,pow_one] using q.1 1 le_rfl (by decide) :
      ‖fderiv ℝ firstLeg z‖≤survey.choose).trans b₁
  have dcost:‖C‖≤B:=by
    have q:=survey.choose_spec.2 site.center site.scale site.smallScale o (owner j.val)
      z seen hz second.ownerWindow
    exact (by simpa only [norm_iteratedFDeriv_one,pow_one] using q.1 1 le_rfl (by decide) :
      ‖C‖≤survey.choose).trans b₁
  let K:=Metric.closedBall (R i.val).center (E₀.width i.val) ∩ Metric.closedBall x (t₁+cut₁)
  have nonneg:0≤t₁+cut₁:=dist_nonneg.trans first.toLattice
  have startDist:dist x (R i.val).center≤8*w:=first.toRoom.trans (by linarith only [step])
  have hx:x∈K:=⟨Metric.mem_closedBall.mpr (startDist.trans (wide i)),
    Metric.mem_closedBall_self nonneg⟩
  have hc:c₁∈K:=⟨center,Metric.mem_closedBall.mpr (by simpa only [dist_comm c₁ x] using first.toLattice)⟩
  have hhδ:0≤δ:=(mul_nonneg site.scale.property.le nonneg).trans collar
  let Ω:=e₁.target∩(e₁.symm:Model→M) ⁻¹' e₂.source
  have op:IsOpen Ω:=e₁.isOpen_inter_preimage_symm e₂.open_source
  have paid (q:Model) (hq:q∈K) :
      q∈Ω ∧ e₁.symm q∈site.window (owner j.val)∩site.window (owner i.val) := by
    have inner:= (E₀.buffer i.val).2 hq.1
    have initial:=interior_subset ((R i.val).source (subset_closure inner.1))
    have d:dist (e₁ (e₁.symm q)) (e₁ p)≤t₁+cut₁:=by
      rw [e₁.right_inv inner.2]
      exact Metric.mem_closedBall.mp hq.2
    obtain ⟨visible,small⟩:=compare site.center site.scale (owner i.val) (owner j.val) p p (e₁.symm q)
      second.ownerWindow first.ownerWindow (e₁.map_target inner.2) ps₁
      (by simpa only [dist_self,mul_zero] using hhδ)
      ((mul_le_mul_of_nonneg_left d site.scale.property.le).trans collar)
    have move:dist (e₂ (e₁.symm q)) (e₂ p)≤A*(t₁+cut₁):=
      small.trans (mul_le_mul_of_nonneg_left d hA)
    have room:dist (e₂ (e₁.symm q)) (R j.val).center≤8*w:=
      (dist_triangle _ (e₂ p) _).trans ((add_le_add move second.toRoom).trans (by linarith only [fit]))
    have secondInner:=(E₀.buffer j.val).2 (Metric.mem_closedBall.mpr (room.trans (wide j)))
    have secondWindow:=(interior_subset ((R j.val).source (subset_closure secondInner.1))).2
    change e₂.symm (e₂ (e₁.symm q))∈site.window (owner j.val) at secondWindow
    rw [e₂.left_inv visible] at secondWindow
    exact ⟨⟨inner.2,visible⟩,secondWindow,initial.2⟩
  have sc:ContDiffOn ℝ ∞ cross Ω:=maximalTransition_contDiffOn max₂ max₁
  have ds:=sc.fderiv_of_isOpen op (m:=∞) (by simp)
  have hess (q:Model) (hq:q∈K) : ‖fderiv ℝ (fderiv ℝ cross) q‖≤B^2:=by
    have iq:=paid q hq
    have secondJet:=ownerJets.choose_spec.2 (owner j.val) (owner i.val)
      (site.center (owner j.val)) (site.center (owner i.val)) site.scale site.smallScale 2 (by decide) le_rfl q iq.1.1 iq.2
    have eq:‖fderiv ℝ (fderiv ℝ cross) q‖=‖iteratedFDeriv ℝ 2 cross q‖:=by
      rw [←norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact eq.trans_le (secondJet.trans (pow_le_pow_left₀ (zero_le_one.trans ownerJets.choose_spec.1) b₂ 2))
  have cv:Convex ℝ K:=(convex_closedBall _ _).inter (convex_closedBall _ _)
  have move:=cv.norm_image_sub_le_of_norm_fderiv_le
    (fun q hq=>(ds.contDiffAt (op.mem_nhds (paid q hq).1)).differentiableAt (by simp)) hess hc hx
  have changeJ:‖fderiv ℝ cross x-fderiv ℝ cross c₁‖≤B^2*(t₁+cut₁):=
    move.trans (mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using first.toLattice)
      (sq_nonneg B))
  let O:=ob.target∩(ob.symm:Model→M) ⁻¹' e₁.source
  have openO:IsOpen O:=ob.isOpen_inter_preimage_symm e₁.open_source
  have reg:ContDiffOn ℝ ∞ firstLeg O:=maximalTransition_contDiffOn max₁ maxOb
  have agrees:direct=ᶠ[𝓝 z] cross ∘ firstLeg:=by
    filter_upwards [openO.mem_nhds (show z∈O from ⟨hz,ps₁⟩)] with v hv
    change e₂ (ob.symm v)=e₂ (e₁.symm (e₁ (ob.symm v)))
    rw [e₁.left_inv hv.2]
  have chain:C=(fderiv ℝ cross x).comp (fderiv ℝ firstLeg z):=agrees.fderiv_eq.trans
    (fderiv_comp z ((sc.contDiffAt (op.mem_nhds (paid x hx).1)).differentiableAt (by simp))
      ((reg.contDiffAt (openO.mem_nhds (show z∈O from ⟨hz,ps₁⟩))).differentiableAt (by simp)))
  have actual:(C-Z)=(fderiv ℝ cross x-fderiv ℝ cross c₁).comp (fderiv ℝ firstLeg z):=by
    rw [chain]
    ext u
    rfl
  have drift:‖C-Z‖≤B^3*(t₁+cut₁):=by
    rw [actual]
    calc
      _≤_:=ContinuousLinearMap.opNorm_comp_le _ _
      _≤(B^2*(t₁+cut₁))*B:=mul_le_mul changeJ fcost (norm_nonneg _) (mul_nonneg (sq_nonneg B) nonneg)
      _=_:=by ring
  refine ⟨bpos,dcost,drift,?_⟩
  intro ξ η
  have sep:ξ.comp C-η.comp Z=(ξ-η).comp C+η.comp (C-Z):=by
    ext u
    simp only [_root_.sub_apply,_root_.add_apply,
      ContinuousLinearMap.comp_apply,map_sub]
    abel
  rw [sep]
  exact (norm_add_le _ _).trans (add_le_add
    (((ξ-η).opNorm_comp_le C).trans (mul_le_mul_of_nonneg_left dcost (norm_nonneg _)))
    ((η.opNorm_comp_le (C-Z)).trans (mul_le_mul_of_nonneg_left drift (norm_nonneg _))))


private lemma equivFin_symm_eq_of_val {α : Type*} (i₁ i₂ : Fintype α)
    (x : Fin (@Fintype.card α i₁)) (y : Fin (@Fintype.card α i₂)) (h : x.val = y.val) :
    (@Fintype.equivFin α i₁).symm x = (@Fintype.equivFin α i₂).symm y := by
  cases Subsingleton.elim i₁ i₂
  exact congrArg (@Fintype.equivFin α i₁).symm (Fin.ext h)

theorem ReachedGaussianPartition.charged_registered_lattice_letters [DecidableEq L]
    (order p N sheets angles : ℕ) (C : ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (small:site.amplitude≤1) (step:{s:ℝ//0<s}) (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (within:Real.sqrt (site.amplitude^x)≤(w:ℝ)) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀i a,E₀.admitsBand R order par x site.amplitude i a)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleBound:∀i l,(atoms i l).count≤angles) (other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ) :
    let d : {s:ℝ//0<s} := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let prim := fun i => E₀.chargedGridPrimary R order p C par band i d step
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
    let layout := Σj:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))),Fin 1 × Fin (atoms j.1 j.2).count
    let enum : Fin U.weight.count ≃ layout := (Fintype.equivFin layout).symm
    let room := fun a:Fin U.weight.count=>(enum a).1.1
    let pick := fun a:Fin U.weight.count=>(Fintype.equivFin (E₀.chargedGridIndex R (room a) step)).symm (enum a).1.2
    let center := fun a:Fin U.weight.count=>physicalLatticeSite (step:ℝ) (pick a).2.val

    let jac := ((step:ℝ)/(d:ℝ))^n
    let magnitude := fun a:Fin U.weight.count=>Real.sqrt ((atoms (room a) (enum a).1.2).weight (enum a).2.2) *
      Real.sqrt (jac*((R (room a).val).packet.density (pick a).1:ℝ)*
        max 0 (E₀.actualStrength R order p C (room a) (pick a).1 d (center a)))
    let tariff := (2:ℝ)^(N+1)*materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)*
      ((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    let price:=primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*angles) 2 2
    ∃src:Fin U.weight.count→FixedGaussianMaterial site,
      let phase:=chargedPhaseRegister src other
      let wave:=chargedWaveRegister U.weight.count d later
      ∃cover:MixedPrimaryCover (site.withMaterialPhases phase wave) U,cover.countRate=price.coefficient ∧
        cover.loss=price.loss*⟨par.β,par.beta_pos.le⟩ ∧
        E₀.ChargedBufferedLayout R cover src (E₀.chargedGridPhaseData R order step d atoms) room ∧
      (∀a:Fin U.weight.count,
        let e := site.chart (cover.source a)
        let φ := fun key=>(chargedPhaseRegister src other key) ∘ (e.symm:Model→M)
        let tab := WeightCarrierTable.integer U.weight U.label φ (chargedWaveRegister U.weight.count d later)
        let fee := magnitude a * tariff * (1+(2:ℝ)^N*‖(src a).frequency‖)
        cover.source a=owner (room a).val ∧ (src a).source=cover.source a ∧
          (src a).center=center a ∧ (src a).width=d ∧ ‖(src a).frequency‖≤value ∧
          e.symm '' cover.body a⊆site.window (cover.source a) ∧
          ∃O:Set Model,IsOpen O ∧ cover.body a⊆O ∧ O⊆e.target ∧
            ForcingJet N d O (cover.body a) (fun z=>(fullIntegerVelocityOperators tab e z (some a)).1) fee ∧
            ForcingJet N d O (cover.body a) (fun z=>(fullIntegerVelocityOperators tab e z (some a)).2) fee) ∧
        ∀(wide:∀i:↥E₀.labels,8*(w:ℝ)≤E₀.width i.val) (δ A:ℝ),1≤A →
          ChargedAtlasComparisonNear site.atlas ⟨site.window,site.closed,site.inside⟩ δ A →
          (∀o:L,tsupport (site.atlas.part o)⊆site.window o) →
        ∀(origins:L→Model) (b:{u:ℝ//0<u}) (o:L) (idx:Fin n→ℤ),
          let diam:=(2*(n+1:ℝ))*(b:ℝ)
          (site.scale:ℝ)*diam≤δ → A*diam≤4*(w:ℝ) →
          (physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty →
          2*materialGridRadius n b≤site.atlas.radius →
        ∀(a:Fin U.weight.count),(∃y∈nativeGridPaletteWindow site origins b o idx,
          (site.chart o).symm y∈(site.chart (cover.source a)).symm '' cover.body a) →
        ∀z∈Metric.closedBall (nativeGridCenter (origins o) b idx) (materialGridRadius n b),
          (src a).center=center a ∧ ChargedLatticeLetterAt site (owner (room a).val)
            (R (room a).val).center (center a) (w:ℝ) (A*diam)
            (Real.sqrt (n:ℝ)*((d:ℝ)*(2/site.amplitude^par.β))) ((site.chart o).symm z) := by
  classical
  intro d prim U layout enum room pick center jac magnitude tariff price
  let sites (i : ↥E₀.labels) := physicalLatticeSites (closedBall (R i.val).center (E₀.width i.val))
    (isCompact_closedBall _ _) step
  have inj : Injective (fun a : Fin U.weight.count => (room a, (pick a).1.val, (enum a).2.2.val, -(pick a).2.val)) :=
    (gaussian_site_register_injective (fun i : ↥E₀.labels => (R i.val).packet.count)
      sites (fun i l => (atoms i l).count)).comp enum.injective
  have hPick : ∀ a : Fin U.weight.count,
      pick a = (Fintype.equivFin (E₀.chargedGridIndex R (enum a).1.1 step)).symm (enum a).1.2 := fun _ => rfl
  have hPrim : ∀ a : Fin U.weight.count,
      prim (enum a).1.1 (enum a).1.2 = E₀.chargedBandPrimary R order p C par band (enum a).1.1 (pick a).1
        (Real.sqrt (site.amplitude ^ x)) (((step : ℝ) / Real.sqrt (site.amplitude ^ x)) ^ n)
        (physicalLatticeSite (step : ℝ) (pick a).2.val) :=
    fun a => E₀.chargedGridPrimary_eq R order p C par band (enum a).1.1 (d : ℝ) step (enum a).1.2 (pick a) (hPick a)
  have hLabel : ∀ a : Fin U.weight.count, U.label a = Finsupp.single (Sum.inl a.val) 1 := fun _ => rfl
  have hReal : ∀ a : Fin U.weight.count, U.weight.realField a = siteRealAt atoms prim (enum a) := fun a => by
    have h1 := originalSiteLatticeWeight_realField_eq_siteRealAt atoms prim (fun _ => (d : ℝ) ^ 2) a
    exact h1.trans (congrArg (siteRealAt atoms prim) (equivFin_symm_eq_of_val (α := layout) _ _ a a rfl))
  have hImag : ∀ a : Fin U.weight.count, U.weight.imagField a = siteImagAt atoms prim (enum a) := fun a => by
    have h1 := originalSiteLatticeWeight_imagField_eq_siteImagAt atoms prim (fun _ => (d : ℝ) ^ 2) a
    exact h1.trans (congrArg (siteImagAt atoms prim) (equivFin_symm_eq_of_val (α := layout) _ _ a a rfl))
  have hPhase : ∀ a : Fin U.weight.count,
      E₀.chargedGridPhaseData R order step (d : ℝ) atoms a =
        E₀.chargedGridPhaseAt R order step (d : ℝ) atoms (enum a) := fun a => by
    unfold ReachedGaussianPartition.chargedGridPhaseData
    exact congrArg (E₀.chargedGridPhaseAt R order step (d : ℝ) atoms)
      (equivFin_symm_eq_of_val (α := layout) _ _ a a rfl)
  have hwReg : ∀ a : Fin U.weight.count,
      chargedWaveRegister U.weight.count d later (.inl a.val) = (Real.sqrt (site.amplitude ^ x)) ^ 2 :=
    fun a => by simp only [chargedWaveRegister, a.isLt, ↓reduceIte]; rfl
  obtain ⟨rawCover,countEq,lossEq,src,receipt,smallBody,rows⟩ :=
    E₀.charged_sitewise_native_velocities_of_node R order p N sheets angles C par band
      small step spacing w within bumps siteSmall sheetBound cut rate value positive early admitted atoms
      angleBound other (chargedWaveRegister U.weight.count d later) prim U enum pick hPick hPrim
      (E₀.chargedGridPhaseData R order step d atoms)
      room (fun _ => rfl) inj hLabel hReal hImag hPhase hwReg
  refine ⟨src,?_⟩
  intro phase wave
  let cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U :=
    ⟨rawCover.source,rawCover.body,rawCover.primary,rawCover.closed,rawCover.realBody,rawCover.imagBody,
      rawCover.label,rawCover.countRate,rawCover.loss,rawCover.count⟩
  refine ⟨cover,countEq,lossEq,receipt,rows,?_⟩
  intro wide δ A hA compare carried origins b o idx diam collar mesh live observation a hit z hz
  have centerEq : (src a).center=center a := (rows a).2.2.1
  have hRoomAt : E₀.chargedGridRoom R order step atoms a = room a :=
    congrArg (fun nd : layout => nd.1.1) (equivFin_symm_eq_of_val (α := layout) _ _ a a rfl)
  have hAtCenter (nd : layout) :
      (E₀.chargedGridPhaseAt R order step (d : ℝ) atoms nd).2.1 =
        physicalLatticeSite (step : ℝ)
          ((Fintype.equivFin (E₀.chargedGridIndex R nd.1.1 step)).symm nd.1.2).2.val :=
    congrArg (fun q : E₀.chargedGridIndex R nd.1.1 step => physicalLatticeSite (step : ℝ) q.2.val)
      (equivFin_symm_eq_of_val (α := E₀.chargedGridIndex R nd.1.1 step) _ _ nd.1.2 nd.1.2 rfl)
  have hCenterAt : (E₀.chargedGridPhaseData R order step d atoms a).2.1 = center a :=
    (congrArg (fun q => q.2.1) (hPhase a)).trans (hAtCenter (enum a))
  have atCenter : center a ∈ Metric.closedBall (R (room a).val).center (E₀.width (room a).val) := by
    have hMem := E₀.charged_grid_phase_center_mem R order step d atoms a
    rw [hCenterAt, hRoomAt] at hMem
    exact hMem
  have registered:=E₀.charged_lattice_letter_at R phase wave cover src (E₀.chargedGridPhaseData R order step d atoms)
    room receipt w bumps wide δ A hA compare carried origins b o idx collar mesh a hit live observation z hz
    (Real.sqrt (n:ℝ)*((d:ℝ)*(2/site.amplitude^par.β)))
    (by rw [centerEq];exact smallBody a) (by rw [centerEq];exact atCenter)
  exact ⟨centerEq,centerEq ▸ registered⟩


/-- The actual coarse solving mesh and the actual cutoff of each of the
two bands have a common entry. The displacement of the second lattice
center, divided by its flight width, retains the determinant power. -/
theorem exists_charged_lattice_reference_entry_with_span {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (A δ fee tolerance:ℝ) (hA:1≤A) (hδ:0<δ) (feeNN:0≤fee) (tol:0<tolerance) :
    ∃entry>0,entry≤1 ∧ ∀h:ℝ,0<h→ h≤entry→
      let e:=blockExponent stage
      let w:=33*h^(e/2-e/640)/128
      let diam:=(2*(n+1:ℝ))*Real.sqrt (h^e)
      let step:=A*diam
      let cut:=fun x:ℝ=>Real.sqrt (n:ℝ)*(Real.sqrt (h^x)*(2/h^par.β))
      ∀s:ℝ,0≤s→ s≤1→∀x y:ℝ,(x=e ∨ x=e+2*par.β)→(y=e ∨ y=e+2*par.β)→
        ((A+1)*(A*(2*(n+1:ℝ))+2*Real.sqrt (n:ℝ)))*h^(e/2-par.β)≤w ∧
        A*(step+cut x)+step+cut y≤((A+1)*(A*(2*(n+1:ℝ))+2*Real.sqrt (n:ℝ)))*h^(e/2-par.β) ∧
        s*diam≤δ ∧ step≤4*w ∧ s*(step+cut x)≤δ ∧ A*(step+cut x)+step≤4*w ∧
        fee*((A*(step+cut x)+step+cut y)/w)≤tolerance*(h^(2*par.β))^n*h^par.η := by
  let base:=A*(2*(n+1:ℝ))+2*Real.sqrt (n:ℝ)
  let span:=(A+1)*base
  have nn:0≤A:=zero_le_one.trans hA
  have mon:0≤base:=by dsimp only [base];positivity
  have spanNN:0≤span:=mul_nonneg (by linarith only [hA]) mon
  let target:=min δ (min 1 tolerance)
  have positive:0<target:=lt_min hδ (lt_min one_pos tol)
  let cost:=max 1 fee
  have costOne:1≤cost:=le_max_left _ _
  obtain ⟨entry,pos,one,paid⟩:=exists_registered_cluster_transfer_entry par span cost target 1
    spanNN (zero_le_one.trans costOne) positive one_pos
  refine ⟨entry,pos,one,?_⟩
  intro h hp low e w diam step cut s hs ss x y xb yb
  let u:=h^(e/2-par.β)
  have small:=low.trans one
  have hβ:0<h^par.β:=Real.rpow_pos_of_pos hp _
  have hu:0≤u:=Real.rpow_nonneg hp.le _
  have wp:0<w:=by dsimp only [w];positivity
  have wone:w≤1:=by
    have p:=Real.rpow_le_one hp.le small (show 0≤e/2-e/640 by dsimp only [e];linarith only [blockExponent_pos stage])
    change 33*h^(e/2-e/640)/128≤1
    linarith only [p]
  have uratio:h^(e/2)/h^par.β=u:=by dsimp only [u];rw [Real.rpow_sub hp]
  have sqrtBound (x:ℝ) (band:x=e ∨ x=e+2*par.β):Real.sqrt (h^x)≤h^(e/2):=by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hp.le]
    apply Real.rpow_le_rpow_of_exponent_ge hp small
    rcases band with eq|eq <;> rw [eq] <;> linarith only [par.beta_pos]
  have widen:h^(e/2)≤u:=Real.rpow_le_rpow_of_exponent_ge hp small (by linarith only [par.beta_pos])
  have dBound:diam≤(2*(n+1:ℝ))*u:=
    mul_le_mul_of_nonneg_left ((sqrtBound e (Or.inl rfl)).trans widen) (by positivity)
  have cutBound (a:ℝ) (band:a=e ∨ a=e+2*par.β):cut a≤(2*Real.sqrt (n:ℝ))*u:=by
    calc
      cut a = (2*Real.sqrt (n:ℝ))*(Real.sqrt (h^a)/h^par.β) := by dsimp only [cut]; ring
      _ ≤ (2*Real.sqrt (n:ℝ))*(h^(e/2)/h^par.β) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (sqrtBound a band) hβ.le) (by positivity)
      _ = _ := by rw [uratio]
  have leg (a:ℝ) (band:a=e ∨ a=e+2*par.β):step+cut a≤base*u:=by
    have bound:=add_le_add (mul_le_mul_of_nonneg_left dBound nn) (cutBound a band)
    dsimp only [step,base]
    linarith only [bound]
  have total:A*(step+cut x)+step+cut y≤span*u:=by
    have bound:=add_le_add (mul_le_mul_of_nonneg_left (leg x xb) nn) (leg y yb)
    dsimp only [span]
    linarith only [bound]
  have diamNN:0≤diam:=by dsimp only [diam];positivity
  have stepNN:0≤step:=mul_nonneg nn diamNN
  have cutNN (a:ℝ):0≤cut a:=by dsimp only [cut];positivity
  have firstNN:=add_nonneg stepNN (cutNN x)
  have bigNN:0≤span*u:=mul_nonneg spanNN hu
  have weight:(h^(2*par.β))^n*h^par.η≤1:= by
    have v:=Real.rpow_le_one hp.le small (mul_nonneg (by norm_num:0≤(2:ℝ)) par.beta_pos.le)
    calc
      _ ≤ 1*1 := mul_le_mul (pow_le_one₀ (Real.rpow_nonneg hp.le _) v)
        (Real.rpow_le_one hp.le small par.eta_pos.le) (Real.rpow_nonneg hp.le _) zero_le_one
      _ = _ := one_mul _
  have shrunk:=((paid h hp low).2 (span*u) bigNN le_rfl)
  have ratio:span*u/w≤target:=by
    have unit:span*u/w≤cost*(span*u/w):=le_mul_of_one_le_left (div_nonneg bigNN wp.le) costOne
    have tar:target*(h^(2*par.β))^n*h^par.η≤target:=by
      rw [mul_assoc]
      exact mul_le_of_le_one_right positive.le weight
    exact unit.trans (shrunk.trans tar)
  have cap:span*u≤target:=((div_le_iff₀ wp).mp ratio).trans (mul_le_of_le_one_right positive.le wone)
  have tδ:target≤δ:=min_le_left _ _
  have tOne:target≤1:=(min_le_right _ _).trans (min_le_left _ _)
  have budget:span*u≤w:=(div_le_one wp).mp (ratio.trans tOne)
  have scaleMotion:s*(step+cut x)≤δ:=by
    have enlarge:step+cut x≤A*(step+cut x):=le_mul_of_one_le_left firstNN hA
    have sBound:step+cut x≤target:=by linarith only [enlarge,total,cap,stepNN,cutNN y]
    exact (mul_le_of_le_one_left firstNN ss).trans (sBound.trans tδ)
  have diamStep:diam≤step:=le_mul_of_one_le_left diamNN hA
  have smallDiagram:s*diam≤δ:=(mul_le_mul_of_nonneg_left
    (diamStep.trans (le_add_of_nonneg_right (cutNN x))) hs).trans scaleMotion
  have full:A*(step+cut x)+step≤w:=by linarith only [total,budget,cutNN y]
  refine ⟨budget,total,smallDiagram,by linarith only [full,mul_nonneg nn firstNN,wp],scaleMotion,
    by linarith only [full,wp],?_⟩
  calc
    _ ≤ cost*(span*u/w) := mul_le_mul (le_max_right 1 fee) (div_le_div_of_nonneg_right total wp.le)
      (div_nonneg (by linarith only [mul_nonneg nn firstNN,stepNN,cutNN y]) wp.le) (zero_le_one.trans costOne)
    _ ≤ target*(h^(2*par.β))^n*h^par.η := shrunk
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_right _ _)) (pow_nonneg (Real.rpow_nonneg hp.le _) _))
      (Real.rpow_nonneg hp.le _)


theorem exists_charged_lattice_reference_entry {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (A δ fee tolerance:ℝ) (hA:1≤A) (hδ:0<δ) (feeNN:0≤fee) (tol:0<tolerance) :
    ∃entry>0,entry≤1 ∧ ∀h:ℝ,0<h→ h≤entry→
      let e:=blockExponent stage
      let w:=33*h^(e/2-e/640)/128
      let diam:=(2*(n+1:ℝ))*Real.sqrt (h^e)
      let step:=A*diam
      let cut:=fun x:ℝ=>Real.sqrt (n:ℝ)*(Real.sqrt (h^x)*(2/h^par.β))
      ∀s:ℝ,0≤s→ s≤1→∀x y:ℝ,(x=e ∨ x=e+2*par.β)→(y=e ∨ y=e+2*par.β)→
        s*diam≤δ ∧ step≤4*w ∧ s*(step+cut x)≤δ ∧ A*(step+cut x)+step≤4*w ∧
        fee*((A*(step+cut x)+step+cut y)/w)≤tolerance*(h^(2*par.β))^n*h^par.η := by
  obtain ⟨entry,hp,one,works⟩:=exists_charged_lattice_reference_entry_with_span par A δ fee tolerance
    hA hδ feeNN tol
  refine ⟨entry,hp,one,?_⟩
  intro h hh low e w diam step cut s hs ss x y xb yb
  exact (works h hh low s hs ss x y xb yb).2.2


abbrev chargedVisibleBandWidth (x : Fin 2 → ℝ) (t : Fin 2) : {s : ℝ // 0 < s} :=
  ⟨Real.sqrt (site.amplitude ^ (x t)), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩

abbrev chargedVisibleSites (step : Fin 2 → {s : ℝ // 0 < s}) (t : Fin 2) :=
  Σ i : ↥Eᵣ.labels, Eᵣ.chargedGridIndex Rᵣ i (step t)

abbrev chargedVisibleKey (step : Fin 2 → {s : ℝ // 0 < s}) (slots : ℕ) :=
  Σ t : Fin 2, Σ i : ↥Eᵣ.labels, Eᵣ.chargedGridIndex Rᵣ i (step t) × Fin slots

abbrev chargedVisibleLay (step : Fin 2 → {s : ℝ // 0 < s}) (slots : ℕ) (t : Fin 2) :=
  Σ p : (Σ i : ↥Eᵣ.labels, Fin (Fintype.card (Eᵣ.chargedGridIndex Rᵣ i (step t)))), Fin 1 × Fin slots

abbrev chargedVisibleAtoms (order degree slots : ℕ)
    (step : Fin 2 → {s : ℝ // 0 < s})
    (arity : ∀ i : ↥Eᵣ.labels, Fin (Rᵣ i.val).packet.count → ℕ)
    (selected : ∀ i, (Rᵣ i.val).packet.arity = fun j => arity i j + 1)
    (packets : ∀ t : Fin 2, ∀ v : chargedVisibleSites Rᵣ Eᵣ step t, RadialFixedMomentPacket (arity v.1) degree slots)
    (t : Fin 2) (i : ↥Eᵣ.labels) (l : Fin (Fintype.card (Eᵣ.chargedGridIndex Rᵣ i (step t)))) :=
  Eᵣ.radialSiteMomentAtoms Rᵣ order i (arity i) (selected i)
    (packets t ⟨i, (Fintype.equivFin (Eᵣ.chargedGridIndex Rᵣ i (step t))).symm l⟩)

abbrev chargedVisiblePrim [DecidableEq L] (order p : ℕ) (C : ℝ) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) (x : Fin 2 → ℝ)
    (band : ∀ t, x t = blockExponent stage ∨ x t = blockExponent stage + 2 * par.β)
    (step : Fin 2 → {s : ℝ // 0 < s}) (t : Fin 2) (i : ↥Eᵣ.labels) :=
  Eᵣ.chargedGridPrimary Rᵣ order p C par (band t) i (chargedVisibleBandWidth (site := site) x t) (step t)

abbrev chargedVisibleWeight [DecidableEq L] (order p degree slots : ℕ) (C : ℝ) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) (x : Fin 2 → ℝ)
    (band : ∀ t, x t = blockExponent stage ∨ x t = blockExponent stage + 2 * par.β)
    (step : Fin 2 → {s : ℝ // 0 < s})
    (arity : ∀ i : ↥Eᵣ.labels, Fin (Rᵣ i.val).packet.count → ℕ)
    (selected : ∀ i, (Rᵣ i.val).packet.arity = fun j => arity i j + 1)
    (packets : ∀ t : Fin 2, ∀ v : chargedVisibleSites Rᵣ Eᵣ step t, RadialFixedMomentPacket (arity v.1) degree slots)
    (t : Fin 2) : MixedPhysicalWeight (ℕ ⊕ ℕ) n M :=
  ⟨originalSiteLatticeWeight
      (chargedVisibleAtoms Rᵣ Eᵣ order degree slots step arity selected packets t)
      (chargedVisiblePrim Rᵣ Eᵣ order p C par x band step t)
      (fun _ => (chargedVisibleBandWidth (site := site) x t : ℝ) ^ 2),
    sampledPrimaryLabel⟩

/-- Read the word of an occupied solving cell on the two actual primary
registers. The first point is the fixed lattice center of its letter.
Every letter of that word sees this point in its own packet window. -/
theorem ReachedGaussianPartition.charged_visible_radial_cell_words [DecidableEq L]
    (order p N sheets degree slots:ℕ) (C:ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (x:Fin 2→ℝ) (band:∀t,x t=blockExponent stage ∨ x t=blockExponent stage+2*par.β)
    (step:Fin 2→{s:ℝ//0<s})
    (spacing:∀t,(step t:ℝ)=Real.sqrt (site.amplitude^(x t))*site.amplitude^par.β)
    (w:{s:ℝ//0<s})
    (widthEq:(w:ℝ)=33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)
    (within:∀t,Real.sqrt (site.amplitude^(x t))≤(w:ℝ))
    (bumps:Eᵣ.PhysicalBumps Rᵣ w) (wide:∀i:↥Eᵣ.labels,8*(w:ℝ)≤Eᵣ.width i.val)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥Eᵣ.labels,(Rᵣ i.val).packet.count≤sheets)
    (cut:∀i:↥Eᵣ.labels,(Rᵣ i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate)
    (early:∀i:↥Eᵣ.labels,(Rᵣ i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀t i a,Eᵣ.admitsBand Rᵣ order par (x t) site.amplitude i a)
    (arity:∀i:↥Eᵣ.labels,Fin (Rᵣ i.val).packet.count→ℕ)
    (selected:∀i,(Rᵣ i.val).packet.arity=fun j=>arity i j+1)
    (A δ fee tolerance:ℝ) (hA:1≤A) (hδ:0<δ) (feeNN:0≤fee) (tol:0<tolerance)
    (compare:ChargedAtlasComparisonNear site.atlas ⟨site.window,site.closed,site.inside⟩ δ A)
    (carried:∀o:L,tsupport (site.atlas.part o)⊆site.window o) :
    site.amplitude ≤ (exists_charged_lattice_reference_entry_with_span par A δ fee tolerance hA hδ feeNN tol).choose →
    0 ≤ ((A+1)*(A*(2*(n+1:ℝ))+2*Real.sqrt (n:ℝ)))*site.amplitude^(blockExponent stage/2-par.β) ∧
    ((A+1)*(A*(2*(n+1:ℝ))+2*Real.sqrt (n:ℝ)))*site.amplitude^(blockExponent stage/2-par.β) ≤ (w:ℝ) ∧
    ∀ (packets:∀t:Fin 2,∀v:chargedVisibleSites Rᵣ Eᵣ step t,RadialFixedMomentPacket (arity v.1) degree slots)
      (other:Fin 2→(ℕ⊕ℕ)→M→ℝ) (later:Fin 2→(ℕ⊕ℕ)→ℝ),
      ∃(src:∀t:Fin 2,Fin (chargedVisibleWeight Rᵣ Eᵣ order p degree slots C par x band step arity selected packets t).weight.count→FixedGaussianMaterial site)
        (cover:∀t:Fin 2,MixedPrimaryCover (site.withMaterialPhases (chargedPhaseRegister (src t) (other t))
          (chargedWaveRegister (chargedVisibleWeight Rᵣ Eᵣ order p degree slots C par x band step arity selected packets t).weight.count
            (chargedVisibleBandWidth (site := site) x t) (later t)))
          (chargedVisibleWeight Rᵣ Eᵣ order p degree slots C par x band step arity selected packets t)),
        (∀t,(cover t).countRate=(primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*slots) 2 2).coefficient ∧
          (cover t).loss=(primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*slots) 2 2).loss*
            ⟨par.β,par.beta_pos.le⟩ ∧ Eᵣ.ChargedBufferedLayout Rᵣ (cover t) (src t)
              (Eᵣ.chargedGridPhaseData Rᵣ order (step t) (chargedVisibleBandWidth (site := site) x t)
                (chargedVisibleAtoms Rᵣ Eᵣ order degree slots step arity selected packets t))
              (fun l => ((Fintype.equivFin (chargedVisibleLay Rᵣ Eᵣ step slots t)).symm l).1.1)) ∧
        ∀(origins:L→Model) (o:L) (idx:Fin n→ℤ),
          (physicalGridSourceBody site.atlas site.center site.scale origins
            ⟨Real.sqrt (site.amplitude^(blockExponent stage)),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ o idx).Nonempty →
          2*materialGridRadius n ⟨Real.sqrt (site.amplitude^(blockExponent stage)),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ ≤ site.atlas.radius →
          ∀m:chargedVisibleKey Rᵣ Eᵣ step slots →₀ ℤ,
            m ∈ integerPrimaryWords
              (Finset.univ.filter fun a:chargedVisibleKey Rᵣ Eᵣ step slots =>
                ∃z∈nativeGridPaletteWindow site origins
                    ⟨Real.sqrt (site.amplitude^(blockExponent stage)),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ o idx,
                  (site.chart o).symm z ∈
                    (site.chart ((cover a.1).source (Fintype.equivFin (chargedVisibleLay Rᵣ Eᵣ step slots a.1)
                      ⟨⟨a.2.1,Fintype.equivFin (Eᵣ.chargedGridIndex Rᵣ a.2.1 (step a.1)) a.2.2.1⟩,0,a.2.2.2⟩))).symm ''
                    (cover a.1).body (Fintype.equivFin (chargedVisibleLay Rᵣ Eᵣ step slots a.1)
                      ⟨⟨a.2.1,Fintype.equivFin (Eᵣ.chargedGridIndex Rᵣ a.2.1 (step a.1)) a.2.2.1⟩,0,a.2.2.2⟩)) 4 →
            (∀a∈m.support,∀l∈m.support,
              l ∈ chargedVisibleClusterZone site.chart (fun a:chargedVisibleKey Rᵣ Eᵣ step slots => owner a.2.1.val)
                (fun a:chargedVisibleKey Rᵣ Eᵣ step slots => physicalLatticeSite (step a.1:ℝ) a.2.2.1.2.val)
                (fun a:chargedVisibleKey Rᵣ Eᵣ step slots => (Rᵣ a.2.1.val).packet.window)
                (((A+1)*(A*(2*(n+1:ℝ))+2*Real.sqrt (n:ℝ)))*site.amplitude^(blockExponent stage/2-par.β)) a) ∧
            (2≤m.support.card → ∃sign:Fin 4→Fin 3,∃ℓ:Fin 4→chargedVisibleKey Rᵣ Eᵣ step slots,
              (some sign,ℓ) ∈ registeredClusterTests
                (chargedVisibleClusterZone site.chart (fun a:chargedVisibleKey Rᵣ Eᵣ step slots => owner a.2.1.val)
                  (fun a:chargedVisibleKey Rᵣ Eᵣ step slots => physicalLatticeSite (step a.1:ℝ) a.2.2.1.2.val)
                  (fun a:chargedVisibleKey Rᵣ Eᵣ step slots => (Rᵣ a.2.1.val).packet.window)
                  (((A+1)*(A*(2*(n+1:ℝ))+2*Real.sqrt (n:ℝ)))*site.amplitude^(blockExponent stage/2-par.β))) ∧
              quarticOccurrenceWord sign ℓ=m ∧ ∀j,ℓ j∈m.support) := by
  classical
  intro low
  let entry:=(exists_charged_lattice_reference_entry_with_span par A δ fee tolerance hA hδ feeNN tol).choose
  let e:=blockExponent stage
  let h₀:=site.amplitude
  let span:=(A+1)*(A*(2*(n+1:ℝ))+2*Real.sqrt (n:ℝ))
  let halo:=span*h₀^(e/2-par.β)
  let b:{s:ℝ//0<s}:=⟨Real.sqrt (h₀^e),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
  let d:=chargedVisibleBandWidth (site := site) x
  let Sites:=chargedVisibleSites Rᵣ Eᵣ step
  let Key:=chargedVisibleKey Rᵣ Eᵣ step slots
  let center:=fun a:Key=>physicalLatticeSite (step a.1:ℝ) a.2.2.1.2.val
  let zone:=chargedVisibleClusterZone site.chart (fun a:Key=>owner a.2.1.val) center
    (fun a:Key=>(Rᵣ a.2.1.val).packet.window) halo
  have spec:=(exists_charged_lattice_reference_entry_with_span par A δ fee tolerance hA hδ feeNN tol).choose_spec
  have small:=low.trans spec.2.1
  have paid:=spec.2.2 h₀ site.positive low (site.scale:ℝ) site.scale.property.le siteSmall
  have base:=paid e e (Or.inl rfl) (Or.inl rfl)
  have nonneg : 0 ≤ halo :=
    mul_nonneg (mul_nonneg (by linarith only [hA])
      (add_nonneg (mul_nonneg (by linarith only [hA]) (by positivity)) (by positivity)))
      (Real.rpow_nonneg site.positive.le _)
  refine ⟨nonneg,(by rw [widthEq]; exact base.1),?_⟩
  intro packets other later
  let index:=fun (t:Fin 2) (i:↥Eᵣ.labels)=>(Fintype.equivFin (Eᵣ.chargedGridIndex Rᵣ i (step t))).symm
  let atoms:=chargedVisibleAtoms Rᵣ Eᵣ order degree slots step arity selected packets
  let prim:=chargedVisiblePrim Rᵣ Eᵣ order p C par x band step
  let U:=chargedVisibleWeight Rᵣ Eᵣ order p degree slots C par x band step arity selected packets
  let lay:=chargedVisibleLay Rᵣ Eᵣ step slots
  let room:=fun (t:Fin 2) (l:Fin (U t).weight.count)=>((Fintype.equivFin (lay t)).symm l).1.1
  let ticket:=fun a:Key=>Fintype.equivFin (lay a.1)
    ⟨⟨a.2.1,Fintype.equivFin (Eᵣ.chargedGridIndex Rᵣ a.2.1 (step a.1)) a.2.2.1⟩,0,a.2.2.2⟩
  let layA := fun t : Fin 2 =>
    Σ j : (Σ i : ↥Eᵣ.labels, Fin (Fintype.card (Eᵣ.chargedGridIndex Rᵣ i (step t)))),
      Fin 1 × Fin (atoms t j.1 j.2).count
  have hEnumEq (t : Fin 2) (l : Fin (U t).weight.count) :
      (Fintype.equivFin (layA t)).symm l = (Fintype.equivFin (lay t)).symm l :=
    equivFin_symm_eq_of_val (α := lay t) _ _ l l rfl
  have hRoomEq (t : Fin 2) :
      (fun l : Fin (U t).weight.count => ((Fintype.equivFin (layA t)).symm l).1.1) = room t :=
    funext fun l => congrArg (fun nd : lay t => nd.1.1) (hEnumEq t l)
  choose src cover hCnt hLoss hBuf _hRows hLet using fun t : Fin 2 =>
    Eᵣ.charged_registered_lattice_letters Rᵣ order p N sheets slots C par (band t)
      small (step t) (spacing t) w (within t) bumps siteSmall sheetBound cut rate value positive early
      (admitted t) (atoms t) (fun _ _ => le_rfl) (other t) (later t)
  refine ⟨src, cover, fun t => ⟨hCnt t, hLoss t, hRoomEq t ▸ hBuf t⟩, ?_⟩
  intro origins o idx active observation m hm
  let z:=nativeGridCenter (origins o) b idx
  let diameter:=(2*(n+1:ℝ))*(b:ℝ)
  let leg:=A*diameter
  let reach:=fun t:Fin 2=>Real.sqrt (n:ℝ)*((d t:ℝ)*(2/h₀^par.β))
  have mesh:leg≤4*(w:ℝ):=by rw [widthEq]; exact base.2.2.2.1
  obtain ⟨inside,mass⟩:=integerPrimaryWords_support_mass hm
  have hits (a:Key) (ha:a∈m.support) :
      ChargedLatticeLetterAt site (owner a.2.1.val) (Rᵣ a.2.1.val).center (center a)
        (w:ℝ) leg (reach a.1) ((site.chart o).symm z) := by
    have hit := (Finset.mem_filter.mp (inside ha)).2
    obtain ⟨t,i,k,j⟩:=a
    let a:Key:=⟨t,i,k,j⟩
    have found:=hLet t wide δ A hA compare carried origins b o idx base.2.2.1 mesh
      active observation (ticket a) hit z (Metric.mem_closedBall_self (materialGridRadius_pos n b).le)
    let nd : lay t := ⟨⟨i, Fintype.equivFin (Eᵣ.chargedGridIndex Rᵣ i (step t)) k⟩, 0, j⟩
    have hNd : (Fintype.equivFin (layA t)).symm (ticket a) = nd :=
      (hEnumEq t (ticket a)).trans ((Fintype.equivFin (lay t)).symm_apply_apply nd)
    have hLetter : ∀ (i' : ↥Eᵣ.labels) (c' : Model),
        ChargedLatticeLetterAt site (owner i'.val) (Rᵣ i'.val).center c'
          (w : ℝ) leg (reach t) ((site.chart o).symm z) →
        i' = i → c' = center a →
        ChargedLatticeLetterAt site (owner a.2.1.val) (Rᵣ a.2.1.val).center (center a)
          (w : ℝ) leg (reach a.1) ((site.chart o).symm z) := by
      intro i' c' he hi' hc'
      subst hi'; subst hc'; exact he
    have hR : ((Fintype.equivFin (layA t)).symm (ticket a)).1.1 = i :=
      congrArg (fun x : lay t => x.1.1) hNd
    have hV : (((Fintype.equivFin (layA t)).symm (ticket a)).1.2).val = nd.1.2.val :=
      congrArg (fun x : lay t => x.1.2.val) hNd
    have hCenterEq : ∀ (i' : ↥Eᵣ.labels) (i₁ : Fintype (Eᵣ.chargedGridIndex Rᵣ i' (step t)))
        (v : Fin (@Fintype.card _ i₁)) (i₂ : Fintype (Eᵣ.chargedGridIndex Rᵣ i (step t))),
        i' = i → v.val = (@Fintype.equivFin _ i₂ k).val →
        physicalLatticeSite (step t : ℝ) ((@Fintype.equivFin _ i₁).symm v).2.val = center a := by
      intro i' i₁ v i₂ hi' hv
      subst hi'
      have hBack : (@Fintype.equivFin _ i₁).symm v = k :=
        (equivFin_symm_eq_of_val i₁ i₂ v (@Fintype.equivFin _ i₂ k) hv).trans
          ((@Fintype.equivFin _ i₂).symm_apply_apply k)
      rw [hBack]
    exact hLetter _ _ found.2 hR (hCenterEq _ _ _ _ hR hV)
  have close (a:Key) (ha:a∈m.support) (l:Key) (hl:l∈m.support):l∈zone a:=by
    have gates:=paid (x a.1) (x l.1) (band a.1) (band l.1)
    have fit:A*(leg+reach a.1)+leg≤4*(w:ℝ):=by rw [widthEq]; exact gates.2.2.2.2.2.1
    obtain ⟨source,_,_,window,_,motion⟩:=Eᵣ.charged_lattice_reference_window Rᵣ
      (hits a ha) (hits l hl) (zero_le_one.trans hA) compare gates.2.2.2.2.1 fit (wide l.2.1)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,source,window,?_⟩
    rw [dist_comm]
    exact motion.trans gates.2.1
  exact ⟨close,fun mixed=>registeredClusterTests_complete zone m mixed mass close⟩

end FixedSiteMomentPacket
end ReachedPhysicalCoefficients

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
