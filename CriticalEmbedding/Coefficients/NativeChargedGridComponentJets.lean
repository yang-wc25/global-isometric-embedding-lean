import CriticalEmbedding.Coefficients.NativeChargedGridObserverRead

/-!
# Charged Grid Angular Selection & Sitewise Primary Returns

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

private local instance localFinMetric (N : ℕ) : MetricSpace (Fin N) :=
  (MetricSpace.induced (fun i : Fin N => (i.val : ℝ))
    (Nat.cast_injective.comp Fin.val_injective) inferInstance).replaceTopology
    (by ext s; simp [isOpen_discrete])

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

variable (H₁ : ReachedGaussianTarget R E₀)

private local instance roomCommonBody_compact (x : M) :
    CompactSpace (R x).packet.commonBody :=
  isCompact_iff_compactSpace.mp
    (materialProductBody_compact (R x).packet.arity _ (R x).compact)

/-- The continuous half of the broad physical component test at the prescribed
time scale. Its scalar price includes both operator arguments and the
same linear strain used by the MTJ mean constructor. -/
theorem ReachedGaussianPartition.positive_primary_component_at_entry (order p N J:ℕ)
    (orderPaid:N+p+5≤J) (C:ℝ) (count:ℕ) (counted:∀i:↥E₀.labels,(R i.val).packet.count≤count)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x h:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (hh:0<h) (rate value:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (w:{s:ℝ//0<s}) (one:(w:ℝ)≤1) (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (mass joint:ℝ) (mpos:1≤mass) (prices:ℕ→ℝ) (tolerance:ℝ) :
    let stages:=E₀.sharedTargets R order C
    let d:=Real.sqrt (h^x)
    let pair:=physicalPositivePrimaryPairFee site.atlas ⟨site.window,site.closed,site.inside⟩ p N count par
      mass joint rate value positive prices
    pair*(d/(w:ℝ))^(p+1)≤tolerance*h^(9/8:ℝ) →
    (∀i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤mass) →
    (∀i:↥E₀.labels,∀a,((R i.val).packet.density a:ℝ)≤mass) →
    (∀i:↥E₀.labels,∀K⊆(R i.val).packet.window,(R i.val).packet.JointCoefficientPrice J w K joint) →
    (∀i:↥E₀.labels,∀j≤p,∀a,WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (stages j).densityRead R E₀ order j C i a z) (prices j)) →
    (∀i:↥E₀.labels,∀a,E₀.admitsBand R order par x h i a)→ d≤w →
    (∀i:↥E₀.labels,∀a,∀z∈closedBall (R i.val).center (E₀.width i.val),
      0≤E₀.actualStrength R order p C i a d z) →
    ∀o:L,let ob:=site.chart o
    let leading:=chartTensorField ob site.demand.val-chartTensorField ob
      (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p C d).field)
    let physical:=fun z=>∑i:↥E₀.labels,chartTensorField ob (E₀.integratedRoomTensor R order p C par band i d).val z
    ∀z∈CenteredGaussianMenu.sourceInterior site o,∀k≤N,∀u v:Model,
      Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k (h^x)
        ((tolerance*h^(9/8:ℝ))*(‖u‖*‖v‖))) := by
  classical
  intro stages d pair budget lawMass sheetMass gaussian weights bandAdmitted within floorAt o ob leading physical z hz k hk u v
  let Z:=CenteredGaussianMenu.sourceInterior site o
  let base:=physicalPositivePrimaryFee site.atlas ⟨site.window,site.closed,site.inside⟩ p N count
    mass joint rate value (2*par.β/x) positive (physical_band_radius par band).1 prices
  have native:WeightedJetBound N w Z (physical-leading) ((d/(w:ℝ))^(p+1)*base):=
    E₀.positive_primary_observer_price R order p N J orderPaid C count counted cut par band hh rate value
      positive early w one bumps siteSmall mass joint mpos prices lawMass sheetMass gaussian weights
      bandAdmitted within floorAt o
  have paid:base≤pair:=physicalPositivePrimaryFee_le_pair site.atlas ⟨site.window,site.closed,site.inside⟩
    p N count par mass joint rate value positive prices band
  let δ₀:{s:ℝ//0<s}:=⟨h^x,Real.rpow_pos_of_pos hh _⟩
  have dn:0≤d:=Real.sqrt_nonneg _
  have sq:d^2=h^x:=Real.sq_sqrt (Real.rpow_nonneg hh.le _)
  have δw:(δ₀:ℝ)≤1*(w:ℝ):=by
    change h^x≤1*(w:ℝ)
    rw [←sq,pow_two,one_mul]
    exact (mul_le_of_le_one_right dn (within.trans one)).trans within
  have down:=weighted_jet_scale_comparison (physical-leading) Z w δ₀ N native (cap:=1) le_rfl δw
  have bill:((d/(w:ℝ))^(p+1)*base)≤tolerance*h^(9/8:ℝ):=by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right paid (pow_nonneg (div_nonneg dn w.property.le) _)).trans budget
  have smooth:ContDiffOn ℝ ∞ (physical-leading) ob.target:=
    (ContDiffOn.sum (s:=Finset.univ) (fun i _=>
      E₀.observed_triangle_regular R order p C par band hh i o (bandAdmitted i) (floorAt i))).congr
      (E₀.continuous_primary_balance R order p C par band d o)
  have hzO:z∈ob.target:=(interior_subset hz).1
  have reg:ContDiffAt ℝ k (physical-leading) z:=
    (smooth.contDiffAt (ob.open_target.mem_nhds hzO)).of_le (by simp)
  have reading:(fun y=>leading y-physical y)=(fun y=>(-1:ℝ) • (physical-leading) y):=by
    funext y
    simp only [Pi.sub_apply,neg_one_smul,neg_sub]
  apply quadrature_bilinear_jet ob.open_target hzO
    (f:=fun y=>leading y-physical y) (by rw [reading]; exact (reg.const_smul _).contDiffWithinAt) δ₀.property.le _ u v
  rw [reading,iteratedFDeriv_const_smul_apply' reg,norm_smul,Real.norm_eq_abs,abs_neg,abs_one,one_mul]
  have bound:=down.2 k hk z hz
  rw [one_pow,one_mul] at bound
  exact bound.trans bill

/-- The original sheet index paired with an actual point of the paid spatial lattice. -/
abbrev ReachedGaussianPartition.chargedGridIndex (i:↥E₀.labels) (step:{s:ℝ//0<s}) :=
  Fin (R i.val).packet.count × ↥(physicalLatticeSites (closedBall (R i.val).center (E₀.width i.val))
    (isCompact_closedBall _ _) step)

/-- Enumerate the positive physical positions once, retaining their center and sheet. -/
def ReachedGaussianPartition.chargedGridPrimary (order p:ℕ) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (i:↥E₀.labels)
    (d:ℝ) (step:{s:ℝ//0<s}) (l:Fin (Fintype.card (E₀.chargedGridIndex R i step))) :
    GlobalSamplingPrimary ((R i.val).packet.commonBody) n M :=
  let a:=((Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l)
  E₀.chargedBandPrimary R order p C par band i a.1 d (((step:ℝ)/d)^n)
    (physicalLatticeSite (step:ℝ) a.2.val)

/-- Reindexing the actual centers also reindexes their continuum angular integrals. -/
private theorem ReachedGaussianPartition.charged_grid_reindex (order p:ℕ) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (i:↥E₀.labels) (d:ℝ) (step:{s:ℝ//0<s}) (ob:OpenPartialHomeomorph M Model) (y:Model) :
    let prim:=E₀.chargedGridPrimary R order p C par band i d step
    (∑l:Fin (Fintype.card (E₀.chargedGridIndex R i step)),∫θ,(prim l).chartMean ob θ y ∂(E₀.gaussian R order i).law₀)=
      E₀.chargedGridObserverMean R order p C par band i d step ob y := by
  classical
  intro prim
  let I:=E₀.chargedGridIndex R i step
  let enum:Fin (Fintype.card I)≃I:=(Fintype.equivFin I).symm
  let value:=fun a:I=>∫θ,(E₀.chargedBandPrimary R order p C par band i a.1 d (((step:ℝ)/d)^n)
    (physicalLatticeSite (step:ℝ) a.2.val)).chartMean ob θ y ∂(E₀.gaussian R order i).law₀
  change (∑l,value (enum l))=_
  rw [enum.sum_comp]
  change (∑a:Fin (R i.val).packet.count × ↥(physicalLatticeSites
    (closedBall (R i.val).center (E₀.width i.val)) (isCompact_closedBall _ _) step),value a)=_
  rw [Fintype.sum_prod_type]
  dsimp only [value, ReachedGaussianPartition.chargedGridObserverMean]
  apply Finset.sum_congr rfl
  intro a _
  exact Finset.sum_bij (fun m _ => m.val) (fun m _ => m.property)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun m₁ hm₁ => ⟨⟨m₁, hm₁⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ => rfl)

/-- Choose one angular measure per occupied room for every source observation, at the requested
spatial order. The comparison is against the Haar integrals of these same enumerated physical sites. -/
theorem ReachedGaussianPartition.charged_grid_angular_selection (order p N:ℕ) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x h:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (hh:0<h) (step:{s:ℝ//0<s}) (ε:ℝ) (eps:0<ε)
    (admitted:∀i a,E₀.admitsBand R order par x h i a) :
    let G:=E₀.gaussian R order
    let d:=Real.sqrt (h^x)
    let prim:=fun i=>E₀.chargedGridPrimary R order p C par band i d step
    (∀ (i:↥E₀.labels) a (z:(E₀.equation R i).domain),(1/2:ℝ)≤
      ∑j:Fin (p+1),d^j.val*(E₀.sharedTargets R order C j.val).intensities R E₀ j.val C i z
        ((G i).labels z a).1 ((G i).labels z a).2) →
    ∃atoms:∀i:↥E₀.labels,OriginalAngularAtoms (G i).law₀,
      (∀i,(∀j,0<Real.sqrt ((atoms i).weight j)) ∧
        (∑j,(Real.sqrt ((atoms i).weight j))^2=(G i).law₀.real univ)) ∧
      ∀o:L,let ob:=site.chart o
      let sampled:=fun z=>∑i:↥E₀.labels,∑l,(atoms i).diagonal (prim i l) ob z
      let grid:=fun z=>∑i:↥E₀.labels,E₀.chargedGridObserverMean R order p C par band i d step ob z
      ContDiffOn ℝ N (sampled-grid) ob.target ∧
        ∀z∈site.obs o,∀k≤N,(h^x)^k*‖iteratedFDeriv ℝ k (sampled-grid) z‖<ε := by
  classical
  intro G d prim floor
  let labels:=Fintype.equivFin L
  let ob:=fun b:Fin (Fintype.card L)=>site.chart (labels.symm b)
  let W:=fun b:Fin (Fintype.card L)=>site.obs (labels.symm b)
  have compact(b):IsCompact (W b):=
    nativeOuterCutoff_hasCompactSupport (site.atlas.compactCutoff (labels.symm b)) _ _
  have inside(b):W b⊆(ob b).target:=nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff _) _ _
  have ax(b):ob b∈maximalAtlas IM ∞ M:=original_mixed_chart_maximal (site:=site) _
  let K:=fun i:↥E₀.labels=>closedBall (R i.val).center (E₀.width i.val)
  let loc:=fun (i:↥E₀.labels)(l:Fin (Fintype.card (E₀.chargedGridIndex R i step)))=>
    (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l
  have hit(i l):physicalLatticeSite (step:ℝ) (loc i l).2.val∈(E₀.equation R i).domain:=
    (E₀.buffer i.val).2.trans inter_subset_left
      ((mem_physicalLatticeSites (K i) (isCompact_closedBall _ _) step _).mp (loc i l).2.property)
  have pos(i l):0≤E₀.actualStrength R order p C i (loc i l).1 d (physicalLatticeSite (step:ℝ) (loc i l).2.val):=by
    rw [E₀.actualStrength_eq R order p C i (loc i l).1 d ⟨_,hit i l⟩]
    exact (by norm_num : (0:ℝ)≤1/2).trans (floor i (loc i l).1 _)
  let Q:=fun i:↥E₀.labels=>powerGaussianFamily (G i) (2*par.β/x)
    (physical_band_radius par band).1 (physical_band_radius par band).2.1
  let original:=fun (i:↥E₀.labels)(l:Fin (Fintype.card (E₀.chargedGridIndex R i step)))=>
    let a:=loc i l
    let c:=physicalLatticeSite (step:ℝ) a.2.val
    (materialAmplitudePrimary (((Q i).plan a.1).family d c) (E₀.amplitude R i)
      ((E₀.amplitude_data R).1 i).1).reweight
        (fun _=>(((step:ℝ)/d)^n)*((R i.val).packet.density a.1:ℝ)*E₀.actualStrength R order p C i a.1 d c)
  have same(i):original i=prim i:=by
    funext l
    change _=(materialAmplitudePrimary _ _ _).reweight
      (fun _=>(((step:ℝ)/d)^n)*((R i.val).packet.density (loc i l).1:ℝ)*
        max 0 (E₀.actualStrength R order p C i (loc i l).1 d (physicalLatticeSite (step:ℝ) (loc i l).2.val)))
    rw [max_eq_right (pos i l)]
  let prior:=E₀.powered_lattice_weight R order p C par band hh admitted step N (Fintype.card L)
    ob ax W compact inside (h^x) ε (Real.rpow_nonneg hh.le _) eps
  obtain ⟨_,_,A,atoms,chosen,approx,_⟩:=prior floor
  have pn(i): (A i).primary=prim i:=((chosen i).1.trans (same i))
  have charts(i):(A i).chart=ob:=(chosen i).2.1
  refine ⟨atoms,fun i=>(chosen i).2.2.2,?_⟩
  intro o ob₀ sampled grid
  let b:=labels o
  have bo:ob b=ob₀:=by dsimp only [b,ob,ob₀];rw [Equiv.symm_apply_apply]
  have bw:W b=site.obs o:=by dsimp only [W,b];rw [Equiv.symm_apply_apply]
  let err:=fun (i:↥E₀.labels)(l:Fin (Fintype.card (E₀.chargedGridIndex R i step)))=>
    (atoms i).diagonal (prim i l) ob₀-(A i).continuum (G i).law₀ l b
  have reg(i l):ContDiffOn ℝ N (err i l) ob₀.target:=by
    letI: IsFiniteMeasure (G i).law₀:=(G i).law₀_finite
    have smooth:=((A i).family.atInput l b).mean_regular (G i).law₀
    change ContDiffOn ℝ N ((A i).continuum (G i).law₀ l b) ((A i).chart b).target at smooth
    rw [charts i,bo] at smooth
    have atom:ContDiffOn ℝ N ((atoms i).diagonal (prim i l) ob₀) ob₀.target:=
      ((atoms i).diagonal_smooth (prim i l) ob₀ (original_mixed_chart_maximal (site:=site) o)).of_le (by simp)
    exact atom.sub smooth
  have integral(i l y):(A i).continuum (G i).law₀ l b y=
      ∫θ,(prim i l).chartMean ob₀ θ y ∂(G i).law₀:=by
    change (∫θ,((A i).primary l).chartMean ((A i).chart b) θ y ∂(G i).law₀)=_
    rw [pn i,charts i,bo]
  have exactRead:(fun y=>∑i:↥E₀.labels,∑l,err i l y)=sampled-grid:=by
    funext y
    dsimp only [sampled,grid,Pi.sub_apply]
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [err,Pi.sub_apply,Finset.sum_sub_distrib,integral]
    rw [E₀.charged_grid_reindex R order p C par band i d step ob₀ y]
  refine ⟨exactRead ▸ ContDiffOn.sum (s:=Finset.univ) (fun i _=>
    ContDiffOn.sum (s:=Finset.univ) (fun l _=>reg i l)),?_⟩
  intro z hz k hk
  rw [←exactRead]
  have observed:=approx b z (bw.symm ▸ hz) k hk (h^x) (Real.rpow_nonneg hh.le _) le_rfl
  change (h^x)^k*‖iteratedFDeriv ℝ k (fun y=>∑i:↥E₀.labels,∑l,
    ((atoms i).diagonal (original i l) (ob b)-(A i).continuum (G i).law₀ l b) y) z‖<ε at observed
  simpa only [same,bo,err] using observed

/-- Total grid fee for the two actual physical powers of the same feedback parameters. -/
def physicalFrozenGridPairFee {L₀:Type*} [Fintype L₀] (base:BufferedScalarAtlas L₀ n M)
    (window:MixedPriceGeometry base) (p N Ngrid count:ℕ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (mass joint rate cap:ℝ) (positive:0<rate) (prices:ℕ→ℝ) : ℝ :=
  let amp:=materialNativeAmplitudePrice base window (N+1)
  let transition:=(compact_material_native_transition_price base.chart base.smoothChart window.window
    (fun l=>(window.closed l).isCompact) window.inside (N+1)).choose
  let fee:=fun x (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)=>
    physicalFrozenGridObserverFee n p N Ngrid count amp transition rate cap (2*par.β/x) mass joint
      positive (physical_band_radius par band).1 prices (physicalMaterialOverlap (n:=n) M L₀)
  max 1 (max (fee _ (Or.inl rfl)) (fee _ (Or.inr rfl)))

/-- A positive moment rule can be fixed independently at each charged sheet and
lattice site. The two errors refer to its own registered diagonal in every observer. -/
def ReachedGaussianPartition.SitewisePrimaryReturn (order p N:ℕ) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (h d:ℝ) (step:{s:ℝ//0<s}) (angular leftBound rightBound:ℝ) : Prop :=
  let G:=E₀.gaussian R order
  let prim:=fun i=>E₀.chargedGridPrimary R order p C par band i d step
  ∀ atoms:∀ i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (G i).law₀,
    (∀o:L,let ob:=site.chart o
      let sampled:=fun z=>∑i:↥E₀.labels,∑l,(atoms i l).diagonal (prim i l) ob z
      let grid:=fun z=>∑i:↥E₀.labels,E₀.chargedGridObserverMean R order p C par band i d step ob z
      ∀ z∈site.obs o,∀ k≤N,(h^x)^k*‖iteratedFDeriv ℝ k (sampled-grid) z‖≤angular) →
    ∀o:L,let ob:=site.chart o
    let physical:=fun z=>∑i:↥E₀.labels,chartTensorField ob (E₀.integratedRoomTensor R order p C par band i d).val z
    let sampled:=fun z=>∑i:↥E₀.labels,∑l,(atoms i l).diagonal (prim i l) ob z
    let leading:=chartTensorField ob site.demand.val-chartTensorField ob
      (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p C d).field)
    ∀z∈site.obs o,∀k≤N,∀u v:Model,
      Nonempty (QuarticComponentJet (fun y=>(physical y-sampled y) u v) z k (h^x)
        (leftBound*(‖u‖*‖v‖))) ∧
      Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k (h^x)
        (rightBound*(‖u‖*‖v‖)))

/-- Pay both parts of the broad Fourier mean on one realized state. Its first component
compares the continuous spatial primary to the genuine positive spatial and angular lattice.
Its second component uses the same physical tensor and the same intrinsic strain. -/
theorem ReachedGaussianPartition.charged_grid_component_jets_of_site_atoms (order p N J Ngrid:ℕ) (fit:N+p+5≤J)
    (C:ℝ) (count:ℕ) (counted:∀i:↥E₀.labels,(R i.val).packet.count≤count)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hh:0<h)
    (rate cap:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate cap)
    (w:{s:ℝ//0<s}) (one:(w:ℝ)≤1) (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (mass joint:ℝ) (mpos:1≤mass) (prices:ℕ→ℝ) (step:{s:ℝ//0<s})
    (leftFee rightFee angular:ℝ) :
    let stages:=E₀.sharedTargets R order C
    let G:=E₀.gaussian R order
    let d:=Real.sqrt (h^x)
    let prim:=fun i=>E₀.chargedGridPrimary R order p C par band i d step
    let gridFee:=physicalFrozenGridPairFee site.atlas ⟨site.window,site.closed,site.inside⟩ p N Ngrid count
      par mass joint rate cap positive prices
    let contFee:=physicalPositivePrimaryPairFee site.atlas ⟨site.window,site.closed,site.inside⟩ p N count
      par mass joint rate cap positive prices
    (((d/(w:ℝ))^(p+1)+((step:ℝ)/d)^Ngrid)*gridFee+angular≤leftFee*h^(9/8:ℝ)) →
    contFee*(d/(w:ℝ))^(p+1)≤rightFee*h^(9/8:ℝ) →
    (∀i:↥E₀.labels,(G i).law₀.real univ≤mass) →
    (∀i:↥E₀.labels,∀a,((R i.val).packet.density a:ℝ)≤mass) →
    (∀i:↥E₀.labels,∀K⊆(R i.val).packet.window,(R i.val).packet.JointCoefficientPrice J w K joint) →
    (∀i:↥E₀.labels,∀j≤p,∀a,WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (stages j).densityRead R E₀ order j C i a z) (prices j)) →
    (∀i:↥E₀.labels,∀a,E₀.admitsBand R order par x h i a) → d≤w → (step:ℝ)≤d →
    (∀ (i:↥E₀.labels) a (z:(E₀.equation R i).domain),(1/2:ℝ)≤
      ∑j:Fin (p+1),d^j.val*(stages j.val).intensities R E₀ j.val C i z ((G i).labels z a).1 ((G i).labels z a).2) →
    ∀atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (G i).law₀,
      (∀o:L,let ob:=site.chart o
        let sampled:=fun z=>∑i:↥E₀.labels,∑l,(atoms i l).diagonal (prim i l) ob z
        let grid:=fun z=>∑i:↥E₀.labels,E₀.chargedGridObserverMean R order p C par band i d step ob z
        ∀z∈site.obs o,∀k≤N,(h^x)^k*‖iteratedFDeriv ℝ k (sampled-grid) z‖≤angular) →
      ∀o:L,let ob:=site.chart o
      let physical:=fun z=>∑i:↥E₀.labels,chartTensorField ob (E₀.integratedRoomTensor R order p C par band i d).val z
      let sampled:=fun z=>∑i:↥E₀.labels,∑l,(atoms i l).diagonal (prim i l) ob z
      let leading:=chartTensorField ob site.demand.val-chartTensorField ob
        (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p C d).field)
      ∀z∈site.obs o,z∈CenteredGaussianMenu.sourceInterior site o→∀k≤N,∀u v:Model,
        Nonempty (QuarticComponentJet (fun y=>(physical y-sampled y) u v) z k (h^x)
          ((leftFee*h^(9/8:ℝ))*(‖u‖*‖v‖))) ∧
        Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k (h^x)
          ((rightFee*h^(9/8:ℝ))*(‖u‖*‖v‖))) := by
  classical
  intro stages G d prim gridFee contFee leftCap rightCap lawMass sheetMass gaussian weights
    admitted within mesh floor atoms angle
  have success(i:↥E₀.labels)(a)(z:Model)(hz:z∈closedBall (R i.val).center (E₀.width i.val)):
      0≤E₀.actualStrength R order p C i a d z:=by
    let pt:(E₀.equation R i).domain:=⟨z,(E₀.buffer i.val).2.trans inter_subset_left hz⟩
    rw [E₀.actualStrength_eq R order p C i a d pt]
    exact (by norm_num : (0:ℝ)≤1/2).trans (floor i a pt)
  let amp:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)
  let A:=(compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
    (fun l=>(site.closed l).isCompact) site.inside (N+1)).choose
  let localFee:=physicalFrozenGridObserverFee n p N Ngrid count amp A rate cap (2*par.β/x) mass joint
    positive (physical_band_radius par band).1 prices (physicalMaterialOverlap (n:=n) M L)
  have feeLe:localFee≤gridFee:=by
    rcases band with rfl|rfl
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  let sc:=(d/(w:ℝ))^(p+1)+((step:ℝ)/d)^Ngrid
  have scNonneg:0≤sc:=
    add_nonneg (pow_nonneg (div_nonneg (Real.sqrt_nonneg _) w.property.le) _)
      (pow_nonneg (div_nonneg step.property.le (Real.sqrt_nonneg _)) _)
  intro o ob physical sampled leading z hz observed k hk u v
  have continuousPart:=E₀.positive_primary_component_at_entry R order p N J fit C count counted cut
    par band hh rate cap positive early w one bumps siteSmall mass joint mpos prices rightFee rightCap
    lawMass sheetMass gaussian weights admitted within success o z observed k hk u v
  refine ⟨?_,continuousPart⟩
  let grid:=fun y=>∑i:↥E₀.labels,E₀.chargedGridObserverMean R order p C par band i d step ob y
  let Δ:=fun y=>∑i:↥E₀.labels,chartTensorField ob (E₀.chargedGridErrorTensor R order p C par band i d step).val y
  have obMax:=original_mixed_chart_maximal (site:=site) o
  have oz:z∈ob.target:=(interior_subset observed).1
  have «near»:Δ=ᶠ[𝓝 z] grid-physical:=by
    filter_upwards [ob.open_target.mem_nhds oz] with y hy
    dsimp only [Δ, grid, physical, Pi.sub_apply]
    rw [←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _=>
      E₀.charged_grid_observer_read R order p C par band hh i (admitted i) step ob obMax hy
  have localGrid:=(E₀.charged_grid_observer_price R order p N J Ngrid (by omega) C count counted cut
    par band hh rate cap positive early w one bumps siteSmall mass joint prices step lawMass sheetMass gaussian
    weights admitted within mesh success o).2 k hk z observed
  change (h^x)^k*‖iteratedFDeriv ℝ k Δ z‖≤sc*localFee at localGrid
  rw [(«near».iteratedFDeriv ℝ k).eq_of_nhds] at localGrid
  have observedAtoms:(h^x)^k*‖iteratedFDeriv ℝ k (sampled-grid) z‖≤angular:=
    angle o z hz k hk
  have sr:ContDiffOn ℝ ∞ sampled ob.target:=
    ContDiffOn.sum (s:=Finset.univ) fun i _=>ContDiffOn.sum (s:=Finset.univ) fun l _=>
      (atoms i l).diagonal_smooth (prim i l) ob obMax
  have sampledReg:ContDiffAt ℝ k sampled z:=(sr.contDiffAt (ob.open_target.mem_nhds oz)).of_le (by simp)
  have gr:ContDiffOn ℝ k grid ob.target:=ContDiffOn.sum (s:=Finset.univ) fun i _=>
    E₀.charged_grid_observer_regular R order p k C par band hh i (admitted i) step ob obMax
  have gridReg:ContDiffAt ℝ k grid z:=gr.contDiffAt (ob.open_target.mem_nhds oz)
  have angleReg:ContDiffAt ℝ k (sampled-grid) z:=sampledReg.sub gridReg
  have pr:ContDiffOn ℝ ∞ physical ob.target:=by
    apply ContDiffOn.sum (s:=Finset.univ)
    intro i _
    let e:=site.chart (owner i.val)
    have source:tsupport (E₀.amplitude R i)⊆e.source:=by
      rw [((E₀.amplitude_data R).1 i).2.2.1]
      exact (E₀.subordinate i).trans inter_subset_left
    have full:=materialPatchTensor_regular e (original_mixed_chart_maximal (site:=site) _)
      (E₀.integratedRoomForm R order p C par band i d) (E₀.integrated_room_symmetric R order p C par band i d)
      (E₀.integrated_room_smooth R order p C par band hh i (admitted i) (success i)).2
      (tsupport (E₀.amplitude R i)) (isClosed_tsupport _) source (E₀.integrated_room_off R order p C par band i d)
      ob obMax
    exact full
  have physReg:ContDiffAt ℝ k physical z:=(pr.contDiffAt (ob.open_target.mem_nhds oz)).of_le (by simp)
  have reading:(physical-sampled)=(fun y=>(-1:ℝ) • ((grid-physical)+(sampled-grid)) y):=by
    funext y
    simp only [Pi.sub_apply,Pi.add_apply,neg_one_smul]
    abel
  apply quadrature_bilinear_jet ob.open_target oz (f:=physical-sampled) (physReg.sub sampledReg).contDiffWithinAt
    (Real.rpow_nonneg hh.le _) _ u v
  have hsubReg : ContDiffAt ℝ k (grid - physical) z := gridReg.sub physReg
  have hsumReg : ContDiffAt ℝ k ((grid - physical) + (sampled - grid)) z :=
    hsubReg.add angleReg
  rw [reading,iteratedFDeriv_const_smul_apply' hsumReg,
    norm_smul,Real.norm_eq_abs,abs_neg,abs_one,one_mul,iteratedFDeriv_add_apply hsubReg angleReg]
  calc
    _≤(h^x)^k*(‖iteratedFDeriv ℝ k (grid-physical) z‖+‖iteratedFDeriv ℝ k (sampled-grid) z‖):=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg (Real.rpow_nonneg hh.le _) _)
    _≤sc*localFee+angular:=by rw [mul_add];exact add_le_add localGrid observedAtoms
    _≤leftFee*h^(9/8:ℝ):=(add_le_add (mul_le_mul_of_nonneg_left feeLe scNonneg) le_rfl).trans leftCap

/-- The difference between the actual finite angular rule and its own original
Haar integral at one positive site, before summing over sheets or centers. -/
def chargedAngularDifference {Θ:Type} [MeasurableSpace Θ] {μ:Measure Θ}
    (atoms:OriginalAngularAtoms μ) (U:GlobalSamplingPrimary Θ n M)
    (ob:OpenPartialHomeomorph M Model) (z:Model) : ChartForm Model :=
  atoms.diagonal U ob z-∫θ,U.chartMean ob θ z ∂μ

theorem chargedAngularDifference_read {Θ:Type} [MeasurableSpace Θ] {μ:Measure Θ}
    (atoms:OriginalAngularAtoms μ) (U:GlobalSamplingPrimary Θ n M)
    (ob:OpenPartialHomeomorph M Model) (z u v:Model)
    (hi:Integrable (fun θ=>U.chartMean ob θ z) μ) :
    chargedAngularDifference atoms U ob z u v=
      atoms.read (fun θ=>U.chartMean ob θ z u v)-∫θ,U.chartMean ob θ z u v ∂μ := by
  have ev:(∫θ,U.chartMean ob θ z ∂μ) u v=∫θ,U.chartMean ob θ z u v ∂μ:=
    ((bilinearEvaluation u v).integral_comp_comm hi).symm
  change atoms.diagonal U ob z u v-(∫θ,U.chartMean ob θ z ∂μ) u v=_
  rw [ev,atoms.diagonal_eq_read]
  simp only [OriginalAngularAtoms.read,_root_.sum_apply,_root_.smul_apply,
    smul_eq_mul]

theorem ReachedGaussianPartition.charged_site_quadrature_regular
    (order p:ℕ) (C:ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hp:0<h)
    (i:↥E₀.labels) (admitted:∀a,E₀.admitsBand R order par x h i a)
    (step:{t:ℝ//0<t}) (l:Fin (Fintype.card (E₀.chargedGridIndex R i step)))
    (atoms:OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (ob:OpenPartialHomeomorph M Model) (maximal:ob∈maximalAtlas IM ∞ M) :
    let d:=Real.sqrt (h^x)
    let U:=E₀.chargedGridPrimary R order p C par band i d step l
    ContDiffOn ℝ ∞ (chargedAngularDifference atoms U ob) ob.target := by
  classical
  intro d U
  let key:=(Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l
  let c:=physicalLatticeSite (step:ℝ) key.2.val
  let jac:=((step:ℝ)/d)^n
  let G:=E₀.gaussian R order i
  let law:=G.law₀
  let P:=(R i.val).packet
  letI : IsFiniteMeasure law:=G.law₀_finite
  have hc:c∈(E₀.equation R i).domain:=(E₀.buffer i.val).2.trans inter_subset_left
    ((mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp key.2.property)
  apply (atoms.diagonal_smooth U ob maximal).sub
  apply contDiffOn_infty.2
  intro m
  let obs:NativeMeanObservation P.commonBody Model (ChartForm Model) m:=
    U.observed ob maximal ∅ isCompact_empty (empty_subset _)
      (fun k _=>E₀.charged_grid_angular_jets R order p C par band hp i key.1 (admitted key.1)
        ob maximal c hc jac k)
  exact obs.mean_regular law

/-- The normalized Gaussian lattice, including its spatial Jacobian, pays
every occupied center in a single room. Its bound is independent of the
number of spatial sites and permits a different moment rule at each site. -/
theorem ReachedGaussianPartition.fixed_moment_room_jets
    (order p N:ℕ) (C:ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hp:0<h)
    (i:↥E₀.labels) (admitted:∀a,E₀.admitsBand R order par x h i a)
    (step:{t:ℝ//0<t}) (fine:(step:ℝ)≤Real.sqrt (h^x)) (count:ℕ)
    (counted:(R i.val).packet.count≤count) (rate B:ℝ) (positive:0<rate) (nn:0≤B)
    (atoms:Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀) :
    let d:=Real.sqrt (h^x)
    let I:=E₀.chargedGridIndex R i step
    let c:=fun l:Fin (Fintype.card I)=>
      physicalLatticeSite (step:ℝ) (((Fintype.equivFin I).symm l).2.val)
    let e:=site.chart (owner i.val)
    let prim:=E₀.chargedGridPrimary R order p C par band i d step
    let V:=ball (R i.val).center (E₀.width i.val/2)
    let δ:{t:ℝ//0<t}:=⟨h^x,Real.rpow_pos_of_pos hp _⟩
    let universePrice:=(exists_original_physical_gaussian_lattice_mass n rate positive).choose
    (∀ l,∀z∈V,∀k≤N,((δ:ℝ)^k)*‖iteratedFDeriv ℝ k (chargedAngularDifference (atoms l) (prim l) e) z‖≤
      (((step:ℝ)/d)^n)*B*Real.exp (-rate*‖siteOffset d z (c l)‖^2)) →
    WeightedJetBound N δ V (fun z=>∑l,chargedAngularDifference (atoms l) (prim l) e z)
      ((count:ℝ)*B*universePrice) := by
  classical
  intro d I c e prim V δ universePrice point
  let K:=closedBall (R i.val).center (E₀.width i.val)
  let sites:=physicalLatticeSites K (isCompact_closedBall _ _) step
  let jac:=((step:ℝ)/d)^n
  have hd:0<d:=Real.sqrt_pos.mpr δ.property
  have price:0<universePrice:=(exists_original_physical_gaussian_lattice_mass n rate positive).choose_spec.1
  have targe:V⊆e.target:=by
    intro z hz
    exact (E₀.equation R i).inside (((E₀.buffer i.val).2
      (closedBall_subset_closedBall (half_le_self (E₀.buffer i.val).1.le) (ball_subset_closedBall hz))).1)
  refine ⟨mul_nonneg (mul_nonneg (Nat.cast_nonneg _) nn) price.le,?_⟩
  intro k hk z hz
  let one:=fun l:Fin (Fintype.card I)=>chargedAngularDifference (atoms l) (prim l) e
  have smooth(l):ContDiffAt ℝ k (one l) z:=
    ((E₀.charged_site_quadrature_regular R order p C par band hp i admitted step l (atoms l) e
      (original_mixed_chart_maximal (site:=site) _)).contDiffAt (e.open_target.mem_nhds (targe hz))).of_le (by simp)
  change _*‖iteratedFDeriv ℝ k (fun y=>∑l,one l y) z‖≤_
  rw [iteratedFDeriv_fun_sum_apply (fun l _=>smooth l)]
  let φ:=fun m:Fin n→ℤ=>Real.exp (-rate*‖siteOffset d z (physicalLatticeSite (step:ℝ) m)‖^2)
  have mass:jac*(∑m∈sites,φ m)≤universePrice:=
    (exists_original_physical_gaussian_lattice_mass n rate positive).choose_spec.2 K (isCompact_closedBall _ _)
      step d z hd fine
  let enum:Fin (Fintype.card I)≃I:=(Fintype.equivFin I).symm
  let pay:=fun a:I=>jac*B*φ a.2.val
  have per:∀ l:Fin (Fintype.card I),((δ:ℝ)^k)*‖iteratedFDeriv ℝ k (one l) z‖≤pay (enum l):=
    fun l=>point l z hz k hk
  calc
    _≤((δ:ℝ)^k)*∑l,‖iteratedFDeriv ℝ k (one l) z‖:=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg δ.property.le _)
    _≤∑l,pay (enum l):=by rw [Finset.mul_sum];exact Finset.sum_le_sum fun l _=>per l
    _=∑a:I,pay a:=enum.sum_comp _
    _=((R i.val).packet.count:ℝ)*B*(jac*∑m∈sites,φ m):=by
      change (∑a:Fin (R i.val).packet.count × ↥sites,jac*B*φ a.2.val)=_
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_coe_sort,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul]
      ring
    _≤((R i.val).packet.count:ℝ)*B*universePrice:=
      mul_le_mul_of_nonneg_left mass (mul_nonneg (Nat.cast_nonneg _) nn)
    _≤(count:ℝ)*B*universePrice:=by
      apply mul_le_mul_of_nonneg_right _ price.le
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast counted) nn

theorem ReachedGaussianPartition.charged_site_angle_integrable
    (order p:ℕ) (C:ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hp:0<h)
    (i:↥E₀.labels) (admitted:∀a,E₀.admitsBand R order par x h i a)
    (step:{t:ℝ//0<t}) (l:Fin (Fintype.card (E₀.chargedGridIndex R i step)))
    (ob:OpenPartialHomeomorph M Model) (maximal:ob∈maximalAtlas IM ∞ M) (z:Model) (hz:z∈ob.target) :
    let d:=Real.sqrt (h^x)
    let U:=E₀.chargedGridPrimary R order p C par band i d step l
    Integrable (fun θ=>U.chartMean ob θ z) (E₀.gaussian R order i).law₀ := by
  intro d U
  let key:=(Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l
  let c:=physicalLatticeSite (step:ℝ) key.2.val
  have hc:c∈(E₀.equation R i).domain:=(E₀.buffer i.val).2.trans inter_subset_left
    ((mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp key.2.property)
  exact E₀.charged_grid_angular_integrable R order p C par band hp i key.1 (admitted key.1) ob maximal z hz c hc _

private theorem chargedAngularDifference_symmetric {Θ:Type} [MeasurableSpace Θ] {μ:Measure Θ}
    (Q:OriginalAngularAtoms μ) (U:GlobalSamplingPrimary Θ n M) (ob:OpenPartialHomeomorph M Model)
    (z:Model) (hi:Integrable (fun θ=>U.chartMean ob θ z) μ) (u v:Model) :
    chargedAngularDifference Q U ob z u v=chargedAngularDifference Q U ob z v u := by
  rw [chargedAngularDifference_read Q U ob z u v hi,chargedAngularDifference_read Q U ob z v u hi]
  have same:(fun θ=>U.chartMean ob θ z u v)=fun θ=>U.chartMean ob θ z v u:=by
    funext θ
    exact ((physicalHermitianMeanTensor (U.realPosition θ) (U.imagPosition θ)).property (ob.symm z)).eq
      (inverseChartTangent ob z u) (inverseChartTangent ob z v)
  rw [same]

private theorem chargedAngularDifference_transition {Θ:Type} [MeasurableSpace Θ] {μ:Measure Θ}
    (Q:OriginalAngularAtoms μ) (U:GlobalSamplingPrimary Θ n M) (e ob:OpenPartialHomeomorph M Model)
    (own:e∈maximalAtlas IM ∞ M) (maximal:ob∈maximalAtlas IM ∞ M) (z:Model)
    (hz:z∈ob.target) (active:ob.symm z∈e.source)
    (hi:Integrable (fun θ=>U.chartMean ob θ z) μ)
    (hj:Integrable (fun θ=>U.chartMean e θ (e (ob.symm z))) μ) :
    let transition:Model→Model:=(e:M→Model) ∘ (ob.symm:Model→M)
    chargedAngularDifference Q U ob z=(chargedAngularDifference Q U e (transition z)).bilinearComp
      (fderiv ℝ transition z) (fderiv ℝ transition z) := by
  intro transition
  ext u v
  change chargedAngularDifference Q U ob z u v=
    chargedAngularDifference Q U e (transition z) (fderiv ℝ transition z u) (fderiv ℝ transition z v)
  dsimp only [transition, Function.comp_apply]
  rw [chargedAngularDifference_read Q U ob z u v hi,chargedAngularDifference_read Q U e _ _ _ hj]
  have same:(fun θ=>U.chartMean ob θ z u v)=fun θ=>U.chartMean e θ
      (transition z) (fderiv ℝ transition z u) (fderiv ℝ transition z v):=by
    funext θ
    exact quarticPacketComponent_chart_transition e ob own maximal
      (physicalHermitianMeanTensor (U.realPosition θ) (U.imagPosition θ)).val z u v hz active
  rw [same]
  rfl

private theorem ReachedGaussianPartition.charged_site_angle_off
    (order p:ℕ) (C:ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hp:0<h)
    (i:↥E₀.labels) (step:{t:ℝ//0<t}) (l:Fin (Fintype.card (E₀.chargedGridIndex R i step)))
    (atoms:OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (ob:OpenPartialHomeomorph M Model) (maximal:ob∈maximalAtlas IM ∞ M) (z:Model) (hz:z∈ob.target)
    (off:ob.symm z∉tsupport (E₀.amplitude R i)) :
    let d:=Real.sqrt (h^x)
    let U:=E₀.chargedGridPrimary R order p C par band i d step l
    chargedAngularDifference atoms U ob z=0 := by
  classical
  intro d U
  let α:=E₀.amplitude R i
  let sm:=((E₀.amplitude_data R).1 i).1
  let key:=(Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l
  let c:=physicalLatticeSite (step:ℝ) key.2.val
  let jac:=((step:ℝ)/d)^n
  let gain:=jac*((R i.val).packet.density key.1:ℝ)*max 0 (E₀.actualStrength R order p C i key.1 d c)
  let G:=E₀.gaussian R order i
  let plan:=powerGaussianFamily G (2*par.β/x) (physical_band_radius par band).1 (physical_band_radius par band).2.1
  let V:=(plan.plan key.1).family d c
  have positive:0≤gain:=mul_nonneg (mul_nonneg (pow_nonneg (div_nonneg step.property.le (Real.sqrt_nonneg _)) _)
    ((R i.val).packet.density key.1).property) (le_max_left _ _)
  have far:∀ᶠ y in 𝓝 z,ob.symm y∉tsupport α:=
    (ob.symm.continuousOn.continuousAt (ob.open_target.mem_nhds hz)).preimage_mem_nhds
      ((isClosed_tsupport _).isOpen_compl.mem_nhds off)
  have gone:α ∘ (ob.symm:Model→M)=ᶠ[𝓝 z] (0:Model→ℝ):=
    far.mono fun t hy=>show α (ob.symm t) = 0 from image_eq_zero_of_notMem_tsupport hy
  have dz:fderiv ℝ (α ∘ (ob.symm:Model→M)) z=0:=by
    rw [gone.fderiv_eq (𝕜:=ℝ)];simp
  have value(θ):U.chartMean ob θ z=0:=by
    ext u v
    change ((materialAmplitudePrimary V α sm).reweight (fun _=>gain)).chartMean ob θ z u v=0
    rw [(materialAmplitudePrimary V α sm).chartMean_reweight (fun _=>gain) (fun _=>positive) ob θ z]
    change gain*(materialAmplitudePrimary V α sm).chartMean ob θ z u v=0
    rw [materialAmplitudePrimary_mean V α sm ob maximal θ hz]
    have hα : α (ob.symm z) = 0 := image_eq_zero_of_notMem_tsupport off
    simp [hα,dz]
  simp [chargedAngularDifference,atoms.diagonal_eq_read,OriginalAngularAtoms.read,value]

/-- Transfer the measured, per-center angular error into every original
chart. Both covector arguments and every spatial derivative are transported
before summing over the bounded physical overlap. -/
theorem ReachedGaussianPartition.fixed_moment_observer_jets
    (order p N:ℕ) (C:ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hp:0<h)
    (admitted:∀i a,E₀.admitsBand R order par x h i a) (w:{v:ℝ//0<v}) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (small:h^x≤1) (step:{s:ℝ//0<s}) (fine:(step:ℝ)≤Real.sqrt (h^x))
    (count:ℕ) (counted:∀i:↥E₀.labels,(R i.val).packet.count≤count)
    (rate B:ℝ) (positive:0<rate) (nn:0≤B)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀) :
    let d:=Real.sqrt (h^x)
    let δ:{v:ℝ//0<v}:=⟨h^x,Real.rpow_pos_of_pos hp _⟩
    let e:=fun i:↥E₀.labels=>site.chart (owner i.val)
    let V:=fun i:↥E₀.labels=>ball (R i.val).center (E₀.width i.val/2)
    let c:=fun (i:↥E₀.labels) (l:Fin (Fintype.card (E₀.chargedGridIndex R i step)))=>
      physicalLatticeSite (step:ℝ) (((Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l).2.val)
    let prim:=fun i:↥E₀.labels=>E₀.chargedGridPrimary R order p C par band i d step
    let A:=(compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
      (fun l=>(site.closed l).isCompact) site.inside (N+1)).choose
    let universePrice:=(exists_original_physical_gaussian_lattice_mass n rate positive).choose
    (∀i l,∀z∈V i,∀k≤N,(h^x)^k*‖iteratedFDeriv ℝ k (chargedAngularDifference (atoms i l) (prim i l) (e i)) z‖≤
      (((step:ℝ)/d)^n)*B*Real.exp (-rate*‖siteOffset d z (c i l)‖^2)) →
    ∀o:L,let ob:=site.chart o
      let sampled:=fun z=>∑i:↥E₀.labels,∑l,(atoms i l).diagonal (prim i l) ob z
      let grid:=fun z=>∑i:↥E₀.labels,E₀.chargedGridObserverMean R order p C par band i d step ob z
      WeightedJetBound N δ (CenteredGaussianMenu.sourceInterior site o) (sampled-grid)
        ((physicalMaterialOverlap (n:=n) M L:ℝ)*(materialTensorPullbackPrice N A*((count:ℝ)*B*universePrice))) := by
  classical
  intro d δ e V c prim A universePrice pointwise o ob sampled grid
  let obs:=(original_mixed_chart_maximal (site:=site) o)
  let F:=fun (i:↥E₀.labels) (chart:OpenPartialHomeomorph M Model) (z:Model)=>
    ∑l,chargedAngularDifference (atoms i l) (prim i l) chart z
  let native:=fun (i:↥E₀.labels) (z:Model)=>if z∈(e i).target then F i (e i) z else 0
  have own(i:↥E₀.labels):e i∈maximalAtlas IM ∞ M:=original_mixed_chart_maximal (site:=site) _
  have integrable(i:↥E₀.labels)(l)(chart:OpenPartialHomeomorph M Model)(hc:chart∈maximalAtlas IM ∞ M)
      (z:Model)(hz:z∈chart.target):Integrable (fun θ=>(prim i l).chartMean chart θ z) (E₀.gaussian R order i).law₀:=
    E₀.charged_site_angle_integrable R order p C par band hp i (admitted i) step l chart hc z hz
  have symmetric(i:↥E₀.labels)(z u v:Model):native i z u v=native i z v u:=by
    by_cases here:z∈(e i).target
    · simp only [native,if_pos here,F,_root_.sum_apply]
      exact Finset.sum_congr rfl fun l _=>chargedAngularDifference_symmetric (atoms i l) (prim i l)
        (e i) z (integrable i l _ (own i) z here) u v
    · simp only [native,if_neg here,_root_.zero_apply]
  have regular(i:↥E₀.labels):ContDiffOn ℝ ∞ (native i) (e i).target:=by
    have sum:ContDiffOn ℝ ∞ (F i (e i)) (e i).target:=ContDiffOn.sum (s:=Finset.univ) fun l _=>
      E₀.charged_site_quadrature_regular R order p C par band hp i (admitted i) step l (atoms i l) (e i) (own i)
    exact sum.congr fun z hz=>by simp only [native,if_pos hz]
  have outside(i:↥E₀.labels)(chart:OpenPartialHomeomorph M Model)(hc:chart∈maximalAtlas IM ∞ M)
      (z:Model)(hz:z∈chart.target)(off:chart.symm z∉tsupport (E₀.amplitude R i)):F i chart z=0:=
    Finset.sum_eq_zero fun l _=>E₀.charged_site_angle_off R order p C par band hp i step l (atoms i l) chart hc z hz off
  let Xi:=fun i=>materialPatchTensor (e i) (native i) (symmetric i)
  have equiv(i:↥E₀.labels)(z:Model)(hz:z∈ob.target):chartTensorField ob (Xi i).val z=F i ob z:=by
    change chartTensorField ob (materialPatchTensor (e i) (native i) (symmetric i)).val z=F i ob z
    by_cases src:ob.symm z∈(e i).source
    · let g:Model→Model:=(e i:M→Model) ∘ (ob.symm:Model→M)
      have inTarget:g z∈(e i).target:=(e i).map_source src
      rw [materialPatchTensor_observed (e i) ob (own i) obs (native i) (symmetric i) hz src]
      change (native i (g z)).bilinearComp (fderiv ℝ g z) (fderiv ℝ g z)=_
      rw [show native i (g z)=F i (e i) (g z) by simp only [native,if_pos inTarget]]
      ext u v
      change (∑l,chargedAngularDifference (atoms i l) (prim i l) (e i) (g z)) _ _=
        (∑l,chargedAngularDifference (atoms i l) (prim i l) ob z) u v
      simp only [_root_.sum_apply]
      apply Finset.sum_congr rfl
      intro l _
      have moved:=chargedAngularDifference_transition (atoms i l) (prim i l) (e i) ob
        (own i) obs z hz src (integrable i l ob obs z hz) (integrable i l (e i) (own i) _ inTarget)
      exact (congrArg (fun T:ChartForm Model=>T u v) moved).symm
    · have supp:tsupport (E₀.amplitude R i)⊆(e i).source:=by
        rw [((E₀.amplitude_data R).1 i).2.2.1]
        exact (E₀.subordinate i).trans inter_subset_left
      rw [outside i ob obs z hz (fun mem=>src (supp mem))]
      ext u v
      change (if ob.symm z∈(e i).source then forgetScalarForm _ else 0)
        (inverseChartTangent ob z u) (inverseChartTangent ob z v)=0
      simp [src]
  have ownerPrice(i:↥E₀.labels):WeightedJetBound N δ (V i) (native i) ((count:ℝ)*B*universePrice):=by
    have paid:=E₀.fixed_moment_room_jets R order p N C par band hp i (admitted i) step fine count (counted i)
      rate B positive nn (atoms i) (pointwise i)
    refine ⟨paid.1,?_⟩
    intro k hk z hz
    have valid:z∈(e i).target:=(E₀.equation R i).inside (((E₀.buffer i.val).2
      (closedBall_subset_closedBall (half_le_self (E₀.buffer i.val).1.le) (ball_subset_closedBall hz))).1)
    have same:native i=ᶠ[𝓝 z] F i (e i):=Filter.eventually_of_mem ((e i).open_target.mem_nhds valid)
      fun y hy=>by simp only [native,if_pos hy]
    rw [(same.iteratedFDeriv ℝ k).eq_of_nhds]
    exact paid.2 k hk z hz
  have total:=E₀.sum_funded_patch_jets R o w δ bumps small siteSmall N native symmetric regular
    (fun i z hz off=>by simp only [native,outside i (e i) (own i) z hz off,ite_self]) _
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) nn)
      (exists_original_physical_gaussian_lattice_mass n rate positive).choose_spec.1.le) ownerPrice
  refine ⟨total.1,?_⟩
  intro k hk z hz
  have same:(sampled-grid)=ᶠ[𝓝 z] fun y=>∑i:↥E₀.labels,chartTensorField ob (Xi i).val y:=by
    filter_upwards [ob.open_target.mem_nhds (interior_subset hz).1] with y hy
    dsimp only [sampled, grid, Pi.sub_apply]
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [equiv i y hy,←E₀.charged_grid_reindex R order p C par band i d step ob y,←Finset.sum_sub_distrib]
    rfl
  rw [(same.iteratedFDeriv ℝ k).eq_of_nhds]
  exact total.2 k hk z hz

/-- A common original rule may be used at every material site of the same room. -/
theorem ReachedGaussianPartition.charged_grid_component_jets_of_atoms (order p N J Ngrid:ℕ) (fit:N+p+5≤J)
    (C:ℝ) (count:ℕ) (counted:∀i:↥E₀.labels,(R i.val).packet.count≤count)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hh:0<h)
    (rate cap:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate cap)
    (w:{s:ℝ//0<s}) (one:(w:ℝ)≤1) (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (mass joint:ℝ) (mpos:1≤mass) (prices:ℕ→ℝ) (step:{s:ℝ//0<s})
    (leftFee rightFee angular:ℝ) :
    let stages:=E₀.sharedTargets R order C
    let G:=E₀.gaussian R order
    let d:=Real.sqrt (h^x)
    let prim:=fun i=>E₀.chargedGridPrimary R order p C par band i d step
    let gridFee:=physicalFrozenGridPairFee site.atlas ⟨site.window,site.closed,site.inside⟩ p N Ngrid count
      par mass joint rate cap positive prices
    let contFee:=physicalPositivePrimaryPairFee site.atlas ⟨site.window,site.closed,site.inside⟩ p N count
      par mass joint rate cap positive prices
    (((d/(w:ℝ))^(p+1)+((step:ℝ)/d)^Ngrid)*gridFee+angular≤leftFee*h^(9/8:ℝ)) →
    contFee*(d/(w:ℝ))^(p+1)≤rightFee*h^(9/8:ℝ) →
    (∀i:↥E₀.labels,(G i).law₀.real univ≤mass) →
    (∀i:↥E₀.labels,∀a,((R i.val).packet.density a:ℝ)≤mass) →
    (∀i:↥E₀.labels,∀K⊆(R i.val).packet.window,(R i.val).packet.JointCoefficientPrice J w K joint) →
    (∀i:↥E₀.labels,∀j≤p,∀a,WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (stages j).densityRead R E₀ order j C i a z) (prices j)) →
    (∀i:↥E₀.labels,∀a,E₀.admitsBand R order par x h i a) → d≤w → (step:ℝ)≤d →
    (∀ (i:↥E₀.labels) a (z:(E₀.equation R i).domain),(1/2:ℝ)≤
      ∑j:Fin (p+1),d^j.val*(stages j.val).intensities R E₀ j.val C i z ((G i).labels z a).1 ((G i).labels z a).2) →
    ∀atoms:∀i:↥E₀.labels,OriginalAngularAtoms (G i).law₀,
      (∀o:L,let ob:=site.chart o
        let sampled:=fun z=>∑i:↥E₀.labels,∑l,(atoms i).diagonal (prim i l) ob z
        let grid:=fun z=>∑i:↥E₀.labels,E₀.chargedGridObserverMean R order p C par band i d step ob z
        ∀z∈site.obs o,∀k≤N,(h^x)^k*‖iteratedFDeriv ℝ k (sampled-grid) z‖≤angular) →
      ∀o:L,let ob:=site.chart o
      let physical:=fun z=>∑i:↥E₀.labels,chartTensorField ob (E₀.integratedRoomTensor R order p C par band i d).val z
      let sampled:=fun z=>∑i:↥E₀.labels,∑l,(atoms i).diagonal (prim i l) ob z
      let leading:=chartTensorField ob site.demand.val-chartTensorField ob
        (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p C d).field)
      ∀z∈site.obs o,z∈CenteredGaussianMenu.sourceInterior site o→∀k≤N,∀u v:Model,
        Nonempty (QuarticComponentJet (fun y=>(physical y-sampled y) u v) z k (h^x)
          ((leftFee*h^(9/8:ℝ))*(‖u‖*‖v‖))) ∧
        Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k (h^x)
          ((rightFee*h^(9/8:ℝ))*(‖u‖*‖v‖))) := by
  intro stages G d prim gridFee contFee leftCap rightCap lawMass sheetMass gaussian weights
    admitted within mesh floor atoms angle
  exact E₀.charged_grid_component_jets_of_site_atoms R order p N J Ngrid fit C count counted cut par
    band hh rate cap positive early w one bumps siteSmall mass joint mpos prices step leftFee rightFee
    angular leftCap rightCap lawMass sheetMass gaussian weights admitted within mesh floor
    (fun i _ => atoms i) angle


/-- Choose a single positive angular rule at a prescribed tolerance and consume it in both components. -/
theorem ReachedGaussianPartition.charged_grid_component_jets (order p N J Ngrid:ℕ) (fit:N+p+5≤J)
    (C:ℝ) (count:ℕ) (counted:∀i:↥E₀.labels,(R i.val).packet.count≤count)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hh:0<h)
    (rate cap:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate cap)
    (w:{s:ℝ//0<s}) (one:(w:ℝ)≤1) (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (mass joint:ℝ) (mpos:1≤mass) (prices:ℕ→ℝ) (step:{s:ℝ//0<s})
    (leftFee rightFee angular:ℝ) (apos:0<angular) :
    let stages:=E₀.sharedTargets R order C
    let G:=E₀.gaussian R order
    let d:=Real.sqrt (h^x)
    let prim:=fun i=>E₀.chargedGridPrimary R order p C par band i d step
    let gridFee:=physicalFrozenGridPairFee site.atlas ⟨site.window,site.closed,site.inside⟩ p N Ngrid count
      par mass joint rate cap positive prices
    let contFee:=physicalPositivePrimaryPairFee site.atlas ⟨site.window,site.closed,site.inside⟩ p N count
      par mass joint rate cap positive prices
    (((d/(w:ℝ))^(p+1)+((step:ℝ)/d)^Ngrid)*gridFee+angular≤leftFee*h^(9/8:ℝ)) →
    contFee*(d/(w:ℝ))^(p+1)≤rightFee*h^(9/8:ℝ) →
    (∀i:↥E₀.labels,(G i).law₀.real univ≤mass) →
    (∀i:↥E₀.labels,∀a,((R i.val).packet.density a:ℝ)≤mass) →
    (∀i:↥E₀.labels,∀K⊆(R i.val).packet.window,(R i.val).packet.JointCoefficientPrice J w K joint) →
    (∀i:↥E₀.labels,∀j≤p,∀a,WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (stages j).densityRead R E₀ order j C i a z) (prices j)) →
    (∀i:↥E₀.labels,∀a,E₀.admitsBand R order par x h i a) → d≤w → (step:ℝ)≤d →
    (∀ (i:↥E₀.labels) a (z:(E₀.equation R i).domain),(1/2:ℝ)≤
      ∑j:Fin (p+1),d^j.val*(stages j.val).intensities R E₀ j.val C i z ((G i).labels z a).1 ((G i).labels z a).2) →
    ∃atoms:∀i:↥E₀.labels,OriginalAngularAtoms (G i).law₀,
      (∀i,(∀j,0<Real.sqrt ((atoms i).weight j)) ∧
        (∑j,(Real.sqrt ((atoms i).weight j))^2=(G i).law₀.real univ)) ∧
      ∀o:L,let ob:=site.chart o
      let physical:=fun z=>∑i:↥E₀.labels,chartTensorField ob (E₀.integratedRoomTensor R order p C par band i d).val z
      let sampled:=fun z=>∑i:↥E₀.labels,∑l,(atoms i).diagonal (prim i l) ob z
      let leading:=chartTensorField ob site.demand.val-chartTensorField ob
        (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p C d).field)
      ∀z∈site.obs o,z∈CenteredGaussianMenu.sourceInterior site o→∀k≤N,∀u v:Model,
        Nonempty (QuarticComponentJet (fun y=>(physical y-sampled y) u v) z k (h^x)
          ((leftFee*h^(9/8:ℝ))*(‖u‖*‖v‖))) ∧
        Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k (h^x)
          ((rightFee*h^(9/8:ℝ))*(‖u‖*‖v‖))) := by
  classical
  intro stages G d prim gridFee contFee leftCap rightCap lawMass sheetMass gaussian weights
    admitted within mesh floor
  obtain ⟨atoms,weightsPositive,angularPaid⟩:=
    E₀.charged_grid_angular_selection R order p N C par band hh step angular apos admitted floor
  refine ⟨atoms,weightsPositive,?_⟩
  exact E₀.charged_grid_component_jets_of_atoms R order p N J Ngrid fit C count counted cut
    par band hh rate cap positive early w one bumps siteSmall mass joint mpos prices step leftFee rightFee angular
    leftCap rightCap lawMass sheetMass gaussian weights admitted within mesh floor atoms
    (fun o z hz k hk=>((angularPaid o).2 z hz k hk).le)

/-- Evaluate the actual phase table after removing only its constant character. Both real
coefficients retain their original values at every nonzero integer row. -/
private def originalNonconstantTable {T:Type*} [AddCommGroup T]
    (f:(T→₀ℝ)×(T→₀ℝ)) : (T→₀ℝ)×(T→₀ℝ) :=
  f-(Finsupp.single 0 (f.1 0),Finsupp.single 0 (f.2 0))

private theorem originalNonconstantTable_realize {T:Type*} [AddCommGroup T] (θ:T→+ℝ)
    (f:(T→₀ℝ)×(T→₀ℝ)) :
    trigRealize θ (originalNonconstantTable f)=trigRealize θ f-formalTrigMean f := by
  rw [originalNonconstantTable,map_sub]
  simp [formalTrigMean,trigRealize,LinearMap.coprod_apply,Finsupp.linearCombination_single]

/-- The remainder in the true phase of the registered packet is exactly the realized
nonconstant part of its own forcing table. This function identity includes all double
phases and all cross terms and is valid before taking spatial derivatives. -/
theorem originalLatticeWeight_phase_remainder {I₁:Type*} [Fintype I₁]
    {Θ:I₁→Type*} [∀i,MeasurableSpace (Θ i)] {μ:∀i,Measure (Θ i)} {points:I₁→ℕ}
    (atoms:∀i,OriginalAngularAtoms (μ i))
    (prim:∀i,Fin (points i)→GlobalSamplingPrimary (Θ i) n M)
    (waves:(Σi:I₁,Fin (points i) × Fin (atoms i).count)→ℝ)
    (site₀:MixedPhysicalSite (ℕ⊕ℕ) L n M) (phase:(ℕ⊕ℕ)→M→ℝ) (wavelength:(ℕ⊕ℕ)→ℝ)
    (o:L) (u v:Model) :
    let site₁:=site₀.withMaterialPhases phase wavelength
    let ob:=site₁.chart o
    let weight:=originalLatticeWeight atoms prim waves
    let live:MixedPhysicalWeight (ℕ⊕ℕ) n M:=⟨weight,sampledPrimaryLabel⟩
    let lift:=live.carriers (site₁.phase o) (site₁.wavelength o)
    let table:=site₁.forcing live live live 0 o u v
    ∃osc:Model→(((ℕ⊕ℕ)→₀ℤ)→₀ℝ)×(((ℕ⊕ℕ)→₀ℤ)→₀ℝ),
      (∀z,(osc z).1 0=0 ∧ (osc z).2 0=0 ∧ ∀g,g≠0→
        (osc z).1 g=(table z).1 g ∧ (osc z).2 g=(table z).2 g) ∧
      (fun z=>quarticPacketComponent ob u v site₁.demand.val z-
        quarticPacketComponent ob u v (inducedMetric (I:=IM) weight.field) z-
        (mixedChartLift site₁ live live live (0:Fin 2).castSucc).formalMean o ob u v z)=
        fun z=>trigRealize (lift.angle z) (osc z) := by
  classical
  intro site₁ ob weight live lift table
  refine ⟨fun z=>originalNonconstantTable (table z),?_,?_⟩
  · intro z
    refine ⟨by simp [originalNonconstantTable],by simp [originalNonconstantTable],?_⟩
    intro g nonzero
    simp [originalNonconstantTable,nonzero]
  · funext z
    let gram:=physicalGramCoefficients lift lift ob z u v
    have neg:table z= -gram:=rfl
    have metric:quarticPacketComponent ob u v (inducedMetric (I:=IM) weight.field) z=
        trigRealize (lift.angle z) gram:=by
      rw [selfFourierGram_metric (WeightCarrierTable.integer weight sampledPrimaryLabel (site₁.phase o) (site₁.wavelength o)),
        selfFourierGram_eq]
      exact (physicalGramCoefficients_realize lift lift ob z u v rfl).symm
    have mean:(mixedChartLift site₁ live live live (0:Fin 2).castSucc).formalMean o ob u v z=
        quarticPacketComponent ob u v site₁.demand.val z-formalTrigMean gram:=rfl
    rw [metric,mean,originalNonconstantTable_realize,neg,map_neg]
    change quarticPacketComponent ob u v site₁.demand.val z-trigRealize (lift.angle z) gram-
      (quarticPacketComponent ob u v site₁.demand.val z-gram.1 0)=
      -(trigRealize (lift.angle z) gram)-(-(gram.1 0))
    ring

/-- The off-zero Fourier table still uses the same spatially chosen angular nodes and both positions. -/
theorem originalSiteLatticeWeight_phase_remainder {I₁:Type*} [Fintype I₁]
    {Θ:I₁→Type*} [∀i,MeasurableSpace (Θ i)] {μ:∀i,Measure (Θ i)} {points:I₁→ℕ}
    (atoms:∀i,Fin (points i)→OriginalAngularAtoms (μ i))
    (prim:∀i,Fin (points i)→GlobalSamplingPrimary (Θ i) n M)
    (waves:(Σj:(Σi:I₁,Fin (points i)),Fin (atoms j.1 j.2).count)→ℝ)
    (site₀:MixedPhysicalSite (ℕ⊕ℕ) L n M) (phase:(ℕ⊕ℕ)→M→ℝ) (wavelength:(ℕ⊕ℕ)→ℝ)
    (o:L) (u v:Model) :
    let site₁:=site₀.withMaterialPhases phase wavelength
    let ob:=site₁.chart o
    let weight:=originalSiteLatticeWeight atoms prim waves
    let live:MixedPhysicalWeight (ℕ⊕ℕ) n M:=⟨weight,sampledPrimaryLabel⟩
    let lift:=live.carriers (site₁.phase o) (site₁.wavelength o)
    let table:=site₁.forcing live live live 0 o u v
    ∃osc:Model→(((ℕ⊕ℕ)→₀ℤ)→₀ℝ)×(((ℕ⊕ℕ)→₀ℤ)→₀ℝ),
      (∀z,(osc z).1 0=0 ∧ (osc z).2 0=0 ∧ ∀g,g≠0→
        (osc z).1 g=(table z).1 g ∧ (osc z).2 g=(table z).2 g) ∧
      (fun z=>quarticPacketComponent ob u v site₁.demand.val z-
        quarticPacketComponent ob u v (inducedMetric (I:=IM) weight.field) z-
        (mixedChartLift site₁ live live live (0:Fin 2).castSucc).formalMean o ob u v z)=
        fun z=>trigRealize (lift.angle z) (osc z) := by
  exact originalLatticeWeight_phase_remainder (I₁:=Σi:I₁,Fin (points i)) (Θ:=fun j=>Θ j.1)
    (μ:=fun j=>μ j.1) (points:=fun _=>1)
    (fun j=>atoms j.1 j.2) (fun j _=>prim j.1 j.2) (fun a=>waves ⟨a.1,a.2.2⟩)
    site₀ phase wavelength o u v


theorem ReachedGaussianPartition.grid_mean_prices_of_components (order p N grade:ℕ)
    (C:ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (band:site.exponent=blockExponent stage ∨ site.exponent=blockExponent stage+2*par.β)
    (raw:NativeGridSeedCosts) (sampled:L→Model→ChartForm Model) (leftFee rightFee:ℝ)
    (enough:grade≤N) (budget:leftFee+rightFee≤(raw.meanError 0:ℝ))
    (obs:∀o:L,site.obs o⊆CenteredGaussianMenu.sourceInterior site o) :
    let d:=Real.sqrt site.δ
    let means:=fun j:Fin (p+1)=>materialScaledMean (d^j.val)
      (finiteNormalMean Finset.univ (E₀.triangleFields R order p C j))
    let continuum:=fun (o:L) (z:Model)=>∑i:↥E₀.labels,
      chartTensorField (site.chart o) (E₀.integratedRoomTensor R order p C par band i d).val z
    (∀o:L,let e:=site.chart o
      let leading:=chartTensorField e site.demand.val-chartTensorField e
        (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p C d).field)
      ∀z∈site.obs o,z∈CenteredGaussianMenu.sourceInterior site o→∀k≤N,∀u v:Model,
        Nonempty (QuarticComponentJet (fun y=>(continuum o y-sampled o y) u v) z k site.δ
          ((leftFee*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖))) ∧
        Nonempty (QuarticComponentJet (fun y=>(leading y-continuum o y) u v) z k site.δ
          ((rightFee*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖)))) →
    ∀o z,z∈site.obs o→∀k≤grade,∀u v:Model,∃left right:ℝ,
      left+right≤((raw.meanError 0:ℝ)*site.amplitude^(1+1/8:ℝ))*(‖u‖*‖v‖) ∧
      Nonempty (QuarticComponentJet (fun y=>continuum o y u v-sampled o y u v) z k site.δ left) ∧
      Nonempty (QuarticComponentJet (fun y=>quarticPacketComponent (site.chart o) u v site.demand.val y-
        quarticPacketComponent (site.chart o) u v
          (linearStrain (I:=IM) site.slope site.G (finiteNormalMean Finset.univ means).field) y-
        continuum o y u v) z k site.δ right) := by
  intro d means continuum components o z hz k hk u v
  obtain ⟨first,⟨second⟩⟩:=components o z hz (obs o hz) k (hk.trans enough) u v
  let e:=site.chart o
  let size:=‖u‖*‖v‖
  let hpow:=site.amplitude^(9/8:ℝ)
  refine ⟨leftFee*hpow*size,rightFee*hpow*size,?_,?_,?_⟩
  · change leftFee*hpow*size+rightFee*hpow*size≤
      ((raw.meanError 0:ℝ)*site.amplitude^(1+1/8:ℝ))*size
    rw [show (1+1/8:ℝ)=9/8 by norm_num,←add_mul,←add_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right budget
      (Real.rpow_nonneg site.positive.le _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  · simpa only [_root_.sub_apply] using first
  · let supplied:=fun y=>quarticPacketComponent e u v site.demand.val y-
      quarticPacketComponent e u v (linearStrain (I:=IM) site.slope site.G
        (finiteNormalMean Finset.univ means).field) y-continuum o y u v
    let expected:=fun y=>(chartTensorField e site.demand.val y-chartTensorField e
      (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p C d).field) y-continuum o y) u v
    have target:z∈e.target:=(interior_subset (obs o hz)).1
    let V:=second.window∩e.target
    have vo:IsOpen V:=second.isOpen.inter e.open_target
    have here:z∈V:=⟨second.mem,target⟩
    have same:EqOn supplied expected V:=by
      intro y hy
      have strain:=mixed_divided_strain_observer site (E₀.triangleMean R order p C d) e
        (original_mixed_chart_maximal (site:=site) o) hy.2
      have val:=congrArg (fun A:ChartForm Model=>A u v) strain
      change quarticPacketComponent e u v (linearStrain (I:=IM) site.slope site.G
        (finiteNormalMean Finset.univ means).field) y=_ at val
      simp only [expected, supplied, _root_.sub_apply]
      exact congrArg (fun b:ℝ=>quarticPacketComponent e u v site.demand.val y-b-continuum o y u v) val
    change Nonempty (QuarticComponentJet supplied z k site.δ _)
    refine ⟨⟨V,vo,here,?_,?_⟩⟩
    · exact (second.reg.mono (show V⊆second.window from inter_subset_left)).congr_of_mem (fun _ hy=>same hy) here
    · rw [same.iteratedFDerivWithin (𝕜:=ℝ) k here]
      exact second.restrict_bound vo here

end ReachedPhysicalCoefficients

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
