import CriticalEmbedding.Coefficients.NativeBandGaussianPlans

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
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
  _root_.CriticalEmbedding.Installation.NativeAccelerationJets
  _root_.CriticalEmbedding.Installation.DonorGramJets
  _root_.CriticalEmbedding.NewBatch01 _root_.CriticalEmbedding.NewBatch06
  _root_.CriticalEmbedding.NewBatch09
  _root_.CriticalEmbedding.SignedPencils.P04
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

section SpatialJetReading

open _root_.CriticalEmbedding.Endpoint GaussianPrimary CriticalEmbedding.Convergence MeasureTheory Metric

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

variable {Ω : Type*} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [FiniteDimensional ℝ Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] {Kθ:Set Ω}
local notation "PacketSpace" => ((Ω×(ℝ×Model))×Model)

private def spatialJetInclusion : Model→L[ℝ]PacketSpace :=
  ((0:Model→L[ℝ]Ω).prod ((0:Model→L[ℝ]ℝ).prod (ContinuousLinearMap.id ℝ Model))).prod 0

private def spatialJetProjection (r:ℕ) :
    (PacketSpace [×r]→L[ℝ] ℝ) →L[ℝ] (Model [×r]→L[ℝ] ℝ) :=
  ContinuousMultilinearMap.compContinuousLinearMapL (fun _:Fin r=>spatialJetInclusion (n:=n) (Ω:=Ω))

private theorem spatialJetProjection_norm (r:ℕ) : ‖spatialJetProjection (n:=n) (Ω:=Ω) r‖≤1 := by
  let L:=spatialJetInclusion (n:=n) (Ω:=Ω)
  have nL:‖L‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖(((0:Ω),((0:ℝ),x)),(0:Model))‖≤1*‖x‖
    simp [Prod.norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro jet
  apply (jet.norm_compContinuousLinearMap_le (fun _:Fin r=>L)).trans
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,one_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) nL)

def packetCenterJet (r:ℕ) (F:PacketSpace→ℝ) : PacketSpace→Model [×r]→L[ℝ] ℝ :=
  (spatialJetProjection r) ∘ iteratedFDeriv ℝ r F

theorem packetCenterJet_smooth (r:ℕ) {F:PacketSpace→ℝ} (smooth:ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (packetCenterJet r F) :=
  (spatialJetProjection (n:=n) (Ω:=Ω) r).contDiff.comp (smooth.iteratedFDeriv_right (m:=∞) (i:=r) (by simp))

theorem packetCenterJet_mixed_bound (r k:ℕ) (F:PacketSpace→ℝ) (smooth:ContDiff ℝ ∞ F) (x:PacketSpace) :
    ‖iteratedFDeriv ℝ k (packetCenterJet r F) x‖ ≤ ‖iteratedFDeriv ℝ (r+k) F x‖ := by
  let P:=spatialJetProjection (n:=n) (Ω:=Ω) r
  have sf:=smooth.iteratedFDeriv_right (m:=∞) (i:=r) (by simp)
  change ‖iteratedFDeriv ℝ k (P ∘ iteratedFDeriv ℝ r F) x‖≤_
  rw [P.iteratedFDeriv_comp_left sf.contDiffAt (by simp : (k:ℕ∞ω)≤(∞:ℕ∞ω))]
  apply (P.norm_compContinuousMultilinearMap_le _).trans
  rw [spatial_nested_derivative_norm]
  exact mul_le_of_le_one_left (norm_nonneg _) (spatialJetProjection_norm _)

private def frozenOffsetInclusion : Model→L[ℝ]PacketSpace :=
  ContinuousLinearMap.inr ℝ (Ω×(ℝ×Model)) Model

private def frozenOffsetProjection (r:ℕ) :
    (PacketSpace [×r]→L[ℝ] ℝ) →L[ℝ] (Model [×r]→L[ℝ] ℝ) :=
  ContinuousMultilinearMap.compContinuousLinearMapL (fun _:Fin r=>frozenOffsetInclusion (n:=n) (Ω:=Ω))

private theorem frozenOffsetProjection_norm (r:ℕ) : ‖frozenOffsetProjection (n:=n) (Ω:=Ω) r‖≤1 := by
  let L:=frozenOffsetInclusion (n:=n) (Ω:=Ω)
  have nL:‖L‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖((0:Ω×(ℝ×Model)),x)‖≤1*‖x‖
    simp [Prod.norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro jet
  apply (jet.norm_compContinuousLinearMap_le (fun _:Fin r=>L)).trans
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,one_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) nL)

def packetFrozenJet (r:ℕ) (F:PacketSpace→ℝ) : PacketSpace→Model [×r]→L[ℝ] ℝ :=
  (frozenOffsetProjection r) ∘ iteratedFDeriv ℝ r F

theorem packetFrozenJet_smooth (r:ℕ) {F:PacketSpace→ℝ} (smooth:ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (packetFrozenJet r F) :=
  (frozenOffsetProjection (n:=n) (Ω:=Ω) r).contDiff.comp (smooth.iteratedFDeriv_right (m:=∞) (i:=r) (by simp))

private theorem packetFrozenJet_mixed_bound (r k:ℕ) (F:PacketSpace→ℝ) (smooth:ContDiff ℝ ∞ F) (x:PacketSpace) :
    ‖iteratedFDeriv ℝ k (packetFrozenJet r F) x‖ ≤ ‖iteratedFDeriv ℝ (r+k) F x‖ := by
  let P:=frozenOffsetProjection (n:=n) (Ω:=Ω) r
  have sf:=smooth.iteratedFDeriv_right (m:=∞) (i:=r) (by simp)
  change ‖iteratedFDeriv ℝ k (P ∘ iteratedFDeriv ℝ r F) x‖≤_
  rw [P.iteratedFDeriv_comp_left sf.contDiffAt (by simp : (k:ℕ∞ω)≤(∞:ℕ∞ω))]
  apply (P.norm_compContinuousMultilinearMap_le _).trans
  rw [spatial_nested_derivative_norm]
  exact mul_le_of_le_one_left (norm_nonneg _) (frozenOffsetProjection_norm _)

private theorem packetFrozenJet_read (k:ℕ) (F:PacketSpace→ℝ) (reg:ContDiff ℝ ∞ F)
    (p:Ω×(ℝ×Model)) (y:Model) :
    iteratedFDeriv ℝ k (fun v:Model=>F (p,v)) y=packetFrozenJet k F (p,y) := by
  let L:=frozenOffsetInclusion (n:=n) (Ω:=Ω)
  have add_inr (v:Model): (p,(0:Model))+L v=(p,v):=by simp [L,frozenOffsetInclusion]
  change _=(iteratedFDeriv ℝ k F (p,y)).compContinuousLinearMap (fun _=>L)
  simpa only [add_inr] using material_affine_slice_jet F reg (p,0) L y k

/-- The offset derivative at a named physical center is taken before the
width is varied along the translated material segment. -/
def frozenSlotTrack (μ:Measure ↥Kθ) (F:PacketSpace→ℝ) (k:ℕ) (z y:Model) (s:ℝ) :
    Model [×k]→L[ℝ] ℝ :=
  ∫ θ:Kθ, packetFrozenJet k F ((θ.val,(s,z-s•y)),y) ∂μ

theorem frozenSlotTrack_eq (μ:Measure ↥Kθ) [IsFiniteMeasure μ] (compact:IsCompact Kθ)
    (F:PacketSpace→ℝ) (reg:ContDiff ℝ ∞ F) (k:ℕ) (z y:Model) (s:ℝ) :
    frozenSlotTrack μ F k z y s =
      iteratedFDeriv ℝ k (fun u:Model=>∫θ:Kθ,F ((θ.val,(s,z-s•y)),u) ∂μ) y := by
  letI : CompactSpace ↥Kθ:=isCompact_iff_compactSpace.mp compact
  let key:=fun θ:↥Kθ=>(θ.val,(s,z-s•y))
  let obs : NativeMeanObservation ↥Kθ Model ℝ k :=
    { domain:=univ,openDomain:=isOpen_univ,window:=∅,compact:=isCompact_empty,inside:=empty_subset _
      field:=fun θ u=>F (key θ,u)
      regular:=fun θ=>(reg.comp (contDiff_const.prodMk contDiff_id)).contDiffOn
      joint:=by
        intro j _
        let get:=fun w:Model×↥Kθ=>(key w.2,w.1)
        have cg:Continuous get:=by dsimp [get,key]; fun_prop
        apply (((packetFrozenJet_smooth j reg).continuous.comp cg).continuousOn).congr
        intro w _
        exact packetFrozenJet_read j F reg (key w.2) w.1 }
  have h := obs.mean_jet μ k (Nat.le_succ k) (mem_univ y)
  have hm : obs.mean μ = fun u => ∫ θ : Kθ, F ((θ.val, (s, z - s • y)), u) ∂μ := rfl
  rw [hm] at h
  simpa only [frozenSlotTrack,NativeMeanObservation.jet,obs,key,packetFrozenJet_read _ _ reg] using h.symm

private theorem frozen_material_segment {Z:Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {K:Set Z} (convex:Convex ℝ K) {z y:Z} {d s:ℝ} (pos:0<d)
    (hz:z∈K) (hc:z-d•y∈K) (hs:s∈Icc (0:ℝ) d) : z-s•y∈K := by
  let b:=s/d
  have hb:0≤b:=div_nonneg hs.1 pos.le
  have h₁:b≤1:=(div_le_one pos).mpr hs.2
  have mul:b*d=s:=div_mul_cancel₀ s pos.ne'
  have eqn:(1-b)•z+b•(z-d•y)=z-s•y:=by
    rw [sub_smul,one_smul,smul_sub,smul_smul,mul]
    abel
  exact eqn ▸ convex hz hc (sub_nonneg.mpr h₁) hb (sub_add_cancel 1 b)

/-- The cutoff and the full packet differ on the same frozen offset
slots, including all native tangent directions at the fixed site. -/
private theorem frozenSlotTrack_cut_difference (μ:Measure ↥Kθ) [IsFiniteMeasure μ] (compact:IsCompact Kθ)
    (F H:PacketSpace→ℝ) (sf:ContDiff ℝ ∞ F) (sh:ContDiff ℝ ∞ H)
    (k:ℕ) (z y:Model) (d bound:ℝ)
    (price:∀θ∈Kθ,‖iteratedFDeriv ℝ k (F-H) ((θ,(d,z-d•y)),y)‖≤bound) :
    ‖frozenSlotTrack μ F k z y d-frozenSlotTrack μ H k z y d‖≤bound*μ.real univ := by
  letI : CompactSpace ↥Kθ:=isCompact_iff_compactSpace.mp compact
  let read:=fun θ:↥Kθ=>((θ.val,(d,z-d•y)),y)
  have cr:Continuous read:=by dsimp [read]; fun_prop
  have c₁:=((packetFrozenJet_smooth k sf).continuous.comp cr).integrable_of_hasCompactSupport
    (μ:=μ) (isClosed_tsupport _).isCompact
  have c₂:=((packetFrozenJet_smooth k sh).continuous.comp cr).integrable_of_hasCompactSupport
    (μ:=μ) (isClosed_tsupport _).isCompact
  unfold frozenSlotTrack
  change ‖∫ θ:Kθ, (packetFrozenJet k F ∘ read) θ ∂μ - ∫ θ:Kθ, (packetFrozenJet k H ∘ read) θ ∂μ‖ ≤ _
  rw [←integral_sub c₁ c₂]
  apply norm_integral_le_of_norm_le_const (ae_of_all _ ?_)
  intro θ
  let «π»:=frozenOffsetProjection (Ω:=Ω) (n:=n) k
  change ‖«π» _-«π» _‖≤bound
  rw [←map_sub,←iteratedFDeriv_sub_apply (sf.contDiffAt.of_le (by simp)) (sh.contDiffAt.of_le (by simp))]
  exact ((«π».le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (frozenOffsetProjection_norm _))).trans
    (price θ.val θ.property)


private theorem packetCenterJet_read (r:ℕ) (F:PacketSpace→ℝ) (smooth:ContDiff ℝ ∞ F)
    (θ:Ω) (s:ℝ) (z y:Model) :
    iteratedFDeriv ℝ r (fun u:Model=>F ((θ,(s,u-s•y)),y)) z=
      packetCenterJet r F ((θ,(s,z-s•y)),y) := by
  let L:=spatialJetInclusion (n:=n) (Ω:=Ω)
  let base:PacketSpace:=((θ,(s,-(s•y))),y)
  have shift (u:Model) : base+L u=((θ,(s,u-s•y)),y) := by
    change ((θ+0,(s+0,-(s•y)+u)),y+0)=_
    rw [add_zero,add_zero,add_zero,show -(s•y)+u=u-s•y by abel]
  change _=(iteratedFDeriv ℝ r F ((θ,(s,z-s•y)),y)).compContinuousLinearMap (fun _=>L)
  simpa only [shift] using material_affine_slice_jet F smooth base L z r

/-- Reading the spatial derivative of the angular integral keeps the
original law and every tangent direction of the native coordinate. -/
theorem angular_packetCenterJet (μ:Measure ↥Kθ) [IsFiniteMeasure μ] (compact:IsCompact Kθ)
    (r:ℕ) (F:PacketSpace→ℝ) (smooth:ContDiff ℝ ∞ F) (s:ℝ) (y z:Model) :
    iteratedFDeriv ℝ r (fun x:Model=>∫θ:Kθ,F ((θ.val,(s,x-s•y)),y) ∂μ) z=
      ∫θ:Kθ,packetCenterJet r F ((θ.val,(s,z-s•y)),y) ∂μ := by
  letI : CompactSpace ↥Kθ:=isCompact_iff_compactSpace.mp compact
  let obs : NativeMeanObservation ↥Kθ Model ℝ r :=
    { domain:=univ,openDomain:=isOpen_univ,window:=∅,compact:=isCompact_empty,inside:=empty_subset _
      field:=fun θ x=>F ((θ.val,(s,x-s•y)),y)
      regular:=fun θ=>(smooth.comp (show ContDiff ℝ ∞ (fun x:Model=>((θ.val,(s,x-s•y)),y)) by fun_prop)).contDiffOn
      joint:=by
        intro k _
        let get:=fun x:Model×↥Kθ=>((x.2.val,(s,x.1-s•y)),y)
        have cg : Continuous get:=by dsimp [get]; fun_prop
        apply (((packetCenterJet_smooth k smooth).continuous.comp cg).continuousOn).congr
        intro x _
        exact packetCenterJet_read k F smooth x.2.val s x.1 y }
  have h := obs.mean_jet μ r (Nat.le_succ r) (mem_univ z)
  have hm : obs.mean μ = fun x => ∫ θ : Kθ, F ((θ.val, (s, x - s • y)), y) ∂μ := rfl
  rw [hm] at h
  simpa only [NativeMeanObservation.jet,obs,packetCenterJet_read _ _ smooth] using h

private theorem spatialJet_cut_difference (k:ℕ) (F H:PacketSpace→ℝ) (sf:ContDiff ℝ ∞ F)
    (sh:ContDiff ℝ ∞ H) (x:PacketSpace) :
    ‖packetCenterJet k F x-packetCenterJet k H x‖≤‖iteratedFDeriv ℝ k (F-H) x‖ := by
  let «π» := spatialJetProjection (n:=n) (Ω:=Ω) k
  rw [iteratedFDeriv_sub_apply (sf.contDiffAt.of_le (by simp)) (sh.contDiffAt.of_le (by simp))]
  change ‖«π» _-«π» _‖≤_
  rw [←map_sub]
  exact («π».le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (spatialJetProjection_norm (n:=n) (Ω:=Ω) k))


variable {L I : Type*} [Fintype I] [Fintype L] {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {index : L}
  {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] {h : ℕ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {σ : ℝ} {N : NormalMeanChart S h F (site.chart index) σ}
  {A : (z : N.domain) → PhysicalMeanCover N z.val z.property Kθ}
  (G : SpatialGaussianFamily (site:=site) (i:=index) A I) {t : MeanIntensityField A}

/-- All native spatial directions of the angular integral, using the
material center translated by the same offset at each width. -/
def movingSlotSpatialJet (a:I) (E₁:G.Coefficients a t) (slot:(Model×Model)⊕Option Model)
    (k:ℕ) (z y:Model) (d:ℝ) : Model [×k]→L[ℝ] ℝ :=
  iteratedFDeriv ℝ k (fun x=>movingAngularSlot G a E₁ slot x y d) z

def movingCutSlotSpatialJet (a:I) (E₁:G.Coefficients a t) (slot:(Model×Model)⊕Option Model)
    (k:ℕ) (d ρ:ℝ) (z y:Model) : Model [×k]→L[ℝ] ℝ :=
  iteratedFDeriv ℝ k (fun x=>movingCutAngularSlot G a E₁ slot d ρ x y) z


/-- The physical cutoff support fixes a single offset bound for all derivative
orders and all intensities attached to this label. -/
private def materialCutoffNorms (a:I) : Set ℝ :=
  insert 1 ((fun y:Model=>‖y‖) '' tsupport (G.menu a).cutoff)

private theorem materialCutoffNorms_bounded (a:I) : BddAbove (materialCutoffNorms G a) := by
  obtain ⟨b,hb⟩:=(G.menu a).compactCutoff.exists_bound_of_continuousOn (f:=id) continuous_id.continuousOn
  refine ⟨max 1 b,?_⟩
  rintro v (hv|⟨y,hy,rfl⟩)
  · rw [hv]
    exact le_max_left _ _
  · exact (hb y hy).trans (le_max_right _ _)

noncomputable def materialCutoffBound (a:I) : ℝ := sSup (materialCutoffNorms G a)

theorem materialCutoffBound_one (a:I) : 1 ≤ materialCutoffBound G a :=
  le_csSup (materialCutoffNorms_bounded G a) ((Or.inl rfl))

theorem materialCutoffBound_support (a:I) (y:Model) (hy:y∈tsupport (G.menu a).cutoff) :
    ‖y‖≤materialCutoffBound G a :=
  le_csSup (materialCutoffNorms_bounded G a) (Or.inr ⟨y,hy,rfl⟩)

theorem materialCutoffBound_le (a:I) {b:ℝ} (one:1≤b)
    (upper:∀y∈tsupport (G.menu a).cutoff,‖y‖≤b) : materialCutoffBound G a≤b := by
  apply csSup_le (show (materialCutoffNorms G a).Nonempty from ⟨1,(Or.inl rfl)⟩)
  rintro v (hv|⟨y,hy,rfl⟩)
  · rcases hv with rfl
    exact one
  · exact upper y hy

/-- A width interval on which the original signed mark is paid. The
last condition uses the actual radius and the occupied cutoff. -/
structure MaterialWidthSlab (a:I) (row:G.Coefficients a t) (c:Model) (r ν cap:ℝ) : Prop where
  positive : 0<cap
  one : cap≤1
  buffer : ∀d, |d|≤cap→∀z∈closedBall c r,(d,z)∈row.buffer
  damping : ∀θ∈Kθ,∀d,|d|≤cap→∀z∈closedBall c r,∀y:Model,
    (row.floor.choose/2)*‖y‖^2≤(row.raw (θ,(d,z))).damping y y
  track : ∀d∈Ioc (0:ℝ) cap,∀z∈closedBall c (r/2),∀y:Model,‖d^ν • y‖≤materialCutoffBound G a→
    ∀s∈Icc (0:ℝ) d,z-s•y∈closedBall c r

theorem exists_material_width_slab (ν:ℝ) (small:ν<1) (a:I) (row:G.Coefficients a t)
    (c:Model) {r:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain) :
    ∃cap,MaterialWidthSlab G a row c r ν cap := by
  obtain ⟨base,hb,one,buffer,damping⟩:=positive_original_material_tube G a row _ (isCompact_closedBall _ _) inside
  obtain ⟨v,hv,_,track⟩:=positive_power_offset_collar c hr
    (zero_lt_one.trans_le (materialCutoffBound_one G a)) ν small
  exact ⟨min base v,lt_min hb hv,(min_le_left _ _).trans one,
    fun d hd=>buffer d (hd.trans (min_le_left _ _)),
    fun θ hθ d hd=>damping θ hθ d (hd.trans (min_le_left _ _)),
    fun d hd=>track d ⟨hd.1,hd.2.trans (min_le_right _ _)⟩⟩

private theorem spatial_jet_taylor_inside_fixed (ν:ℝ) (small:ν<1) (a : I) (E₁ : G.Coefficients a t)
    (c:Model) {r cap:ℝ} (hr:0<r) (W:MaterialWidthSlab G a E₁ c r ν cap)
    (rate:ℝ) (ratePos:0<rate) (slot:(Model×Model)⊕Option Model) (k q:ℕ) (B:ℝ) (hB:0<B)
    (smooth:ContDiff ℝ ∞ (translatedPacketSlot (originalPositionMenu G a E₁) slot))
    (price:∀θ∈Kθ,∀s,|s|≤cap→∀x∈closedBall c r,∀y:Model,∀l≤k+(q+1),
      ‖iteratedFDeriv ℝ l (translatedPacketSlot (originalPositionMenu G a E₁) slot) ((θ,(s,x)),y)‖≤
        B*Real.exp (-(rate/4)*‖y‖^2)) :
    let P:=(1+G.law₀.real univ)*(B*(((q+1).factorial:ℝ)*Real.exp (1+1/(2*(rate/4)))))
    0<P ∧ Integrable (fun y:Model=>P*Real.exp (-(rate/8)*‖y‖^2)) ∧
      (∀ z∈closedBall c (r/2),∀ y:Model,∀ j≤q+1,
        ‖iteratedDeriv j (movingSlotSpatialJet G a E₁ slot k z y) 0‖ ≤ P*Real.exp (-(rate/8)*‖y‖^2)) ∧
      ∀d∈Ioc (0:ℝ) cap,∀z∈closedBall c (r/2),∀ y:Model,‖d^ν • y‖≤materialCutoffBound G a →
        ‖movingSlotSpatialJet G a E₁ slot k z y d -
          materialTaylorPolynomial q (movingSlotSpatialJet G a E₁ slot k z y) d‖
          ≤ (P*Real.exp (-(rate/8)*‖y‖^2))*d^(q+1)/(q.factorial:ℝ) := by
  letI := G.law₀_finite
  letI : CompactSpace ↥Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  intro P
  let read := translatedPacketSlot (originalPositionMenu G a E₁) slot
  let jet:=packetCenterJet k read
  have sj : ContDiff ℝ ∞ jet:=packetCenterJet_smooth k smooth
  have read_eq (z y:Model) : movingSlotSpatialJet G a E₁ slot k z y =
      (fun s:ℝ=>∫θ:Kθ,jet ((θ.val,(s,z-s•y)),y) ∂G.law₀) := by
    funext s
    exact angular_packetCenterJet G.law₀ G.compactAngle k read smooth s y z
  have hlam : 0<rate/4 := div_pos ratePos (by norm_num)
  obtain ⟨hP,hi,paid⟩ := angular_translated_line_price_fixed G.law₀ G.compactAngle jet sj
    (closedBall c r) hlam hB (q+1) (fun θ hθ s hs x hx y j hj=>
      (packetCenterJet_mixed_bound k j read smooth _).trans (price θ hθ s hs x hx y (k+j) (by omega)))
  rw [show rate/4/2=rate/8 by ring] at hi paid
  refine ⟨hP,hi,?_,?_⟩
  · intro z hz y j hj
    rw [read_eq]
    apply paid z y 0 (by simpa using W.positive.le) _ j hj
    simpa using (closedBall_subset_closedBall (show r/2≤r by linarith) hz)
  intro d hd z hz y hy
  rw [read_eq]
  have cts : ContDiff ℝ ∞ (fun s:ℝ=>∫θ:Kθ,jet ((θ.val,(s,z-s•y)),y) ∂G.law₀) :=
    (angularIntegral_smooth G.law₀ ((↑):Kθ→Ω) continuous_subtype_val jet sj).comp
      (show ContDiff ℝ ∞ (fun s:ℝ=>((s,z-s•y),y)) by fun_prop)
  apply materialTaylor_remainder _ hd.1 (fun s _=>cts.contDiffAt.of_le (by simp)) _ ⟨hd.1.le,le_rfl⟩
  intro s hs
  exact paid z y s (by rw [abs_of_nonneg hs.1]; exact hs.2.trans hd.2)
    (W.track d hd z hz y hy s hs) (q+1) le_rfl

private theorem spatial_jet_taylor_inside (ν:ℝ) (small:ν<1) (a : I) (E₁ : G.Coefficients a t)
    (c:Model) {r cap:ℝ} (hr:0<r) (W:MaterialWidthSlab G a E₁ c r ν cap)
    (rate:ℝ) (ratePos:0<rate) (damping:∀θ∈Kθ,∀d,|d|≤cap→∀z∈closedBall c r,∀y:Model,
      (rate/2)*‖y‖^2≤(E₁.raw (θ,(d,z))).damping y y) :
    ∀ (test:Fin n) (slot:(Model×Model)⊕Option Model) (k q:ℕ),
      ∃ P>0, Integrable (fun y:Model=>P*Real.exp (-(rate/8)*‖y‖^2)) ∧
      (∀ z∈closedBall c (r/2),∀ y:Model,∀ j≤q+1,
        ‖iteratedDeriv j (movingSlotSpatialJet G a E₁ slot k z y) 0‖ ≤ P*Real.exp (-(rate/8)*‖y‖^2)) ∧
      ∀d∈Ioc (0:ℝ) cap,∀z∈closedBall c (r/2),∀ y:Model,‖d^ν • y‖≤materialCutoffBound G a →
        ‖movingSlotSpatialJet G a E₁ slot k z y d -
          materialTaylorPolynomial q (movingSlotSpatialJet G a E₁ slot k z y) d‖
          ≤ (P*Real.exp (-(rate/8)*‖y‖^2))*d^(q+1)/(q.factorial:ℝ) := by
  intro test slot k q
  obtain ⟨smooth,B,hB,price⟩:=original_slot_price_at_width_of_floor G a E₁ (closedBall c r)
    (isCompact_closedBall _ _) cap rate ratePos damping test slot (k+(q+1))
  exact ⟨_,spatial_jet_taylor_inside_fixed G ν small a E₁ c hr W rate ratePos slot k q B hB smooth price⟩

private theorem angular_power_cut_jet_fixed (ν:ℝ) (a:I) (E₁:G.Coefficients a t) (K:Set Model)
    (u rate:ℝ) (slot:(Model×Model)⊕Option Model) (test:Fin n) (k q:ℕ) (B:ℝ) (hn:0≤B)
    (bd:∀d∈Ioc (0:ℝ) u,∀θ∈Kθ,∀x∈K,∀y:Model,
      ‖iteratedFDeriv ℝ k (cutTranslatedPacketSlot (originalPositionMenu G a E₁) slot (d^ν)-
        translatedPacketSlot (originalPositionMenu G a E₁) slot) ((θ,(d,x)),y)‖≤
          d^(q+1)*(B*Real.exp (-(rate/4)*‖y‖^2))) :
    ∀d∈Ioc (0:ℝ) u,∀z y:Model,z-d•y∈K →
      ‖movingCutSlotSpatialJet G a E₁ slot k d (d^ν) z y-movingSlotSpatialJet G a E₁ slot k z y d‖ ≤
        d^(q+1)*(((1+G.law₀.real univ)*B)*Real.exp (-(rate/4)*‖y‖^2)) := by
  letI := G.law₀_finite
  letI : CompactSpace ↥Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  let menu:=originalPositionMenu G a E₁
  let mass:=G.law₀.real univ
  have hm : 0≤mass := ENNReal.toReal_nonneg
  intro d hd z y hx
  let x:=z-d•y
  let get:=fun θ:Kθ=>((θ.val,(d,x)),y)
  have getCont : Continuous get := (continuous_subtype_val.prodMk continuous_const).prodMk continuous_const
  have reg : ContDiff ℝ ∞ (translatedPacketSlot menu slot) := by
    cases slot with
    | inl uv => exact menu.fullSlot_smooth _ _
    | inr dir => exact (positionMassRead_price menu (G.menu a).plateau test dir 0).1
  let full:=translatedPacketSlot menu slot
  let realCut:=cutTranslatedPacketSlot menu slot (d^ν)
  have sc : ContDiff ℝ ∞ realCut:=cutTranslatedPacketSlot_regular menu test slot (d^ν)
  have h1 := (((packetCenterJet_smooth k sc).continuous.comp getCont).integrable_of_hasCompactSupport
    (isClosed_tsupport _).isCompact : Integrable _ G.law₀)
  have h2 := (((packetCenterJet_smooth k reg).continuous.comp getCont).integrable_of_hasCompactSupport
    (isClosed_tsupport _).isCompact : Integrable _ G.law₀)
  unfold movingCutSlotSpatialJet movingSlotSpatialJet movingCutAngularSlot movingAngularSlot
  rw [angular_packetCenterJet G.law₀ G.compactAngle k realCut sc,
    angular_packetCenterJet G.law₀ G.compactAngle k full reg]
  change ‖∫ θ:Kθ, (packetCenterJet k realCut ∘ get) θ ∂G.law₀ -
    ∫ θ:Kθ, (packetCenterJet k (translatedPacketSlot menu slot) ∘ get) θ ∂G.law₀‖ ≤ _
  rw [←integral_sub h1 h2]
  have point (θ:Kθ) := (spatialJet_cut_difference k realCut full sc reg (get θ)).trans
    (bd d hd θ.val θ.property x hx y)
  have b:=norm_integral_le_of_norm_le_const (μ:=G.law₀) (ae_of_all _ point)
  apply b.trans
  change _*mass≤_
  have hd0 : 0 < d := hd.1
  have nonneg : 0≤d^(q+1)*B*Real.exp (-(rate/4)*‖y‖^2) := by positivity
  nlinarith only [nonneg]

private theorem angular_power_cut_jet_difference (ν:ℝ) (hν:0<ν) (a:I) (E₁:G.Coefficients a t) (K:Set Model)
    (compact:IsCompact K) (u:ℝ) (one:u≤1) (rate:ℝ) (ratePos:0<rate)
    (floor:∀θ∈Kθ,∀d,|d|≤u→∀z∈K,∀y:Model,
      (rate/2)*‖y‖^2≤(E₁.raw (θ,(d,z))).damping y y) : ∀ (test:Fin n) (slot:(Model×Model)⊕Option Model) (k q:ℕ),
    ∃B>0,∀d∈Ioc (0:ℝ) u,∀z y:Model,z-d•y∈K →
      ‖movingCutSlotSpatialJet G a E₁ slot k d (d^ν) z y-movingSlotSpatialJet G a E₁ slot k z y d‖ ≤
      d^(q+1)*(B*Real.exp (-(rate/4)*‖y‖^2)) := by
  letI := G.law₀_finite
  letI : CompactSpace ↥Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  let menu := GaussianSourcePlan.angularMenu (G.menu a) E₁.raw E₁.smooth E₁.density E₁.smoothDensity
    (Kθ ×ˢ (Icc (-u) u ×ˢ K)) (G.compactAngle.prod (isCompact_Icc.prod compact))
    (rate/2) (half_pos ratePos) (by
      rintro ⟨θ,d,x⟩ ⟨hθ,hd,hx⟩ y
      exact floor θ hθ d (abs_le.mpr hd) x hx y)
  intro test slot k q
  have old : translatedPacketSlot (originalPositionMenu G a E₁) slot=translatedPacketSlot menu slot := by
    cases slot <;> rfl
  have cut (ρ:ℝ) : cutTranslatedPacketSlot (originalPositionMenu G a E₁) slot ρ=cutTranslatedPacketSlot menu slot ρ := by
    cases slot <;> rfl
  obtain ⟨B,positive,bd⟩ := power_cut_packet_mixed ν hν menu (G.menu a).plateau test slot k (q+1)
  let mass:=G.law₀.real univ
  have hm : 0≤mass := ENNReal.toReal_nonneg
  refine ⟨(1+mass)*B,mul_pos (by linarith) positive,?_⟩
  intro d hd z y hx
  let x:=z-d•y
  let get:=fun θ:Kθ=>((θ.val,(d,x)),y)
  have getCont : Continuous get := (continuous_subtype_val.prodMk continuous_const).prodMk continuous_const
  have reg : ContDiff ℝ ∞ (translatedPacketSlot menu slot) := by
    cases slot with
    | inl uv => exact menu.fullSlot_smooth _ _
    | inr dir => exact (positionMassRead_price menu (G.menu a).plateau test dir 0).1
  let full:=translatedPacketSlot menu slot
  let realCut:=cutTranslatedPacketSlot menu slot (d^ν)
  have sc : ContDiff ℝ ∞ realCut:=cutTranslatedPacketSlot_regular menu test slot (d^ν)
  have h1 := (((packetCenterJet_smooth k sc).continuous.comp getCont).integrable_of_hasCompactSupport
    (isClosed_tsupport _).isCompact : Integrable _ G.law₀)
  have h2 := (((packetCenterJet_smooth k reg).continuous.comp getCont).integrable_of_hasCompactSupport
    (isClosed_tsupport _).isCompact : Integrable _ G.law₀)
  unfold movingCutSlotSpatialJet movingSlotSpatialJet movingCutAngularSlot movingAngularSlot
  rw [cut,old,angular_packetCenterJet G.law₀ G.compactAngle k realCut sc,
    angular_packetCenterJet G.law₀ G.compactAngle k full reg]
  change ‖∫ θ:Kθ, (packetCenterJet k realCut ∘ get) θ ∂G.law₀ -
    ∫ θ:Kθ, (packetCenterJet k (translatedPacketSlot menu slot) ∘ get) θ ∂G.law₀‖ ≤ _
  rw [←integral_sub h1 h2]
  have point (θ:Kθ) := (spatialJet_cut_difference k realCut full sc reg (get θ)).trans
    (bd d ⟨hd.1,hd.2.trans one⟩ (θ.val,(d,x))
      ⟨θ.property,⟨by linarith [hd.1,hd.2],hd.2⟩,hx⟩ y k le_rfl)
  have e : menu.dampingFloor/2=rate/4 := by change rate/2/2=_; ring
  have b:=norm_integral_le_of_norm_le_const (μ:=G.law₀) (ae_of_all _ point)
  rw [e] at b
  apply b.trans
  change _*mass≤_
  have hd0 : 0 < d := hd.1
  have nonneg : 0≤d^(q+1)*B*Real.exp (-(rate/4)*‖y‖^2) := by positivity
  nlinarith only [nonneg]

/-- The complete spatial multilinear derivative of the finite-radius physical slot has an integrable Taylor error on every offset, at every order. -/
private theorem power_spatial_jet_slab_join (ν:ℝ) (hν:0<ν) (a:I) (E₁:G.Coefficients a t)
    (c:Model) {r η:ℝ} (W:MaterialWidthSlab G a E₁ c r ν η) (rate:ℝ) (ratePos:0<rate)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (k q:ℕ) (P B:ℝ) (hP:0<P) (hB:0<B)
    (coeff:∀z∈closedBall c (r/2),∀y:Model,∀j≤q+1,
      ‖iteratedDeriv j (movingSlotSpatialJet G a E₁ slot k z y) 0‖≤P*Real.exp (-(rate/8)*‖y‖^2))
    (inner:∀d∈Ioc (0:ℝ) η,∀z∈closedBall c (r/2),∀y:Model,‖d^ν • y‖≤materialCutoffBound G a →
      ‖movingSlotSpatialJet G a E₁ slot k z y d-materialTaylorPolynomial q (movingSlotSpatialJet G a E₁ slot k z y) d‖≤
        (P*Real.exp (-(rate/8)*‖y‖^2))*d^(q+1)/(q.factorial:ℝ))
    (cutPrice:∀d∈Ioc (0:ℝ) η,∀z y:Model,z-d•y∈closedBall c r →
      ‖movingCutSlotSpatialJet G a E₁ slot k d (d^ν) z y-movingSlotSpatialJet G a E₁ slot k z y d‖≤
        d^(q+1)*(B*Real.exp (-(rate/4)*‖y‖^2))) :
    let C:=B+P+((q+1:ℕ):ℝ)*P*(((gaussianEscapeOrder ν (q+1)).factorial:ℝ)*Real.exp (1+1/(2*(rate/8))))
    0<C ∧ Integrable (fun y:Model=>C*Real.exp (-(rate/16)*‖y‖^2)) ∧
      ∀ d∈Ioc (0:ℝ) η,∀z∈closedBall c (r/2),∀y:Model,
      ‖movingCutSlotSpatialJet G a E₁ slot k d (d^ν) z y-
        materialTaylorPolynomial q (movingSlotSpatialJet G a E₁ slot k z y) d‖ ≤
        d^(q+1)*(C*Real.exp (-(rate/16)*‖y‖^2)) := by
  let L₀:=materialCutoffBound G a
  have hL:1≤L₀:=materialCutoffBound_one G a
  have ηone:=W.one
  let lam₀:=rate/8
  have hlam : 0<lam₀:=div_pos ratePos (by norm_num)
  let H:=((gaussianEscapeOrder ν (q+1)).factorial:ℝ)*Real.exp (1+1/(2*lam₀))
  have hH : 0<H:= by dsimp [H]; positivity
  let outsideFee:=((q+1:ℕ):ℝ)*P*H
  have hW : 0≤outsideFee:= by dsimp [outsideFee]; positivity
  intro C
  have hC : 0<C:=by change 0<B+P+outsideFee; linarith
  have half : rate/16=lam₀/2 := by dsimp [lam₀]; ring
  refine ⟨hC,(integrable_floor_gaussian n (div_pos ratePos (by norm_num : 0<(16:ℝ)))).const_mul C,?_⟩
  intro d hd z hz y
  let g:=Real.exp (-(lam₀/2)*‖y‖^2)
  have leG (b:ℝ) (hb:lam₀/2≤b) : Real.exp (-b*‖y‖^2)≤g := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg hb) (sq_nonneg _)
  have gpos : 0≤g := (Real.exp_pos _).le
  rw [half]
  by_cases hit : ‖(d^ν) • y‖≤L₀
  · have hx:=W.track d hd z hz y hit d ⟨hd.1.le,le_rfl⟩
    have hcut:=cutPrice d hd z y hx
    have hrec:=inner d hd z hz y hit
    let pow:=d^(q+1)
    have hp : 0≤pow:=pow_nonneg hd.1.le _
    have cutFee : ‖movingCutSlotSpatialJet G a E₁ slot k d (d^ν) z y-movingSlotSpatialJet G a E₁ slot k z y d‖≤pow*(B*g) :=
      hcut.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (leG _ (by dsimp [lam₀]; linarith [ratePos])) hB.le) hp)
    have fpos : (1:ℝ)≤(q.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos q
    have innerFee : ‖movingSlotSpatialJet G a E₁ slot k z y d-materialTaylorPolynomial q (movingSlotSpatialJet G a E₁ slot k z y) d‖≤pow*(P*g) := by
      apply hrec.trans
      calc
        _ ≤ (P*Real.exp (-lam₀*‖y‖^2))*pow := div_le_self (by positivity) fpos
        _ ≤ (P*g)*pow := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (leG lam₀ (by linarith)) hP.le) hp
        _ = _ := mul_comm _ _
    have triangle := dist_triangle (movingCutSlotSpatialJet G a E₁ slot k d (d^ν) z y)
      (movingSlotSpatialJet G a E₁ slot k z y d) (materialTaylorPolynomial q (movingSlotSpatialJet G a E₁ slot k z y) d)
    simp only [dist_eq_norm] at triangle
    apply triangle.trans
    apply (add_le_add cutFee innerFee).trans
    change pow*(B*g)+pow*(P*g)≤pow*(C*g)
    have fee : B+P≤C := by change B+P≤B+P+outsideFee; linarith
    calc
      _ = pow*((B+P)*g) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right fee gpos) hp
  · have esc : L₀<‖(d^ν) • y‖:=lt_of_not_ge hit
    have off : (d^ν) • y∉tsupport (G.menu a).cutoff := by
      intro h
      exact (not_le_of_gt esc) (materialCutoffBound_support G a _ h)
    have zero : movingCutSlotSpatialJet G a E₁ slot k d (d^ν) z y=0 := by
      have vanished : (fun x=>movingCutAngularSlot G a E₁ slot d (d^ν) x y)=0 := by
        funext x
        unfold movingCutAngularSlot
        rw [show (fun θ:Kθ=>cutTranslatedPacketSlot (originalPositionMenu G a E₁) slot (d^ν)
          ((θ.val,(d,x-d•y)),y))=0 by funext θ; exact cutTranslatedPacketSlot_off _ test slot off]
        simp
      unfold movingCutSlotSpatialJet
      rw [vanished]
      simp
    rw [zero,zero_sub,norm_neg]
    have poly:=original_taylor_polynomial_bound (movingSlotSpatialJet G a E₁ slot k z y) q
      ⟨hd.1.le,hd.2.trans ηone⟩ (mul_nonneg hP.le (Real.exp_pos _).le)
      (fun j hj=>coeff z hz y j (by omega))
    apply poly.trans
    have tail:=escaping_power_gaussian ν hν (q+1) hlam ⟨hd.1,hd.2.trans ηone⟩ y (hL.trans esc.le)
    have e:=mul_le_mul_of_nonneg_left tail (show 0≤((q+1:ℕ):ℝ)*P by positivity)
    change _ ≤ d^(q+1)*(C*g)
    calc
      _ ≤ d^(q+1)*(outsideFee*g) := by dsimp [outsideFee,H,g]; convert e using 1 <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (show outsideFee≤C by change outsideFee≤B+P+outsideFee; linarith) gpos) (pow_nonneg hd.1.le _)

theorem power_spatial_jet_on_slab_at_floor (ν:ℝ) (hν:0<ν) (small:ν<1) (a:I) (E₁:G.Coefficients a t)
    (c:Model) {r η:ℝ} (hr:0<r) (W:MaterialWidthSlab G a E₁ c r ν η)
    (rate:ℝ) (ratePos:0<rate) (damping:∀θ∈Kθ,∀d,|d|≤η→∀z∈closedBall c r,∀y:Model,
      (rate/2)*‖y‖^2≤(E₁.raw (θ,(d,z))).damping y y) :
    ∀ (test:Fin n) (slot:(Model×Model)⊕Option Model) (k q:ℕ),
      ∃C>0,Integrable (fun y:Model=>C*Real.exp (-(rate/16)*‖y‖^2)) ∧
      ∀ d∈Ioc (0:ℝ) η,∀z∈closedBall c (r/2),∀y:Model,
      ‖movingCutSlotSpatialJet G a E₁ slot k d (d^ν) z y-
        materialTaylorPolynomial q (movingSlotSpatialJet G a E₁ slot k z y) d‖ ≤
        d^(q+1)*(C*Real.exp (-(rate/16)*‖y‖^2)) := by
  let L₀:=materialCutoffBound G a
  have hL:1≤L₀:=materialCutoffBound_one G a
  have priced:=spatial_jet_taylor_inside G ν small a E₁ c hr W rate ratePos damping
  have cut:=angular_power_cut_jet_difference G ν hν a E₁ (closedBall c r) (isCompact_closedBall _ _) η W.one rate ratePos damping
  have ηone:=W.one
  intro test slot k q
  obtain ⟨P,hP,_,coeff,inner⟩:=priced test slot k q
  obtain ⟨B,hB,cutPrice⟩:=cut test slot k q
  exact ⟨_,power_spatial_jet_slab_join G ν hν a E₁ c W rate ratePos test slot k q P B hP hB coeff inner cutPrice⟩

/-- The constants from following a moving center through the angular integral
and crossing the finite-radius Gaussian cutoff. They depend only on the
prescribed band exponent, the common quadratic damping and the Taylor order. -/
def materialTaylorOffsetFactor (ν rate:ℝ) (q:ℕ) : ℝ :=
  let along:=((q+1).factorial:ℝ)*Real.exp (1+1/(2*(rate/4)))
  let tail:=((gaussianEscapeOrder ν (q+1)).factorial:ℝ)*Real.exp (1+1/(2*(rate/8)))
  1+along+((q+1:ℕ):ℝ)*along*tail

/-- A weighted bound for the two physical slots pays the whole moving-center
remainder. The angular law enters only by its total mass. Each missing
Taylor order costs one ratio between the physical width and the length at
which the joint mark was differentiated. -/
theorem power_spatial_jet_from_slot_prices (ν:ℝ) (hν:0<ν) (small:ν<1)
    (a:I) (E₁:G.Coefficients a t) (c:Model) {r η:ℝ} (hr:0<r)
    (W:MaterialWidthSlab G a E₁ c r ν η) (rate:ℝ) (ratePos:0<rate)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (k q:ℕ)
    (v:{s:ℝ//0<s}) (one:(v:ℝ)≤1) (B:ℝ) (bpos:0<B)
    (paid:∀θ∈Kθ,∀s,|s|≤η→∀x∈closedBall c r,∀y:Model,∀j≤k+(q+1),
      (v:ℝ)^j*‖iteratedFDeriv ℝ j (translatedPacketSlot (originalPositionMenu G a E₁) slot)
        ((θ,(s,x)),y)‖≤B*Real.exp (-(rate/2)*‖y‖^2) ∧
      ∀d∈Ioc (0:ℝ) 1,(v:ℝ)^j*‖iteratedFDeriv ℝ j
        (cutTranslatedPacketSlot (originalPositionMenu G a E₁) slot (d^ν)-
         translatedPacketSlot (originalPositionMenu G a E₁) slot) ((θ,(s,x)),y)‖≤
          d^(q+1)*(B*Real.exp (-(rate/2)*‖y‖^2))) :
    ∀d∈Ioc (0:ℝ) η,∀z∈closedBall c (r/2),∀y:Model,
      (v:ℝ)^k*‖movingCutSlotSpatialJet G a E₁ slot k d (d^ν) z y-
        materialTaylorPolynomial q (movingSlotSpatialJet G a E₁ slot k z y) d‖≤
        (d/(v:ℝ))^(q+1)*((1+G.law₀.real univ)*B*materialTaylorOffsetFactor ν rate q*
          Real.exp (-(rate/16)*‖y‖^2)) := by
  let m:=k+(q+1)
  let unit:=B/(v:ℝ)^m
  have vp:0<(v:ℝ)^m:=pow_pos v.property _
  have up:0<unit:=div_pos bpos vp
  have weaken (y:Model) : Real.exp (-(rate/2)*‖y‖^2)≤Real.exp (-(rate/4)*‖y‖^2):=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [ratePos]) (sq_nonneg _))
  have full:∀θ∈Kθ,∀s,|s|≤η→∀x∈closedBall c r,∀y:Model,∀j≤m,
      ‖iteratedFDeriv ℝ j (translatedPacketSlot (originalPositionMenu G a E₁) slot) ((θ,(s,x)),y)‖≤
        unit*Real.exp (-(rate/4)*‖y‖^2):=by
    intro θ hθ s hs x hx y j hj
    calc
      _ ≤ (B*Real.exp (-(rate/4)*‖y‖^2))/(v:ℝ)^m := by
        apply (le_div_iff₀ vp).mpr
        rw [mul_comm _ ((v:ℝ)^m)]
        exact ((mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one v.property.le one hj) (norm_nonneg _)).trans
          ((paid θ hθ s hs x hx y j hj).1)).trans (mul_le_mul_of_nonneg_left (weaken y) bpos.le)
      _ = _ := by dsimp [unit]; ring
  have cut:∀d∈Ioc (0:ℝ) η,∀θ∈Kθ,∀x∈closedBall c r,∀y:Model,
      ‖iteratedFDeriv ℝ k (cutTranslatedPacketSlot (originalPositionMenu G a E₁) slot (d^ν)-
        translatedPacketSlot (originalPositionMenu G a E₁) slot) ((θ,(d,x)),y)‖≤
        d^(q+1)*(unit*Real.exp (-(rate/4)*‖y‖^2)):=by
    intro d hd θ hθ x hx y
    have hk:k≤m:=by dsimp only [m]; omega
    have h:|d|≤η:=by simpa only [abs_of_pos hd.1] using hd.2
    have bd:=(paid θ hθ d h x hx y k hk).2 d ⟨hd.1,hd.2.trans W.one⟩
    calc
      _ ≤ (d^(q+1)*(B*Real.exp (-(rate/4)*‖y‖^2)))/(v:ℝ)^m := by
        apply (le_div_iff₀ vp).mpr
        rw [mul_comm _ ((v:ℝ)^m)]
        exact ((mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one v.property.le one hk) (norm_nonneg _)).trans bd).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (weaken y) bpos.le) (pow_nonneg hd.1.le _))
      _ = _ := by dsimp [unit]; ring
  have regular:ContDiff ℝ ∞ (translatedPacketSlot (originalPositionMenu G a E₁) slot):=by
    cases slot with
    | inl uv => exact (originalPositionMenu G a E₁).fullSlot_smooth _ _
    | inr dir => exact (positionMassRead_price _ (G.menu a).plateau test dir 0).1
  have ⟨hp,_,coeff,inside⟩:=spatial_jet_taylor_inside_fixed G ν small a E₁ c hr W rate ratePos slot k q unit up regular full
  have cprice:=angular_power_cut_jet_fixed G ν a E₁ (closedBall c r) η rate slot test k q unit up.le cut
  have mass:0≤G.law₀.real univ:=ENNReal.toReal_nonneg
  have cb:0<(1+G.law₀.real univ)*unit:=mul_pos (by linarith) up
  have ⟨_,_,remainder⟩:=power_spatial_jet_slab_join G ν hν a E₁ c W rate ratePos test slot k q
    _ _ hp cb coeff inside cprice
  intro d hd z hz y
  apply (mul_le_mul_of_nonneg_left (remainder d hd z hz y) (pow_nonneg v.property.le _)).trans_eq
  dsimp only [unit,m,materialTaylorOffsetFactor]
  simp only [div_pow,pow_add]
  field_simp [v.property.ne'] <;> ring

theorem frozen_slot_taylor_on_centers (ν:ℝ) (hν:0<ν) (small:ν<1)
    (a:I) (E₁:G.Coefficients a t) (c:Model) {r η:ℝ} (hr:0<r)
    (W:MaterialWidthSlab G a E₁ c r ν η) (rate:ℝ) (ratePos:0<rate)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (k q:ℕ)
    (v:{s:ℝ//0<s}) (one:(v:ℝ)≤1) (B:ℝ) (bpos:0<B)
    (paid:∀θ∈Kθ,∀s,|s|≤η→∀x∈closedBall c r,∀y:Model,∀j≤k+(q+1),
      (v:ℝ)^j*‖iteratedFDeriv ℝ j (translatedPacketSlot (originalPositionMenu G a E₁) slot)
        ((θ,(s,x)),y)‖≤B*Real.exp (-(rate/2)*‖y‖^2) ∧
      ∀d∈Ioc (0:ℝ) 1,(v:ℝ)^j*‖iteratedFDeriv ℝ j
        (cutTranslatedPacketSlot (originalPositionMenu G a E₁) slot (d^ν)-
         translatedPacketSlot (originalPositionMenu G a E₁) slot) ((θ,(s,x)),y)‖≤
          d^(q+1)*(B*Real.exp (-(rate/2)*‖y‖^2))) :
    let F:=translatedPacketSlot (originalPositionMenu G a E₁) slot
    let fee:=(1+G.law₀.real univ)*B*
      (1+((q+1).factorial:ℝ)*Real.exp (1+1/(2*(rate/4)))/(q.factorial:ℝ))
    ∀d∈Ioc (0:ℝ) η,∀z∈closedBall c r,∀y:Model,z-d•y∈closedBall c r →
      (v:ℝ)^k*‖frozenSlotTrack G.law₀ (cutTranslatedPacketSlot (originalPositionMenu G a E₁) slot (d^ν)) k z y d-
        materialTaylorPolynomial q (frozenSlotTrack G.law₀ F k z y) d‖≤
        (d/(v:ℝ))^(q+1)*fee*Real.exp (-(rate/8)*‖y‖^2) := by
  letI := G.law₀_finite
  letI : CompactSpace ↥Kθ:=isCompact_iff_compactSpace.mp G.compactAngle
  intro F fee
  let m:=k+(q+1)
  let unit:=B/(v:ℝ)^m
  have vp:0<(v:ℝ)^m:=pow_pos v.property _
  have up:0<unit:=div_pos bpos vp
  have weaken (y:Model) : Real.exp (-(rate/2)*‖y‖^2)≤Real.exp (-(rate/4)*‖y‖^2):=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [ratePos]) (sq_nonneg _))
  have full:∀θ∈Kθ,∀s,|s|≤η→∀x∈closedBall c r,∀y:Model,∀j≤m,
      ‖iteratedFDeriv ℝ j (translatedPacketSlot (originalPositionMenu G a E₁) slot) ((θ,(s,x)),y)‖≤
        unit*Real.exp (-(rate/4)*‖y‖^2):=by
    intro θ hθ s hs x hx y j hj
    calc
      _ ≤ (B*Real.exp (-(rate/4)*‖y‖^2))/(v:ℝ)^m := by
        apply (le_div_iff₀ vp).mpr
        rw [mul_comm _ ((v:ℝ)^m)]
        exact ((mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one v.property.le one hj) (norm_nonneg _)).trans
          ((paid θ hθ s hs x hx y j hj).1)).trans (mul_le_mul_of_nonneg_left (weaken y) bpos.le)
      _ = _ := by dsimp [unit]; ring
  have cut:∀d∈Ioc (0:ℝ) η,∀θ∈Kθ,∀x∈closedBall c r,∀y:Model,
      ‖iteratedFDeriv ℝ k (cutTranslatedPacketSlot (originalPositionMenu G a E₁) slot (d^ν)-
        translatedPacketSlot (originalPositionMenu G a E₁) slot) ((θ,(d,x)),y)‖≤
        d^(q+1)*(unit*Real.exp (-(rate/4)*‖y‖^2)):=by
    intro d hd θ hθ x hx y
    have hk:k≤m:=by dsimp only [m]; omega
    have h:|d|≤η:=by simpa only [abs_of_pos hd.1] using hd.2
    have bd:=(paid θ hθ d h x hx y k hk).2 d ⟨hd.1,hd.2.trans W.one⟩
    calc
      _ ≤ (d^(q+1)*(B*Real.exp (-(rate/4)*‖y‖^2)))/(v:ℝ)^m := by
        apply (le_div_iff₀ vp).mpr
        rw [mul_comm _ ((v:ℝ)^m)]
        exact ((mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one v.property.le one hk) (norm_nonneg _)).trans bd).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (weaken y) bpos.le) (pow_nonneg hd.1.le _))
      _ = _ := by dsimp [unit]; ring
  have regular:ContDiff ℝ ∞ (translatedPacketSlot (originalPositionMenu G a E₁) slot):=by
    cases slot with
    | inl uv => exact (originalPositionMenu G a E₁).fullSlot_smooth _ _
    | inr dir => exact (positionMassRead_price _ (G.menu a).plateau test dir 0).1
  let Φ:=fun y:Model=>Real.exp (-(rate/8)*‖y‖^2)
  let H:=((q+1).factorial:ℝ)*Real.exp (1+1/(2*(rate/4)))
  let P₁:=(1+G.law₀.real univ)*(unit*H)
  have sj:=packetFrozenJet_smooth k regular
  have hlam:0<rate/4:=by linarith
  obtain ⟨_,_,line⟩:=angular_translated_line_price_fixed G.law₀ G.compactAngle (packetFrozenJet k F) sj
    (closedBall c r) hlam up (q+1) (fun θ hθ s hs x hx y j hj=>
      (packetFrozenJet_mixed_bound k j F regular _).trans (full θ hθ s hs x hx y (k+j) (by dsimp [m]; omega)))
  rw [show rate/4/2=rate/8 by ring] at line
  intro d hd z hz y hc
  have cts:ContDiff ℝ ∞ (frozenSlotTrack G.law₀ F k z y):=
    (angularIntegral_smooth G.law₀ ((↑):Kθ→Ω) continuous_subtype_val _ sj).comp
      (show ContDiff ℝ ∞ (fun s:ℝ=>((s,z-s•y),y)) by fun_prop)
  have tail:‖frozenSlotTrack G.law₀ F k z y d-materialTaylorPolynomial q
      (frozenSlotTrack G.law₀ F k z y) d‖≤(P₁*Φ y)*d^(q+1)/(q.factorial:ℝ):=by
    apply materialTaylor_remainder _ hd.1 (fun s _=>cts.contDiffAt.of_le (by simp)) _ ⟨hd.1.le,le_rfl⟩
    intro s hs
    exact line z y s (by rw [abs_of_nonneg hs.1]; exact hs.2.trans hd.2)
      (frozen_material_segment (convex_closedBall c r) hd.1 hz hc hs) (q+1) le_rfl
  let Fcut:=cutTranslatedPacketSlot (originalPositionMenu G a E₁) slot (d^ν)
  have diff:=frozenSlotTrack_cut_difference G.law₀ G.compactAngle Fcut F
    (cutTranslatedPacketSlot_regular _ test slot _) regular k z y d _ (fun θ hθ=>cut d hd θ hθ _ hc y)
  have hn:0≤G.law₀.real univ:=ENNReal.toReal_nonneg
  have decay:Real.exp (-(rate/4)*‖y‖^2)≤Φ y:=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [ratePos]) (sq_nonneg _))
  have cutBound:=diff.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left decay up.le) (pow_nonneg hd.1.le _))
    hn)
  have hd0 : 0 < d := hd.1
  have enlarged:=cutBound.trans (mul_le_mul_of_nonneg_left
    (show G.law₀.real univ≤1+G.law₀.real univ by linarith) (by dsimp [Φ];positivity))
  have result:=(norm_sub_le_norm_sub_add_norm_sub (frozenSlotTrack G.law₀ Fcut k z y d)
    (frozenSlotTrack G.law₀ F k z y d)
    (materialTaylorPolynomial q (frozenSlotTrack G.law₀ F k z y) d)).trans (add_le_add enlarged tail)
  apply (mul_le_mul_of_nonneg_left result (pow_nonneg v.property.le _)).trans_eq
  dsimp only [Fcut,fee,P₁,H,unit,m,Φ]
  simp only [div_pow,pow_add]
  field_simp [v.property.ne'] <;> ring


theorem power_spatial_jet_on_slab (ν:ℝ) (hν:0<ν) (small:ν<1) (a:I) (E₁:G.Coefficients a t)
    (c:Model) {r η:ℝ} (hr:0<r) (W:MaterialWidthSlab G a E₁ c r ν η) :
    ∀ (test:Fin n) (slot:(Model×Model)⊕Option Model) (k q:ℕ),
      ∃C>0,Integrable (fun y:Model=>C*Real.exp (-(E₁.floor.choose/16)*‖y‖^2)) ∧
      ∀ d∈Ioc (0:ℝ) η,∀z∈closedBall c (r/2),∀y:Model,
      ‖movingCutSlotSpatialJet G a E₁ slot k d (d^ν) z y-
        materialTaylorPolynomial q (movingSlotSpatialJet G a E₁ slot k z y) d‖ ≤
        d^(q+1)*(C*Real.exp (-(E₁.floor.choose/16)*‖y‖^2)) :=
  power_spatial_jet_on_slab_at_floor G ν hν small a E₁ c hr W E₁.floor.choose E₁.floor.choose_spec.1 W.damping


theorem power_spatial_jet_full_remainder (ν:ℝ) (hν:0<ν) (small:ν<1) (a:I) (E₁:G.Coefficients a t)
    (c:Model) {r:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain) :
    ∃η>0,η≤1 ∧ (∀d, |d|≤η → ∀z∈closedBall c r,(d,z)∈E₁.buffer) ∧
    ∀ (test:Fin n) (slot:(Model×Model)⊕Option Model) (k q:ℕ),
      ∃C>0,Integrable (fun y:Model=>C*Real.exp (-(E₁.floor.choose/16)*‖y‖^2)) ∧
      ∀ d∈Ioc (0:ℝ) η,∀z∈closedBall c (r/2),∀y:Model,
      ‖movingCutSlotSpatialJet G a E₁ slot k d (d^ν) z y-
        materialTaylorPolynomial q (movingSlotSpatialJet G a E₁ slot k z y) d‖ ≤
        d^(q+1)*(C*Real.exp (-(E₁.floor.choose/16)*‖y‖^2)) := by
  obtain ⟨η,W⟩:=exists_material_width_slab G ν small a E₁ c hr inside
  exact ⟨η,W.positive,W.one,W.buffer,power_spatial_jet_on_slab G ν hν small a E₁ c hr W⟩

end SpatialJetReading


section SmoothWidthExchange

open _root_.CriticalEmbedding.Endpoint GaussianPrimary CriticalEmbedding.Convergence MeasureTheory Metric

/-- Keep width directions and offset parameters jointly smooth, including
after specialization to width zero. -/
theorem zero_width_derivative_smooth {X B:Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (f:ℝ×X→B) (hf:ContDiff ℝ ∞ f) (j:ℕ) :
    ContDiff ℝ ∞ (fun x:X=>iteratedDeriv j (fun a=>f (a,x)) 0) := by
  let v:ℝ×X:=(1,0)
  let ev:=ContinuousMultilinearMap.apply ℝ (fun _:Fin j=>ℝ×X) B (fun _=>v)
  have eq (x:X) : iteratedDeriv j (fun a:ℝ=>f (a,x)) 0=ev (iteratedFDeriv ℝ j f (0,x)) := by
    have path : (fun a:ℝ=>f (a,x))=GlobalEmbedding.Offline.lineProfile f (0,x) v := by
      funext a
      change _=f ((0,x)+a•v)
      simp [v,Prod.smul_mk]
    rw [path,GlobalEmbedding.Offline.lineProfile_iteratedDeriv hf _ _ _ (by simp) 0]
    simp [ev]
  simp_rw [eq]
  exact ev.contDiff.comp ((hf.iteratedFDeriv_right (m:=∞) (i:=j) (by simp)).comp
    (contDiff_const.prodMk contDiff_id))

section FrozenGaussianCoefficients

open CriticalEmbedding.Endpoint GaussianPrimary



/-- Mixed price for a Taylor coefficient at one material point, tested
against fixed material directions. The material map is charged through
order q, including when the lattice requests a larger offset order. -/
theorem frozen_gaussian_mixed_coefficient {Z:Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (rate cap:ℝ) (positive:0<rate) (test:Fin n) (slot:(Model×Model)⊕Option Model)
    (q k b:ℕ) (param:Z→GroundParameterSpace n) (smooth:ContDiff ℝ ∞ param)
    (p:Z) (v:{s:ℝ//0<s}) (L:ℝ) (one:1≤L)
    (member:param p∈(groundParameterMenu n rate cap positive).parameters)
    (inner:∀ j,1≤j → j≤q→(v:ℝ)^j*‖iteratedFDeriv ℝ j param p‖≤L) :
    let menu:=groundParameterMenu n rate cap positive
    let F:=translatedPacketSlot menu slot
    let B:=groundParameterPrice rate cap positive 1 one_pos test slot (k+b+q) 0
    ∀y:Model,∀dir:Fin q→Z,
      (v:ℝ)^q*‖iteratedFDeriv ℝ b (fun t:Model=>iteratedFDeriv ℝ q
        (fun a:Z=>originalOffsetDifferential F k (param a,t)) p dir) y‖≤
        ((q.factorial:ℝ)*B*L^q)*(∏j,‖dir j‖)*Real.exp (-(rate/2)*‖y‖^2) := by
  intro menu F B y dir
  have full:ContDiff ℝ ∞ F:=by
    cases slot with
    | inl uv=>exact menu.fullSlot_smooth _ _
    | inr u=>exact (positionMassRead_price menu (groundParameterMenu_plateau _ _ _) test u 0).1
  let off:=originalOffsetDifferential F k
  let twice:=originalOffsetDifferential off b
  have first:ContDiff ℝ ∞ off:=originalOffsetDifferential_regular F full k
  have second:ContDiff ℝ ∞ twice:=originalOffsetDifferential_regular off first b
  let g:=fun z:Z×Model=>off (param z.1,z.2)
  have sg:ContDiff ℝ ∞ g:=first.comp ((smooth.comp contDiff_fst).prodMk contDiff_snd)
  have swap:=frozen_material_offset_exchange g sg p y q b dir
  change (v:ℝ)^q*‖iteratedFDeriv ℝ b (fun t=>iteratedFDeriv ℝ q (fun a=>g (a,t)) p dir) y‖≤_
  rw [swap]
  let slice:=fun a:GroundParameterSpace n=>twice (a,y)
  have sr:ContDiff ℝ ∞ slice:=second.comp (contDiff_id.prodMk contDiff_const)
  have point (j:ℕ) (hj:j≤q):‖iteratedFDeriv ℝ j slice (param p)‖≤B*Real.exp (-(rate/2)*‖y‖^2):=by
    let ins:=ContinuousLinearMap.inl ℝ (GroundParameterSpace n) Model
    have ni:‖ins‖≤1:=ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun a=>by simp [ins])
    have add (a:GroundParameterSpace n):((0:GroundParameterSpace n),y)+ins a=(a,y):=by simp [ins]
    have eqn:=material_affine_slice_jet twice second ((0:GroundParameterSpace n),y) ins (param p) j
    simp only [add] at eqn
    change ‖iteratedFDeriv ℝ j (fun a=>twice (a,y)) (param p)‖≤_
    rw [eqn]
    have norm:=((iteratedFDeriv ℝ j twice (param p,y)).norm_compContinuousLinearMap_le (fun _:Fin j=>ins))
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at norm
    have mixed:=(originalOffsetDifferential_bound off first b j (param p,y)).trans
      (originalOffsetDifferential_bound F full k (b+j) (param p,y))
    exact (norm.trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ni))).trans
      (mixed.trans (((ground_parameter_slot_prices rate cap positive 1 one_pos test slot (k+b+q) 0).choose_spec.2
        (param p) member y (k+(b+j)) (by omega)).1))
  have comp:=ground_composite_jet slice param p q q le_rfl sr smooth v.property one point inner
  have read:=(iteratedFDeriv ℝ q (slice ∘ param) p).le_opNorm dir
  change (v:ℝ)^q*‖iteratedFDeriv ℝ q (slice ∘ param) p dir‖≤_
  calc
    _ ≤ ((v:ℝ)^q*‖iteratedFDeriv ℝ q (slice ∘ param) p‖)*(∏j,‖dir j‖):=by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left read (pow_nonneg v.property.le _)
    _ ≤ _ := (mul_le_mul_of_nonneg_right comp (Finset.prod_nonneg (fun _ _=>norm_nonneg _))).trans_eq (by ring)


private theorem frozen_direction_expansion {Z:Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {B:Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ Z] (q:ℕ)
    (T:Z [×q]→L[ℝ] B) (u:Z) :
    let basis:=Module.finBasis ℝ Z
    T (fun _=>u)=∑i:Fin q→Fin (Module.finrank ℝ Z),
      (∏j,basis.repr u (i j)) • T (fun j=>basis (i j)) := by
  classical
  intro basis
  have expand:=T.map_sum (fun (_:Fin q) j=>basis.repr u j • basis j)
  simpa only [basis.sum_repr,T.map_smul_univ] using expand

private def frozenDirectionPolynomial (q:ℕ)
    (i:Fin q→Fin (Module.finrank ℝ (ℝ×Model))) (z:ℝ×Model):ℝ :=
  ∏j,(Module.finBasis ℝ (ℝ×Model)).repr z (i j)

private theorem frozenDirectionPolynomial_smooth (q:ℕ)
    (i:Fin q→Fin (Module.finrank ℝ (ℝ×Model))) :
    ContDiff ℝ ∞ (frozenDirectionPolynomial (n:=n) q i) := by
  classical
  let b:=Module.finBasis ℝ (ℝ×Model)
  change ContDiff ℝ ∞ (fun z:ℝ×Model=>∏j,(b.coord (i j)).toContinuousLinearMap z)
  fun_prop

/-- The affine direction in the width track is (1,-y). After taking
any number of offset derivatives its q-fold coordinate product grows
at most like (1+‖y‖)^q, with a constant fixed before the Gaussian. -/
private theorem frozenDirectionPolynomial_price (q b:ℕ) :
    ∃P₀>0,∀(i:Fin q→Fin (Module.finrank ℝ (ℝ×Model))) (y:Model) (j:ℕ),j≤b →
      ‖iteratedFDeriv ℝ j (fun t:Model=>frozenDirectionPolynomial q i (1,-t)) y‖≤P₀*(1+‖y‖)^q := by
  classical
  let Z:=ℝ×Model
  let labels:=Fin q→Fin (Module.finrank ℝ Z)
  let basis:=Module.finBasis ℝ Z
  let K:=closedBall (0:Z) 1
  choose C bound using fun (i:labels) (j:Fin (b+1))=>(isCompact_closedBall (0:Z) 1).exists_bound_of_continuousOn
    (f:=iteratedFDeriv ℝ j.val (frozenDirectionPolynomial q i))
    (((frozenDirectionPolynomial_smooth q i).iteratedFDeriv_right (m:=∞) (i:=j.val) (by simp)).continuous.continuousOn)
  let M₀:=1+∑p:labels×Fin (b+1),|C p.1 p.2|
  have mp:0<M₀:=by dsimp [M₀]; positivity
  refine ⟨M₀,mp,?_⟩
  intro i y j hj
  let P:=frozenDirectionPolynomial q i
  let a:=1+‖y‖
  have ha:1≤a:=by dsimp [a]; linarith [norm_nonneg y]
  have hp:0<a:=zero_lt_one.trans_le ha
  let e:Model→L[ℝ] Z:=-(ContinuousLinearMap.inr ℝ ℝ Model)
  have ne:‖e‖≤1:=by
    rw [show e=-(ContinuousLinearMap.inr ℝ ℝ Model) from rfl,norm_neg]
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    simp
  let p:Z:=(1,-y)
  let c:Z:=a⁻¹ • p
  let L:=a⁻¹ • e
  have nL:‖L‖≤1:=by
    rw [show L=a⁻¹ • e from rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
    exact (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ ha) (norm_nonneg e)).trans
      (by simpa only [one_mul] using ne)
  have nc:c∈K:=by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
    change a⁻¹*max ‖(1:ℝ)‖ ‖-y‖≤1
    rw [norm_one,norm_neg]
    calc
      _ ≤ a⁻¹*a:=mul_le_mul_of_nonneg_left (max_le ha (by dsimp [a];linarith)) (inv_nonneg.mpr hp.le)
      _=1:=inv_mul_cancel₀ hp.ne'
  have homo (z:Z):P (a•z)=a^q*P z:=by
    change (∏j,(basis.repr (a•z)) (i j))=a^q*∏j,basis.repr z (i j)
    simp [Finset.prod_mul_distrib]
  have identify (v:Model):P (1,-(y+v))=a^q • P (c+L v):=by
    have pe:a•(c+L v)=((1:ℝ),-(y+v)):=by
      dsimp only [c,L]
      rw [smul_add,smul_smul,mul_inv_cancel₀ hp.ne',one_smul,
        ContinuousLinearMap.smul_apply,smul_smul,mul_inv_cancel₀ hp.ne',one_smul]
      apply Prod.ext
      · change (1:ℝ) + -(0:ℝ) = 1; norm_num
      · change -y + -v = -(y + v); abel
    rw [←pe,homo,smul_eq_mul]
  have regP:=frozenDirectionPolynomial_smooth q i
  have reg:ContDiff ℝ ∞ (fun v:Model=>P (c+L v)):=regP.comp (contDiff_const.add L.contDiff)
  have hh:=iteratedFDeriv_comp_add_left (𝕜:=ℝ) (f:=fun t:Model=>P (1,-t)) j y 0
  have atZero:iteratedFDeriv ℝ j (fun v:Model=>P (1,-(y+v))) 0=
      (a^q) • ((iteratedFDeriv ℝ j P c).compContinuousLinearMap (fun _=>L)) := by
    rw [show (fun v:Model=>P (1,-(y+v)))=(fun v:Model=>(a^q) • P (c+L v)) from funext identify,
      iteratedFDeriv_const_smul_apply' (reg.contDiffAt.of_le (by simp))]
    simpa only [map_zero,add_zero] using congrArg (fun T:Model [×j]→L[ℝ] ℝ=>(a^q) • T)
      (material_affine_slice_jet P regP c L 0 j)
  rw [add_zero] at hh
  rw [←hh,atZero,norm_smul,Real.norm_of_nonneg (pow_nonneg hp.le _)]
  let j₀:Fin (b+1):=⟨j,by omega⟩
  have inc:=Finset.single_le_sum (f:=fun p:labels×Fin (b+1)=>|C p.1 p.2|)
    (fun p _=>abs_nonneg _) (Finset.mem_univ (i,j₀))
  have pp:‖iteratedFDeriv ℝ j P c‖≤M₀:=by
    apply (bound i j₀ c nc).trans
    exact (le_abs_self _).trans (inc.trans (by dsimp [M₀]; linarith))
  have contraction:‖(iteratedFDeriv ℝ j P c).compContinuousLinearMap (fun _=>L)‖≤M₀:=by
    apply ((iteratedFDeriv ℝ j P c).norm_compContinuousLinearMap_le (fun _:Fin j=>L)).trans
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) nL)).trans pp
  exact (mul_le_mul_of_nonneg_left contraction (pow_nonneg hp.le _)).trans_eq (mul_comm _ _)

private theorem frozen_constant_material_row_smooth {Z X B:Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (g:Z×X→B) (sg:ContDiff ℝ ∞ g)
    (p:Z) (q:ℕ) (dirs:Fin q→Z) :
    ContDiff ℝ ∞ (fun y:X=>iteratedFDeriv ℝ q (fun u:Z=>g (u,y)) p dirs) := by
  let L:=ContinuousLinearMap.inl ℝ Z X
  let ev:=ContinuousMultilinearMap.apply ℝ (fun _:Fin q=>Z×X) B (fun j=>L (dirs j))
  have row (y:X):iteratedFDeriv ℝ q (fun u:Z=>g (u,y)) p dirs=ev (iteratedFDeriv ℝ q g (p,y)):=by
    have pair (u:Z):((0:Z),y)+L u=(u,y):=by simp [L]
    simpa only [pair,ev,ContinuousMultilinearMap.apply_apply,ContinuousMultilinearMap.compContinuousLinearMap_apply] using
      congrArg (fun T:Z [×q]→L[ℝ] B=>T dirs) (material_affine_slice_jet g sg ((0:Z),y) L p q)
  simp_rw [row]
  exact ev.contDiff.comp ((sg.iteratedFDeriv_right (m:=∞) (i:=q) (by simp)).comp
    (contDiff_const.prodMk contDiff_id))

/-- Any requested lattice derivative of the genuine width coefficient.
At width zero the material point is z and the direction is (1,-y).
The early constant is independent of the material map and its scale;
only q derivatives of that map are used. -/
theorem frozen_gaussian_width_coefficient (rate cap:ℝ) (positive:0<rate) (test:Fin n)
    (slot:(Model×Model)⊕Option Model) (q k N₁:ℕ) :
    let F:=translatedPacketSlot (groundParameterMenu n rate cap positive) slot
    ∃C₁>0,∀(param:(ℝ×Model)→GroundParameterSpace n),ContDiff ℝ ∞ param →
      ∀z:Model,∀v:{s:ℝ//0<s},∀L:ℝ,1≤L→
      param (0,z)∈(groundParameterMenu n rate cap positive).parameters →
      (∀j,1≤j → j≤q→(v:ℝ)^j*‖iteratedFDeriv ℝ j param (0,z)‖≤L) →
      let coeff:=fun y:Model=>iteratedDeriv q (fun s:ℝ=>
        originalOffsetDifferential F k (param (s,z-s•y),y)) 0
      ContDiff ℝ ∞ coeff ∧ ∀y:Model,∀b≤N₁,(v:ℝ)^q*‖iteratedFDeriv ℝ b coeff y‖≤
        C₁*L^q*Real.exp (-(rate/4)*‖y‖^2) := by
  classical
  intro F
  obtain ⟨A,hA,poly⟩:=frozenDirectionPolynomial_price (n:=n) q N₁
  let Z:=ℝ×Model
  let ix:=Fin (Module.finrank ℝ Z)
  let basis:=Module.finBasis ℝ Z
  let dirs:=fun (i:Fin q → ix) (j:Fin q)=>basis (i j)
  let cost:=fun (b:ℕ)=>groundParameterPrice rate cap positive 1 one_pos test slot (k+b+q) 0
  let maxCost:=1+∑b∈Finset.range (N₁+1),|cost b|
  let m:=1+∑i:Fin q → ix,∏j,‖dirs i j‖
  let T:ℝ:=1+∑b∈Finset.range (N₁+1),∑j∈Finset.range (b+1),(b.choose j:ℝ)
  let factor:ℝ:=(q.factorial:ℝ)*Real.exp (1+1/(2*(rate/2)))
  let C₁:=T*A*(q.factorial:ℝ)*maxCost*m*factor
  have mc:0<maxCost:=by dsimp [maxCost]; positivity
  have mm:0<m:=by dsimp [m]; positivity
  have tt:0<T:=by dsimp [T]; positivity
  have ff:0<factor:=by dsimp [factor]; positivity
  refine ⟨C₁,by dsimp [C₁]; positivity,?_⟩
  intro param sp z v L one member inner coeff
  have full:ContDiff ℝ ∞ F:=by
    cases slot with
    | inl uv=>exact (groundParameterMenu n rate cap positive).fullSlot_smooth _ _
    | inr u=>exact (positionMassRead_price _ (groundParameterMenu_plateau _ _ _) test u 0).1
  let g:=fun p:Z×Model=>originalOffsetDifferential F k (param p.1,p.2)
  have sg:ContDiff ℝ ∞ g:=(originalOffsetDifferential_regular F full k).comp ((sp.comp contDiff_fst).prodMk contDiff_snd)
  let u:=fun y:Model=>((1:ℝ),-y)
  let dirPoly:=fun (i:Fin q → ix) (y:Model)=>frozenDirectionPolynomial q i (u y)
  let ro:=fun (i:Fin q → ix) (y:Model)=>iteratedFDeriv ℝ q (fun a:Z=>g (a,y)) (0,z) (dirs i)
  let term:=fun (i:Fin q → ix) (y:Model)=>dirPoly i y • ro i y
  have ds (i:Fin q → ix):ContDiff ℝ ∞ (dirPoly i):=
    (frozenDirectionPolynomial_smooth q i).comp (contDiff_const.prodMk contDiff_id.neg)
  have rs (i:Fin q → ix):ContDiff ℝ ∞ (ro i):=frozen_constant_material_row_smooth g sg (0,z) q (dirs i)
  have ts (i:Fin q → ix):ContDiff ℝ ∞ (term i):=(ds i).smul (rs i)
  have same:coeff=fun y:Model=>∑i:Fin q → ix,term i y:=by
    funext y
    let G:=fun t:Z=>g (t,y)
    have reg:ContDiff ℝ ∞ G:=sg.comp (contDiff_id.prodMk contDiff_const)
    have path:(fun s:ℝ=>originalOffsetDifferential F k (param (s,z-s•y),y))=
        GlobalEmbedding.Offline.lineProfile G (0,z) (u y):=by
      funext s
      change _=originalOffsetDifferential F k (param ((0:ℝ)+s•1,z+s•(-y)),y)
      simp [sub_eq_add_neg,smul_neg]
    change iteratedDeriv q _ 0=_
    rw [path,GlobalEmbedding.Offline.lineProfile_iteratedDeriv reg _ _ _ (by simp) 0]
    simpa [term,dirPoly,ro,dirs,frozenDirectionPolynomial,G,g,u] using
      frozen_direction_expansion q (iteratedFDeriv ℝ q G (0,z)) (u y)
  rw [same]
  refine ⟨ContDiff.sum (fun i _=>ts i),?_⟩
  intro y b hb
  let weight:=(v:ℝ)^q
  let phi:=Real.exp (-(rate/2)*‖y‖^2)
  let out:=Real.exp (-(rate/4)*‖y‖^2)
  have absorb:(1+‖y‖)^q*phi≤factor*out:=by
    simpa only [phi,factor,out,show rate/2/2=rate/4 by ring] using
      absorb_gaussian_power q (half_pos positive) ‖y‖ (norm_nonneg _)
  have subCost {j:ℕ} (hj:j≤N₁):cost j≤maxCost:=by
    have inc:=Finset.single_le_sum (f:=fun j=>|cost j|) (fun _ _=>abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    exact (le_abs_self _).trans (inc.trans (by dsimp [maxCost]; linarith))
  let mult:ℝ:=∑j∈Finset.range (b+1),(b.choose j:ℝ)
  have mt:mult≤T:=by
    have inc:=Finset.single_le_sum (f:=fun b=>∑j∈Finset.range (b+1),(b.choose j:ℝ))
      (fun _ _=>by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hb))
    exact inc.trans (by dsimp [T];linarith)
  have oneTerm (i:Fin q → ix):
      weight*‖iteratedFDeriv ℝ b (term i) y‖≤
        mult*A*(q.factorial:ℝ)*maxCost*(∏j,‖dirs i j‖)*factor*L^q*out:=by
    have leib:=norm_iteratedFDeriv_smul_le (ds i) (rs i) y (n:=b) (by simp)
    apply (mul_le_mul_of_nonneg_left leib (pow_nonneg v.property.le q)).trans
    rw [Finset.mul_sum]
    calc
      _≤∑j∈Finset.range (b+1),(b.choose j:ℝ)*
          (A*(q.factorial:ℝ)*maxCost*(∏j,‖dirs i j‖)*factor*L^q*out):=by
        apply Finset.sum_le_sum
        intro j hj
        have jj:=Finset.mem_range.mp hj
        have r₀:=frozen_gaussian_mixed_coefficient rate cap positive test slot q k (b-j) param sp
          (0,z) v L one member inner y (dirs i)
        have r₁:weight*‖iteratedFDeriv ℝ (b-j) (ro i) y‖≤
            ((q.factorial:ℝ)*maxCost*L^q)*(∏t,‖dirs i t‖)*phi:=by
          apply r₀.trans
          have zL:0≤L:=zero_le_one.trans one
          dsimp only [phi]
          gcongr
          exact subCost (by omega : b-j≤N₁)
        calc
          _=(b.choose j:ℝ)*(‖iteratedFDeriv ℝ j (dirPoly i) y‖*
              (weight*‖iteratedFDeriv ℝ (b-j) (ro i) y‖)):=by ring
          _≤(b.choose j:ℝ)*((A*(1+‖y‖)^q)*(((q.factorial:ℝ)*maxCost*L^q)*(∏t,‖dirs i t‖)*phi)):=
            mul_le_mul_of_nonneg_left (mul_le_mul (poly i y j (by omega)) r₁
              (mul_nonneg (pow_nonneg v.property.le _) (norm_nonneg _)) (by positivity)) (by positivity)
          _=(b.choose j:ℝ)*(A*(q.factorial:ℝ)*maxCost*(∏t,‖dirs i t‖)*L^q)*
              ((1+‖y‖)^q*phi):=by ring
          _≤_ := (mul_le_mul_of_nonneg_left absorb (by have zL:0≤L:=zero_le_one.trans one; positivity)).trans_eq (by ring)
      _ = _ := by rw [←Finset.sum_mul];dsimp [mult];ring
  rw [iteratedFDeriv_fun_sum_apply (fun i _=>(ts i).contDiffAt.of_le (by simp))]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg v.property.le _)).trans
  rw [Finset.mul_sum]
  apply (Finset.sum_le_sum (fun i _=>oneTerm i)).trans
  have mass: (∑i:Fin q → ix,∏j,‖dirs i j‖)≤m:=by dsimp [m];linarith
  have zL:0≤L:=zero_le_one.trans one
  calc
    _ = mult*A*(q.factorial:ℝ)*maxCost*(∑i:Fin q → ix,∏j,‖dirs i j‖)*factor*L^q*out:=by
      simp only [Finset.mul_sum,Finset.sum_mul]
    _ ≤ _ := by dsimp [C₁,out];gcongr


theorem compact_param_integral_smooth
    {Θ P X B : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (μ : Measure Θ) [IsFiniteMeasure μ] (key : Θ → P) (ck : Continuous key)
    (F : P × X → B) (sf : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun x : X => ∫ θ : Θ, F (key θ, x) ∂μ) := by
  apply contDiff_infty.mpr
  intro m
  let obs : NativeMeanObservation Θ X B m :=
    { domain := univ, openDomain := isOpen_univ, window := ∅, compact := isCompact_empty,
      inside := empty_subset _,
      field := fun θ x => F (key θ, x),
      regular := fun θ => (sf.comp (contDiff_const.prodMk contDiff_id)).contDiffOn,
      joint := fun j _ => by
        let L := ContinuousLinearMap.inr ℝ P X
        let pull : (P × X [×j]→L[ℝ] B) →L[ℝ] (X [×j]→L[ℝ] B) :=
          ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => L)
        have c : Continuous (fun w : X × Θ => (key w.2, w.1)) :=
          (ck.comp continuous_snd).prodMk continuous_fst
        apply (pull.continuous.comp ((sf.iteratedFDeriv_right (m := ∞) (i := j) (by simp)).continuous.comp c)).continuousOn.congr
        intro w _
        have htr (u : X) : (key w.2, (0 : X)) + L u = (key w.2, u) := by simp [L]
        change _ = (iteratedFDeriv ℝ j F (key w.2, w.1)).compContinuousLinearMap (fun _ => L)
        simpa only [htr] using material_affine_slice_jet F sf (key w.2, 0) L w.1 j }
  exact contDiffOn_univ.mp (obs.mean_regular μ)

/-- The complete derivative of the cutoff-free packet coefficient
after integrating over its original compact Haar law. The integer
order of the offset quadrature does not enter the material budget. -/
theorem original_frozen_haar_coefficient {Ω:Type} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω]
    [FiniteDimensional ℝ Ω] [MeasurableSpace Ω] [BorelSpace Ω] {Kθ:Set Ω}
    (μ:Measure ↥Kθ) [IsFiniteMeasure μ] (compact:IsCompact Kθ)
    (rate cap:ℝ) (positive:0<rate) (test:Fin n) (slot:(Model×Model)⊕Option Model) (q k N₁:ℕ) :
    let C₁:=(frozen_gaussian_width_coefficient rate cap positive test slot q k N₁).choose
    ∀A:GrowingPrimaryMenu (Fin 1) (Ω×(ℝ×Model)) n,
      A.cutoff=(groundParameterMenu n rate cap positive).cutoff →
      A.coordinate=(groundParameterMenu n rate cap positive).coordinate →
      A.grade=(groundParameterMenu n rate cap positive).grade →
      A.powers=(groundParameterMenu n rate cap positive).powers →
      ∀z:Model,∀v:{s:ℝ//0<s},∀gain L:ℝ,0<gain→1≤L →
        let par:=fun w:Ω×(ℝ×Model)=>normalizedGroundParameter gain (A.mark w)
        (∀θ∈Kθ,par (θ,(0,z))∈(groundParameterMenu n rate cap positive).parameters) →
        (∀θ∈Kθ,∀j≤q,(v:ℝ)^j*‖iteratedFDeriv ℝ j par (θ,(0,z))‖≤L) →
        let coeff:=fun y:Model=>iteratedDeriv q (frozenSlotTrack μ (translatedPacketSlot A slot) k z y) 0
        ContDiff ℝ ∞ coeff ∧ ∀b≤N₁,∀y:Model,(v:ℝ)^q*‖iteratedFDeriv ℝ b coeff y‖≤
          gain*μ.real univ*C₁*L^q*Real.exp (-(rate/4)*‖y‖^2) := by
  classical
  letI : CompactSpace ↥Kθ:=isCompact_iff_compactSpace.mp compact
  intro C₁
  have priced:=(frozen_gaussian_width_coefficient rate cap positive test slot q k N₁).choose_spec.2
  intro A cut coords grades powers z v gain L hg hl par member paid coeff
  let F:=translatedPacketSlot (groundParameterMenu n rate cap positive) slot
  let src:=translatedPacketSlot A slot
  have sp:ContDiff ℝ ∞ par:=normalized_parameter_smooth A.mark A.smoothMark gain
  have sF:ContDiff ℝ ∞ F:=by
    cases slot with
    | inl uv=>exact (groundParameterMenu n rate cap positive).fullSlot_smooth _ _
    | inr u=>exact (positionMassRead_price _ (groundParameterMenu_plateau _ _ _) test u 0).1
  have ident (p:Ω×(ℝ×Model)) (y:Model):src (p,y)=gain • F (par p,y):=by
    simpa only [cut_slot_at_zero A test slot,cut_slot_at_zero _ test slot,smul_eq_mul] using
      ground_parameter_cut_slot A rate cap positive gain hg cut coords grades powers test slot 0 p y
  have ssrc:ContDiff ℝ ∞ src:=by
    have all:src=fun w:(Ω×(ℝ×Model))×Model=>gain • F (par w.1,w.2):=funext (fun w=>ident w.1 w.2)
    rw [all]
    exact (sF.comp ((sp.comp contDiff_fst).prodMk contDiff_snd)).const_smul _
  let off:=originalOffsetDifferential F k
  let field:=fun (p:Ω×Model) (s:ℝ)=>off (par (p.1,(s,z-s•p.2)),p.2)
  let frozen:=fun p:Ω×Model=>iteratedDeriv q (field p) 0
  have sf:ContDiff ℝ ∞ (fun w:ℝ×(Ω×Model)=>field w.2 w.1):=by
    apply (originalOffsetDifferential_regular F sF k).comp
    exact (sp.comp (show ContDiff ℝ ∞ (fun w:ℝ×(Ω×Model)=>(w.2.1,(w.1,z-w.1•w.2.2))) by fun_prop)).prodMk
      (contDiff_snd.comp contDiff_snd)
  have sr:ContDiff ℝ ∞ frozen:=zero_width_derivative_smooth _ sf q
  have fiber (θ:Ω) (s:ℝ) (y:Model):packetFrozenJet k src ((θ,(s,z-s•y)),y)=gain • field (θ,y) s:=by
    have sf0 : ContDiff ℝ ∞ (fun u:Model=>F (par (θ,(s,z-s•y)),u)) :=
      sF.comp (contDiff_const.prodMk contDiff_id)
    rw [←packetFrozenJet_read k src ssrc,show (fun u:Model=>src ((θ,(s,z-s•y)),u))=
      (fun u:Model=>gain • F (par (θ,(s,z-s•y)),u)) from funext (ident _),
      iteratedFDeriv_const_smul_apply' (sf0.contDiffAt.of_le (by simp))]
    rfl
  have transfer:coeff=fun y:Model=>gain • (∫θ:Kθ,frozen (θ.val,y) ∂μ):=by
    funext y
    have trk:frozenSlotTrack μ src k z y=fun s:ℝ=>gain • (∫θ:Kθ,field (θ.val,y) s ∂μ):=by
      funext s
      simp only [frozenSlotTrack,fiber,integral_smul]
    let jF:=fun t:Ω×ℝ=>field (t.1,y) t.2
    have sj:ContDiff ℝ ∞ jF:=sf.comp (contDiff_snd.prodMk (contDiff_fst.prodMk contDiff_const))
    change iteratedDeriv q (frozenSlotTrack μ src k z y) 0=_
    let mean:=fun s:ℝ=>∫θ:Kθ,jF (θ.val,s) ∂μ
    have sm:ContDiff ℝ ∞ mean:=compact_param_integral_smooth μ (Subtype.val : Kθ→Ω) continuous_subtype_val jF sj
    rw [trk]
    change iteratedDeriv q (fun s=>gain • mean s) 0=_
    rw [iteratedDeriv_eq_iteratedFDeriv,iteratedFDeriv_const_smul_apply' (sm.contDiffAt.of_le (by simp)),
      _root_.smul_apply,←iteratedDeriv_eq_iteratedFDeriv]
    exact congrArg (gain • ·) (compactAngle_deriv μ (Subtype.val : Kθ→Ω) continuous_subtype_val jF sj q 0)
  rw [transfer]
  have sm:ContDiff ℝ ∞ (fun y:Model=>∫θ:Kθ,frozen (θ.val,y) ∂μ):=
    compact_param_integral_smooth μ (Subtype.val : Kθ→Ω) continuous_subtype_val frozen sr
  refine ⟨sm.const_smul _,?_⟩
  intro b hb y
  rw [iteratedFDeriv_const_smul_apply' (sm.contDiffAt.of_le (by simp)),norm_smul,Real.norm_of_nonneg hg.le]
  let H:=fun θ:Kθ=>iteratedFDeriv ℝ b (fun t:Model=>frozen (θ.val,t)) y
  have averaged:iteratedFDeriv ℝ b (fun y:Model=>∫θ:Kθ,frozen (θ.val,y) ∂μ) y=∫θ:Kθ,H θ ∂μ:=by
    let obs:NativeMeanObservation ↥Kθ Model ((Model [×k]→L[ℝ] ℝ)) b :=
      { domain:=univ,openDomain:=isOpen_univ,window:=∅,compact:=isCompact_empty,inside:=empty_subset _
        field:=fun θ t=>frozen (θ.val,t)
        regular:=fun θ=>(sr.comp (contDiff_const.prodMk contDiff_id)).contDiffOn
        joint:=by
          intro l _
          exact (((originalOffsetDifferential_regular frozen sr l).continuous.comp
            ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)).continuousOn) }
    exact obs.mean_jet μ b (Nat.le_succ b) (mem_univ y)
  rw [averaged]
  let bound:=C₁*L^q*Real.exp (-(rate/4)*‖y‖^2)
  have pos:0<(v:ℝ)^q:=pow_pos v.property _
  have point (θ:↥Kθ):‖H θ‖≤bound/(v:ℝ)^q:=by
    let g:=fun w:ℝ×Model=>par (θ.val,w)
    have ss:ContDiff ℝ ∞ g:=sp.comp (contDiff_const.prodMk contDiff_id)
    have inner (l:ℕ) (_hl:1≤l) (lh:l≤q):(v:ℝ)^l*‖iteratedFDeriv ℝ l g (0,z)‖≤L:=
      (mul_le_mul_of_nonneg_left (by simpa only [norm_iteratedFDeriv_zero,Nat.add_zero,originalOffsetDifferential] using
        (originalOffsetDifferential_bound par sp l 0 (θ.val,(0,z)))) (pow_nonneg v.property.le l)).trans
          (paid θ.val θ.property l lh)
    have right:=(priced g ss z v L hl (member θ.val θ.property) inner).2 y b hb
    exact (le_div_iff₀ pos).mpr (by simpa only [mul_comm _ ((v:ℝ)^q)] using right)
  have avg:=norm_integral_le_of_norm_le_const (μ:=μ) (ae_of_all _ point)
  calc
    _ ≤ (v:ℝ)^q*(gain*((bound/(v:ℝ)^q)*μ.real univ)):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left avg hg.le) pos.le
    _ = _ := by dsimp [bound];field_simp [pos.ne']

/-- Apply the native translated-lattice rule to a complete tensor
coefficient. Its Gaussian jet bounds construct the actual Schwartz map. -/
theorem frozen_gaussian_grid {B:Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (rate:ℝ) (positive:0<rate) (N:ℕ) (f:Model→B) (reg:ContDiff ℝ ∞ f)
    (fee:ℕ→ℝ) (nn:∀k,0≤fee k)
    (paid:∀k:ℕ,∀y:Model,‖iteratedFDeriv ℝ k f y‖≤fee k*Real.exp (-rate*‖y‖^2)) :
    let C₁:=(exists_translated_lattice_quadrature_bound_banach.{0} n N).choose
    ∀mesh:ℝ,0<mesh → mesh≤1→∀shift:Model,
      ‖mesh^n • (∑'m:Fin n→ℤ,f (shift+mesh • nativeIntegerPoint m))-∫y:Model,f y‖≤
        C₁*mesh^N*(∑l∈Finset.range (N+n+1+1),fee l)*∫y:Model,Real.exp (-rate*‖y‖^2) := by
  intro C₁ mesh hmesh small shift
  let sch:SchwartzMap Model B:=
    { toFun:=f, smooth':=reg
      decay':=by
        intro k j
        let P:ℝ:=(k.factorial:ℝ)*Real.exp (1+1/(2*rate))
        refine ⟨fee j*P,?_⟩
        intro y
        have absb:=absorb_gaussian_power k positive ‖y‖ (norm_nonneg _)
        have unit:Real.exp (-(rate/2)*‖y‖^2)≤1:=Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
        have pow:‖y‖^k≤(1+‖y‖)^k:=pow_le_pow_left₀ (norm_nonneg _) (by linarith) k
        calc
          _≤(1+‖y‖)^k*(fee j*Real.exp (-rate*‖y‖^2)):=
            mul_le_mul pow (paid j y) (norm_nonneg _) (by positivity)
          _=fee j*((1+‖y‖)^k*Real.exp (-rate*‖y‖^2)):=by ring
          _≤fee j*(P*Real.exp (-(rate/2)*‖y‖^2)):=mul_le_mul_of_nonneg_left absb (nn j)
          _≤_:=mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by dsimp [P];positivity) unit) (nn j) }
  have actual:=(exists_translated_lattice_quadrature_bound_banach.{0} n N).choose_spec.2 B sch mesh shift hmesh small
  have ints (l:ℕ): (∫y:Model,‖iteratedFDeriv ℝ l f y‖)≤fee l*∫y:Model,Real.exp (-rate*‖y‖^2):=by
    have integrable:Integrable (fun y:Model=>fee l*Real.exp (-rate*‖y‖^2)):=
      (integrable_floor_gaussian n positive).const_mul _
    have cont:Continuous (fun y:Model=>‖iteratedFDeriv ℝ l f y‖):=
      (reg.iteratedFDeriv_right (m:=∞) (i:=l) (by simp)).continuous.norm
    have first:Integrable (fun y:Model=>‖iteratedFDeriv ℝ l f y‖):=
      integrable.mono' cont.aestronglyMeasurable (ae_of_all _ fun y=>by simpa using paid l y)
    simpa only [integral_const_mul] using integral_mono first integrable (paid l)
  apply actual.trans
  rw [mul_assoc (C₁*mesh^N),Finset.sum_mul]
  change C₁ * mesh ^ N * ∑ l ∈ Finset.range (N + n + 1 + 1), ∫ y : Model, ‖iteratedFDeriv ℝ l f y‖ ≤ _
  apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun l _=>ints l))
    (mul_nonneg ((exists_translated_lattice_quadrature_bound_banach.{0} n N).choose_spec.1.le) (pow_nonneg hmesh.le _))


end FrozenGaussianCoefficients


theorem smooth_width_spatial_exchange {X:Type} {B:Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (g:ℝ×X→B) (sg:ContDiff ℝ ∞ g) (j k:ℕ) (z:X) :
    iteratedDeriv j (fun a:ℝ=>iteratedFDeriv ℝ k (fun x:X=>g (a,x)) z) 0 =
      iteratedFDeriv ℝ k (fun x:X=>iteratedDeriv j (fun a:ℝ=>g (a,x)) 0) z := by
  let p₀:ℝ×X:=(0,z)
  let I:=ContinuousLinearMap.inl ℝ ℝ X
  let J:=ContinuousLinearMap.inr ℝ ℝ X
  let Q:=fun (a:ℝ) (x:X)=>g (a,x)
  let H:=fun x:X=>iteratedDeriv j (fun a=>Q a x) 0
  have hMx:=material_mixed_slices isOpen_univ g sg.contDiffOn (p:=p₀) (mem_univ _) I J j k (fun _=>1)
  have inWX (a : ℝ) (b : X) : p₀ + I a + J b = (a,z+b) := by
    apply Prod.ext <;> simp [p₀,I,J]
  have inXW (b : X) (a : ℝ) : p₀ + J b + I a = (a,z+b) := by
    apply Prod.ext <;> simp [p₀,I,J]
  have lf : (fun a : ℝ ↦ iteratedFDeriv ℝ k (fun b : X ↦ g (p₀+I a+J b)) 0) =
      (fun a ↦ iteratedFDeriv ℝ k (Q a) z) := by
    funext a
    simp only [inWX]
    exact (iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := Q a) k z 0).trans
      (congrArg (iteratedFDeriv ℝ k (Q a)) (add_zero z))
  have rf : (fun b : X ↦ iteratedFDeriv ℝ j (fun a : ℝ ↦ g (p₀+J b+I a)) 0 (fun _ ↦ 1)) =
      (fun b : X ↦ H (z+b)) := by
    funext b
    simp only [inXW,H,Q,iteratedDeriv_eq_iteratedFDeriv]
  rw [lf,rf,iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := H) k z 0,add_zero] at hMx

  simpa only [H,Q,iteratedDeriv_eq_iteratedFDeriv] using hMx

/-- A genuine smooth width polynomial has spatial derivative equal to
the width polynomial of the complete spatial derivative. -/
theorem spatial_jet_width_polynomial {X:Type} {B:Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (f:ℝ×X→B) (hf:ContDiff ℝ ∞ f) (q k:ℕ) (d:ℝ) (z:X) :
    iteratedFDeriv ℝ k (fun x:X=>materialTaylorPolynomial q (fun s:ℝ=>f (s,x)) d) z =
      materialTaylorPolynomial q (fun s:ℝ=>iteratedFDeriv ℝ k (fun x:X=>f (s,x)) z) d := by
  let term (j:ℕ) (x:X):=(d^j*(j.factorial:ℝ)⁻¹) • iteratedDeriv j (fun s:ℝ=>f (s,x)) 0
  have eq : (fun x:X=>materialTaylorPolynomial q (fun s:ℝ=>f (s,x)) d)=
      ∑j∈Finset.range (q+1),term j := by funext x; simp [materialTaylorPolynomial,term,Finset.sum_apply]
  have reg (j:ℕ) : ContDiff ℝ ∞ (term j):=(zero_width_derivative_smooth f hf j).const_smul _
  rw [eq,iteratedFDeriv_sum_apply (fun j _=>(reg j).contDiffAt.of_le (by simp))]
  unfold materialTaylorPolynomial
  apply Finset.sum_congr rfl
  intro j _
  unfold term
  rw [iteratedFDeriv_const_smul_apply' ((zero_width_derivative_smooth f hf j).contDiffAt.of_le (by simp)),
    ←smooth_width_spatial_exchange f hf j k z]

end SmoothWidthExchange
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
