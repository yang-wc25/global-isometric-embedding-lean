import CriticalEmbedding.Feedback.FailedRadialRoom
import CriticalEmbedding.Feedback.PhysicalGridGeometry

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open scoped Classical ContDiff Topology BigOperators NNReal

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M]

open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily Installation.TerminalMetricBudget.InstalledPacket
local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,Model)
set_option maxHeartbeats 7200000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 12000

open GaussianPrimary Metric
open scoped MeasureTheory
@[reducible] private local instance (priority := 2500) registeredTicketRiemannianENorm
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) : M → Type _)] (x : M) :
    ENorm (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) x) :=
  letI : NormedAddCommGroup (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
  SeminormedAddGroup.toESeminormedAddMonoid.toENorm
variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "Pos" => {s:ℝ // 0<s}
local notation "X" => CriticalEmbedding.E n

/-- The exact ticket of each two-band node, including the singleton Gaussian
slot. Flattening both bands keeps both inverses for subsequent phase reads. -/
def registered_node_ticket {I : Type*} [Fintype I]
    (G : Fin 2 → I → Type*) [∀ t i, Fintype (G t i)] (slots : ℕ) :
    let lay := fun t => Σ p : (Σ i : I, Fin (Fintype.card (G t i))), Fin 1 × Fin slots
    (Σ t : Fin 2, Σ i : I, G t i × Fin slots) ≃ (Σ t : Fin 2, Fin (Fintype.card (lay t))) := by
  intro lay
  refine ⟨fun a => ⟨a.1,Fintype.equivFin (lay a.1)
    ⟨⟨a.2.1,Fintype.equivFin (G a.1 a.2.1) a.2.2.1⟩,0,a.2.2.2⟩⟩,
    fun a =>
      let u := (Fintype.equivFin (lay a.1)).symm a.2
      ⟨a.1,u.1.1,(Fintype.equivFin (G a.1 u.1.1)).symm u.1.2,u.2.2⟩,?_,?_⟩
  · rintro ⟨t,i,k,j⟩
    simp only [Equiv.symm_apply_apply]
  · rintro ⟨t,l⟩
    obtain ⟨⟨⟨i,k⟩,s,j⟩,rfl⟩ := (Fintype.equivFin (lay t)).surjective l
    have hs : s = 0 := Subsingleton.elim _ _
    subst s
    simp only [Equiv.symm_apply_apply,Equiv.apply_symm_apply]

#print axioms registered_node_ticket

/-- Freeze the actual chart change. Outside the common compact windows
the extension has no duty and is taken to be the identity. -/
theorem registered_ticket_coordinate
    (site : MixedPhysicalSite (ℕ⊕ℕ) L n M) (i j : L) (y : Model) :
    let e := site.chart i
    let b := site.chart j
    let cost := chargedReferenceJacobianPrice site.atlas ⟨site.window,site.closed,site.inside⟩
    let J := fderiv ℝ ((b:M→Model) ∘ (e.symm:Model→M)) y
    ∃ T : StrongDual ℝ Model ≃L[ℝ] StrongDual ℝ Model,
      1 ≤ cost ∧ ‖T.symm.toContinuousLinearMap‖ ≤ cost ∧
      (y ∈ e.target → e.symm y ∈ site.window i → e.symm y ∈ site.window j →
        ∀ v : StrongDual ℝ Model, T v = v.comp J) := by
  intro e b cost J
  let bill := compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart
    site.window (fun k => (site.closed k).isCompact) site.inside 2
  have enough : bill.choose ≤ cost := le_max_right _ _
  have unit := bill.choose_spec.1.trans enough
  by_cases active : y ∈ e.target ∧ e.symm y ∈ site.window i ∧ e.symm y ∈ site.window j
  case neg =>
    exact ⟨ContinuousLinearEquiv.refl ℝ _,unit,
      (ContinuousLinearMap.norm_id_le (𝕜:=ℝ) (E:=StrongDual ℝ Model)).trans unit,
      fun h u v => (active ⟨h,u,v⟩).elim⟩
  obtain ⟨hy,here,there⟩ := active
  have he := nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
  have hb := nativeChart_mem_maximalAtlas (site.atlas.smoothChart j) (site.center j) site.scale
  have hj : e.symm y ∈ b.source := site.inside j there
  let z := b (e.symm y)
  have hz : z ∈ b.target := b.map_source hj
  have idz : b.symm z = e.symm y := b.left_inv hj
  have hi : b.symm z ∈ e.source := idz.symm ▸ e.map_target hy
  let K := fderiv ℝ ((e:M→Model) ∘ (b.symm:Model→M)) z
  have right : J.comp K = ContinuousLinearMap.id ℝ Model :=
    registered_center_jacobian_right e b he hb y hy hj
  have left : K.comp J = ContinuousLinearMap.id ℝ Model := by
    have back := registered_center_jacobian_right b e hb he z hz hi
    change K.comp (fderiv ℝ ((b:M→Model) ∘ (e.symm:Model→M)) (e (b.symm z))) = _ at back
    rw [idz,e.right_inv hy] at back
    exact back
  let F : StrongDual ℝ Model →L[ℝ] StrongDual ℝ Model := (ContinuousLinearMap.compL ℝ Model Model ℝ).flip J
  let G : StrongDual ℝ Model →L[ℝ] StrongDual ℝ Model := (ContinuousLinearMap.compL ℝ Model Model ℝ).flip K
  let iso : StrongDual ℝ Model ≃ₗ[ℝ] StrongDual ℝ Model :=
    { F.toLinearMap with
      invFun := G
      left_inv := by
        intro v
        change v.comp (J.comp K) = v
        rw [right,ContinuousLinearMap.comp_id]
      right_inv := by
        intro v
        change v.comp (K.comp J) = v
        rw [left,ContinuousLinearMap.comp_id] }
  refine ⟨iso.toContinuousLinearEquiv,unit,?_,fun _ _ _ v => rfl⟩
  have inv : ‖K‖ ≤ bill.choose := by
    have jets := bill.choose_spec.2 i j (site.center i) (site.center j) site.scale site.smallScale
      1 le_rfl (by decide) z hz (show b.symm z ∈ site.window i ∩ site.window j by
        rw [idz]; exact ⟨here,there⟩)
    simpa only [norm_iteratedFDeriv_one,pow_one] using jets
  apply ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans unit)
  intro v
  exact (v.opNorm_comp_le K).trans ((mul_comm _ _).le.trans
    (mul_le_mul_of_nonneg_right (inv.trans enough) (norm_nonneg _)))

#print axioms registered_ticket_coordinate


private theorem registered_ticket_same_chart
    (e : OpenPartialHomeomorph M Model) (y : Model) (hy : y ∈ e.target) :
    fderiv ℝ ((e:M→Model) ∘ (e.symm:Model→M)) y = ContinuousLinearMap.id ℝ Model := by
  have eq : (e:M→Model) ∘ (e.symm:Model→M) =ᶠ[𝓝 y] id := by
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    exact e.right_inv hz
  exact eq.fderiv_eq.trans (by simp only [fderiv_id])

section OriginalRegisterReading
open SignedPencils SignedPencils.P03 SignedPencils.P04
open Module MeasureTheory GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
open Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.PulseStageMetricBudget Installation.TerminalShapeBudget Incidence.ActualCopies
open scoped AtlasParameterInstances

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

variable {pos : 0<n} {inv : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos} {Nmin : Fin 2 → ℕ}
  {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
  {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
  {d ds : RetainedSite n (inv.beforePulse+1) → M → ℝ} {ε δ : ℝ}
  {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ} {code : Fin ((inv.beforePulse+1)*colors n) → ℝ}
  {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ} {weak : Fin 4 → M → ReferenceAmbient n}
  {fields : ReferencePulseFields (f:=f) weight weak}
  {g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _)}
  {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f:=f)
    (materialPulseInterval 4).2.1.le (fun (_:OldLine n) (_:M×ℝ) ↦ (1:ℝ)) B}
  {parameter : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
  {qFrame : ℕ} {names : Fin qFrame ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n))}
  {atlas : BufferedScalarAtlas L n M} {j₀ : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)}
  {met : S ≃L[ℝ] StrongDual ℝ S} {eb : Basis (Fin n) ℝ (CriticalEmbedding.E n)} {chart : L → M} {r δ₁ : ℝ}
  {δpos : 0 < δ₁} {δsmall : δ₁ ≤ r}

local notation "momentCore" idx =>
  nominalUnitChartCore (f:=f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ ↦ 1)
    B parameter (fun a x ↦ (fields.2.1 a x).2) (chart idx) j₀ g (originalCutoffBody atlas chart idx)
local notation "ordinaryLaw" idx => (fun (_ : momentCore idx) k ↦ (volume : Measure (NativeMarkSource 96 k)))
local notation "ordinaryBody" idx => (fun (_ : momentCore idx) k ↦ nativeSamplingUnitBall k)
local notation "packetAt" idx => (fun p ↦ nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code
  weight (fun _ _ ↦ 1) B spray parameter (fun a x ↦ (fields.2.1 a x).2) (chart idx) j₀ (Prod.fst p))

variable {cbk : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=parameter)
  (fields:=fields) j₀ basis₀ chart met eb (fun _ _ k ↦ (volume : Measure (NativeMarkSource 96 k)))
  (fun _ _ k ↦ nativeSamplingUnitBall k) r}
variable (fullBank : cbk.Anchors δ₁ δpos δsmall)

set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 420000
set_option maxRecDepth 18000

/-- The original radial ticket read through the actual change of charts.
No extra inverse price or freedom to replace the draw is needed. -/
theorem registered_radial_ticket_frequency
    {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L} {radius : ℝ}
    {R : ∀ p : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner p) j₀ met
      (nativeRadialLaws (ordinaryLaw (owner p))) (nativeRadialBodies (ordinaryBody (owner p))) radius p}
    (E₀ : ReachedGaussianPartition R)
    (o : L) (z₀ : Model) (seen : z₀ ∈ site.obs o) (i j : ↥E₀.labels)
    (slot : Fin (R j.val).packet.count)
    (trace : OriginalRadialRoomTrace (δ₁:=δ₁) fullBank (R j.val) true)
    {c₁ c₂ : Model} (w : Pos) (small : (w:ℝ) ≤ 1) {t₁ t₂ cut₁ cut₂ δ₀ A : ℝ}
    (first : ChargedLatticeLetterAt site (owner i.val) (R i.val).center c₁ (w:ℝ) t₁ cut₁
      ((site.chart o).symm z₀))
    (second : ChargedLatticeLetterAt site (owner j.val) (R j.val).center c₂ (w:ℝ) t₂ cut₂
      ((site.chart o).symm z₀))
    (center₁ : c₁ ∈ Metric.closedBall (R i.val).center (E₀.width i.val))
    (center₂ : c₂ ∈ Metric.closedBall (R j.val).center (E₀.width j.val))
    (wide : ∀ k : ↥E₀.labels, 8*(w:ℝ) ≤ E₀.width k.val) (step : t₁ ≤ 4*(w:ℝ))
    (hA : 1 ≤ A) (compare : ChargedAtlasComparisonNear site.atlas ⟨site.window,site.closed,site.inside⟩ δ₀ A)
    (collar : (site.scale:ℝ)*(t₁+cut₁) ≤ δ₀) (fit : A*(t₁+cut₁)+t₂ ≤ 4*(w:ℝ))
    (arity : Fin (R j.val).packet.count → ℕ) (shape : (R j.val).packet.arity = fun k => arity k+1)
    (node : radialMomentBody arity) (order J : ℕ) (firstOrder : 1 ≤ J)
    (rate value fee : ℝ) (feeNN : 0 ≤ fee) (valueNN : 0 ≤ value)
    (values : (R j.val).packet.PolynomialGaussianBounds radius rate value)
    (joint : ∀ S ⊆ (R j.val).packet.window, (R j.val).packet.JointCoefficientPrice J w S fee)
    (d₀ : ℝ) :
    let price := chargedReferenceJacobianPrice site.atlas ⟨site.window,site.closed,site.inside⟩
    let P := (R j.val).packet
    let θ₀ := radialMomentCommonRead P.sheet P.arity arity shape node
    let ob := site.chart o
    let e₁ := site.chart (owner i.val)
    let e₂ := site.chart (owner j.val)
    let ref := e₂ (e₁.symm c₁)
    let ξ := (trace.registered_sheet (anchors:=fullBank) slot).momentFrequency ref arity shape node
    let η := (((E₀.gaussian R order j).menu slot).mark θ₀ (d₀,c₂)).frequency
    let cross := fderiv ℝ ((e₂:M→Model) ∘ (e₁.symm:Model→M)) c₁
    let toFirst := fderiv ℝ ((e₁:M→Model) ∘ (ob.symm:Model→M)) z₀
    let toOther := fderiv ℝ ((e₂:M→Model) ∘ (ob.symm:Model→M)) z₀
    ref ∈ P.window ∧ e₁.symm c₁ ∈ site.window (owner i.val) ∧
      e₁.symm c₁ ∈ site.window (owner j.val) ∧
      ‖η.comp toOther - (ξ.comp cross).comp toFirst‖ ≤
        (fee*price+value*price^3)*((A*(t₁+cut₁)+t₂+cut₂)/(w:ℝ)) := by
  intro price P θ₀ ob e₁ e₂ ref ξ η cross toFirst toOther
  obtain ⟨visible,_,active,valid,_,_⟩ := E₀.charged_lattice_reference_window R first second
    (zero_le_one.trans hA) compare collar fit (wide j)
  have left := (interior_subset ((R i.val).source (subset_closure (((E₀.buffer i.val).2 center₁).1)))).2
  have right := (interior_subset ((R j.val).source (subset_closure active))).2
  change e₂.symm (e₂ (e₁.symm c₁)) ∈ site.window (owner j.val) at right
  rw [e₂.left_inv visible] at right
  refine ⟨valid,left,right,?_⟩
  exact OriginalRadialRoomTrace.charged_reference_frequency (anchors:=fullBank)
    E₀ o z₀ seen i j slot trace w small first second center₁ center₂ wide step hA compare collar fit
    (materialChartPart e₂ (E₀.part j)) (E₀.charts j).1 (E₀.charts j).2.1 (E₀.charts j).2.2.1
    order θ₀ d₀ J firstOrder rate value fee feeNN valueNN values joint

#print axioms registered_radial_ticket_frequency


/-- Choose the coordinate maps before the cubature packets. The two real
mesh enumerations, the occupied zones and all the per-letter comparisons
are then valid simultaneously, on the widened observation mask. -/
theorem registered_radial_ticket_window [DecidableEq L]
    {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L} {radius : ℝ}
    (Rᵣ : ∀ p : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner p) j₀ met
      (nativeRadialLaws (ordinaryLaw (owner p))) (nativeRadialBodies (ordinaryBody (owner p))) radius p)
    (Eᵣ : ReachedGaussianPartition Rᵣ)
    (trace : ∀ p, OriginalRadialRoomTrace (δ₁:=δ₁) fullBank (Rᵣ p) true)
    (order p N sheets degree slots:ℕ) (C₀:ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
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
    (early:∀i:↥Eᵣ.labels,(Rᵣ i.val).packet.PolynomialGaussianBounds radius rate value)
    (admitted:∀t i a,Eᵣ.admitsBand Rᵣ order par (x t) site.amplitude i a)
    (arity:∀i:↥Eᵣ.labels,Fin (Rᵣ i.val).packet.count→ℕ)
    (selected:∀i,(Rᵣ i.val).packet.arity=fun j=>arity i j+1)
    (A δ₀ fee : ℝ) (hA : 1 ≤ A) (hδ : 0 < δ₀) (feeNN : 0 ≤ fee) (vNN : 0 ≤ value)
    (compare : ChargedAtlasComparisonNear site.atlas ⟨site.window,site.closed,site.inside⟩ δ₀ A)
    (carried : ∀ o:L, tsupport (site.atlas.part o) ⊆ site.window o)
    (hJ : 1 ≤ N)
    (joint : ∀ i : ↥Eᵣ.labels, ∀ T ⊆ (Rᵣ i.val).packet.window,
      (Rᵣ i.val).packet.JointCoefficientPrice N w T fee) :
    let price := chargedReferenceJacobianPrice site.atlas ⟨site.window,site.closed,site.inside⟩
    let bill := fee*price + value*price^3
    let priceOne : 1 ≤ price := (compact_material_native_transition_price site.atlas.chart
      site.atlas.smoothChart site.window (fun k => (site.closed k).isCompact) site.inside 2).choose_spec.1.trans
        (le_max_right _ _)
    let priceNN := zero_le_one.trans priceOne
    let billNN : 0 ≤ bill := add_nonneg (mul_nonneg feeNN priceNN) (mul_nonneg vNN (pow_nonneg priceNN 3))
    let entry := (registered_wide_word_entry par A δ₀ site.atlas.radius bill hA hδ
      site.atlas.radius_pos billNN).2.2.choose
    let factor := 4*((n:ℝ)+1)*(1+A*(A*2+2))
    let C₁ := A*factor
    let e := blockExponent stage
    let h₀ := site.amplitude
    let span := (C₁+1)*(C₁*(2*(n+1:ℝ))+2*Real.sqrt (n:ℝ))
    let halo := span*h₀^(e/2-par.β)
    let big := factor*Real.sqrt (h₀^e)
    let d:=fun t:Fin 2=>(⟨Real.sqrt (h₀^(x t)),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩:{s:ℝ//0<s})
    let Sites:=fun t:Fin 2=>Σi:↥Eᵣ.labels,Eᵣ.chargedGridIndex Rᵣ i (step t)
    let Key:=Σt:Fin 2,Σi:↥Eᵣ.labels,Eᵣ.chargedGridIndex Rᵣ i (step t)×Fin slots
    let center:=fun a:Key=>physicalLatticeSite (step a.1:ℝ) a.2.2.1.2.val
    let zone:=chargedVisibleClusterZone site.chart (fun a:Key=>owner a.2.1.val) center
      (fun a:Key=>(Rᵣ a.2.1.val).packet.window) halo
    let own := fun a : Key => owner a.2.1.val
    let ref := fun (a k : Key) => site.chart (own k) ((site.chart (own a)).symm (center a))
    let baseRadius := ((n:ℝ)+1)*Real.sqrt (h₀^e)
    let sheet := fun a : Key => (trace a.2.1.val).registered_sheet (anchors:=fullBank) a.2.2.1.1
    1 ≤ price ∧ 0 < entry ∧ entry ≤ 1 ∧ (h₀ ≤ entry →
    0 ≤ halo ∧ halo ≤ (w:ℝ) ∧ ∃ b : Pos, (b:ℝ) = big ∧
    (site.scale:ℝ)*(A*(2*baseRadius)+2*baseRadius) ≤ δ₀ ∧
    2*materialGridRadius n b ≤ site.atlas.radius ∧
    (site.scale:ℝ)*((2*(n+1:ℝ))*(b:ℝ)) ≤ δ₀ ∧ A*((2*(n+1:ℝ))*(b:ℝ)) ≤ 4*(w:ℝ) ∧
    ∃ coord : Key → Key → StrongDual ℝ Model ≃L[ℝ] StrongDual ℝ Model,
    let idv := ContinuousLinearEquiv.refl ℝ (StrongDual ℝ Model)
    let chartRead := fun a k => if a=k then idv else
      if ‖(coord a k).symm.toContinuousLinearMap‖ ≤ price then coord a k else idv
    let rf := fun a k => if ref a k ∈ (Rᵣ k.2.1.val).packet.window then
      fun t : radialMomentBody (arity k.2.1) =>
        chartRead a k ((sheet k).momentFrequency (ref a k) (arity k.2.1) (selected k.2.1) t)
      else fun _ => 0
    ∀ (packets:∀t:Fin 2,∀v:Sites t,RadialFixedMomentPacket (arity v.1) degree slots)
      (other:Fin 2→(ℕ⊕ℕ)→M→ℝ) (later:Fin 2→(ℕ⊕ℕ)→ℝ),
      let index:=fun (t:Fin 2) (i:↥Eᵣ.labels)=>(Fintype.equivFin (Eᵣ.chargedGridIndex Rᵣ i (step t))).symm
      let atoms:=fun t i l=>Eᵣ.radialSiteMomentAtoms Rᵣ order i (arity i) (selected i) (packets t ⟨i,index t i l⟩)
      let prim:=fun t i=>Eᵣ.chargedGridPrimary Rᵣ order p C₀ par (band t) i (d t) (step t)
      let U:=fun t:Fin 2=>(⟨originalSiteLatticeWeight (atoms t) (prim t) (fun _=>(d t:ℝ)^2),
        sampledPrimaryLabel⟩:MixedPhysicalWeight (ℕ⊕ℕ) n M)
      let lay:=fun t:Fin 2=>Σp:(Σi:↥Eᵣ.labels,Fin (Fintype.card (Eᵣ.chargedGridIndex Rᵣ i (step t)))),
        Fin 1×Fin slots
      let room:=fun (t:Fin 2) (l:Fin (U t).weight.count)=>((Fintype.equivFin (lay t)).symm l).1.1
      let ticket:=fun a:Key=>Fintype.equivFin (lay a.1)
        ⟨⟨a.2.1,Fintype.equivFin (Eᵣ.chargedGridIndex Rᵣ a.2.1 (step a.1)) a.2.2.1⟩,0,a.2.2.2⟩
      let geometry := fun t => Eᵣ.chargedGridPhaseData Rᵣ order (step t) (d t) (atoms t)
      let draw := fun a : Key => (packets a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
      let reach := fun t : Fin 2 => Real.sqrt (n:ℝ)*((d t:ℝ)*(2/h₀^par.β))
      ∃ enumerate : Key ≃ (Σ t : Fin 2, Fin (U t).weight.count),
        (∀ a : Key, enumerate a = ⟨a.1,ticket a⟩) ∧
      ∃(src:∀t:Fin 2,Fin (U t).weight.count→FixedGaussianMaterial site)
        (cover:∀t:Fin 2,MixedPrimaryCover (site.withMaterialPhases (chargedPhaseRegister (src t) (other t))
          (chargedWaveRegister (U t).weight.count (d t) (later t))) (U t)),
        (∀t,(cover t).countRate=(primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*slots) 2 2).coefficient ∧
          (cover t).loss=(primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*slots) 2 2).loss*
            ⟨par.β,par.beta_pos.le⟩ ∧ Eᵣ.ChargedBufferedLayout Rᵣ (cover t) (src t)
              (Eᵣ.chargedGridPhaseData Rᵣ order (step t) (d t) (atoms t)) (room t)) ∧
      (∀ a : Key,
        room a.1 (ticket a) = a.2.1 ∧ (src a.1 (ticket a)).center = center a ∧
        (cover a.1).body (ticket a) ⊆ Metric.closedBall (center a) (reach a.1) ∧
        center a ∈ Metric.closedBall (Rᵣ a.2.1.val).center (Eᵣ.width a.2.1.val) ∧
        (geometry a.1 (ticket a)).1 = own a ∧ ‖(geometry a.1 (ticket a)).2.2‖ ≤ value) ∧
      ∀ (origins:L→Model) (o:L) (idx:Fin n→ℤ),
        (physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty →
        let z₀ := nativeGridCenter (origins o) b idx
        let hit := fun a : Key => ∃ y ∈ nativeGridPaletteWindow site origins b o idx,
          (site.chart o).symm y ∈ (site.chart ((cover a.1).source (ticket a))).symm '' (cover a.1).body (ticket a)
        let J := fun a : Key => fderiv ℝ ((site.chart (own a):M→Model) ∘ ((site.chart o).symm:Model→M)) z₀
        ∀ a k, hit a → hit k →
          k ∈ zone a ∧ ref a a = center a ∧
          ‖(geometry k.1 (ticket k)).2.2.comp (J k) - (rf a k (draw k)).comp (J a)‖ ≤ h₀^par.detLoss/4) := by
  intro price bill priceOne priceNN billNN entry factor C₁ e h₀ span halo big d Sites Key center zone own ref baseRadius sheet
  have ticketPrices := registered_wide_word_entry par A δ₀ site.atlas.radius bill hA hδ site.atlas.radius_pos billNN
  have nf : 1 ≤ factor := ticketPrices.1
  have entryOne : entry ≤ 1 := ticketPrices.2.2.choose_spec.2.1
  refine ⟨priceOne,ticketPrices.2.2.choose_spec.1,entryOne,?_⟩
  intro low
  have small := low.trans entryOne
  obtain ⟨bw,_,radiusPaid,stepPaid,spanPaid,gates⟩ := ticketPrices.2.2.choose_spec.2.2 h₀ site.positive low
  have positiveBig : 0 < big := (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive e)).trans_le bw
  let b : Pos := ⟨big,positiveBig⟩
  let diameter := (2*(n+1:ℝ))*(b:ℝ)
  let leg := A*diameter
  have mesh : leg ≤ 4*(w:ℝ) := by rw [widthEq]; exact stepPaid
  have observation : 2*materialGridRadius n b ≤ site.atlas.radius := radiusPaid
  have collar : (site.scale:ℝ)*diameter ≤ δ₀ :=
    (gates site.scale site.scale.property.le siteSmall e e (Or.inl rfl) (Or.inl rfl)).2.1
  have haloNN : 0 ≤ halo := by
    have h : 0 < h₀ := site.positive
    have ann := zero_le_one.trans hA
    unfold halo span C₁
    have fnn := zero_le_one.trans nf
    positivity
  have haloSmall : halo ≤ (w:ℝ) := by rw [widthEq]; exact spanPaid
  have widthOne : (w:ℝ) ≤ 1 := by
    rw [widthEq]
    have expPos : 0 ≤ blockExponent stage/2-blockExponent stage/640 := by linarith [blockExponent_pos stage]
    linarith only [Real.rpow_le_one site.positive.le small expPos]
  let chooseChart := fun a k : Key => registered_ticket_coordinate site (own a) (own k) (center a)
  let coord := fun a k : Key => (chooseChart a k).choose
  have path := (gates site.scale site.scale.property.le siteSmall e e (Or.inl rfl) (Or.inl rfl)).1
  refine ⟨haloNN,haloSmall,b,rfl,path,observation,collar,mesh,coord,?_⟩
  intro idv chartRead rf packets other later index atoms prim U lay room ticket geometry draw reach
  let enumerate := registered_node_ticket (fun t i => Eᵣ.chargedGridIndex Rᵣ i (step t)) slots
  refine ⟨enumerate,fun a => rfl,?_⟩
  have buy (t:Fin 2):=Eᵣ.charged_sitewise_native_velocities_with_center_radius Rᵣ order p N sheets slots C₀ par (band t)
    small (step t) (spacing t) w (within t) bumps siteSmall sheetBound cut rate value positive early
    (admitted t) (atoms t) (fun _ _=>le_rfl) (other t) (later t)
  let raw := fun t => (buy t).choose
  let src := fun t => (buy t).choose_spec.2.2.choose
  let cover (t : Fin 2) : MixedPrimaryCover (site.withMaterialPhases (chargedPhaseRegister (src t) (other t))
      (chargedWaveRegister (U t).weight.count (d t) (later t))) (U t) :=
    ⟨(raw t).source,(raw t).body,(raw t).primary,(raw t).closed,(raw t).realBody,(raw t).imagBody,
      (raw t).label,(raw t).countRate,(raw t).loss,(raw t).count⟩
  have result (t : Fin 2) := (buy t).choose_spec.2.2.choose_spec
  have receipt (t : Fin 2) : Eᵣ.ChargedBufferedLayout Rᵣ (cover t) (src t) (geometry t) (room t) :=
    (result t).1
  have read (a : Key) :
      let j := a.2.1
      let P := (Rᵣ j.val).packet
      let θ₀ := radialMomentCommonRead P.sheet P.arity (arity j) (selected j) (draw a)
      geometry a.1 (ticket a) =
        (own a,center a,(((Eᵣ.gaussian Rᵣ order j).menu a.2.2.1.1).mark θ₀ ((d a.1:ℝ),center a)).frequency) := by
    obtain ⟨t,i,k,l⟩ := a
    have readKey := (Eᵣ.radial_grid_register_keys Rᵣ order step t arity selected (d t) packets).2
      (ticket ⟨t,i,k,l⟩)
    simpa only [geometry,atoms,index,ticket,lay,draw,own,center,Equiv.symm_apply_apply] using readKey.1
  have atCenter (a : Key) : center a ∈ Metric.closedBall (Rᵣ a.2.1.val).center (Eᵣ.width a.2.1.val) :=
    (mem_physicalLatticeSites _ (isCompact_closedBall _ _) (step a.1) _).mp a.2.2.1.2.property
  have roomEq (a : Key) : room a.1 (ticket a) = a.2.1 := by
    simp only [room,ticket,Equiv.symm_apply_apply]
  have srcEq (a : Key) : (src a.1 (ticket a)).center = center a :=
    ((receipt a.1).1 (ticket a)).2.2.1.trans (congrArg (fun v => v.2.1) (read a))
  have body (a : Key) : (cover a.1).body (ticket a) ⊆ Metric.closedBall (center a) (reach a.1) := by
    rw [← srcEq a,((result a.1).2.2 (ticket a)).2.2.1]
    exact (result a.1).2.1 (ticket a)
  refine ⟨src,cover,fun t => ⟨(buy t).choose_spec.1,(buy t).choose_spec.2.1,receipt t⟩,?_,?_⟩
  · intro a
    refine ⟨roomEq a,srcEq a,body a,atCenter a,congrArg Prod.fst (read a),?_⟩
    rw [← ((receipt a.1).1 (ticket a)).2.2.2.1]
    exact ((result a.1).2.2 (ticket a)).2.2.2.2.1
  intro origins o idx active z₀ hit J
  have resident : z₀ ∈ Metric.closedBall z₀ (materialGridRadius n b) :=
    Metric.mem_closedBall_self (materialGridRadius_pos n b).le
  have seen := physicalGrid_closedBall_observed site origins b o idx active observation resident
  have found (a : Key) (ha : hit a) :
      ChargedLatticeLetterAt site (own a) (Rᵣ a.2.1.val).center (center a)
        (w:ℝ) leg (reach a.1) ((site.chart o).symm z₀) := by
    let t := a.1
    have taken := Eᵣ.charged_lattice_letter_at Rᵣ (chargedPhaseRegister (src t) (other t))
      (chargedWaveRegister (U t).weight.count (d t) (later t)) (cover t) (src t) (geometry t)
      (room t) (receipt t) w bumps wide δ₀ A hA compare carried origins b o idx collar mesh (ticket a)
      ha active observation z₀ resident (reach t) (by rw [srcEq a]; exact body a)
      (by rw [srcEq a,roomEq a]; exact atCenter a)
    rw [srcEq a,roomEq a] at taken
    exact taken
  intro a k ha hk
  have first := found a ha
  have second := found k hk
  have paid := gates site.scale site.scale.property.le siteSmall (x a.1) (x k.1) (band a.1) (band k.1)
  have move : (site.scale:ℝ)*(leg+reach a.1) ≤ δ₀ := paid.2.2.1
  have fit : A*(leg+reach a.1)+leg ≤ 4*(w:ℝ) := by rw [widthEq]; exact paid.2.2.2.1
  have gap : A*(leg+reach a.1)+leg+reach k.1 ≤ halo := paid.2.2.2.2.1
  have error : 4*(bill*((A*(leg+reach a.1)+leg+reach k.1)/(w:ℝ))) ≤ h₀^par.detLoss := by
    rw [widthEq]
    exact paid.2.2.2.2.2
  obtain ⟨source,_,_,window,_,motion⟩ := Eᵣ.charged_lattice_reference_window Rᵣ first second
    (zero_le_one.trans hA) compare move fit (wide k.2.1)
  refine ⟨?_,(site.chart (own a)).right_inv first.centerTarget,?_⟩
  · apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,source,window,?_⟩
    rw [dist_comm]
    exact motion.trans gap
  obtain ⟨visible,left,right,rawCost⟩ := registered_radial_ticket_frequency (fullBank:=fullBank)
    Eᵣ o z₀ seen a.2.1 k.2.1 k.2.2.1.1 (trace k.2.1.val) w widthOne first second
    (atCenter a) (atCenter k) wide mesh hA compare move fit (arity k.2.1) (selected k.2.1)
    (draw k) order N hJ rate value fee feeNN vNN (early k.2.1) (joint k.2.1) (d k.1)
  let cross := fderiv ℝ ((site.chart (own k):M→Model) ∘ ((site.chart (own a)).symm:Model→M)) (center a)
  have transport (v : StrongDual ℝ Model) : chartRead a k v = v.comp cross := by
    by_cases eqn : a=k
    · subst k
      have identity := registered_ticket_same_chart (site.chart (own a)) (center a) first.centerTarget
      simp only [chartRead,if_pos rfl,idv,ContinuousLinearEquiv.refl_apply,cross,identity,ContinuousLinearMap.comp_id]
    · have checked := (chooseChart a k).choose_spec
      have cap : ‖(coord a k).symm.toContinuousLinearMap‖ ≤ price := checked.2.1
      simp only [chartRead,if_neg eqn,if_pos cap]
      exact checked.2.2 first.centerTarget left right v
  have visibleHere : ref a k ∈ (Rᵣ k.2.1.val).packet.window := visible
  simp only [rf,if_pos visibleHere,transport,read k]
  exact rawCost.trans (show bill*((A*(leg+reach a.1)+leg+reach k.1)/(w:ℝ)) ≤ h₀^par.detLoss/4 by
    linarith only [error])

#print axioms registered_radial_ticket_window

def registered_actual_ticket {I : Type*} [Fintype I]
    (G : I → Type*) [∀ i, Fintype (G i)] (slots : ℕ) :
    let lay := Σ p : (Σ i : I, Fin (Fintype.card (G i))), Fin 1 × Fin slots
    (Σ i : I, G i × Fin slots) ≃ Fin (Fintype.card lay) := by
  intro lay
  refine ⟨fun a => Fintype.equivFin lay
    ⟨⟨a.1,Fintype.equivFin (G a.1) a.2.1⟩,0,a.2.2⟩,
    fun a =>
      let u := (Fintype.equivFin lay).symm a
      ⟨u.1.1,(Fintype.equivFin (G u.1.1)).symm u.1.2,u.2.2⟩,?_,?_⟩
  · rintro ⟨i,k,j⟩
    simp only [Equiv.symm_apply_apply]
  · intro l
    obtain ⟨⟨⟨i,k⟩,s,j⟩,rfl⟩ := (Fintype.equivFin lay).surjective l
    have hs : s = 0 := Subsingleton.elim _ _
    subst s
    simp only [Equiv.symm_apply_apply,Equiv.apply_symm_apply]

#print axioms registered_actual_ticket

set_option maxHeartbeats 80000000 in
/-- The same preselected chart works for every corrected table on the chosen
grid. Only its measured radius and the phase registration are used. -/
theorem registered_actual_ticket_window [DecidableEq L]
    {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L} {radius : ℝ}
    (Rᵣ : ∀ p : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner p) j₀ met
      (nativeRadialLaws (ordinaryLaw (owner p))) (nativeRadialBodies (ordinaryBody (owner p))) radius p)
    (Eᵣ : ReachedGaussianPartition Rᵣ)
    (trace : ∀ p, OriginalRadialRoomTrace (δ₁:=δ₁) fullBank (Rᵣ p) true)
    (order p N sheets degree slots:ℕ) (C₀:ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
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
    (early:∀i:↥Eᵣ.labels,(Rᵣ i.val).packet.PolynomialGaussianBounds radius rate value)
    (admitted:∀t i a,Eᵣ.admitsBand Rᵣ order par (x t) site.amplitude i a)
    (arity:∀i:↥Eᵣ.labels,Fin (Rᵣ i.val).packet.count→ℕ)
    (selected:∀i,(Rᵣ i.val).packet.arity=fun j=>arity i j+1)
    (A δ₀ fee : ℝ) (hA : 1 ≤ A) (hδ : 0 < δ₀) (feeNN : 0 ≤ fee) (vNN : 0 ≤ value)
    (compare : ChargedAtlasComparisonNear site.atlas ⟨site.window,site.closed,site.inside⟩ δ₀ A)
    (carried : ∀ o:L, tsupport (site.atlas.part o) ⊆ site.window o)
    (hJ : 1 ≤ N)
    (joint : ∀ i : ↥Eᵣ.labels, ∀ T ⊆ (Rᵣ i.val).packet.window,
      (Rᵣ i.val).packet.JointCoefficientPrice N w T fee) :
    let price := chargedReferenceJacobianPrice site.atlas ⟨site.window,site.closed,site.inside⟩
    let bill := fee*price + value*price^3
    let priceOne : 1 ≤ price := (compact_material_native_transition_price site.atlas.chart
      site.atlas.smoothChart site.window (fun k => (site.closed k).isCompact) site.inside 2).choose_spec.1.trans
        (le_max_right _ _)
    let priceNN := zero_le_one.trans priceOne
    let billNN : 0 ≤ bill := add_nonneg (mul_nonneg feeNN priceNN) (mul_nonneg vNN (pow_nonneg priceNN 3))
    let entry := (registered_wide_word_entry par A δ₀ site.atlas.radius bill hA hδ
      site.atlas.radius_pos billNN).2.2.choose
    let factor := 4*((n:ℝ)+1)*(1+A*(A*2+2))
    let C₁ := A*factor
    let e := blockExponent stage
    let h₀ := site.amplitude
    let span := (C₁+1)*(C₁*(2*(n+1:ℝ))+2*Real.sqrt (n:ℝ))
    let halo := span*h₀^(e/2-par.β)
    let big := factor*Real.sqrt (h₀^e)
    let d:=fun t:Fin 2=>(⟨Real.sqrt (h₀^(x t)),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩:{s:ℝ//0<s})
    let Sites:=fun t:Fin 2=>Σi:↥Eᵣ.labels,Eᵣ.chargedGridIndex Rᵣ i (step t)
    let Key:=Σt:Fin 2,Σi:↥Eᵣ.labels,Eᵣ.chargedGridIndex Rᵣ i (step t)×Fin slots
    let center:=fun a:Key=>physicalLatticeSite (step a.1:ℝ) a.2.2.1.2.val
    let zone:=chargedVisibleClusterZone site.chart (fun a:Key=>owner a.2.1.val) center
      (fun a:Key=>(Rᵣ a.2.1.val).packet.window) halo
    let own := fun a : Key => owner a.2.1.val
    let ref := fun (a k : Key) => site.chart (own k) ((site.chart (own a)).symm (center a))
    let baseRadius := ((n:ℝ)+1)*Real.sqrt (h₀^e)
    let sheet := fun a : Key => (trace a.2.1.val).registered_sheet (anchors:=fullBank) a.2.2.1.1
    1 ≤ price ∧ 0 < entry ∧ entry ≤ 1 ∧ (h₀ ≤ entry →
    0 ≤ halo ∧ halo ≤ (w:ℝ) ∧ ∃ b : Pos, (b:ℝ) = big ∧
    (site.scale:ℝ)*(A*(2*baseRadius)+2*baseRadius) ≤ δ₀ ∧
    2*materialGridRadius n b ≤ site.atlas.radius ∧
    (site.scale:ℝ)*((2*(n+1:ℝ))*(b:ℝ)) ≤ δ₀ ∧ A*((2*(n+1:ℝ))*(b:ℝ)) ≤ 4*(w:ℝ) ∧
    ∃ coord : Key → Key → StrongDual ℝ Model ≃L[ℝ] StrongDual ℝ Model,
    let idv := ContinuousLinearEquiv.refl ℝ (StrongDual ℝ Model)
    let chartRead := fun a k => if a=k then idv else
      if ‖(coord a k).symm.toContinuousLinearMap‖ ≤ price then coord a k else idv
    let rf := fun a k => if ref a k ∈ (Rᵣ k.2.1.val).packet.window then
      fun t : radialMomentBody (arity k.2.1) =>
        chartRead a k ((sheet k).momentFrequency (ref a k) (arity k.2.1) (selected k.2.1) t)
      else fun _ => 0
    ∀ (packets:∀t:Fin 2,∀v:Sites t,RadialFixedMomentPacket (arity v.1) degree slots)
      (other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ) (t:Fin 2)
      (prim:∀ i : ↥Eᵣ.labels, Fin (Fintype.card (Eᵣ.chargedGridIndex Rᵣ i (step t))) →
        GlobalSamplingPrimary ((Rᵣ i.val).packet.commonBody) n M),
      let index:=fun (t:Fin 2) (i:↥Eᵣ.labels)=>(Fintype.equivFin (Eᵣ.chargedGridIndex Rᵣ i (step t))).symm
      let atoms:=fun t i l=>Eᵣ.radialSiteMomentAtoms Rᵣ order i (arity i) (selected i) (packets t ⟨i,index t i l⟩)
      let U:MixedPhysicalWeight (ℕ⊕ℕ) n M :=
        ⟨originalSiteLatticeWeight (atoms t) prim (fun _=>(d t:ℝ)^2),sampledPrimaryLabel⟩
      let Node := Σ i:↥Eᵣ.labels,Eᵣ.chargedGridIndex Rᵣ i (step t) × Fin slots
      let emb : Node → Key := fun a => ⟨t,a⟩
      let number : Node ≃ Fin U.weight.count :=
        registered_actual_ticket (fun i => Eᵣ.chargedGridIndex Rᵣ i (step t)) slots
      let room := Eᵣ.chargedGridRoom Rᵣ order (step t) (atoms t)
      let geometry := Eᵣ.chargedGridPhaseData Rᵣ order (step t) (d t) (atoms t)
      let draw := fun a : Key => (packets a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
      let reach := Real.sqrt (n:ℝ)*((d t:ℝ)*(2/h₀^par.β))
      ∀ (src:Fin U.weight.count→FixedGaussianMaterial site)
        (cover:MixedPrimaryCover (site.withMaterialPhases (chargedPhaseRegister src other)
          (chargedWaveRegister U.weight.count (d t) later)) U),
        Eᵣ.ChargedBufferedLayout Rᵣ cover src geometry room →
        (∀ a, cover.body a ⊆ Metric.closedBall (geometry a).2.1 reach) →
      (∀ a : Node,
        room (number a) = a.1 ∧ (src (number a)).center = center (emb a) ∧
        cover.body (number a) ⊆ Metric.closedBall (center (emb a)) reach ∧
        center (emb a) ∈ Metric.closedBall (Rᵣ a.1.val).center (Eᵣ.width a.1.val) ∧
        (geometry (number a)).1 = own (emb a) ∧ ‖(geometry (number a)).2.2‖ ≤ value) ∧
      ∀ (origins:L→Model) (o:L) (idx:Fin n→ℤ),
        (physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty →
        let z₀ := nativeGridCenter (origins o) b idx
        let hit := fun a : Node => ∃ y ∈ nativeGridPaletteWindow site origins b o idx,
          (site.chart o).symm y ∈ (site.chart (cover.source (number a))).symm '' cover.body (number a)
        let J := fun a : Node => fderiv ℝ ((site.chart (own (emb a)):M→Model) ∘ ((site.chart o).symm:Model→M)) z₀
        ∀ a k, hit a → hit k →
          emb k ∈ zone (emb a) ∧ ref (emb a) (emb a) = center (emb a) ∧
          ‖(geometry (number k)).2.2.comp (J k) - (rf (emb a) (emb k) (draw (emb k))).comp (J a)‖ ≤ h₀^par.detLoss/4) := by
  intro price bill priceOne priceNN billNN entry factor C₁ e h₀ span halo big d Sites Key center zone own ref baseRadius sheet
  have ticketPrices := registered_wide_word_entry par A δ₀ site.atlas.radius bill hA hδ site.atlas.radius_pos billNN
  have nf : 1 ≤ factor := ticketPrices.1
  have entryOne : entry ≤ 1 := ticketPrices.2.2.choose_spec.2.1
  refine ⟨priceOne,ticketPrices.2.2.choose_spec.1,entryOne,?_⟩
  intro low
  have small := low.trans entryOne
  obtain ⟨bw,_,radiusPaid,stepPaid,spanPaid,gates⟩ := ticketPrices.2.2.choose_spec.2.2 h₀ site.positive low
  have positiveBig : 0 < big := (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive e)).trans_le bw
  let b : Pos := ⟨big,positiveBig⟩
  let diameter := (2*(n+1:ℝ))*(b:ℝ)
  let leg := A*diameter
  have mesh : leg ≤ 4*(w:ℝ) := by rw [widthEq]; exact stepPaid
  have observation : 2*materialGridRadius n b ≤ site.atlas.radius := radiusPaid
  have collar : (site.scale:ℝ)*diameter ≤ δ₀ :=
    (gates site.scale site.scale.property.le siteSmall e e (Or.inl rfl) (Or.inl rfl)).2.1
  have haloNN : 0 ≤ halo := by
    have h : 0 < h₀ := site.positive
    have ann := zero_le_one.trans hA
    unfold halo span C₁
    have fnn := zero_le_one.trans nf
    positivity
  have haloSmall : halo ≤ (w:ℝ) := by rw [widthEq]; exact spanPaid
  have widthOne : (w:ℝ) ≤ 1 := by
    rw [widthEq]
    have expPos : 0 ≤ blockExponent stage/2-blockExponent stage/640 := by linarith [blockExponent_pos stage]
    linarith only [Real.rpow_le_one site.positive.le small expPos]
  let chooseChart := fun a k : Key => registered_ticket_coordinate site (own a) (own k) (center a)
  let coord := fun a k : Key => (chooseChart a k).choose
  have path := (gates site.scale site.scale.property.le siteSmall e e (Or.inl rfl) (Or.inl rfl)).1
  refine ⟨haloNN,haloSmall,b,rfl,path,observation,collar,mesh,coord,?_⟩
  intro idv chartRead rf packets other later t prim index atoms U Node emb number room geometry draw reach
    src cover receipt smallBody
  let lay := Σp:(Σi:↥Eᵣ.labels,Fin (Fintype.card (Eᵣ.chargedGridIndex Rᵣ i (step t)))),Fin 1×Fin slots
  have numberEq (a : Node) : number a = Fintype.equivFin lay
      ⟨⟨a.1,Fintype.equivFin (Eᵣ.chargedGridIndex Rᵣ a.1 (step t)) a.2.1⟩,0,a.2.2⟩ := rfl
  have read (a : Node) :
      let j := a.1
      let P := (Rᵣ j.val).packet
      let θ₀ := radialMomentCommonRead P.sheet P.arity (arity j) (selected j) (draw (emb a))
      geometry (number a) =
        (own (emb a),center (emb a),(((Eᵣ.gaussian Rᵣ order j).menu a.2.1.1).mark θ₀ ((d t:ℝ),center (emb a))).frequency) := by
    obtain ⟨i,k,l⟩ := a
    have readKey := (Eᵣ.radial_grid_register_keys Rᵣ order step t arity selected (d t) packets).2
      (number ⟨i,k,l⟩)
    simpa only [geometry,atoms,index,numberEq,lay,emb,draw,own,center,
      Equiv.symm_apply_apply] using readKey.1
  have atCenter (a : Node) : center (emb a) ∈ Metric.closedBall (Rᵣ a.1.val).center (Eᵣ.width a.1.val) :=
    (mem_physicalLatticeSites _ (isCompact_closedBall _ _) (step t) _).mp a.2.1.2.property
  have roomEq (a : Node) : room (number a) = a.1 := by
    simp only [room,ReachedGaussianPartition.chargedGridRoom,numberEq,lay,
      Equiv.symm_apply_apply]
  have srcEq (a : Node) : (src (number a)).center = center (emb a) :=
    (receipt.1 (number a)).2.2.1.trans (congrArg (fun v => v.2.1) (read a))
  have body (a : Node) : cover.body (number a) ⊆ Metric.closedBall (center (emb a)) reach := by
    rw [← srcEq a,(receipt.1 (number a)).2.2.1]
    exact smallBody (number a)
  constructor
  · intro a
    refine ⟨roomEq a,srcEq a,body a,atCenter a,congrArg Prod.fst (read a),?_⟩
    exact Eᵣ.chargedGridPhaseData_norm Rᵣ order (step t) (d t) (atoms t) rate value early (number a)
  intro origins o idx active z₀ hit J
  have resident : z₀ ∈ Metric.closedBall z₀ (materialGridRadius n b) :=
    Metric.mem_closedBall_self (materialGridRadius_pos n b).le
  have seen := physicalGrid_closedBall_observed site origins b o idx active observation resident
  have found (a : Node) (ha : hit a) :
      ChargedLatticeLetterAt site (own (emb a)) (Rᵣ a.1.val).center (center (emb a))
        (w:ℝ) leg reach ((site.chart o).symm z₀) := by
    have taken := Eᵣ.charged_lattice_letter_at Rᵣ (chargedPhaseRegister src other)
      (chargedWaveRegister U.weight.count (d t) later) cover src geometry
      room receipt w bumps wide δ₀ A hA compare carried origins b o idx collar mesh (number a)
      ha active observation z₀ resident reach (by rw [srcEq a]; exact body a)
      (by rw [srcEq a,roomEq a]; exact atCenter a)
    rw [srcEq a,roomEq a] at taken
    exact taken
  intro a k ha hk
  have first := found a ha
  have second := found k hk
  have paid := gates site.scale site.scale.property.le siteSmall (x t) (x t) (band t) (band t)
  have move : (site.scale:ℝ)*(leg+reach) ≤ δ₀ := paid.2.2.1
  have fit : A*(leg+reach)+leg ≤ 4*(w:ℝ) := by rw [widthEq]; exact paid.2.2.2.1
  have gap : A*(leg+reach)+leg+reach ≤ halo := paid.2.2.2.2.1
  have error : 4*(bill*((A*(leg+reach)+leg+reach)/(w:ℝ))) ≤ h₀^par.detLoss := by
    rw [widthEq]
    exact paid.2.2.2.2.2
  obtain ⟨source,_,_,window,_,motion⟩ := Eᵣ.charged_lattice_reference_window Rᵣ first second
    (zero_le_one.trans hA) compare move fit (wide k.1)
  refine ⟨?_,(site.chart (own (emb a))).right_inv first.centerTarget,?_⟩
  · apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,source,window,?_⟩
    rw [dist_comm]
    exact motion.trans gap
  obtain ⟨visible,left,right,rawCost⟩ := registered_radial_ticket_frequency (fullBank:=fullBank)
    Eᵣ o z₀ seen a.1 k.1 k.2.1.1 (trace k.1.val) w widthOne first second
    (atCenter a) (atCenter k) wide mesh hA compare move fit (arity k.1) (selected k.1)
    (draw (emb k)) order N hJ rate value fee feeNN vNN (early k.1) (joint k.1) (d t)
  let cross := fderiv ℝ ((site.chart (own (emb k)):M→Model) ∘ ((site.chart (own (emb a))).symm:Model→M)) (center (emb a))
  have transport (v : StrongDual ℝ Model) : chartRead (emb a) (emb k) v = v.comp cross := by
    by_cases eqn : a=k
    · subst k
      have identity := registered_ticket_same_chart (site.chart (own (emb a))) (center (emb a)) first.centerTarget
      simp only [chartRead,if_pos rfl,idv,ContinuousLinearEquiv.refl_apply,cross,identity,ContinuousLinearMap.comp_id]
    · have checked := (chooseChart (emb a) (emb k)).choose_spec
      have cap : ‖(coord (emb a) (emb k)).symm.toContinuousLinearMap‖ ≤ price := checked.2.1
      have ne : emb a ≠ emb k := by simpa [emb] using eqn
      simp only [chartRead,if_neg ne,if_pos cap]
      exact checked.2.2 first.centerTarget left right v
  have visibleHere : ref (emb a) (emb k) ∈ (Rᵣ k.1.val).packet.window := visible
  simp only [rf,if_pos visibleHere,transport,read k]
  exact rawCost.trans (show bill*((A*(leg+reach)+leg+reach)/(w:ℝ)) ≤ h₀^par.detLoss/4 by
    linarith only [error])

#print axioms registered_actual_ticket_window

section RestrictedElection
variable {Node Key : Type*} [Fintype Node] [Fintype Key] [DecidableEq Node] [DecidableEq Key]

def registeredActualZone (emb : Node → Key) (zone : Key → Finset Key) (a : Node) : Finset Node :=
  Finset.univ.filter (fun k => emb k ∈ zone (emb a))

/-- Restrict a chosen test bank to an injective grid. Cancellations occur
before the support is counted, including for repeated occurrences. -/
theorem registered_actual_restrict
    (emb : Node → Key) (inj : Function.Injective emb) (zone : Key → Finset Key)
    (fine : Key → Bool) (wave : Bool → ℝ)
    (field : Key → Key → StrongDual ℝ Model) (valid : Key → StrongDual ℝ Model → Prop)
    (passed : ∀ (sg : Fin 4 → Fin 3) (letters : Fin 4 → Key), (some sg,letters) ∈ registeredClusterTests zone →
       let word := quarticOccurrenceWord sg letters
       let fast := decide (∃ k ∈ word.support, fine k = true)
       ∃ a ∈ word.support, valid a
         (∑ k ∈ word.support, ((word k:ℝ)*(wave fast/wave (fine k))) • field a k)) :
    ∀ (sg : Fin 4 → Fin 3) (letters : Fin 4 → Node),
       (some sg,letters) ∈ registeredClusterTests (registeredActualZone emb zone) →
       let word := quarticOccurrenceWord sg letters
       let fast := decide (∃ k ∈ word.support, fine (emb k) = true)
       ∃ a ∈ word.support, valid (emb a)
         (∑ k ∈ word.support, ((word k:ℝ)*(wave fast/wave (fine (emb k)))) • field (emb a) (emb k)) := by
  classical
  intro sg letters test word fast
  let big := quarticOccurrenceWord sg (emb ∘ letters)
  have value (a : Node) : big (emb a) = word a := by
    simp only [big,word,quarticOccurrenceWord,Finsupp.finsetSum_apply,Finsupp.single_apply,
      Function.comp_apply,inj.eq_iff]
  have support : big.support = word.support.image emb := by
    ext j
    constructor
    · intro hj
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (quarticOccurrenceWord_support sg (emb ∘ letters) hj)
      refine Finset.mem_image.mpr ⟨letters i,?_,rfl⟩
      rw [Finsupp.mem_support_iff,← value]
      exact Finsupp.mem_support_iff.mp hj
    · intro hj
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hj
      rw [Finsupp.mem_support_iff,value]
      exact Finsupp.mem_support_iff.mp ha
  have «near» : ∀ i j, letters j ∈ registeredActualZone emb zone (letters i) :=
    (Finset.mem_filter.mp test).2.1
  have many : 2 ≤ word.support.card := (Finset.mem_filter.mp test).2.2
  have active : (some sg,emb ∘ letters) ∈ registeredClusterTests zone := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,fun i j => (Finset.mem_filter.mp («near» i j)).2,?_⟩
    change 2 ≤ big.support.card
    rw [support,Finset.card_image_of_injective _ inj]
    exact many
  have eqFast : decide (∃ k ∈ big.support, fine k = true) = fast := by
    simp [support,fast]
  obtain ⟨j,hj,good⟩ := passed sg (emb ∘ letters) active
  change j ∈ big.support at hj
  rw [support] at hj
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hj
  refine ⟨a,ha,?_⟩
  change valid (emb a) (∑ k ∈ big.support, ((big k:ℝ)*
    (wave (decide (∃ l ∈ big.support,fine l = true))/wave (fine k))) • field (emb a) k) at good
  rw [eqFast,support,Finset.sum_image inj.injOn] at good
  simpa only [value] using good

#print axioms registered_actual_restrict

end RestrictedElection

section RegisteredFourthMaterial
open Installation.PolarGap
local notation "MaterialWeight" => MixedPhysicalWeight (ℕ⊕ℕ) n M

/-- A single positive entry for both fourth-order purchases. It depends
only on the announced prices and can be supplied before the failed state
or the new Gaussian partition is known. -/
def registeredRadialMaterialCap (frame : ℕ)
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (A : BufferedScalarAtlas L n M)
    (geometry : MixedPriceGeometry A) (N degree sheets : ℕ)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (mass joint rate value cap γ slow radius cost coord : ℝ)
    (hr : 0 < rate) (hγ : 0 < γ) (rowCost invCost : ℝ) : Pos :=
  let p := nativeGridFeedbackDepth n stage-520
  let x := exists_registered_fourth_threshold frame tensor A geometry p N (degree+1) sheets
    par mass joint rate value cap γ slow hr hγ rowCost invCost
  let y := exists_registered_fourth_angular_threshold tensor A geometry p N degree sheets
    par mass joint rate value cap γ slow radius cost coord hr hγ
  ⟨min x.choose y.choose,lt_min x.choose_spec.1 y.choose_spec.1⟩

private theorem registered_radial_packet_exists {s degree slots : ℕ} {arity : Fin s → ℕ}
    {reserve : ℝ} (pos : 0 < reserve) (strata : RadialMomentStrata arity degree slots reserve) :
    Nonempty (RadialFixedMomentPacket arity degree slots) := by
  obtain ⟨U,mass,build⟩ := strata
  have hit (j : Fin slots) : (U j).Nonempty :=
    nonempty_of_measure_ne_zero ((ENNReal.ofReal_pos.mpr pos).trans_le (mass j).2).ne'
  choose node inside using hit
  obtain ⟨packet,_⟩ := build node inside
  exact ⟨packet⟩

/-- Read the frozen derivatives, dimensions, packet strata and coordinate
bounds from the same registered room. The additional radial coordinate is
included in the coordinate comparisons, but not in the old angular rule. -/
theorem registered_room_angular_material
    {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {i : L} {radius : ℝ} {x : M}
    {R : OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met
      (nativeRadialLaws (ordinaryLaw i)) (nativeRadialBodies (ordinaryBody i)) radius x}
    (trace : OriginalRadialRoomTrace (δ₁:=δ₁) fullBank R true)
    {degrees observer : ℕ → ℕ} {angular : ℕ → ℝ} {coord : ℝ}
    (inventory : fullBank.RadialAngularInventory degrees observer coord angular)
    (stage slots : ℕ) (reserve speed : ℝ) (positive : 0 < reserve)
    (counted : R.packet.count ≤ ∑ o : L, Fintype.card (fullBank.Label o true))
    (layouts : ∀ c ≤ ∑ o : L, Fintype.card (fullBank.Label o true), ∀ a : Fin c → ℕ,
      (∀ j, a j ≤ fullBank.momentArityBound) →
        RadialMomentStrata a (degrees stage) slots reserve ∧
        Real.sqrt ((radialMomentHaar a).real univ)*Real.sqrt slots ≤ speed) :
    (∀ k ≤ observer stage, R.packet.FrozenAngularJets (degrees stage+1+k) (angular stage)) ∧
    ∃ a : Fin R.packet.count → ℕ, R.packet.arity = (fun j ↦ a j+1) ∧
      (‖(nativeMomentEuclidean (fun j ↦ a j+1)).toContinuousLinearMap‖ ≤ coord ∧
       ‖(nativeMomentEuclidean (fun j ↦ a j+1)).symm.toContinuousLinearMap‖ ≤ coord) ∧
      RadialMomentStrata a (degrees stage) slots reserve ∧
      Real.sqrt ((radialMomentHaar a).real univ)*Real.sqrt slots ≤ speed ∧
      Nonempty (RadialFixedMomentPacket a (degrees stage) slots) := by
  have old := OriginalRadialRoomTrace.to_unregistered (anchors:=fullBank) trace
  obtain ⟨a,layout,strata,bound⟩ := OriginalRadialRoomTrace.moment_strata (anchors:=fullBank)
    old (degrees stage) slots reserve speed counted layouts
  have coordinates := inventory.2.1 _ counted (fun j ↦ a j+1)
    (fun j => (layout j).symm.le.trans (OriginalRadialRoomTrace.arity_le (anchors:=fullBank) old j))
  exact ⟨inventory.2.2.2 stage i site x radius R old (fun _ _ => Set.Subset.rfl),
    a,funext layout,coordinates,strata,bound,registered_radial_packet_exists positive strata⟩

#print axioms registeredRadialMaterialCap
#print axioms registered_room_angular_material

/-- Apply the fourth solve to the original room witnesses. The partition
is chosen before the packets. The mask estimate uses this new partition
and the actual exit width. All admissible packet choices remain available
to the simultaneous frequency selection. -/
theorem registered_radial_terminal_from_inventory [DecidableEq L]
    {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner x) j₀ met
      (nativeRadialLaws (ordinaryLaw (owner x))) (nativeRadialBodies (ordinaryBody (owner x)))
      (r*site.amplitude^par.β) x)
    (grades degrees : ℕ → ℕ) (coord : ℝ) (angular : ℕ → ℝ)
    (inventory : fullBank.RadialAngularInventory degrees
      (fun k => quarticFeedbackBase (grades k) (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc)
      coord angular)
    (degree : (9/8:ℝ) < ((degrees stage+1:ℕ):ℝ)*par.β)
    (slots : ℕ) (reserve speed : ℝ) (positive : 0 < reserve)
    (layouts : ∀ c ≤ ∑ o : L, Fintype.card (fullBank.Label o true), ∀ a : Fin c → ℕ,
      (∀ j, a j ≤ fullBank.momentArityBound) →
        RadialMomentStrata a (degrees stage) slots reserve ∧
        Real.sqrt ((radialMomentHaar a).real univ)*Real.sqrt slots ≤ speed)
    (joint rate value cap γ slow : ℝ) (hr : 0 < rate) (hγ : 0 < γ) (rowCost invCost : ℝ)
    (oneSlow : 1 ≤ slow)
    (charted : ∀ i, (site.atlas.chart i).toPartialEquiv = extChartAt IM (chart i))
    (cover : ∀ i, originalCutoffBody site.atlas chart i ⊆ interior (site.window i))
    (width : site.exponent = blockExponent stage + 2*par.β)
    (flight : RegisteredFlightGain par site.amplitude)
    (det : Fin 3 → Pos) (phase : (ℕ⊕ℕ) → M → ℝ) (wave : (ℕ⊕ℕ) → ℝ)
    (U V Z : MaterialWeight) (uLabel : U.label = sampledPrimaryLabel) :
    let a := site.amplitude
    let e := blockExponent stage
    let N := grades stage
    let deg := degrees stage
    let count := ∑ o : L, Fintype.card (fullBank.Label o true)
    let mass := fullBank.productMassFee
    let depth := nativeGridFeedbackDepth n stage
    let p := depth-520
    let J₀ := quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade stage N)
      depth (0:Fin 2).castSucc+3
    let t := (1+32:ℝ)*a^(e/2-par.β-(e/640-par.β))
    ∀ ht : 0 < t/128,
    (∀ x : M, (R x).packet.count ≤ count) →
    (∀ x : M, OriginalRadialRoomTrace (δ₁:=δ₁) fullBank (R x) true ∧
      PurchasedNormalRowBounds (R x).normal met J₀ (R x).packet.window t rowCost invCost) →
    (∀ x : M, (R x).FourthReceipt J₀ count ⟨t/128,ht⟩ t cap γ slow) →
    (∀ x : M, (R x).ground.cut = physicalGroundCutoff n ∧
      (R x).packet.PolynomialGaussianBounds (r*a^par.β) rate value ∧
      ((compactMaterialHaar (R x).packet.commonBody (R x).packet.commonHaar).real univ ≤ mass ∧
        ∀ l, ((R x).packet.density l:ℝ) ≤ mass) ∧
      ∀ «D» ⊆ (R x).packet.window, (R x).packet.JointCoefficientPrice J₀ ⟨t/128,ht⟩ «D» joint) →
    let J := N+p+5
    let w : Pos := ⟨Real.sqrt (a^e),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let gain := (a^e)^(-3:ℝ)*a^(-(e/32))
    let d₀ := Real.sqrt (secondaryAmplitude a^e)
    let geometry : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let prices := registeredFourthPrices j₀ site.atlas geometry J count mass joint rate value
      cap (γ/2) slow hr (half_pos hγ)
    let scalar := gain*prices.1
    let step : Pos := ⟨d₀*a^par.β,(registered_fourth_charges par site.positive site.small degree).2.2.1⟩
    a ≤ (registeredRadialMaterialCap qFrame j₀ site.atlas geometry N deg count par mass joint
      rate value cap γ slow r (angular stage) coord hr hγ rowCost invCost:ℝ) →
    let base := site.fourthExit stage
    let live := base.withMaterialPhases phase wave
    let T := mixedFourthZeroTensor live U V Z
    ∀ bill : ℝ, bill ≤ 1 →
    (∀ o z, z ∈ site.obs o → ∃ O, IsOpen O ∧ z ∈ O ∧ O ⊆ (site.chart o).target ∧
      ForcingJet (quarticFeedbackSourceOrder N depth 2) w O {z}
        (gain⁻¹ • chartTensorField (site.chart o) T.val) bill) →
    (∀ i, ∃ (b : L) (palette : Finset (ℕ⊕ℕ)) (O : Set X),
      V.label i ∈ selectedReturnWordSet palette 2 O (live.forcing U U U 0 b)) →
    ∃ reg : ∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (chartTensorField ob T.val) ob.target,
    ∃ fit : ∀ x : M, 32*(w:ℝ) ≤ (R x).radius,
    let F := fun x ↦ (R x).fourthCell stage T reg w (fit x)
    ∃ E₀ : ReachedGaussianPartition F, E₀.width = (fun x ↦ (F x).radius/2) ∧
      E₀.PhysicalBumps F w ∧
    (∀ i : ↥E₀.labels, ∀ j : ℕ, ∀ ell : Pos, (ell:ℝ) ≤ base.δ → ∀ O Z₀ : Set X,
      ForcingJet j ell O Z₀ (materialChartPart (site.chart (owner i.val)) (E₀.amplitude F i))
        (materialNativeAmplitudePrice site.atlas geometry j)) ∧
    ∃ arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ,
    ∃ layout : ∀ i, (R i.val).packet.arity = fun j ↦ arity i j+1,
    (∀ i, RadialMomentStrata (arity i) deg slots reserve ∧
      Real.sqrt ((radialMomentHaar (arity i)).real univ)*Real.sqrt slots ≤ speed) ∧
    Nonempty (∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex F i step)) →
      RadialFixedMomentPacket (arity i) deg slots) ∧
    ∀ (order : ℕ) (packets : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex F i step)) →
      RadialFixedMomentPacket (arity i) deg slots),
    let prim := fun i : ↥E₀.labels ↦ E₀.chargedGridPrimary F order p scalar par.secondary
      (x:=e) (Or.inl rfl) i d₀ step
    let atoms := fun i l ↦ E₀.radialSiteMomentAtoms F order i (arity i) (layout i) (packets i l)
    let W := secondarySiteLatticeWeight atoms prim (fun _ => base.δ)
    ∀ C₀ : MaterialWeight, C₀.weight.mean = 0 →
    (∀ i, ∃ (b : L) (palette : Finset (ℕ⊕ℕ)) (O : Set X),
      C₀.label i ∈ selectedReturnWordSet palette 3 O (live.forcing U W U 1 b)) →
    RadialTerminal site phase wave stage N U V Z W C₀ := by
  intro a e N deg count mass depth p J₀ t ht counts traced receipts rooms J w gain d₀ geometry
    prices scalar step entry base live T bill cheap paid prior
  have material (x : M) := registered_room_angular_material (fullBank:=fullBank)
    (traced x).1 inventory stage slots reserve speed positive (counts x) layouts
  have frozen (x : M) (k : ℕ) (hk : k ≤ N) :=
    (material x).1 k (hk.trans (quarticFeedbackBase_ge N depth (0:Fin 2).castSucc))
  have enough : N+p+5 ≤ J₀ := by
    change N+p+5 ≤ N+p+3+2*(depth+1)+3
    omega
  have nn : 0 ≤ r*a^par.β :=
    mul_nonneg (δpos.le.trans δsmall) (Real.rpow_nonneg site.positive.le _)
  have inside (o : L) : site.obs o ⊆ CenteredGaussianMenu.sourceInterior site o :=
    observed_inside_physical_source site chart charted cover o
  have thin : (w:ℝ) ≤ t/128 :=
    (registered_flight_grid_gain par site width ⟨t/128,ht⟩ rfl flight).2.1
  let xPrice := exists_registered_fourth_threshold qFrame j₀ site.atlas geometry p N (deg+1) count
    par mass joint rate value cap γ slow hr hγ rowCost invCost
  let yPrice := exists_registered_fourth_angular_threshold j₀ site.atlas geometry p N deg count
    par mass joint rate value cap γ slow r (angular stage) coord hr hγ
  have below : a ≤ min xPrice.choose yPrice.choose := entry
  obtain ⟨reg,fit,E₀,kept,bumps,solve⟩ := registered_radial_terminal R par N deg count J₀
    degree enough mass joint rate value cap γ slow hr hγ rowCost invCost fullBank.productMassFee_one
    oneSlow r (angular stage) coord nn rfl inventory.1 inside t ht thin counts (fun x => (traced x).2)
    receipts rooms frozen (registeredPhysicalSeed det) (by norm_num [registeredPhysicalSeed])
    (by norm_num [registeredPhysicalSeed]) phase wave U V Z width uLabel
    (below.trans (min_le_left _ _)) (below.trans (min_le_right _ _)) bill cheap paid prior
  let F := fun x ↦ (R x).fourthCell stage T reg w (fit x)
  refine ⟨reg,fit,E₀,kept,bumps,?_,?_⟩
  · intro i j ell le O Z₀
    have old : site.δ ≤ a^e := by
      change a^site.exponent ≤ a^e
      rw [width]
      exact Real.rpow_le_rpow_of_exponent_ge site.positive site.small
        (le_add_of_nonneg_right (mul_nonneg (by norm_num) par.beta_pos.le))
    have small : (w:ℝ) ≤ 1 :=
      (Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le site.small (blockExponent_pos stage).le)).trans_eq Real.sqrt_one
    have last : a^e ≤ (w:ℝ) := (Real.sq_sqrt (Real.rpow_nonneg site.positive.le _)).symm.le.trans
      (by rw [pow_two]; exact mul_le_of_le_one_right w.property.le small)
    exact E₀.charged_source_mask_jet F i j w ell
      (le.trans ((site.fourthExit_width par width).2.trans (old.trans last))) bumps site.smallScale O Z₀
  let arity := fun i : ↥E₀.labels => (material i.val).2.choose
  have selected (i : ↥E₀.labels) := (material i.val).2.choose_spec
  let layout := fun i : ↥E₀.labels => (selected i).1
  refine ⟨arity,layout,fun i => ⟨(selected i).2.2.1,(selected i).2.2.2.1⟩,
    ⟨fun i _ => Classical.choice (selected i).2.2.2.2⟩,?_⟩
  intro order packets prim atoms W C₀ zero mixed
  exact solve order arity layout (fun i => (selected i).2.1) slots packets
    (fun _ => base.δ) C₀ zero mixed

#print axioms registered_radial_terminal_from_inventory

section RegisteredFourthReturn
variable [DecidableEq L] {tol physicalFee γ floorFee : ℝ} {firstGrade : ℕ}
  (quote : fullBank.WeakMaterialQuote tol physicalFee γ floorFee firstGrade)
  (geometry : MixedPriceGeometry atlas) (chosen : PhysicalTransferBlocks atlas)
  (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ Model)) (basis : Module.Basis (Fin n) ℝ Model)
  (parAt : ∀ k, PhysicalFeedbackParameters n k)
  (degrees slots sector : ℕ → ℕ) (coord : ℝ) (angular : ℕ → ℝ)
  (det : ℕ → Fin 3 → Pos) (dv : ℕ) (power : Pos)
  (replyAt : ℕ → ℝ → ℝ → ℝ → ℝ → RegisteredPhysicalQuote)

/-- A single advance purchase for the installed returns and the two material estimates. -/
def registeredRadialFourthCap (stage : ℕ) (rowCost invCost slow jointCost : ℝ)
    (spatialLoss : ℕ → ℕ := fun _ => 0) : Pos :=
  let reply := replyAt stage rowCost invCost slow jointCost
  let sheets := ∑ o : L, Fintype.card (fullBank.Label o true)
  let slotCount := slots stage
  let total := registeredCoarseCount n (sector stage) M L sheets
  let par := parAt stage
  let N := (chosen.block (stage+1)).grade
  let deg := degrees stage
  let mass := fullBank.productMassFee
  let depth := nativeGridFeedbackDepth n stage
  let J₀ := quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade stage N)
    depth (0:Fin 2).castSucc+3
  let joint := radialMaterialJointFee n J₀ r quote.gaussianValue jointCost
  let rate := quote.«λ»
  let value := radialMaterialValueFee n r quote.gaussianValue
  let cap := max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1
  let hr : 0 < rate := quote.numbers.2.2.2.2.2.2.2.2.1
  let hγ : 0 < γ := quote.margin_pos
  let initialCost := registeredPhysicalAtomsFrom geometry stage N total slotCount
    (registeredReservedSeed (det stage) (spatialLoss stage)) dv power
    reply.pre reply.mass reply.intensity reply.shape reply.frequency
  let cost := registeredFirstMovement initialCost
  let rates := fun i : Fin 3 => MaterialGridKernelCosts.rates basis (reply.inverse i)
  let materials := registeredRadialMaterialCap qFrame j₀ atlas geometry N deg sheets par mass joint
    rate value cap γ slow r (angular stage) coord hr hγ rowCost invCost
  let returns := registeredRadialReturnCap (κ:=ℕ⊕ℕ) (q:=qFrame) atlas geometry stage N rates cost j₀ dual basis
  ⟨min (returns:ℝ) (materials:ℝ),lt_min returns.property materials.property⟩

set_option maxHeartbeats 24000000 in
/-- Read the original installation on the failed state. The two paid stages retain their
full observer orders, and their actual outputs determine the fourth demand. -/
theorem RegisteredFailedStage.radial_return
    {centers : L → Model} {eScale : Pos} {small : (eScale:ℝ) ≤ 1}
    {Fout : M → CriticalEmbedding.E (criticalDim n)} {μ h₀ room : ℝ} {exitCap : ℕ → ℝ}
    (failed : RegisteredFailedStage atlas chosen centers eScale small g Fout
      ((eScale:ℝ)*μ) fourthExitSlope h₀ room exitCap)
    (smooth : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fout)
    (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (rowAt invAt slowAt jointAt ceiling : ℕ → ℝ)
    (limit : ℕ → ℝ → ℝ → ℝ → ℝ → Pos)
    {spatialLoss : ℕ → ℕ}
    (leLimit : ∀ k b i s j, (limit k b i s j:ℝ) ≤
      (registeredRadialFourthCap (fullBank:=fullBank) quote geometry chosen dual basis parAt
        degrees slots sector coord angular det dv power replyAt k b i s j spatialLoss:ℝ))
    (belowLimit : ∀ k, ceiling k ≤ (limit k (rowAt k) (invAt k) (slowAt k) (jointAt k):ℝ))
    (entered : failed.state.amplitude ≤ ceiling failed.stage)
    (charted : ∀ i, (atlas.chart i).toPartialEquiv = extChartAt IM (chart i))
    (covering : ∀ i, originalCutoffBody atlas chart i ⊆ interior (geometry.window i))
    (inventory : fullBank.RadialAngularInventory degrees
      (fun k => quarticFeedbackBase (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc)
      coord angular)
    (reserve speed : ℝ) (positive : 0 < reserve)
    (layouts : ∀ c ≤ ∑ o : L, Fintype.card (fullBank.Label o true), ∀ ar : Fin c → ℕ,
      (∀ j, ar j ≤ fullBank.momentArityBound) →
        RadialMomentStrata ar (degrees failed.stage) (slots failed.stage) reserve ∧
        Real.sqrt ((radialMomentHaar ar).real univ)*Real.sqrt (slots failed.stage) ≤ speed)
    (phase₀ : L → (ℕ⊕ℕ) → Model → ℝ) (wave₀ : L → (ℕ⊕ℕ) → ℝ)
    (phase : (ℕ⊕ℕ) → M → ℝ) (wave : (ℕ⊕ℕ) → ℝ)
    (U : MaterialWeight) (uLabel : U.label = sampledPrimaryLabel) (zero : U.weight.mean = 0)
    {owner : M → L} :
  let stage := failed.stage
  let rowCost := rowAt stage
  let invCost := invAt stage
  let slow := slowAt stage
  let jointCost := jointAt stage
  let reply := replyAt stage rowCost invCost slow jointCost
  let sheets := ∑ o : L, Fintype.card (fullBank.Label o true)
  let slotCount := slots stage
  let total := registeredCoarseCount n (sector stage) M L sheets
  let par := parAt stage
  let N := (chosen.block (stage+1)).grade
  let deg := degrees stage
  let mass := fullBank.productMassFee
  let depth := nativeGridFeedbackDepth n stage
  let J₀ := quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade stage N)
    depth (0:Fin 2).castSucc+3
  let joint := radialMaterialJointFee n J₀ r quote.gaussianValue jointCost
  let rate := quote.«λ»
  let value := radialMaterialValueFee n r quote.gaussianValue
  let cap := max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1
  let hr : 0 < rate := quote.numbers.2.2.2.2.2.2.2.2.1
  let hγ : 0 < γ := quote.margin_pos
  let initialCost := registeredPhysicalAtomsFrom geometry stage N total slotCount
    (registeredReservedSeed (det stage) (spatialLoss stage)) dv power
    reply.pre reply.mass reply.intensity reply.shape reply.frequency
  let cost := registeredFirstMovement initialCost
  let rates := fun i : Fin 3 => MaterialGridKernelCosts.rates basis (reply.inverse i)
  let materials := registeredRadialMaterialCap qFrame j₀ atlas geometry N deg sheets par mass joint
    rate value cap γ slow r (angular stage) coord hr hγ rowCost invCost
  let returns := registeredRadialReturnCap (κ:=ℕ⊕ℕ) (q:=qFrame) atlas geometry stage N rates cost j₀ dual basis
  let Q := cost.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside stage N
  let buffered := fun i : Fin 3 => (rates i).buffered
  let start := prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=L) (q:=qFrame) (M:=M)
    j₀ dual basis N depth buffered Q (nativeGridCountRate L n)
  let site := physicalMixedSite atlas geometry centers eScale small (chosen.block stage) g Fout smooth
    μ hμ hμ₁ stage par.β par.beta_pos.le par.fine_width failed.state phase₀ wave₀
  let installed := site.withMaterialPhases phase wave
  let a := site.amplitude
  let e := blockExponent stage
  let p := depth-520
  (reply.withPrimaryCount total slotCount).PaidFailure (q:=qFrame) j₀ dual basis geometry stage N
    total slotCount (det stage) dv power par rowCost invCost (ceiling stage) chosen centers eScale small
    g Fout smooth μ hμ hμ₁ failed.state (spatialLoss stage) →
  RegisteredFlightGain par a → 1 ≤ slow →
  ∀ degree : (9/8:ℝ) < ((deg+1:ℕ):ℝ)*par.β,
  ∀ R : ∀ x : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner x) j₀ met
      (nativeRadialLaws (ordinaryLaw (owner x))) (nativeRadialBodies (ordinaryBody (owner x)))
      (r*a^par.β) x,
    let t := (1+32:ℝ)*a^(e/2-par.β-(e/640-par.β))
    ∀ ht : 0 < t/128,
    (∀ x : M, (R x).packet.count ≤ sheets) →
    (∀ x : M, OriginalRadialRoomTrace (δ₁:=δ₁) fullBank (R x) true ∧
      PurchasedNormalRowBounds (R x).normal met J₀ (R x).packet.window t rowCost invCost) →
    (∀ x : M, (R x).FourthReceipt J₀ sheets ⟨t/128,ht⟩ t cap γ slow) →
    (∀ x : M, (R x).ground.cut = physicalGroundCutoff n ∧
      (R x).packet.PolynomialGaussianBounds (r*a^par.β) rate value ∧
      ((compactMaterialHaar (R x).packet.commonBody (R x).packet.commonHaar).real univ ≤ mass ∧
        ∀ l, ((R x).packet.density l:ℝ) ≤ mass) ∧
      ∀ «D» ⊆ (R x).packet.window, (R x).packet.JointCoefficientPrice J₀ ⟨t/128,ht⟩ «D» joint) →
    let J := N+p+5
    let w : Pos := ⟨Real.sqrt (a^e),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let gain := (a^e)^(-3:ℝ)*a^(-(e/32))
    let d₀ := Real.sqrt (secondaryAmplitude a^e)
    let prices := registeredFourthPrices j₀ site.atlas geometry J sheets mass joint rate value
      cap (γ/2) slow hr (half_pos hγ)
    let scalar := gain*prices.1
    let step : Pos := ⟨d₀*a^par.β,(registered_fourth_charges par site.positive site.small degree).2.2.1⟩
    ∀ cover : MixedPrimaryCover installed U, cover.countRate ≤ cost.primaryCount.coefficient →
    (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*(par.β+par.η) →
    (∀ (i : Fin 3) (y : ℝ), y = e ∨ y = e+2*par.β →
      ∀ o z, z ∈ site.obs o →
      let ell : Pos := ⟨Real.sqrt (a^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
      installed.observedVelocityWindow U o (quarticFeedbackSourceOrder N depth i) ell (start.2 0)
        (par.β+par.η) 0 z) →
    Nonempty (MaterialGridMeanData (q:=qFrame) j₀ dual basis site phase wave stage N rates cost U U U 0) →
    ∀ origins : L → Model,
    RegisteredCellCarriers (q:=qFrame) j₀ dual basis site phase wave stage N rates cost origins w
      U cover reply.inverse reply.kernel →
    ∃ second : PaidQuarticStage installed (quarticFeedbackBase N depth 0) U U U 0 (4,4),
    ∃ third : PaidQuarticStage installed (quarticFeedbackBase N depth 1) U second.output U 1 (4,4),
    let V := second.output
    let Z := third.output
    let base := site.fourthExit stage
    let live := base.withMaterialPhases phase wave
    let T := mixedFourthZeroTensor live U V Z
    Z.weight.mean = 0 ∧ Z.hasLetterOrder 3 ∧
      (∀ i, ∃ (o : L) (palette : Finset (ℕ⊕ℕ)) (O : Set Model),
        V.label i ∈ selectedReturnWordSet palette 2 O (live.forcing U U U 0 o)) ∧
      (∀ i, ∃ (o : L) (palette : Finset (ℕ⊕ℕ)) (O : Set Model),
        Z.label i ∈ selectedReturnWordSet palette 3 O (live.forcing U V U 1 o)) ∧
    ∃ reg : ∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (chartTensorField ob T.val) ob.target,
    ∃ fit : ∀ x : M, 32*(w:ℝ) ≤ (R x).radius,
    let F := fun x ↦ (R x).fourthCell stage T reg w (fit x)
    ∃ E₀ : ReachedGaussianPartition F, E₀.width = (fun x ↦ (F x).radius/2) ∧
      E₀.PhysicalBumps F w ∧
    (∀ i : ↥E₀.labels, ∀ j : ℕ, ∀ ell : Pos, (ell:ℝ) ≤ base.δ → ∀ O Z₀ : Set X,
      ForcingJet j ell O Z₀ (materialChartPart (site.chart (owner i.val)) (E₀.amplitude F i))
        (materialNativeAmplitudePrice site.atlas geometry j)) ∧
    ∃ arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ,
    ∃ layout : ∀ i, (R i.val).packet.arity = fun j ↦ arity i j+1,
    (∀ i, RadialMomentStrata (arity i) deg slotCount reserve ∧
      Real.sqrt ((radialMomentHaar (arity i)).real univ)*Real.sqrt slotCount ≤ speed) ∧
    Nonempty (∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex F i step)) →
      RadialFixedMomentPacket (arity i) deg slotCount) ∧
    ∀ (order : ℕ) (packets : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex F i step)) →
      RadialFixedMomentPacket (arity i) deg slotCount),
    let prim := fun i : ↥E₀.labels ↦ E₀.chargedGridPrimary F order p scalar par.secondary
      (x:=e) (Or.inl rfl) i d₀ step
    let atoms := fun i l ↦ E₀.radialSiteMomentAtoms F order i (arity i) (layout i) (packets i l)
    let W := secondarySiteLatticeWeight atoms prim (fun _ => base.δ)
    W.weight.mean = 0 ∧ W.label = secondaryRegisterLabel ∧
    (let exit := {(site.fourthExit stage) with demand := T}
     let d : Pos := ⟨Real.sqrt exit.δ,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos exit.positive _)⟩
     let roomAt := E₀.chargedGridRoom F order step atoms
     let address := E₀.chargedGridPhaseData F order step d atoms
     let H₀ := quarticFeedbackOrder N depth
     let radius := reply.mass*reply.intensity
     ∀ (src : Fin W.weight.count → FixedGaussianMaterial exit) (t : Fin W.weight.count → ℝ),
      (∀ a, (src a).width = d) →
      (∀ a, (src a).source = (address a).1 ∧
        (src a).chart.symm '' (src a).body ⊆ tsupport (E₀.amplitude F (roomAt a)) ∧
        ∀ y ∈ (src a).body, ∀ j, |(y-(address a).2.1) j| ≤ (d:ℝ)*(3/site.amplitude^par.β)) →
      (∀ a, t a ≤ (radius:ℝ)^2) →
      ∀ raw : ∀ a, SampledGaussianMaterial (src a).chart (src a).body
        ((src a).onManifold (src a).nativeReal) ((src a).onManifold (src a).nativeImag)
        ((src a).extension.phase ∘ ((src a).chart.symm : X → M)) (((src a).width:ℝ)^2) H₀,
      (∀ a, (raw a).profile ≤ reply.shape) → (∀ a, ‖(raw a).frequency‖ ≤ reply.frequency) →
      (∀ a, ∀ x ∈ (src a).body, ∀ u v : X,
        ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
          ForcingJet N ⟨exit.δ,Real.rpow_pos_of_pos exit.positive _⟩ O {x}
            ((src a).spatialSite.sourceProjection site.reference site.σ u v)
            ((site.amplitude^(2:ℝ))*((reply.error:ℝ)*‖u‖*‖v‖))) →
      let ρ := fun a => Real.sqrt (site.amplitude^((n:ℝ)*par.β))*Real.sqrt (t a)
      (∀ a, W.weight.realField a = ρ a • (src a).onManifold (src a).nativeReal) →
      (∀ a, W.weight.imagField a = ρ a • (src a).onManifold (src a).nativeImag) →
      W.weight.mean = 0 ∧ W.label = secondaryRegisterLabel ∧
      ∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 0 0 W.weight
        site.reference (site.chart b) z N (Real.sqrt site.amplitude) site.σ site.amplitude
          (site.fourthExit stage).δ 11 11)) ∧
    ∀ C₀ : MaterialWeight, C₀.weight.mean = 0 →
    (∀ i, ∃ (b : L) (palette : Finset (ℕ⊕ℕ)) (O : Set X),
      C₀.label i ∈ selectedReturnWordSet palette 3 O (live.forcing U W U 1 b)) →
    RadialTerminal site phase wave stage N U V Z W C₀ := by
  intro stage rowCost invCost slow jointCost reply sheets slotCount total par N deg mass depth J₀
    joint rate value cap hr hγ initialCost cost rates materials returns Q buffered start site installed
    a e p paid flight oneSlow degree R t ht counts traced receipts rooms J w gain d₀ prices scalar step
    cover many loss velocity mean origins supplied
  have reached : a ≤ min (returns:ℝ) (materials:ℝ) :=
    entered.trans ((belowLimit stage).trans (leLimit stage rowCost invCost slow jointCost))
  have carry (i : L) : tsupport (atlas.part i) ⊆ geometry.window i :=
    (registered_part_carried atlas chart charted i).trans ((covering i).trans interior_subset)
  obtain ⟨V,Z,empty,orderZ,quadratic,cubic,jets,buy⟩ :=
    RegisteredPhysicalQuote.PaidFailure.radial_pair (q:=qFrame) (spatialLoss:=spatialLoss stage) j₀ dual basis geometry
      stage N total slotCount (det stage) dv power par (reply.withPrimaryCount total slotCount)
      rowCost invCost (ceiling stage) chosen centers eScale small g Fout smooth μ hμ hμ₁
      failed.state paid phase₀ wave₀ phase wave U carry cover many loss velocity mean zero origins supplied
  obtain ⟨second,third,eV,eZ⟩ := buy (reached.trans (min_le_left _ _))
  subst V Z
  refine ⟨second,third,empty,orderZ,quadratic,cubic,?_⟩
  obtain ⟨reg,fit,E₀,kept,bumps,masks,arity,layout,strata,nonempty,solve⟩ :=
    registered_radial_terminal_from_inventory (fullBank:=fullBank) (site:=site) (owner:=owner)
      par R (fun k => (chosen.block (k+1)).grade) degrees coord angular inventory degree
      slotCount reserve speed positive layouts joint rate value cap γ slow hr hγ rowCost invCost
      oneSlow charted covering rfl flight (det stage) phase wave U second.output third.output
      uLabel ht counts traced receipts rooms (reached.trans (min_le_right _ _)) 1 le_rfl jets quadratic
  refine ⟨reg,fit,E₀,kept,bumps,masks,arity,layout,strata,nonempty,?_⟩
  intro order packets prim atoms W
  refine ⟨rfl,rfl,?_,solve order packets⟩
  exact RegisteredFailedStage.radial_room_secondary (q:=qFrame) (h:=qFrame) (spatialLoss:=spatialLoss stage)
    (owner:=owner) (metric:=met) (H:=fun i => momentCore i) (r:=r*a^par.β)
    failed smooth hμ hμ₁ par geometry phase₀ wave₀ j₀ dual basis (sector stage)
    sheets slotCount (det stage) dv power reply rowCost invCost (ceiling stage) paid R counts
    (mixedFourthZeroTensor ((site.fourthExit stage).withMaterialPhases phase wave) U second.output third.output) reg fit E₀ bumps order deg scalar arity layout packets

#print axioms RegisteredFailedStage.radial_return

set_option maxHeartbeats 24000000 in
/-- Route the actual harmonic and mixed stages into the fourth inventory.
The stages use precisely the spectra bought by their own solves. -/
theorem RegisteredFailedStage.radial_split_return
    {centers : L → Model} {eScale : Pos} {small : (eScale:ℝ) ≤ 1}
    {Fout : M → CriticalEmbedding.E (criticalDim n)} {μ h₀ room : ℝ} {exitCap : ℕ → ℝ}
    (failed : RegisteredFailedStage atlas chosen centers eScale small g Fout
      ((eScale:ℝ)*μ) fourthExitSlope h₀ room exitCap)
    (smooth : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fout)
    (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (rowAt invAt slowAt jointAt ceiling : ℕ → ℝ)
    (limit : ℕ → ℝ → ℝ → ℝ → ℝ → Pos)
    {spatialLoss : ℕ → ℕ}
    (leLimit : ∀ k b i s j, (limit k b i s j:ℝ) ≤
      (registeredRadialFourthCap (fullBank:=fullBank) quote geometry chosen dual basis parAt
        degrees slots sector coord angular det dv power replyAt k b i s j spatialLoss:ℝ))
    (belowLimit : ∀ k, ceiling k ≤ (limit k (rowAt k) (invAt k) (slowAt k) (jointAt k):ℝ))
    (entered : failed.state.amplitude ≤ ceiling failed.stage)
    (charted : ∀ i, (atlas.chart i).toPartialEquiv = extChartAt IM (chart i))
    (covering : ∀ i, originalCutoffBody atlas chart i ⊆ interior (geometry.window i))
    (inventory : fullBank.RadialAngularInventory degrees
      (fun k => quarticFeedbackBase (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc)
      coord angular)
    (reserve speed : ℝ) (positive : 0 < reserve)
    (layouts : ∀ c ≤ ∑ o : L, Fintype.card (fullBank.Label o true), ∀ ar : Fin c → ℕ,
      (∀ j, ar j ≤ fullBank.momentArityBound) →
        RadialMomentStrata ar (degrees failed.stage) (slots failed.stage) reserve ∧
        Real.sqrt ((radialMomentHaar ar).real univ)*Real.sqrt (slots failed.stage) ≤ speed)
    (phase₀ : L → (ℕ⊕ℕ) → Model → ℝ) (wave₀ : L → (ℕ⊕ℕ) → ℝ)
    (phase : (ℕ⊕ℕ) → M → ℝ) (wave : (ℕ⊕ℕ) → ℝ)
    (U : MaterialWeight) (uLabel : U.label = sampledPrimaryLabel)
    {Cut₂ Cut₃ : Type*} [Fintype Cut₂] [Fintype Cut₃]
    {owner : M → L} :
  let stage := failed.stage
  let rowCost := rowAt stage
  let invCost := invAt stage
  let slow := slowAt stage
  let jointCost := jointAt stage
  let reply := replyAt stage rowCost invCost slow jointCost
  let sheets := ∑ o : L, Fintype.card (fullBank.Label o true)
  let slotCount := slots stage
  let total := registeredCoarseCount n (sector stage) M L sheets
  let par := parAt stage
  let N := (chosen.block (stage+1)).grade
  let deg := degrees stage
  let mass := fullBank.productMassFee
  let depth := nativeGridFeedbackDepth n stage
  let J₀ := quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade stage N)
    depth (0:Fin 2).castSucc+3
  let joint := radialMaterialJointFee n J₀ r quote.gaussianValue jointCost
  let rate := quote.«λ»
  let value := radialMaterialValueFee n r quote.gaussianValue
  let cap := max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1
  let hr : 0 < rate := quote.numbers.2.2.2.2.2.2.2.2.1
  let hγ : 0 < γ := quote.margin_pos
  let initialCost := registeredPhysicalAtomsFrom geometry stage N total slotCount
    (registeredReservedSeed (det stage) (spatialLoss stage)) dv power
    reply.pre reply.mass reply.intensity reply.shape reply.frequency
  let cost := registeredFirstMovement initialCost
  let rates := fun i : Fin 3 => MaterialGridKernelCosts.rates basis (reply.inverse i)
  let materials := registeredRadialMaterialCap qFrame j₀ atlas geometry N deg sheets par mass joint
    rate value cap γ slow r (angular stage) coord hr hγ rowCost invCost
  let returns := registeredRadialReturnCap (κ:=ℕ⊕ℕ) (q:=qFrame) atlas geometry stage N rates cost j₀ dual basis
  let Q := cost.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside stage N
  let buffered := fun i : Fin 3 => (rates i).buffered
  let start := prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=L) (q:=qFrame) (M:=M)
    j₀ dual basis N depth buffered Q (nativeGridCountRate L n)
  let site := physicalMixedSite atlas geometry centers eScale small (chosen.block stage) g Fout smooth
    μ hμ hμ₁ stage par.β par.beta_pos.le par.fine_width failed.state phase₀ wave₀
  let installed := site.withMaterialPhases phase wave
  let a := site.amplitude
  let e := blockExponent stage
  let p := depth-520
  (reply.withPrimaryCount total slotCount).PaidFailure (q:=qFrame) j₀ dual basis geometry stage N
    total slotCount (det stage) dv power par rowCost invCost (ceiling stage) chosen centers eScale small
    g Fout smooth μ hμ hμ₁ failed.state (spatialLoss stage) →
  RegisteredFlightGain par a → 1 ≤ slow →
  ∀ degree : (9/8:ℝ) < ((deg+1:ℕ):ℝ)*par.β,
  ∀ R : ∀ x : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner x) j₀ met
      (nativeRadialLaws (ordinaryLaw (owner x))) (nativeRadialBodies (ordinaryBody (owner x)))
      (r*a^par.β) x,
    let t := (1+32:ℝ)*a^(e/2-par.β-(e/640-par.β))
    ∀ ht : 0 < t/128,
    (∀ x : M, (R x).packet.count ≤ sheets) →
    (∀ x : M, OriginalRadialRoomTrace (δ₁:=δ₁) fullBank (R x) true ∧
      PurchasedNormalRowBounds (R x).normal met J₀ (R x).packet.window t rowCost invCost) →
    (∀ x : M, (R x).FourthReceipt J₀ sheets ⟨t/128,ht⟩ t cap γ slow) →
    (∀ x : M, (R x).ground.cut = physicalGroundCutoff n ∧
      (R x).packet.PolynomialGaussianBounds (r*a^par.β) rate value ∧
      ((compactMaterialHaar (R x).packet.commonBody (R x).packet.commonHaar).real univ ≤ mass ∧
        ∀ l, ((R x).packet.density l:ℝ) ≤ mass) ∧
      ∀ «D» ⊆ (R x).packet.window, (R x).packet.JointCoefficientPrice J₀ ⟨t/128,ht⟩ «D» joint) →
    let J := N+p+5
    let w : Pos := ⟨Real.sqrt (a^e),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let gain := (a^e)^(-3:ℝ)*a^(-(e/32))
    let d₀ := Real.sqrt (secondaryAmplitude a^e)
    let prices := registeredFourthPrices j₀ site.atlas geometry J sheets mass joint rate value
      cap (γ/2) slow hr (half_pos hγ)
    let scalar := gain*prices.1
    let step : Pos := ⟨d₀*a^par.β,(registered_fourth_charges par site.positive site.small degree).2.2.1⟩
    let extra := registeredQuadraticVelocity (κ:=ℕ⊕ℕ) («ι»:=L) (q:=qFrame) (M:=M)
      j₀ dual basis stage N buffered Q
    let full := cost.registeredQuadraticReserve extra.coefficient
    let later := full.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside stage N
    let book := prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=L) (q:=qFrame) (M:=M)
      j₀ dual basis N depth buffered later (nativeGridCountRate L n)
    ∀ (second : RegisteredSplitStage (q:=qFrame) j₀ dual basis site phase wave stage N rates cost U U U 0 Cut₂)
      (third : RegisteredSplitStage (q:=qFrame) j₀ dual basis site phase wave stage N rates cost U second.output U 1 Cut₃),
    let V := second.output
    let Z := third.output
    let base := site.fourthExit stage
    let live := base.withMaterialPhases phase wave
    let T := mixedFourthZeroTensor live U V Z
    let H := quarticFeedbackSourceOrder N depth 2
    (∀ o z, z ∈ site.obs o → installed.observedVelocityWindow U o H w (start.2 0) (par.β+par.η) 0 z) →
    (∀ o z, z ∈ site.obs o → installed.observedVelocityWindow V o H w (book.2 1) (par.β+par.η) 1 z) →
    (∀ o z, z ∈ site.obs o → installed.observedVelocityWindow Z o H w (book.2 2) (par.β+par.η) 2 z) →
    Z.hasLetterOrder 3 ∧
      (∀ i, ∃ (o : L) (palette : Finset (ℕ⊕ℕ)) (O : Set Model),
        V.label i ∈ selectedReturnWordSet palette 2 O (live.forcing U U U 0 o)) ∧
      (∀ i, ∃ (o : L) (palette : Finset (ℕ⊕ℕ)) (O : Set Model),
        Z.label i ∈ selectedReturnWordSet palette 3 O (live.forcing U V U 1 o)) ∧
    ∃ reg : ∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (chartTensorField ob T.val) ob.target,
    ∃ fit : ∀ x : M, 32*(w:ℝ) ≤ (R x).radius,
    let F := fun x ↦ (R x).fourthCell stage T reg w (fit x)
    ∃ E₀ : ReachedGaussianPartition F, E₀.width = (fun x ↦ (F x).radius/2) ∧
      E₀.PhysicalBumps F w ∧
    (∀ i : ↥E₀.labels, ∀ j : ℕ, ∀ ell : Pos, (ell:ℝ) ≤ base.δ → ∀ O Z₀ : Set X,
      ForcingJet j ell O Z₀ (materialChartPart (site.chart (owner i.val)) (E₀.amplitude F i))
        (materialNativeAmplitudePrice site.atlas geometry j)) ∧
    ∃ arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ,
    ∃ layout : ∀ i, (R i.val).packet.arity = fun j ↦ arity i j+1,
    (∀ i, RadialMomentStrata (arity i) deg slotCount reserve ∧
      Real.sqrt ((radialMomentHaar (arity i)).real univ)*Real.sqrt slotCount ≤ speed) ∧
    Nonempty (∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex F i step)) →
      RadialFixedMomentPacket (arity i) deg slotCount) ∧
    ∀ (order : ℕ) (packets : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex F i step)) →
      RadialFixedMomentPacket (arity i) deg slotCount),
    let prim := fun i : ↥E₀.labels ↦ E₀.chargedGridPrimary F order p scalar par.secondary
      (x:=e) (Or.inl rfl) i d₀ step
    let atoms := fun i l ↦ E₀.radialSiteMomentAtoms F order i (arity i) (layout i) (packets i l)
    let W := secondarySiteLatticeWeight atoms prim (fun _ => base.δ)
    W.weight.mean = 0 ∧ W.label = secondaryRegisterLabel ∧
    (let exit := {(site.fourthExit stage) with demand := T}
     let d : Pos := ⟨Real.sqrt exit.δ,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos exit.positive _)⟩
     let roomAt := E₀.chargedGridRoom F order step atoms
     let address := E₀.chargedGridPhaseData F order step d atoms
     let H₀ := quarticFeedbackOrder N depth
     let radius := reply.mass*reply.intensity
     ∀ (src : Fin W.weight.count → FixedGaussianMaterial exit) (t : Fin W.weight.count → ℝ),
      (∀ a, (src a).width = d) →
      (∀ a, (src a).source = (address a).1 ∧
        (src a).chart.symm '' (src a).body ⊆ tsupport (E₀.amplitude F (roomAt a)) ∧
        ∀ y ∈ (src a).body, ∀ j, |(y-(address a).2.1) j| ≤ (d:ℝ)*(3/site.amplitude^par.β)) →
      (∀ a, t a ≤ (radius:ℝ)^2) →
      ∀ raw : ∀ a, SampledGaussianMaterial (src a).chart (src a).body
        ((src a).onManifold (src a).nativeReal) ((src a).onManifold (src a).nativeImag)
        ((src a).extension.phase ∘ ((src a).chart.symm : X → M)) (((src a).width:ℝ)^2) H₀,
      (∀ a, (raw a).profile ≤ reply.shape) → (∀ a, ‖(raw a).frequency‖ ≤ reply.frequency) →
      (∀ a, ∀ x ∈ (src a).body, ∀ u v : X,
        ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
          ForcingJet N ⟨exit.δ,Real.rpow_pos_of_pos exit.positive _⟩ O {x}
            ((src a).spatialSite.sourceProjection site.reference site.σ u v)
            ((site.amplitude^(2:ℝ))*((reply.error:ℝ)*‖u‖*‖v‖))) →
      let ρ := fun a => Real.sqrt (site.amplitude^((n:ℝ)*par.β))*Real.sqrt (t a)
      (∀ a, W.weight.realField a = ρ a • (src a).onManifold (src a).nativeReal) →
      (∀ a, W.weight.imagField a = ρ a • (src a).onManifold (src a).nativeImag) →
      W.weight.mean = 0 ∧ W.label = secondaryRegisterLabel ∧
      ∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 0 0 W.weight
        site.reference (site.chart b) z N (Real.sqrt site.amplitude) site.σ site.amplitude
          (site.fourthExit stage).δ 11 11)) ∧
    ∀ C₀ : MaterialWeight, C₀.weight.mean = 0 →
    (∀ i, ∃ (b : L) (palette : Finset (ℕ⊕ℕ)) (O : Set X),
      C₀.label i ∈ selectedReturnWordSet palette 3 O (live.forcing U W U 1 b)) →
    RadialTerminal site phase wave stage N U V Z W C₀ := by
  intro stage rowCost invCost slow jointCost reply sheets slotCount total par N deg mass depth J₀
    joint rate value cap hr hγ initialCost cost rates materials returns Q buffered start site installed
    a e p paid flight oneSlow degree R t ht counts traced receipts rooms J w gain d₀ prices scalar step
    extra full later book second third V Z base live T H primary readV readZ
  have reached : a ≤ min (returns:ℝ) (materials:ℝ) :=
    entered.trans ((belowLimit stage).trans (leLimit stage rowCost invCost slow jointCost))
  have jets := RegisteredPhysicalQuote.PaidFailure.radial_split_jet (q:=qFrame) (spatialLoss:=spatialLoss stage) j₀ dual basis geometry
      stage N total slotCount (det stage) dv power par (reply.withPrimaryCount total slotCount)
      rowCost invCost (ceiling stage) chosen centers eScale small g Fout smooth μ hμ hμ₁
      failed.state paid phase₀ wave₀ phase wave U V Z primary readV readZ
  have quadratic (i : Fin V.weight.count) : ∃ (o : L) (palette : Finset (ℕ⊕ℕ)) (O : Set Model),
      V.label i ∈ selectedReturnWordSet palette 2 O (live.forcing U U U 0 o) := by
    let c := mixedGridCell second.spectrum.labels i
    exact ⟨second.spectrum.origin c,second.spectrum.palette c,second.spectrum.body c,
      (mixedGridIndex second.spectrum.labels i).2.property⟩
  refine ⟨third.spectrum.hasLetterOrder third.data.wavelength
    (finiteNormalMean Finset.univ third.mean.summands) third.modes,quadratic,?_,?_⟩
  · intro i
    let c := mixedGridCell third.spectrum.labels i
    exact ⟨third.spectrum.origin c,third.spectrum.palette c,third.spectrum.body c,
      (mixedGridIndex third.spectrum.labels i).2.property⟩
  obtain ⟨reg,fit,E₀,kept,bumps,masks,arity,layout,strata,nonempty,solve⟩ :=
    registered_radial_terminal_from_inventory (fullBank:=fullBank) (site:=site) (owner:=owner)
      par R (fun k => (chosen.block (k+1)).grade) degrees coord angular inventory degree
      slotCount reserve speed positive layouts joint rate value cap γ slow hr hγ rowCost invCost
      oneSlow charted covering rfl flight (det stage) phase wave U second.output third.output
      uLabel ht counts traced receipts rooms (reached.trans (min_le_right _ _)) 1 le_rfl jets quadratic
  refine ⟨reg,fit,E₀,kept,bumps,masks,arity,layout,strata,nonempty,?_⟩
  intro order packets prim atoms W
  refine ⟨rfl,rfl,?_,solve order packets⟩
  exact RegisteredFailedStage.radial_room_secondary (q:=qFrame) (h:=qFrame) (spatialLoss:=spatialLoss stage)
    (owner:=owner) (metric:=met) (H:=fun i => momentCore i) (r:=r*a^par.β)
    failed smooth hμ hμ₁ par geometry phase₀ wave₀ j₀ dual basis (sector stage)
    sheets slotCount (det stage) dv power reply rowCost invCost (ceiling stage) paid R counts
    (mixedFourthZeroTensor ((site.fourthExit stage).withMaterialPhases phase wave) U second.output third.output) reg fit E₀ bumps order deg scalar arity layout packets

#print axioms RegisteredFailedStage.radial_split_return

/-- Input for the fourth cap of the room obstruction. Both observer fees
are chosen from the same four prices as the physical quote. -/
def registeredRadialRepricedCap (feeAt : ℕ → ℝ → ℝ → ℝ → ℝ → Fin 2 → ForcingSeedRate)
    (stage : ℕ) (rowCost invCost slow jointCost : ℝ)
    (spatialLoss : ℕ → ℕ := fun _ => 0) : Pos :=
  let reply := replyAt stage rowCost invCost slow jointCost
  let sheets := ∑ o : L, Fintype.card (fullBank.Label o true)
  let slotCount := slots stage
  let total := registeredCoarseCount n (sector stage) M L sheets
  let N := (chosen.block (stage+1)).grade
  let old := registeredRadialFourthCap (fullBank:=fullBank) quote geometry chosen dual basis parAt
    degrees slots sector coord angular det dv power replyAt stage rowCost invCost slow jointCost spatialLoss
  let fee := feeAt stage rowCost invCost slow jointCost
  let fourth := registeredRepricedFourth (q:=qFrame) j₀ dual basis geometry stage N total slotCount
    (det stage) dv power reply fee (spatialLoss stage)
  registeredRepricedCap stage fourth old

set_option maxHeartbeats 24000000 in
/-- Use the new cap for the seed and the original cap for the material.
The mode fields keep their original costs and their actual observed rates. -/
theorem RegisteredFailedStage.radial_repriced_return
    {centers : L → Model} {eScale : Pos} {small : (eScale:ℝ) ≤ 1}
    {Fout : M → CriticalEmbedding.E (criticalDim n)} {μ h₀ room : ℝ} {exitCap : ℕ → ℝ}
    (failed : RegisteredFailedStage atlas chosen centers eScale small g Fout
      ((eScale:ℝ)*μ) fourthExitSlope h₀ room exitCap)
    (smooth : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fout)
    (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (rowAt invAt slowAt jointAt ceiling : ℕ → ℝ)
    (feeAt : ℕ → ℝ → ℝ → ℝ → ℝ → Fin 2 → ForcingSeedRate)
    (limit : ℕ → ℝ → ℝ → ℝ → ℝ → Pos)
    {spatialLoss : ℕ → ℕ}
    (leLimit : ∀ k b i s j, (limit k b i s j:ℝ) ≤
      (registeredRadialRepricedCap (fullBank:=fullBank) quote geometry chosen dual basis parAt
        degrees slots sector coord angular det dv power replyAt feeAt k b i s j spatialLoss:ℝ))
    (belowLimit : ∀ k, ceiling k ≤ (limit k (rowAt k) (invAt k) (slowAt k) (jointAt k):ℝ))
    (entered : failed.state.amplitude ≤ ceiling failed.stage)
    (charted : ∀ i, (atlas.chart i).toPartialEquiv = extChartAt IM (chart i))
    (covering : ∀ i, originalCutoffBody atlas chart i ⊆ interior (geometry.window i))
    (inventory : fullBank.RadialAngularInventory degrees
      (fun k => quarticFeedbackBase (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc)
      coord angular)
    (reserve speed : ℝ) (positive : 0 < reserve)
    (layouts : ∀ c ≤ ∑ o : L, Fintype.card (fullBank.Label o true), ∀ ar : Fin c → ℕ,
      (∀ j, ar j ≤ fullBank.momentArityBound) →
        RadialMomentStrata ar (degrees failed.stage) (slots failed.stage) reserve ∧
        Real.sqrt ((radialMomentHaar ar).real univ)*Real.sqrt (slots failed.stage) ≤ speed)
    (phase₀ : L → (ℕ⊕ℕ) → Model → ℝ) (wave₀ : L → (ℕ⊕ℕ) → ℝ)
    (phase : (ℕ⊕ℕ) → M → ℝ) (wave : (ℕ⊕ℕ) → ℝ)
    (U : MaterialWeight) (uLabel : U.label = sampledPrimaryLabel)
    {Cut₂ Cut₃ : Type*} [Fintype Cut₂] [Fintype Cut₃]
    {owner : M → L} :
  let stage := failed.stage
  let rowCost := rowAt stage
  let invCost := invAt stage
  let slow := slowAt stage
  let jointCost := jointAt stage
  let reply := replyAt stage rowCost invCost slow jointCost
  let sheets := ∑ o : L, Fintype.card (fullBank.Label o true)
  let slotCount := slots stage
  let total := registeredCoarseCount n (sector stage) M L sheets
  let par := parAt stage
  let N := (chosen.block (stage+1)).grade
  let deg := degrees stage
  let mass := fullBank.productMassFee
  let depth := nativeGridFeedbackDepth n stage
  let J₀ := quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade stage N)
    depth (0:Fin 2).castSucc+3
  let joint := radialMaterialJointFee n J₀ r quote.gaussianValue jointCost
  let rate := quote.«λ»
  let value := radialMaterialValueFee n r quote.gaussianValue
  let cap := max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1
  let hr : 0 < rate := quote.numbers.2.2.2.2.2.2.2.2.1
  let hγ : 0 < γ := quote.margin_pos
  let initialCost := registeredPhysicalAtomsFrom geometry stage N total slotCount
    (registeredReservedSeed (det stage) (spatialLoss stage)) dv power
    reply.pre reply.mass reply.intensity reply.shape reply.frequency
  let cost := registeredFirstMovement initialCost
  let rates := fun i : Fin 3 => MaterialGridKernelCosts.rates basis (reply.inverse i)
  let materials := registeredRadialMaterialCap qFrame j₀ atlas geometry N deg sheets par mass joint
    rate value cap γ slow r (angular stage) coord hr hγ rowCost invCost
  let returns := registeredRadialReturnCap (κ:=ℕ⊕ℕ) (q:=qFrame) atlas geometry stage N rates cost j₀ dual basis
  let Q := cost.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside stage N
  let buffered := fun i : Fin 3 => (rates i).buffered
  let start := prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=L) (q:=qFrame) (M:=M)
    j₀ dual basis N depth buffered Q (nativeGridCountRate L n)
  let site := physicalMixedSite atlas geometry centers eScale small (chosen.block stage) g Fout smooth
    μ hμ hμ₁ stage par.β par.beta_pos.le par.fine_width failed.state phase₀ wave₀
  let installed := site.withMaterialPhases phase wave
  let a := site.amplitude
  let e := blockExponent stage
  let p := depth-520
  (reply.withPrimaryCount total slotCount).PaidFailure (q:=qFrame) j₀ dual basis geometry stage N
    total slotCount (det stage) dv power par rowCost invCost (ceiling stage) chosen centers eScale small
    g Fout smooth μ hμ hμ₁ failed.state (spatialLoss stage) →
  RegisteredFlightGain par a → 1 ≤ slow →
  ∀ degree : (9/8:ℝ) < ((deg+1:ℕ):ℝ)*par.β,
  ∀ R : ∀ x : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner x) j₀ met
      (nativeRadialLaws (ordinaryLaw (owner x))) (nativeRadialBodies (ordinaryBody (owner x)))
      (r*a^par.β) x,
    let t := (1+32:ℝ)*a^(e/2-par.β-(e/640-par.β))
    ∀ ht : 0 < t/128,
    (∀ x : M, (R x).packet.count ≤ sheets) →
    (∀ x : M, OriginalRadialRoomTrace (δ₁:=δ₁) fullBank (R x) true ∧
      PurchasedNormalRowBounds (R x).normal met J₀ (R x).packet.window t rowCost invCost) →
    (∀ x : M, (R x).FourthReceipt J₀ sheets ⟨t/128,ht⟩ t cap γ slow) →
    (∀ x : M, (R x).ground.cut = physicalGroundCutoff n ∧
      (R x).packet.PolynomialGaussianBounds (r*a^par.β) rate value ∧
      ((compactMaterialHaar (R x).packet.commonBody (R x).packet.commonHaar).real univ ≤ mass ∧
        ∀ l, ((R x).packet.density l:ℝ) ≤ mass) ∧
      ∀ «D» ⊆ (R x).packet.window, (R x).packet.JointCoefficientPrice J₀ ⟨t/128,ht⟩ «D» joint) →
    let J := N+p+5
    let w : Pos := ⟨Real.sqrt (a^e),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let gain := (a^e)^(-3:ℝ)*a^(-(e/32))
    let d₀ := Real.sqrt (secondaryAmplitude a^e)
    let prices := registeredFourthPrices j₀ site.atlas geometry J sheets mass joint rate value
      cap (γ/2) slow hr (half_pos hγ)
    let scalar := gain*prices.1
    let step : Pos := ⟨d₀*a^par.β,(registered_fourth_charges par site.positive site.small degree).2.2.1⟩
    let fee := feeAt stage rowCost invCost slow jointCost
    (∀ i : Fin 2, (fee i).loss ≤ (start.2 i.succ).loss) →
    ∀ (second : RegisteredSplitStage (q:=qFrame) j₀ dual basis site phase wave stage N rates cost U U U 0 Cut₂)
      (third : RegisteredSplitStage (q:=qFrame) j₀ dual basis site phase wave stage N rates cost U second.output U 1 Cut₃),
    let V := second.output
    let Z := third.output
    let base := site.fourthExit stage
    let live := base.withMaterialPhases phase wave
    let T := mixedFourthZeroTensor live U V Z
    let H := quarticFeedbackSourceOrder N depth 2
    (∀ o z, z ∈ site.obs o → installed.observedVelocityWindow U o H w (start.2 0) (par.β+par.η) 0 z) →
    (∀ o z, z ∈ site.obs o → installed.observedVelocityWindow V o H w (fee 0) (par.β+par.η) 1 z) →
    (∀ o z, z ∈ site.obs o → installed.observedVelocityWindow Z o H w (fee 1) (par.β+par.η) 2 z) →
    Z.hasLetterOrder 3 ∧
      (∀ i, ∃ (o : L) (palette : Finset (ℕ⊕ℕ)) (O : Set Model),
        V.label i ∈ selectedReturnWordSet palette 2 O (live.forcing U U U 0 o)) ∧
      (∀ i, ∃ (o : L) (palette : Finset (ℕ⊕ℕ)) (O : Set Model),
        Z.label i ∈ selectedReturnWordSet palette 3 O (live.forcing U V U 1 o)) ∧
    ∃ reg : ∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (chartTensorField ob T.val) ob.target,
    ∃ fit : ∀ x : M, 32*(w:ℝ) ≤ (R x).radius,
    let F := fun x ↦ (R x).fourthCell stage T reg w (fit x)
    ∃ E₀ : ReachedGaussianPartition F, E₀.width = (fun x ↦ (F x).radius/2) ∧
      E₀.PhysicalBumps F w ∧
    (∀ i : ↥E₀.labels, ∀ j : ℕ, ∀ ell : Pos, (ell:ℝ) ≤ base.δ → ∀ O Z₀ : Set X,
      ForcingJet j ell O Z₀ (materialChartPart (site.chart (owner i.val)) (E₀.amplitude F i))
        (materialNativeAmplitudePrice site.atlas geometry j)) ∧
    ∃ arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ,
    ∃ layout : ∀ i, (R i.val).packet.arity = fun j ↦ arity i j+1,
    (∀ i, RadialMomentStrata (arity i) deg slotCount reserve ∧
      Real.sqrt ((radialMomentHaar (arity i)).real univ)*Real.sqrt slotCount ≤ speed) ∧
    Nonempty (∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex F i step)) →
      RadialFixedMomentPacket (arity i) deg slotCount) ∧
    ∀ (order : ℕ) (packets : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex F i step)) →
      RadialFixedMomentPacket (arity i) deg slotCount),
    let prim := fun i : ↥E₀.labels ↦ E₀.chargedGridPrimary F order p scalar par.secondary
      (x:=e) (Or.inl rfl) i d₀ step
    let atoms := fun i l ↦ E₀.radialSiteMomentAtoms F order i (arity i) (layout i) (packets i l)
    let W := secondarySiteLatticeWeight atoms prim (fun _ => base.δ)
    W.weight.mean = 0 ∧ W.label = secondaryRegisterLabel ∧
    (let exit := {(site.fourthExit stage) with demand := T}
     let d : Pos := ⟨Real.sqrt exit.δ,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos exit.positive _)⟩
     let roomAt := E₀.chargedGridRoom F order step atoms
     let address := E₀.chargedGridPhaseData F order step d atoms
     let H₀ := quarticFeedbackOrder N depth
     let radius := reply.mass*reply.intensity
     ∀ (src : Fin W.weight.count → FixedGaussianMaterial exit) (t : Fin W.weight.count → ℝ),
      (∀ a, (src a).width = d) →
      (∀ a, (src a).source = (address a).1 ∧
        (src a).chart.symm '' (src a).body ⊆ tsupport (E₀.amplitude F (roomAt a)) ∧
        ∀ y ∈ (src a).body, ∀ j, |(y-(address a).2.1) j| ≤ (d:ℝ)*(3/site.amplitude^par.β)) →
      (∀ a, t a ≤ (radius:ℝ)^2) →
      ∀ raw : ∀ a, SampledGaussianMaterial (src a).chart (src a).body
        ((src a).onManifold (src a).nativeReal) ((src a).onManifold (src a).nativeImag)
        ((src a).extension.phase ∘ ((src a).chart.symm : X → M)) (((src a).width:ℝ)^2) H₀,
      (∀ a, (raw a).profile ≤ reply.shape) → (∀ a, ‖(raw a).frequency‖ ≤ reply.frequency) →
      (∀ a, ∀ x ∈ (src a).body, ∀ u v : X,
        ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
          ForcingJet N ⟨exit.δ,Real.rpow_pos_of_pos exit.positive _⟩ O {x}
            ((src a).spatialSite.sourceProjection site.reference site.σ u v)
            ((site.amplitude^(2:ℝ))*((reply.error:ℝ)*‖u‖*‖v‖))) →
      let ρ := fun a => Real.sqrt (site.amplitude^((n:ℝ)*par.β))*Real.sqrt (t a)
      (∀ a, W.weight.realField a = ρ a • (src a).onManifold (src a).nativeReal) →
      (∀ a, W.weight.imagField a = ρ a • (src a).onManifold (src a).nativeImag) →
      W.weight.mean = 0 ∧ W.label = secondaryRegisterLabel ∧
      ∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 0 0 W.weight
        site.reference (site.chart b) z N (Real.sqrt site.amplitude) site.σ site.amplitude
          (site.fourthExit stage).δ 11 11)) ∧
    ∀ C₀ : MaterialWeight, C₀.weight.mean = 0 →
    (∀ i, ∃ (b : L) (palette : Finset (ℕ⊕ℕ)) (O : Set X),
      C₀.label i ∈ selectedReturnWordSet palette 3 O (live.forcing U W U 1 b)) →
    RadialTerminal site phase wave stage N U V Z W C₀ := by
  intro stage rowCost invCost slow jointCost reply sheets slotCount total par N deg mass depth J₀
    joint rate value cap hr hγ initialCost cost rates materials returns Q buffered start site installed
    a e p paid flight oneSlow degree R t ht counts traced receipts rooms J w gain d₀ prices scalar step
    fee loss second third V Z base live T H primary readV readZ
  let old := registeredRadialFourthCap (fullBank:=fullBank) quote geometry chosen dual basis parAt
    degrees slots sector coord angular det dv power replyAt stage rowCost invCost slow jointCost spatialLoss
  let fourth := registeredRepricedFourth (q:=qFrame) j₀ dual basis geometry stage N total slotCount
    (det stage) dv power reply fee (spatialLoss stage)
  have paidNew : a ≤ (registeredRepricedCap stage fourth old:ℝ) :=
    entered.trans ((belowLimit stage).trans (leLimit stage rowCost invCost slow jointCost))
  have reached : a ≤ min (returns:ℝ) (materials:ℝ) :=
    (registered_repriced_cap_paid stage fourth old site.positive paidNew).1
  have jets := RegisteredPhysicalQuote.PaidFailure.radial_repriced_jet (q:=qFrame) (spatialLoss:=spatialLoss stage) j₀ dual basis geometry
      stage N total slotCount (det stage) dv power par (reply.withPrimaryCount total slotCount)
      rowCost invCost (ceiling stage) chosen centers eScale small g Fout smooth μ hμ hμ₁
      failed.state paid phase₀ wave₀ phase wave U V Z fee old paidNew loss primary readV readZ
  have quadratic (i : Fin V.weight.count) : ∃ (o : L) (palette : Finset (ℕ⊕ℕ)) (O : Set Model),
      V.label i ∈ selectedReturnWordSet palette 2 O (live.forcing U U U 0 o) := by
    let c := mixedGridCell second.spectrum.labels i
    exact ⟨second.spectrum.origin c,second.spectrum.palette c,second.spectrum.body c,
      (mixedGridIndex second.spectrum.labels i).2.property⟩
  refine ⟨third.spectrum.hasLetterOrder third.data.wavelength
    (finiteNormalMean Finset.univ third.mean.summands) third.modes,quadratic,?_,?_⟩
  · intro i
    let c := mixedGridCell third.spectrum.labels i
    exact ⟨third.spectrum.origin c,third.spectrum.palette c,third.spectrum.body c,
      (mixedGridIndex third.spectrum.labels i).2.property⟩
  obtain ⟨reg,fit,E₀,kept,bumps,masks,arity,layout,strata,nonempty,solve⟩ :=
    registered_radial_terminal_from_inventory (fullBank:=fullBank) (site:=site) (owner:=owner)
      par R (fun k => (chosen.block (k+1)).grade) degrees coord angular inventory degree
      slotCount reserve speed positive layouts joint rate value cap γ slow hr hγ rowCost invCost
      oneSlow charted covering rfl flight (det stage) phase wave U second.output third.output
      uLabel ht counts traced receipts rooms (reached.trans (min_le_right _ _)) 1 le_rfl jets quadratic
  refine ⟨reg,fit,E₀,kept,bumps,masks,arity,layout,strata,nonempty,?_⟩
  intro order packets prim atoms W
  refine ⟨rfl,rfl,?_,solve order packets⟩
  exact RegisteredFailedStage.radial_room_secondary (q:=qFrame) (h:=qFrame) (spatialLoss:=spatialLoss stage)
    (owner:=owner) (metric:=met) (H:=fun i => momentCore i) (r:=r*a^par.β)
    failed smooth hμ hμ₁ par geometry phase₀ wave₀ j₀ dual basis (sector stage)
    sheets slotCount (det stage) dv power reply rowCost invCost (ceiling stage) paid R counts
    (mixedFourthZeroTensor ((site.fourthExit stage).withMaterialPhases phase wave) U second.output third.output) reg fit E₀ bumps order deg scalar arity layout packets

#print axioms RegisteredFailedStage.radial_repriced_return
end RegisteredFourthReturn
end RegisteredFourthMaterial

end OriginalRegisterReading
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end
