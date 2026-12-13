import CriticalEmbedding.Feedback.JoinedPalette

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
@[reducible] private local instance (priority := 2500) registeredReferenceRiemannianENorm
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

local notation "Weight" => MixedPhysicalWeight (ℕ ⊕ ℕ) n M
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) L n M


local notation "PacketTarget" => CriticalEmbedding.E (criticalDim n)
local notation "Letter" => (ℕ⊕ℕ)

section RegisteredElectedAccuracy
variable [DecidableEq L]

/-- A reference test on the selected packet gives an estimate for the
actual observer. Keep its signed multiplicities and both wavelength ratios. -/
theorem registered_chosen_frequency_receipt
    {Node : Type*} [Fintype Node] [DecidableEq Node]
    {site : Site} {U : Weight} (cover : MixedPrimaryCover site U)
    (named : ∀ a, U.label a = Finsupp.single (Sum.inl a.val) 1)
    (ticket : Node ≃ Fin U.weight.count) (zone : Node → Finset Node)
    (o : L) (O : Set Model) (degree : ℕ) (limit : degree ≤ 4)
    (m : (ℕ⊕ℕ) →₀ ℤ) (mixed : 2 ≤ m.support.card)
    (admitted : m ∈ integerPrimaryWords (fourierCellPrimaryPalette site U cover o O) degree)
    (fine : Fin U.weight.count → Bool) (later : Letter → ℝ)
    (e β loss : ℝ) (bp : 0 ≤ β)
    (geometry : Fin U.weight.count → L × Model × StrongDual ℝ Model)
    (other : Letter → M → ℝ) (z : Model) (owner : Node → L)
    (field : Node → Node → StrongDual ℝ Model)
    (home : ∀ k, (geometry (ticket k)).1 = owner k) :
    let h := site.amplitude
    let J := fun a => fderiv ℝ (((site.chart (owner a)):M→Model) ∘ ((site.chart o).symm:Model→M)) z
    let ξ := chargedObservedFrequency site.chart geometry other (site.chart o) z
    let key := fun k : Node => (Sum.inl (ticket k).val : ℕ⊕ℕ)
    let hit := fun k : Node => ∃ y ∈ O, (site.chart o).symm y ∈
      (site.chart (cover.source (ticket k))).symm '' cover.body (ticket k)
    let wave := fun t : Bool => if t then h^(e+2*β) else h^e
    let waves := chargedWavelengthRegister (fun a => wave (fine a)) later
    let x := if ∃ l ∈ m.support, chargedBandAt fine l = true then e+2*β else e
    ∀ valid : Node → StrongDual ℝ Model → Prop,
    (∀ (sg : Fin 4 → Fin 3) (letters : Fin 4 → Node), (some sg,letters) ∈ registeredClusterTests zone →
       let word := quarticOccurrenceWord sg letters
       let fast := decide (∃ k ∈ word.support, fine (ticket k) = true)
       ∃ a ∈ word.support, valid a
         (∑ k ∈ word.support, ((word k:ℝ)*(wave fast/wave (fine (ticket k)))) • field a k)) →
    (∀ a k, hit a → hit k → k ∈ zone a ∧
      ‖(geometry (ticket k)).2.2.comp (J k) - (field a k).comp (J a)‖ ≤ h^loss/4) →
    ∃ sg : Fin 4 → Fin 3, ∃ letters : Fin 4 → Node,
      (some sg,letters) ∈ registeredClusterTests zone ∧
      let word := quarticOccurrenceWord sg letters
      let fast := decide (∃ k ∈ word.support, fine (ticket k) = true)
      word.support.image key = m.support ∧ (∀ k ∈ word.support, hit k) ∧
      wave fast = h^x ∧
      ∃ a ∈ word.support,
        let model := ∑ k ∈ word.support, ((word k:ℝ)*(wave fast/wave (fine (ticket k)))) • field a k
        let actual := ∑ l ∈ m.support, ((m l:ℝ)*(h^x/waves l)) • ξ l
        valid a model ∧
        ‖model.comp (J a) - actual‖ ≤ h^loss ∧
        (2*h^loss ≤ ‖model.comp (J a)‖ → h^loss ≤ ‖actual‖) := by
  intro h J ξ key hit wave waves x valid passed pair
  obtain ⟨sg,letters,test,rows⟩ := registered_mixed_word_nodes cover named ticket zone o O degree limit m mixed
    admitted fine later h e β (fun a k ha hk => (pair a k ha hk).1)
  refine ⟨sg,letters,test,?_⟩
  intro word fast
  obtain ⟨same,live,chosen,transfer⟩ := rows
  change word.support.image key = m.support at same
  obtain ⟨a,ha,accepted⟩ := passed sg letters test
  refine ⟨same,live,chosen,a,ha,?_⟩
  intro model actual
  refine ⟨accepted,?_⟩
  let ρ : Letter → StrongDual ℝ Model := fun l => match l with
    | .inl j => if hj : j < U.weight.count then field a (ticket.symm ⟨j,hj⟩) else 0
    | .inr _ => 0
  have read (k : Node) : ρ (key k) = field a k := by
    change (if hj : (ticket k).val < U.weight.count then
      field a (ticket.symm ⟨(ticket k).val,hj⟩) else 0) = field a k
    rw [dif_pos (ticket k).isLt]
    exact congrArg (field a) (ticket.symm_apply_apply k)
  have eq : model = ∑ l ∈ m.support, ((m l:ℝ)*(h^x/waves l)) • ρ l := by
    refine Eq.trans ?_ (transfer ρ)
    change (∑ k ∈ word.support, ((word k:ℝ)*(wave fast/wave (fine (ticket k)))) • field a k) =
      ∑ k ∈ word.support, ((word k:ℝ)*(wave fast/wave (fine (ticket k)))) • ρ (key k)
    exact Finset.sum_congr rfl (fun k _ => by rw [read])
  have nn := (Real.rpow_pos_of_pos site.positive loss).le
  have per (l : Fin U.weight.count) (_ : Sum.inl l.val ∈ m.support)
      (seen : ∃ y ∈ O, (site.chart o).symm y ∈ (site.chart (cover.source l)).symm '' cover.body l) :
      ‖(geometry l).2.2.comp (fderiv ℝ (((site.chart (geometry l).1):M→Model) ∘
          ((site.chart o).symm:Model→M)) z) - (ρ (Sum.inl l.val)).comp (J a)‖ ≤ h^loss/4 := by
    obtain ⟨k,rfl⟩ := ticket.surjective l
    rw [home k,show ρ (Sum.inl (ticket k).val) = field a k from read k]
    exact (pair a k (live a ha) seen).2
  have error : ‖model.comp (J a) - actual‖ ≤ h^loss := by
    rw [eq]
    have localBound := (registered_word_owner_frequency cover named o O degree m fine later
      (e:=e) site.positive site.small bp admitted geometry other z (J a) ρ (h^loss/4)
      (div_nonneg nn (by norm_num)) per).2
    exact localBound.trans (by
      have hdeg : (degree:ℝ) ≤ 4 := by exact_mod_cast limit
      have hn : 0 ≤ h^loss := nn
      nlinarith only [mul_le_mul_of_nonneg_right hdeg hn])
  refine ⟨error,?_⟩
  intro gap
  have tri := norm_add_le (model.comp (J a) - actual) actual
  rw [sub_add_cancel] at tri
  linarith only [error,gap,tri]

#print axioms registered_chosen_frequency_receipt
end RegisteredElectedAccuracy

section JoinedReferenceReading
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


set_option maxHeartbeats 38000000
set_option synthInstance.maxHeartbeats 420000
set_option maxRecDepth 18000


/-- The simultaneous radial election supplies an ordinary pass at every
visible site and a determinant at a supporting owner for every mixed
word. This owner also witnesses the observer error, at its actual center. -/
theorem registered_joined_reference [DecidableEq L]
    (dual : Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Basis (Fin n) ℝ X)
    (quad : ∀ i side room,(cbk.template i side room).QuadraticWindows)
    (pivots : ∀ i side room,(cbk.template i side room).ShapePivotRadius (2*r))
    (spatial : 2 ≤ n)
    (sheets arityCap : ℕ) (inverseBound gain : ℝ) (boundOne : 1 ≤ inverseBound) (gainNN : 0 ≤ gain) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ powerOrder dᵥ : ℕ, 0 < powerOrder ∧ 0 < dᵥ ∧
    let exponent := min (1/(2*(powerOrder:ℝ))) (1/(4*(n:ℝ)))
    ∃ exponentPos : 0 < exponent, ∃ single pair : ℝ≥0,
    let power : Pos := ⟨exponent,exponentPos⟩
    ∀ stage : ℕ, ∀ par : PhysicalFeedbackParameters n stage,
      ∀ {site : MixedPhysicalSite (ℕ⊕ℕ) L n M}, site.amplitude^(par.η/2)<ε₀ →
      chargedReferenceJacobianPrice site.atlas ⟨site.window,site.closed,site.inside⟩ = inverseBound →
      ∀ (owner : M → L)
    (Rᵣ : ∀ p : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner p) j₀ met
      (nativeRadialLaws (ordinaryLaw (owner p))) (nativeRadialBodies (ordinaryBody (owner p))) (r*site.amplitude^par.β) p)
    (Eᵣ : ReachedGaussianPartition Rᵣ)
    (trace : ∀ p, OriginalRadialRoomTrace (δ₁:=δ₁) fullBank (Rᵣ p) true)
    (order p N grade J degree slots:ℕ) (C₀:ℝ)
    (x:Fin 2→ℝ) (band:∀t,x t=blockExponent stage ∨ x t=blockExponent stage+2*par.β)
    (step:Fin 2→{s:ℝ//0<s})
    (spacing:∀t,(step t:ℝ)=Real.sqrt (site.amplitude^(x t))*site.amplitude^par.β)
    (w:{s:ℝ//0<s})
    (widthEq:(w:ℝ)=33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)
    (bumps:Eᵣ.PhysicalBumps Rᵣ w) (wide:∀i:↥Eᵣ.labels,16*(w:ℝ)≤Eᵣ.width i.val)
    (sheetBound:∀i:↥Eᵣ.labels,(Rᵣ i.val).packet.count≤sheets)
    (cut:∀i:↥Eᵣ.labels,(Rᵣ i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate)
    (early:∀i:↥Eᵣ.labels,(Rᵣ i.val).packet.PolynomialGaussianBounds (r*site.amplitude^par.β) rate value)
    (admitted:∀t i a,Eᵣ.admitsBand Rᵣ order par (x t) site.amplitude i a)
    (arity:∀i:↥Eᵣ.labels,Fin (Rᵣ i.val).packet.count→ℕ)
    (selected:∀i,(Rᵣ i.val).packet.arity=fun j=>arity i j+1)
    (widths : ∀p,Eᵣ.width p≤16*(w:ℝ))
    (reserve : ℝ≥0) (reservePos : 0<reserve)
    (arityBound : ∀i j, arity i j≤arityCap)
    (strata : ∀i, RadialMomentStrata (arity i) degree slots reserve)
    (A δ₀ fee : ℝ) (hA : 1 ≤ A) (hδ : 0 < δ₀) (feeNN : 0 ≤ fee) (vNN : 0 ≤ value)
    (compare : ChargedAtlasComparisonNear site.atlas ⟨site.window,site.closed,site.inside⟩ δ₀ A)
    (hJ : 1 ≤ N)
    (joint : ∀ i : ↥Eᵣ.labels, ∀ T ⊆ (Rᵣ i.val).packet.window,
      (Rᵣ i.val).packet.JointCoefficientPrice N w T fee)
    (det : Fin 3 → Pos) (pre : ℝ)
    {spectral detPrice : Pos}
    (funded : OriginalChargedRadialMeshAt site.atlas ⟨site.window,site.closed,site.inside⟩
      par spectral detPrice site.amplitude site.positive)
    (siteFine : site.exponent = blockExponent stage + 2*par.β)
    (charted : ∀ a, (site.atlas.chart a).toPartialEquiv = extChartAt IM (chart a))
    (covering : ∀ a, originalCutoffBody site.atlas chart a ⊆ interior (site.window a))
    (fees:ℕ→ℝ×ℝ) (μcap sheetCap:ℝ≥0) (lawBound:∀i:↥Eᵣ.labels,(Eᵣ.gaussian Rᵣ order i).law₀.real univ≤μcap)
    (sheetMass:∀(i:↥Eᵣ.labels) a,((Rᵣ i.val).packet.density a:ℝ)≤sheetCap)
    (paid:∀(i:↥Eᵣ.labels) a j, j≤p→WeightedJetBound (J-j) w (Eᵣ.equation Rᵣ i).domain
      (fun z=>(w:ℝ)^j • (Eᵣ.sharedTargets Rᵣ order C₀ j).densityRead Rᵣ Eᵣ order j C₀ i a z) (fees j).2),
    let cap := 3 * registeredAtlasMeshPrice site.atlas ⟨site.window,site.closed,site.inside⟩
    let depth := nativeGridFeedbackDepth n stage
    let Hmax := quarticFeedbackOrder grade depth
    let mass:ℝ≥0 := ⟨Real.sqrt μcap,Real.sqrt_nonneg _⟩
    let material:ℝ≥0 := ⟨Real.sqrt ((sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees),Real.sqrt_nonneg _⟩
    let tariff := (2:ℝ)^(Hmax+1)*materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (Hmax+1)*
      ((groundParameterMenu n rate value positive).positionPrice (Hmax+1):ℝ)
    let windows : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let cost := registeredFirstMovement (registeredPhysicalAtoms windows stage grade
      (registeredCoarseCount n cap M L sheets) slots det dᵥ power pre mass material tariff.toNNReal value.toNNReal)
    let b : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent stage)),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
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
    let ratio := fun a : Key => (Rᵣ a.2.1.val).packet.fieldRatio a.2.2.1.1 (center a) ∘
      (Rᵣ a.2.1.val).packet.key a.2.2.1.1 ∘ radialMomentCommonRead (Rᵣ a.2.1.val).packet.sheet
        (Rᵣ a.2.1.val).packet.arity (arity a.2.1) (selected a.2.1)
    let clusterCap := ⌈∑t:Fin 2,((materialClusterRoomPrice (n:=n) M L*sheets*slots:ℕ):ℝ)*
      (2*(halo/(step t:ℝ))+5)^n⌉₊
    let cost₁ := (single:ℝ)*h₀^(par.η-par.β)
    let cost₂ := (pair:ℝ)*h₀^(exponent*par.η-2*(dᵥ:ℝ)*par.β)
    1 ≤ price ∧ 0 < entry ∧ entry ≤ 1 ∧ (h₀ ≤ entry →
    Real.exp 1*(cost₁/reserve+cost₂/(reserve:ℝ)^2)*
      ((4*(Fintype.card (Option (Fin 4→Fin 3))*clusterCap^4):ℕ)+1:ℝ) < 1 →
    0 ≤ halo ∧ halo ≤ (w:ℝ) ∧ ∃ large : Pos, (large:ℝ) = big ∧
    (site.scale:ℝ)*(A*(2*baseRadius)+2*baseRadius) ≤ δ₀ ∧
    2*materialGridRadius n large ≤ site.atlas.radius ∧
    (site.scale:ℝ)*((2*(n+1:ℝ))*(large:ℝ)) ≤ δ₀ ∧ A*((2*(n+1:ℝ))*(large:ℝ)) ≤ 4*(w:ℝ) ∧
    ∃ coord : Key → Key → StrongDual ℝ Model ≃L[ℝ] StrongDual ℝ Model,
    let idv := ContinuousLinearEquiv.refl ℝ (StrongDual ℝ Model)
    let chartRead := fun a k => if a=k then idv else
      if ‖(coord a k).symm.toContinuousLinearMap‖ ≤ price then coord a k else idv
    let rf := fun a k => if ref a k ∈ (Rᵣ k.2.1.val).packet.window then
      fun t : radialMomentBody (arity k.2.1) =>
        chartRead a k ((sheet k).momentFrequency (ref a k) (arity k.2.1) (selected k.2.1) t)
      else fun _ => 0
    ∃ packets:∀t:Fin 2,∀v:Sites t,RadialFixedMomentPacket (arity v.1) degree slots,
      let sampled := fun a:Key => (packets a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
      (∀ a, a ∈ zone a → sampled a ∉ spectralFailure (ratio a) (h₀^par.η)) ∧
      ∀ (other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ),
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
      let W := registered_band_weight U
      let I := Σ t : Fin 2, Fin (U t).weight.count
      let decode : Fin W.weight.count ≃ I := (Fintype.equivFin I).symm
      let picked := fun l : Fin W.weight.count => geometry (decode l).1 (decode l).2
      let rooms := fun l : Fin W.weight.count => room (decode l).1 (decode l).2
      let fine := fun l : Fin W.weight.count => decide (x (decode l).1 ≠ e)
      let waves := chargedWavelengthRegister (fun l => if fine l then h₀^(e+2*par.β) else h₀^e) later
      W.weight.field = (U 0).weight.field + (U 1).weight.field ∧
      (∀ l, W.label l = Finsupp.single (Sum.inl l.val) 1) ∧
      (∀ l, W.weight.wavelength l = waves (Sum.inl l.val) ∧
        waves (Sum.inl l.val) = site.amplitude^(x (decode l).1)) ∧
      ∃ number : Key ≃ Fin W.weight.count,
        (∀ a, decode (number a) = ⟨a.1,ticket a⟩) ∧
      ∃ src : Fin W.weight.count → FixedGaussianMaterial site,
        let phase := chargedPhaseRegister src other
        let installed := site.withMaterialPhases phase waves
        (∀ (φ : Letter → Model → ℝ) (waves:Letter→ℝ) (e:OpenPartialHomeomorph M Model) (z u v:Model),
          W.observedGram W φ waves e z u v = ∑ t, ∑ i, ∑ l, (atoms t i l).diagonal (prim t i l) e z u v) ∧
        (∀ j : Fin 3,
        ∀y:ℝ,(y=blockExponent stage ∨ y=blockExponent stage+2*par.β)→∀o:L,∀z∈site.obs o,
          let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
          installed.observedVelocityWindow W o (quarticFeedbackSourceOrder grade depth j) v cost.primary (par.β+par.η) 0 z) ∧
        ∃ cover : MixedPrimaryCover installed W,
          Eᵣ.ChargedBufferedLayout Rᵣ cover src picked rooms ∧
          (∀ l, tsupport (W.weight.realField l) ∪ tsupport (W.weight.imagField l) ⊆
            tsupport (Eᵣ.amplitude Rᵣ (rooms l))) ∧
        (∀ l, ‖(picked l).2.2‖ ≤ value) ∧
        (∀ a : Key, rooms (number a) = a.2.1 ∧ (src (number a)).center = center a ∧
          cover.body (number a) ⊆ Metric.closedBall (center a) (reach a.1) ∧
          center a ∈ Metric.closedBall (Rᵣ a.2.1.val).center (Eᵣ.width a.2.1.val) ∧
          (picked (number a)).1 = own a) ∧
          cover.countRate = cost.primaryCount.coefficient ∧
          (cover.loss:ℝ) = (cost.primaryCount.loss:ℝ)*(par.β+par.η) ∧
          (b:ℝ) ≤ 1 ∧
          (∀ y : ℝ, y = blockExponent stage ∨ y = blockExponent stage+2*par.β →
            Real.sqrt (site.amplitude^y) ≤ b) ∧
          ∀ o : L → X, ∃ box : Finset (Fin n → ℤ),
          ∃ enough : ∀ a x, x ∈ tsupport (site.atlas.part a) →
            gridCardinalStencil (nativeChart (site.chart a) (o a) b x) ⊆ box,
          let cuts := (Finset.univ ×ˢ box : Finset (L × (Fin n → ℤ)))
          let part := physicalGridPartition site.atlas site.center site.scale o b box enough
          let origin := fun c : ↥cuts ↦ c.val.1
          let idx := fun c : ↥cuts ↦ c.val.2
          let room := fun c : ↥cuts ↦ tsupport (part c)
          let window := fun c : ↥cuts ↦ (site.chart (origin c)).symm ''
            (nativeGridPaletteWindow site o b (origin c) (idx c) ∪
              Metric.closedBall (nativeGridCenter (o (origin c)) b (idx c)) (materialGridRadius n b))
          ∃ inside : ∀ c, tsupport (part c) ⊆ (installed.chart (origin c)).source,
            (∀ c, room c ⊆ window c) ∧
            (∀ c, ∀ p ∈ room c, ∀ y ∈ window c, RegisteredMeshLeg site ((2*((n:ℝ)+1))*(b:ℝ)) p y) ∧
            (∀ c,
              let B := returnSourceRegion room window (returnSourceRegion room window (room c))
              ∃ K : ℕ, (K:ℝ) ≤ (cost.primaryCount.coefficient:ℝ)*
                  site.amplitude^(-((cost.primaryCount.loss:ℝ)*(par.β+par.η))) ∧
                (W.occupiedModes B).card ≤ K ∧ (W.occupiedLetters B).card ≤ K) ∧
            ∀ (V Z : Weight) (i : Fin 3)
              (two : 1 ≤ i.val → V.hasLetterOrder 2) (three : 2 ≤ i.val → Z.hasLetterOrder 3),
              let G := RegisteredGridSpectrum.on_rooms installed W V Z i cover.hasLetterOrder two three origin part inside
              (∀ x, (G.partition.fintsupport x).card ≤ Fintype.card L * 2^n) ∧
              (∀ c, G.body c = physicalGridSourceBody site.atlas site.center site.scale o b (G.origin c) (idx c)) ∧
              (∀ c, (G.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale o b (G.origin c) (idx c)) ∧
              (∀ c, G.palette c = occupiedFeedbackPalette W V Z i (room c)) ∧
              (∀ (v : Fin G.count → ℝ) (mean : QuarticMeanField n M)
                  (modes : Fin G.count → QuarticModeField n M),
                (∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
                  let c := mixedGridCell G.labels a
                  RegisteredCutoffMode (installed.chart (origin c))
                    (nativeGridCenter (o (origin c)) b (idx c)) (materialGridRadius n b) (modes a)) →
                (∀ a, 2 ≤ (mixedGridLabel G.labels a).support.card →
                  tsupport (modes a).realField ∪ tsupport (modes a).imagField ⊆
                    room (mixedGridCell G.labels a)) →
                let out : Weight := ⟨QuarticWeight.fromComponents v mean modes,mixedGridLabel G.labels⟩
                out.hasLetterOrder (i.val+2) ∧
                out.carriedByRooms window (fun c => occupiedFeedbackPalette W V Z i (room c))) ∧
              ((1 ≤ i.val → V.carriedByRooms window (fun c ↦ W.occupiedLetters (room c))) →
               (2 ≤ i.val → Z.carriedByRooms window (fun c ↦ W.occupiedLetters (room c) ∪ V.occupiedLetters (room c))) →
               RegisteredGridSpectrum.roomPaletteBound site phase waves G cover ∧
               ∀ a : Fin G.count,
                 let c := mixedGridCell G.labels a
                 let word := mixedGridLabel G.labels a
                 let z := nativeGridCenter (o (origin c)) b (idx c)
                 let shifted := fun _ : L => z
                 let zero := fun _ : Fin n => (0:ℤ)
                 let O := nativeGridPaletteWindow installed shifted large (origin c) zero
                 nativeGridCenter (shifted (origin c)) large zero = z ∧
                 (physicalGridSourceBody site.atlas site.center site.scale shifted large (origin c) zero).Nonempty ∧
                 word ∈ integerPrimaryWords (fourierCellPrimaryPalette installed W cover (origin c) O) (i.val+2) ∧
                 (∀ l : Fin W.weight.count, Sum.inl l.val ∈ word.support →
                   ∃ y ∈ O, (site.chart (origin c)).symm y ∈
                     (site.chart (cover.source l)).symm '' cover.body l) ∧
                 (∀ k : Key, Sum.inl (number k).val ∈ word.support →
                    draw k ∉ spectralFailure (ratio k) (h₀^par.η)) ∧
                 (2 ≤ word.support.card →
                  let J₀ := fun a => fderiv ℝ (((site.chart (own a)):M→Model) ∘
                    ((site.chart (origin c)).symm:Model→M)) z
                  let ξ := chargedObservedFrequency site.chart picked other (site.chart (origin c)) z
                  let key := fun k : Key => (Sum.inl (number k).val : ℕ⊕ℕ)
                  let hit := fun k : Key => ∃ y ∈ O, (site.chart (origin c)).symm y ∈
                    (site.chart (cover.source (number k))).symm '' cover.body (number k)
                  let wave := fun t : Bool => if t then h₀^(e+2*par.β) else h₀^e
                  let y := if ∃ l ∈ word.support, chargedBandAt fine l = true then e+2*par.β else e
                  ∃ sg : Fin 4 → Fin 3, ∃ letters : Fin 4 → Key,
                    (some sg,letters) ∈ registeredClusterTests zone ∧
                    let u := quarticOccurrenceWord sg letters
                    let fast := decide (∃ k ∈ u.support, fine (number k) = true)
                    u.support.image key = word.support ∧ (∀ k ∈ u.support, hit k) ∧
                    wave fast = h₀^y ∧
                    ∃ a ∈ u.support,
                      let reference := ∑ k ∈ u.support,
                        ((u k:ℝ)*(wave fast/wave (fine (number k)))) • rf a k (draw k)
                      let actual := ∑ l ∈ word.support, ((word l:ℝ)*(h₀^y/waves l)) • ξ l
                      ‖reference.comp (J₀ a) - actual‖ ≤ h₀^par.detLoss ∧
                      ∃ visible : center a ∈ (Rᵣ a.2.1.val).packet.window,
                        let frame := (Rᵣ a.2.1.val).packet.actualKernelCoordinates (center a) visible
                        gain*h₀^par.detLoss < |(materialGridCenterMatrix j₀ dual basis
                          ((Rᵣ a.2.1.val).normal.row (center a)) frame reference).det|))) := by
  classical
  obtain ⟨ε₀,thinPos,powerOrder,dᵥ,orderPos,dimPos,positiveExponent,single,pair,elect⟩ :=
    fullBank.exists_charged_mixed_grid_packets_full dual basis quad pivots spatial sheets arityCap
      inverseBound gain boundOne gainNN
  refine ⟨ε₀,thinPos,powerOrder,dᵥ,orderPos,dimPos,?_⟩
  intro exponent
  refine ⟨positiveExponent,single,pair,?_⟩
  intro power stage par site thin priceEq owner Rᵣ Eᵣ trace order p N grade J degree slots C₀ x band step spacing w
    widthEq bumps wide sheetBound cut rate value positive early admitted arity selected widths reserve
    reservePos arityBound strata A δ₀ fee hA hδ feeNN vNN compare hJ joint det pre spectral detPrice
    funded siteFine charted covering fees μcap sheetCap lawBound sheetMass paid
  intro cap depth Hmax mass material tariff windows cost b
  intro price bill priceOne priceNN billNN entry factor C₁ e h₀ span halo big d Sites Key center zone own ref baseRadius sheet
  intro ratio clusterCap cost₁ cost₂
  have carried (o : L) : tsupport (site.atlas.part o) ⊆ site.window o :=
    (registered_part_carried site.atlas chart charted o).trans ((covering o).trans interior_subset)
  have eight (i : ↥Eᵣ.labels) : 8*(w:ℝ) ≤ Eᵣ.width i.val := by
    linarith only [wide i,w.property]
  have within (t:Fin 2) :=
    (registered_paid_palette_scale site par pos funded w widthEq).2.2 (x t) (band t)
  obtain ⟨one,posEntry,entryOne,all⟩ := registered_joined_radial_window (fullBank:=fullBank)
    Rᵣ Eᵣ trace order p N sheets degree slots C₀ par x band step spacing w widthEq within bumps eight
    site.smallScale sheetBound cut rate value positive early admitted arity selected A δ₀ fee hA hδ feeNN vNN
    compare carried hJ joint
  refine ⟨one,posEntry,entryOne,?_⟩
  intro low dependency
  obtain ⟨hp,hw,large,largeEq,path,fits,collar,mesh,coord,read⟩ := all low
  refine ⟨hp,hw,large,largeEq,path,fits,collar,mesh,coord,?_⟩
  intro idv chartRead rf
  let tag := fun a : Key => decide (x a.1 ≠ e)
  have selectedPackets := elect stage par (site:=site) thin owner Rᵣ Eᵣ trace w bumps widths step
    degree slots reserve reservePos sheetBound arity selected arityBound strata halo hp hw dependency coord tag
  change price = inverseBound at priceEq
  rw [← priceEq] at selectedPackets
  obtain ⟨packets,ordinary,passed⟩ := selectedPackets
  refine ⟨packets,?_⟩
  intro sampled
  refine ⟨ordinary,?_⟩
  intro other later index atoms prim U lay room ticket geometry draw reach W I decode picked rooms fine waves
  obtain ⟨sum,named,_,number,encoded,src,old,amount,loss,layout,frequency,nodes,comparisonRows⟩ :=
    read packets other later
  have angleBound (t:Fin 2) (i:↥Eᵣ.labels)
      (l:Fin (Fintype.card (Eᵣ.chargedGridIndex Rᵣ i (step t)))) : (atoms t i l).count ≤ slots := le_rfl
  obtain ⟨_,waveEq,_,transfer⟩ := Eᵣ.registered_joined_native_palette Rᵣ order p grade J sheets slots C₀ par
    pos det dᵥ power pre x band step spacing w bumps sheetBound cut rate value positive early admitted
    atoms angleBound other later funded widthEq wide siteFine chart charted covering fees μcap sheetCap
    lawBound sheetMass paid
  refine ⟨sum,named,waveEq,number,encoded,src,?_⟩
  intro phase installed
  obtain ⟨diagonal,velocity,cover,buffer,live,sourceEq,bodyEq,_,rateEq,paidLoss,small,covered,grid⟩ :=
    transfer src old amount loss layout
  refine ⟨diagonal,velocity,cover,buffer,live,frequency,?_,rateEq,paidLoss,small,covered,?_⟩
  · intro a
    rw [bodyEq]
    exact nodes a
  intro o
  obtain ⟨box,enough,rest⟩ := grid o
  refine ⟨box,enough,?_⟩
  intro cuts part origin idx cells window
  obtain ⟨inside,sub,stages⟩ := rest
  have leg (c:↥cuts) (p:M) (hp:p∈cells c) :
      ∀ y ∈ window c, RegisteredMeshLeg site ((2*((n:ℝ)+1))*(b:ℝ)) p y :=
    registered_harmonic_grid_leg site carried o b (origin c) (idx c) funded.2.2.2.1 ⟨p,hp⟩ p (sub c hp)
  refine ⟨inside,sub,leg,?_,?_⟩
  · exact Eᵣ.registered_joined_two_returns Rᵣ order p sheets slots C₀ par x band step spacing w bumps
      sheetBound admitted atoms angleBound pos dᵥ power funded widthEq wide siteFine cells window window
      (fun c p hp y hy => leg c p hp y (sub c hy)) leg leg
  intro V Z i two three G
  obtain ⟨overlap,domain,mask,alphabet,placed,charge⟩ := stages V Z i two three
  refine ⟨overlap,domain,mask,alphabet,placed,?_⟩
  intro second third
  obtain ⟨limit,membership⟩ := charge second third
  refine ⟨limit,?_⟩
  intro a c word z shifted zero O
  obtain ⟨originEq,nonempty,member,hits⟩ := membership δ₀ A hA compare large largeEq path a
  refine ⟨originEq,nonempty,member,hits,?_,?_⟩
  · intro k hk
    have seen : ∃ y ∈ O, (site.chart (origin c)).symm y ∈
        (site.chart (old.source (number k))).symm '' old.body (number k) := by
      rw [← sourceEq,← bodyEq]
      exact hits (number k) hk
    exact ordinary k (comparisonRows shifted (origin c) zero nonempty k k seen seen).1
  intro mixed
  have bound : i.val+2 ≤ 4 := by omega

  intro J₀ ξ key hit wave y
  have tagEq : tag = fun k => fine (number k) := by
    funext k
    change decide (x k.1 ≠ e) = decide (x (decode (number k)).1 ≠ e)
    rw [encoded k] <;> rfl
  rw [tagEq] at passed
  let valid := fun (k:Key) (frequency : StrongDual ℝ Model) =>
    ∃ visible : ref k k ∈ (Rᵣ k.2.1.val).packet.window,
      let frame := (Rᵣ k.2.1.val).packet.actualKernelCoordinates (ref k k) visible
      gain*h₀^par.detLoss < |(materialGridCenterMatrix j₀ dual basis
        ((Rᵣ k.2.1.val).normal.row (ref k k)) frame frequency).det|
  have comparison := comparisonRows shifted (origin c) zero nonempty
  rw [show nativeGridCenter (shifted (origin c)) large zero = z from originEq] at comparison
  have traceHit (j:Key) (hj:hit j) :
      ∃ y ∈ O, (site.chart (origin c)).symm y ∈
        (site.chart (old.source (number j))).symm '' old.body (number j) := by
    rw [← sourceEq,← bodyEq]
    exact hj
  have certified := registered_chosen_frequency_receipt cover named number zone (origin c) O (i.val+2)
    bound word mixed member fine later e par.β par.detLoss par.beta_pos.le picked other z own
    (fun j k => rf j k (draw k)) (fun k => (nodes k).2.2.2.2) valid passed
    (fun j k hj hk => by
      obtain ⟨withinZone,_,err⟩ := comparison j k (traceHit j hj) (traceHit k hk)
      exact ⟨withinZone,err⟩)
  obtain ⟨sg,letters,test,rows⟩ := certified
  refine ⟨sg,letters,test,?_⟩
  intro u fast
  obtain ⟨same,active,exactWave,k,hk,separation,error,_⟩ := rows
  refine ⟨same,active,exactWave,k,hk,?_⟩
  intro reference actual
  refine ⟨error,?_⟩
  have seen := traceHit k (active k hk)
  have self : ref k k = center k := (comparison k k seen seen).2.1
  change valid k reference at separation
  dsimp only [valid] at separation
  rw [self] at separation
  exact separation

#print axioms registered_joined_reference
end JoinedReferenceReading

section ReferenceDebit
open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01

/-- The calibration that pays the actual two-band primary costs also
pays both failure probabilities and the full dependency count. -/
theorem registered_reference_entry_reserved
    (tensor : S ≃ₗ[ℝ] SymmetricSquare Model)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ Model)) (basis : Module.Basis (Fin n) ℝ Model)
    {atlas : BufferedScalarAtlas L n M} (geo : MixedPriceGeometry atlas)
    (stage grade sheets slots : ℕ) (early : Fin 3 → MixedInverseRates) (det : Fin 3 → Pos)
    (dimension : ℕ) (power : Pos) (ε₀ : ℝ) (thin : 0 < ε₀)
    (single pair reserve : ℝ≥0) (positive : 0 < reserve)
    (A : ℝ) (one : 1 ≤ A) (q : ℕ) (spatialLoss : ℕ) :
    let par := registeredCalibratedStart (q:=q) tensor dual basis geo stage grade early
      (registeredReservedSeed det spatialLoss) dimension power
    let factor := 4*((n:ℝ)+1)*(1+A*(A*2+2))
    let C₁ := A*factor
    let span := (C₁+1)*(C₁*(2*(n+1:ℝ))+2*Real.sqrt (n:ℝ))
    (∀ (rates : Fin 3 → MixedInverseRates) (count : ℕ) (pre : ℝ)
        (mass material tariff value : ℝ≥0),
      let cost := registeredFirstMovement (registeredPhysicalAtomsFrom geo stage grade count slots
        (registeredReservedSeed det spatialLoss) dimension power pre mass material tariff value)
      pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) tensor dual basis atlas geo stage grade rates cost = par) ∧
    ∃ entry > 0, entry ≤ 1 ∧ ∀ h:ℝ, 0<h → h≤entry →
      let e := blockExponent stage
      let x := fun t:Fin 2 => if t=0 then e else e+2*par.β
      let halo := span*h^(e/2-par.β)
      let step := fun t => Real.sqrt (h^(x t))*h^par.β
      let clusterCap := ⌈∑t:Fin 2,((materialClusterRoomPrice (n:=n) M L*sheets*slots:ℕ):ℝ)*
        (2*(halo/step t)+5)^n⌉₊
      let cost₁ := (single:ℝ)*h^(par.η-par.β)
      let cost₂ := (pair:ℝ)*h^((power:ℝ)*par.η-2*(dimension:ℝ)*par.β)
      h^(par.η/2)<ε₀ ∧ (∀ t,0<step t) ∧
      Real.exp 1*(cost₁/reserve+cost₂/(reserve:ℝ)^2)*
        ((4*(Fintype.card (Option (Fin 4→Fin 3))*clusterCap^4):ℕ)+1:ℝ) < 1 := by
  intro par factor C₁ span
  have nonnegative : 0 ≤ span := by
    have nn := zero_le_one.trans one
    dsimp only [span,C₁,factor]
    positivity
  have debit := calibrated_quartic_cluster_entry (j₀:=tensor) (codim₁:=q) dual basis geo stage grade early
    (registeredCalibratedSeed (registeredReservedSeed det spatialLoss)) dimension power ε₀ thin
    (materialClusterRoomPrice (n:=n) M L) sheets slots ⟨span,nonnegative⟩ single pair reserve positive
  obtain ⟨entry,entryPos,entryOne,paid⟩ := debit.2
  refine ⟨?_,entry,entryPos,entryOne,?_⟩
  · intro rates count pre mass material tariff value cost
    exact (registered_physical_election_from (q:=q) tensor dual basis geo stage grade count slots
      (registeredReservedSeed det spatialLoss) dimension power pre mass material tariff value early rates).2.1
  intro h hp small e x halo step clusterCap cost₁ cost₂
  obtain ⟨smallTest,_,_,steps,inequality⟩ := paid h hp small
  exact ⟨smallTest,steps,inequality⟩

#print axioms registered_reference_entry_reserved

theorem registered_reference_entry
    (tensor : S ≃ₗ[ℝ] SymmetricSquare Model)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ Model)) (basis : Module.Basis (Fin n) ℝ Model)
    {atlas : BufferedScalarAtlas L n M} (geo : MixedPriceGeometry atlas)
    (stage grade sheets slots : ℕ) (early : Fin 3 → MixedInverseRates) (det : Fin 3 → Pos)
    (dimension : ℕ) (power : Pos) (ε₀ : ℝ) (thin : 0 < ε₀)
    (single pair reserve : ℝ≥0) (positive : 0 < reserve)
    (A : ℝ) (one : 1 ≤ A) (q : ℕ) :
    let par := registeredCalibratedStart (q:=q) tensor dual basis geo stage grade early
      (registeredPhysicalSeed det) dimension power
    let factor := 4*((n:ℝ)+1)*(1+A*(A*2+2))
    let C₁ := A*factor
    let span := (C₁+1)*(C₁*(2*(n+1:ℝ))+2*Real.sqrt (n:ℝ))
    (∀ (rates : Fin 3 → MixedInverseRates) (count : ℕ) (pre : ℝ)
        (mass material tariff value : ℝ≥0),
      let cost := registeredFirstMovement (registeredPhysicalAtoms geo stage grade count slots det
        dimension power pre mass material tariff value)
      pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) tensor dual basis atlas geo stage grade rates cost = par) ∧
    ∃ entry > 0, entry ≤ 1 ∧ ∀ h:ℝ, 0<h → h≤entry →
      let e := blockExponent stage
      let x := fun t:Fin 2 => if t=0 then e else e+2*par.β
      let halo := span*h^(e/2-par.β)
      let step := fun t => Real.sqrt (h^(x t))*h^par.β
      let clusterCap := ⌈∑t:Fin 2,((materialClusterRoomPrice (n:=n) M L*sheets*slots:ℕ):ℝ)*
        (2*(halo/step t)+5)^n⌉₊
      let cost₁ := (single:ℝ)*h^(par.η-par.β)
      let cost₂ := (pair:ℝ)*h^((power:ℝ)*par.η-2*(dimension:ℝ)*par.β)
      h^(par.η/2)<ε₀ ∧ (∀ t,0<step t) ∧
      Real.exp 1*(cost₁/reserve+cost₂/(reserve:ℝ)^2)*
        ((4*(Fintype.card (Option (Fin 4→Fin 3))*clusterCap^4):ℕ)+1:ℝ) < 1 := by
  exact registered_reference_entry_reserved tensor dual basis geo stage grade sheets slots early det dimension power
    ε₀ thin single pair reserve positive A one q 0

#print axioms registered_reference_entry

end ReferenceDebit
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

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
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 18000

open GaussianPrimary Metric
open scoped MeasureTheory
@[reducible] private local instance (priority := 2500) registeredInverseRiemannianENorm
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

local notation "Weight" => MixedPhysicalWeight (ℕ ⊕ ℕ) n M
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) L n M


local notation "PacketTarget" => CriticalEmbedding.E (criticalDim n)
local notation "Letter" => (ℕ⊕ℕ)

/-- Uniform movement reserve for the selected anchor. The paid comparison is at
the wide observation radius even though the inverse is used on the small cell. -/
theorem registered_anchor_entry {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (B δ radius K R₀ : ℝ) (one : 1 ≤ B) (hd : 0 < δ) (hr : 0 < radius) :
    ∃ ε > 0, ∀ h₀ : ℝ, 0 < h₀ → h₀ ≤ ε →
      let e := blockExponent stage
      let w := 33*h₀^(e/2-e/640)/128
      let b := Real.sqrt (h₀^e)
      let factor := 4*((n:ℝ)+1)*(1+B*(B*2+2))
      ∀ W : ℝ, W = factor*b →
      let diam := (2*(n+1:ℝ))*W
      b ≤ W ∧ 2*((Real.sqrt (n:ℝ)+1)*W) ≤ radius ∧ B*diam ≤ 4*w ∧
      ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ x : ℝ, x=e ∨ x=e+2*par.β →
        s*diam ≤ δ ∧ K*(R₀*(B*diam + Real.sqrt (n:ℝ)*(Real.sqrt (h₀^x)*(2/h₀^par.β)))) ≤ h₀^par.detLoss := by
  obtain ⟨_,_,ε,ep,e1,go⟩ := registered_wide_word_entry par B δ radius |K*R₀| one hd hr (abs_nonneg _)
  refine ⟨ε,ep,?_⟩
  intro h₀ hp he e w b factor W eqW
  rw [eqW]
  intro diam
  obtain ⟨le,_,rad,step,_,gates⟩ := go h₀ hp he
  refine ⟨le,rad,step,?_⟩
  intro s nn small x band
  obtain ⟨_,collar,_,_,_,paid⟩ := gates s nn small x x band band
  refine ⟨collar,?_⟩
  have wp : 0 < w := by unfold w; positivity
  have w1 : w ≤ 1 := by
    have pos : 0 ≤ e/2-e/640 := by unfold e; linarith [blockExponent_pos stage]
    unfold w
    linarith only [Real.rpow_le_one hp.le (he.trans e1) pos]
  let cut := Real.sqrt (n:ℝ)*(Real.sqrt (h₀^x)*(2/h₀^par.β))
  have bn := zero_le_one.trans one
  have sc : 0 ≤ B*diam+cut := by
    have fw : 0 ≤ factor*b := (Real.sqrt_nonneg _).trans le
    unfold diam cut
    positivity
  have first : B*diam+cut ≤ (B*(B*diam+cut)+B*diam+cut)/w :=
    (le_div_iff₀ wp).mpr ((mul_le_of_le_one_right sc w1).trans (by linarith only [mul_nonneg bn sc]))
  change 4*(|K*R₀| * ((B*(B*diam+cut)+B*diam+cut)/w)) ≤ h₀^par.detLoss at paid
  calc
    _ = (K*R₀)*(B*diam+cut) := by unfold cut; ring
    _ ≤ |K*R₀| * ((B*(B*diam+cut)+B*diam+cut)/w) :=
      mul_le_mul (le_abs_self _) first sc (abs_nonneg _)
    _ ≤ _ := by linarith only [paid, Real.rpow_pos_of_pos hp par.detLoss]

#print axioms registered_anchor_entry

/-- The tested occurrence supplies its own active anchor. Transport its frozen
determinant to the real observed frequency before purchasing the physical mask. -/
theorem registered_joined_mixed_inverse_higher
    {L₁ : Type*} [Fintype L₁] [DecidableEq L₁]
    {S₁ : Type} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁]
    (tensor : S₁ ≃ₗ[ℝ] SymmetricSquare Model) (metric : S₁ ≃L[ℝ] StrongDual ℝ S₁)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ Model)) (basis : Module.Basis (Fin n) ℝ Model)
    (atlas:BufferedScalarAtlas L₁ n M) (windows:MixedPriceGeometry atlas)
    (J degree h:ℕ) (orderPos:1≤J) (limit:degree≤4)
    (C:{z:ℝ//0<z}) (α₀:{z:ℝ//0<z}) (L₀ R₀ K value:ℝ) (nonneg:0≤value) :
    let T:ℝ:=atlas.integerPacketTransitionCost windows.window windows.closed windows.inside J
    ∃ A:ℝ,1≤A ∧ ∃ P₀:ℝ,0≤P₀ ∧
      let cost:=fun j:ℕ ↦ ∑l:Fin h,materialTensorPullbackPrice j A*(‖physicalNormalColumnRead tensor l‖*R₀)
      let rates:=measuredGridInverseRates α₀ L₀ (cost J) (1+P₀*K) (((J.factorial:ℝ)*A^J)*2) value T J
      let budget:=measuredGridKernelCosts (cost 1) value T degree
      ∃ gain : ℝ, 0 ≤ gain ∧
      ∀ (stage:ℕ) (par:PhysicalFeedbackParameters n stage) (c:L₁→Model) (s:{u:ℝ//0<u}) (small:(s:ℝ)≤1) (blocks:ℕ→TransferBlock)
        (g₁:Reference.Draft.Metric n M) (F:M→Target) (regular:ContMDiff IM 𝓘(ℝ,Target) ∞ F)
        (μ low:ℝ) (hμ:0<μ) (one:μ≤1) (state:PhysicalIterationState (n:=n) (M:=M)),
        ∀ Dsrc : ℕ, J ≤ Dsrc → PhysicalCorrectionOrderAt atlas c s blocks g₁ F μ L₀ α₀ low stage Dsrc state →
        PhysicalIterationStandard atlas c s small blocks g₁ F ((s:ℝ)*μ) stage state →
        (blocks stage).ε=blockExponent stage/2048 →
        state.amplitude≤originalChargedGridRowCap par C →
        state.amplitude^par.detLoss ≤ (C:ℝ) →
      ∀(ph:L₁→(ℕ⊕ℕ)→Model→ℝ) (wv:L₁→(ℕ⊕ℕ)→ℝ),
        let site:=physicalMixedSite atlas windows c s small (blocks stage) g₁ F regular μ hμ one
          stage par.β par.beta_pos.le par.fine_width state ph wv
        ∀ (owner:M→L₁) (H:L₁→Type*) (laws:∀i,H i→∀k,Measure (NativeMarkSource 96 k))
          (bodies:∀i,H i→∀k,Set (NativeMarkSource 96 k)) (r:ℝ)
          (R:∀x:M,OriginalSpatialSiteRoom (h:=h) site (owner x) tensor metric (laws (owner x)) (bodies (owner x)) r x)
          (E₀:ReachedGaussianPartition R) (U:MixedPhysicalWeight (ℕ⊕ℕ) n M)
          (src:Fin U.weight.count→FixedGaussianMaterial site) (other:(ℕ⊕ℕ)→M→ℝ) (fine:Fin U.weight.count→Bool) (later:(ℕ⊕ℕ)→ℝ),
          let exp₀:=blockExponent stage
          let waves:=chargedWavelengthRegister (fun a=>if fine a then state.amplitude^(exp₀+2*par.β) else state.amplitude^exp₀) later
          let phase:=chargedPhaseRegister src other
          let installed:=site.withMaterialPhases phase waves
          ∀ (cover:MixedPrimaryCover installed U) (geometry:Fin U.weight.count→L₁×Model×StrongDual ℝ Model)
            (room:Fin U.weight.count→↥E₀.labels),E₀.ChargedBufferedLayout R cover src geometry room →
            (∀a,U.label a=Finsupp.single (Sum.inl a.val) 1) → (∀a,‖(geometry a).2.2‖≤value) →
          ∀(w:{u:ℝ//0<u}), (w:ℝ)=33*state.amplitude^(blockExponent stage/2-blockExponent stage/640)/128 →
            E₀.PhysicalBumps R w → (∀i:↥E₀.labels,16*(w:ℝ)≤E₀.width i.val) →
          ∀(δ B:ℝ), ∀ (hB:1≤B) (hd:0<δ), ChargedAtlasComparisonNear atlas windows δ B →
            (∀o:L₁,tsupport (atlas.part o)⊆windows.window o) →

          state.amplitude ≤ (registered_anchor_entry par B δ atlas.radius K R₀
            hB hd atlas.radius_pos).choose →
          ∀ (spectral detPrice : Pos) (charge : ℝ),
          (spectral:ℝ) ≤ (budget.spectralFraction tensor dual basis rates:ℝ) →
          (C:ℝ) ≤ (detPrice:ℝ) → gain ≤ charge →
          OriginalChargedRadialMeshAt atlas windows par spectral detPrice state.amplitude state.positive →
          (∀ i : ↥E₀.labels,
            PurchasedNormalRowBounds (R i.val).normal metric J (R i.val).packet.window
              (128*(w:ℝ)) R₀ K) →
          ∀ {Node : Type*} [Fintype Node] [DecidableEq Node]
            (number : Node ≃ Fin U.weight.count) (zone : Node → Finset Node)
            (center : Node → Model) (tag : Node → ↥E₀.labels)
            (band : Node → ℝ) (field : Node → Node → StrongDual ℝ Model),
          (∀ a, band a = exp₀ ∨ band a = exp₀+2*par.β) →
          let own := fun a => owner (tag a).val
          (∀ a, room (number a) = tag a ∧ (src (number a)).center = center a ∧
            cover.body (number a) ⊆ Metric.closedBall (center a)
              (Real.sqrt (n:ℝ)*(Real.sqrt (state.amplitude^(band a))*(2/state.amplitude^par.β))) ∧
            center a ∈ Metric.closedBall (R (tag a).val).center (E₀.width (tag a).val) ∧
            (geometry (number a)).1 = own a) →
          let b : Pos := ⟨Real.sqrt (state.amplitude^exp₀),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos state.positive _)⟩
          ∀ large : Pos, (large:ℝ) = 4*((n:ℝ)+1)*(1+B*(B*2+2))*(b:ℝ) →
          ∀ (origins : L₁ → Model) (o : L₁) (idx : Fin n → ℤ) (word : Letter →₀ ℤ),
          let z := nativeGridCenter (origins o) b idx
          let shifted := fun _ : L₁ => z
          let zero := fun _ : Fin n => (0:ℤ)
          let O := nativeGridPaletteWindow installed shifted large o zero
          nativeGridCenter (shifted o) large zero = z →
          (physicalGridSourceBody atlas c s shifted large o zero).Nonempty →
          word ∈ integerPrimaryWords (fourierCellPrimaryPalette installed U cover o O) degree →
          2 ≤ word.support.card →
                 (2 ≤ word.support.card →
                  let J₀ := fun a => fderiv ℝ (((site.chart (own a)):M→Model) ∘
                    ((site.chart (o)).symm:Model→M)) z
                  let ξ := chargedObservedFrequency site.chart geometry other (site.chart (o)) z
                  let key := fun k : Node => (Sum.inl (number k).val : ℕ⊕ℕ)
                  let hit := fun k : Node => ∃ y ∈ O, (site.chart (o)).symm y ∈
                    (site.chart (cover.source (number k))).symm '' cover.body (number k)
                  let wave := fun t : Bool => if t then state.amplitude^(exp₀+2*par.β) else state.amplitude^exp₀
                  let y := if ∃ l ∈ word.support, chargedBandAt fine l = true then exp₀+2*par.β else exp₀
                  ∃ sg : Fin 4 → Fin 3, ∃ letters : Fin 4 → Node,
                    (some sg,letters) ∈ registeredClusterTests zone ∧
                    let u := quarticOccurrenceWord sg letters
                    let fast := decide (∃ k ∈ u.support, fine (number k) = true)
                    u.support.image key = word.support ∧ (∀ k ∈ u.support, hit k) ∧
                    wave fast = state.amplitude^y ∧
                    ∃ a ∈ u.support,
                      let reference := ∑ k ∈ u.support,
                        ((u k:ℝ)*(wave fast/wave (fine (number k)))) • field a k
                      let actual := ∑ l ∈ word.support, ((word l:ℝ)*(state.amplitude^y/waves l)) • ξ l
                      ‖reference.comp (J₀ a) - actual‖ ≤ state.amplitude^par.detLoss ∧
                      ∃ visible : center a ∈ (R (tag a).val).packet.window,
                        let frame := (R (tag a).val).packet.actualKernelCoordinates (center a) visible
                        charge*state.amplitude^par.detLoss < |(materialGridCenterMatrix tensor dual basis
                          ((R (tag a).val).normal.row (center a)) frame reference).det|) →

          let x := if ∃ l ∈ word.support, chargedBandAt fine l = true then exp₀+2*par.β else exp₀
          let Δ := state.amplitude^par.detLoss/(C:ℝ)
          let ξ := chargedObservedFrequency site.chart geometry other (site.chart o) z
          let η := ∑ l ∈ word.support, ((word l:ℝ)*(state.amplitude^x/waves l)) • ξ l
          0 < Δ ∧ Δ ≤ 1 ∧ materialGridCenterCarrier installed o word x z = Complex.ofRealCLM.comp η ∧
          ∃ data : MaterialGridCarrierSource (q:=h) installed tensor dual basis rates budget J
              o word z (materialGridRadius n b) x Δ,
            data.nominal = η ∧
            2*Δ ≤ |(materialGridCenterMatrix tensor dual basis
              (physicalMaterialShapeRow tensor installed.slope (installed.G ∘ ((installed.chart o).symm:Model→M))
                data.frame data.strength z) data.referenceBasis η).det| ∧
            ∃ «D», MaterialGridWordReceipt installed tensor dual basis rates budget J
              origins b o idx word x Δ data «D» := by
  intro T
  obtain ⟨A,hA,P₀,hP,main⟩ := registered_grid_carrier_from_owner_higher tensor metric dual basis
    atlas windows J degree h orderPos C α₀ L₀ R₀ K value nonneg
  refine ⟨A,hA,P₀,hP,?_⟩
  intro cost rates budget
  obtain ⟨gain,gainNN,go⟩ := main
  refine ⟨gain,gainNN,?_⟩
  intro stage par c s small blocks g₁ F regular μ low hμ one state Dsrc fitsOrder source std exp cap floorCap ph wv site owner H
    laws bodies r R E₀ U src other fine later exp₀ waves phase installed cover geometry room layout named bounded
    w width bumps wide δ B hB hd compare carried early spectral detPrice charge hs hc hg funded prices Node finite dec number zone center tag
    band field bands own matched b large big origins o idx word z shifted zero O eqZ occupied admitted mixed
    reference x Δ ξ η
  obtain ⟨sg,letters,_,_,live,_,a,mem,err,visible,separated⟩ := reference mixed
  let u := quarticOccurrenceWord sg letters
  let fast := decide (∃ k ∈ u.support, fine (number k) = true)
  let wave := fun t : Bool => if t then state.amplitude^(exp₀+2*par.β) else state.amplitude^exp₀
  let frozen := ∑ k ∈ u.support, ((u k:ℝ)*(wave fast/wave (fine (number k)))) • field a k
  obtain ⟨iEq,yEq,body,start,_⟩ := matched a
  obtain ⟨smaller,seen,step,gates⟩ :=
    (registered_anchor_entry par B δ atlas.radius K R₀ hB hd atlas.radius_pos).choose_spec.2
      state.amplitude state.positive early large big
  obtain ⟨collar,movement⟩ := gates s s.property.le small (band a) (bands a)
  have mesh : B*((2*(n+1:ℝ))*(large:ℝ))≤4*(w:ℝ) := by rw [width]; exact step
  have wp := w.property
  have wide' : ∀ i : ↥E₀.labels, 8*(w:ℝ) ≤ E₀.width i.val := fun i => by linarith only [wide i,wp]
  have paid := go stage par c s small blocks g₁ F regular μ low hμ one state Dsrc fitsOrder source std exp cap floorCap ph wv
    owner H laws bodies r R E₀ U src other fine later cover geometry room layout named bounded
    w width bumps wide' δ B hB compare carried shifted large o zero collar mesh (number a) (live a mem) occupied seen
  rw [iEq,eqZ,yEq] at paid
  have paidDet := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hg
    (Real.rpow_pos_of_pos state.positive par.detLoss).le) separated
  have price := paid (128*(w:ℝ)) (by positivity) (by linarith only [wp]) (prices (tag a))
    word admitted start _ body movement frozen err paidDet
  obtain ⟨«D»,hp,unit,reserve,same,data,nom,_,_⟩ := price
  have eqD : «D» = Δ := (eq_div_iff C.property.ne').mpr (by rw [mul_comm]; exact reserve.symm)
  subst «D»
  let narrow := registered_grid_source_restrict (b:=b) (w:=large) data smaller
  have mass := (integerPrimaryWords_support_mass admitted).2.trans (show (degree:ℝ) ≤ 4 by exact_mod_cast limit)
  have debit : state.amplitude^par.detLoss ≤ (detPrice:ℝ)*Δ :=
    reserve.le.trans (mul_le_mul_of_nonneg_right hc hp.le)
  have size := (funded.2.2.2.2.2 Δ debit).2.trans (mul_le_mul_of_nonneg_right hs hp.le)
  refine ⟨hp,unit,same,narrow,nom,?_,?_⟩
  · have tested := narrow.spectrum
    have matchedFreq : narrow.nominal = η := nom
    rw [matchedFreq] at tested
    exact tested
  · exact exists_materialGridWordReceipt installed tensor dual basis rates budget J
      origins b o idx word x Δ hp unit mass size narrow

#print axioms registered_joined_mixed_inverse_higher

theorem registered_joined_mixed_inverse
    {L₁ : Type*} [Fintype L₁] [DecidableEq L₁]
    {S₁ : Type} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁]
    (tensor : S₁ ≃ₗ[ℝ] SymmetricSquare Model) (metric : S₁ ≃L[ℝ] StrongDual ℝ S₁)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ Model)) (basis : Module.Basis (Fin n) ℝ Model)
    (atlas:BufferedScalarAtlas L₁ n M) (windows:MixedPriceGeometry atlas)
    (J degree h:ℕ) (orderPos:1≤J) (limit:degree≤4)
    (C:{z:ℝ//0<z}) (α₀:{z:ℝ//0<z}) (L₀ R₀ K value:ℝ) (nonneg:0≤value) :
    let T:ℝ:=atlas.integerPacketTransitionCost windows.window windows.closed windows.inside J
    ∃ A:ℝ,1≤A ∧ ∃ P₀:ℝ,0≤P₀ ∧
      let cost:=fun j:ℕ ↦ ∑l:Fin h,materialTensorPullbackPrice j A*(‖physicalNormalColumnRead tensor l‖*R₀)
      let rates:=measuredGridInverseRates α₀ L₀ (cost J) (1+P₀*K) (((J.factorial:ℝ)*A^J)*2) value T J
      let budget:=measuredGridKernelCosts (cost 1) value T degree
      ∃ gain : ℝ, 0 ≤ gain ∧
      ∀ (stage:ℕ) (par:PhysicalFeedbackParameters n stage) (c:L₁→Model) (s:{u:ℝ//0<u}) (small:(s:ℝ)≤1) (blocks:ℕ→TransferBlock)
        (g₁:Reference.Draft.Metric n M) (F:M→Target) (regular:ContMDiff IM 𝓘(ℝ,Target) ∞ F)
        (μ low:ℝ) (hμ:0<μ) (one:μ≤1) (state:PhysicalIterationState (n:=n) (M:=M)),
        PhysicalCorrectionOrderAt atlas c s blocks g₁ F μ L₀ α₀ low stage J state →
        PhysicalIterationStandard atlas c s small blocks g₁ F ((s:ℝ)*μ) stage state →
        (blocks stage).ε=blockExponent stage/2048 →
        state.amplitude≤originalChargedGridRowCap par C →
        state.amplitude^par.detLoss ≤ (C:ℝ) →
      ∀(ph:L₁→(ℕ⊕ℕ)→Model→ℝ) (wv:L₁→(ℕ⊕ℕ)→ℝ),
        let site:=physicalMixedSite atlas windows c s small (blocks stage) g₁ F regular μ hμ one
          stage par.β par.beta_pos.le par.fine_width state ph wv
        ∀ (owner:M→L₁) (H:L₁→Type*) (laws:∀i,H i→∀k,Measure (NativeMarkSource 96 k))
          (bodies:∀i,H i→∀k,Set (NativeMarkSource 96 k)) (r:ℝ)
          (R:∀x:M,OriginalSpatialSiteRoom (h:=h) site (owner x) tensor metric (laws (owner x)) (bodies (owner x)) r x)
          (E₀:ReachedGaussianPartition R) (U:MixedPhysicalWeight (ℕ⊕ℕ) n M)
          (src:Fin U.weight.count→FixedGaussianMaterial site) (other:(ℕ⊕ℕ)→M→ℝ) (fine:Fin U.weight.count→Bool) (later:(ℕ⊕ℕ)→ℝ),
          let exp₀:=blockExponent stage
          let waves:=chargedWavelengthRegister (fun a=>if fine a then state.amplitude^(exp₀+2*par.β) else state.amplitude^exp₀) later
          let phase:=chargedPhaseRegister src other
          let installed:=site.withMaterialPhases phase waves
          ∀ (cover:MixedPrimaryCover installed U) (geometry:Fin U.weight.count→L₁×Model×StrongDual ℝ Model)
            (room:Fin U.weight.count→↥E₀.labels),E₀.ChargedBufferedLayout R cover src geometry room →
            (∀a,U.label a=Finsupp.single (Sum.inl a.val) 1) → (∀a,‖(geometry a).2.2‖≤value) →
          ∀(w:{u:ℝ//0<u}), (w:ℝ)=33*state.amplitude^(blockExponent stage/2-blockExponent stage/640)/128 →
            E₀.PhysicalBumps R w → (∀i:↥E₀.labels,16*(w:ℝ)≤E₀.width i.val) →
          ∀(δ B:ℝ), ∀ (hB:1≤B) (hd:0<δ), ChargedAtlasComparisonNear atlas windows δ B →
            (∀o:L₁,tsupport (atlas.part o)⊆windows.window o) →

          state.amplitude ≤ (registered_anchor_entry par B δ atlas.radius K R₀
            hB hd atlas.radius_pos).choose →
          ∀ (spectral detPrice : Pos) (charge : ℝ),
          (spectral:ℝ) ≤ (budget.spectralFraction tensor dual basis rates:ℝ) →
          (C:ℝ) ≤ (detPrice:ℝ) → gain ≤ charge →
          OriginalChargedRadialMeshAt atlas windows par spectral detPrice state.amplitude state.positive →
          (∀ i : ↥E₀.labels,
            PurchasedNormalRowBounds (R i.val).normal metric J (R i.val).packet.window
              (128*(w:ℝ)) R₀ K) →
          ∀ {Node : Type*} [Fintype Node] [DecidableEq Node]
            (number : Node ≃ Fin U.weight.count) (zone : Node → Finset Node)
            (center : Node → Model) (tag : Node → ↥E₀.labels)
            (band : Node → ℝ) (field : Node → Node → StrongDual ℝ Model),
          (∀ a, band a = exp₀ ∨ band a = exp₀+2*par.β) →
          let own := fun a => owner (tag a).val
          (∀ a, room (number a) = tag a ∧ (src (number a)).center = center a ∧
            cover.body (number a) ⊆ Metric.closedBall (center a)
              (Real.sqrt (n:ℝ)*(Real.sqrt (state.amplitude^(band a))*(2/state.amplitude^par.β))) ∧
            center a ∈ Metric.closedBall (R (tag a).val).center (E₀.width (tag a).val) ∧
            (geometry (number a)).1 = own a) →
          let b : Pos := ⟨Real.sqrt (state.amplitude^exp₀),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos state.positive _)⟩
          ∀ large : Pos, (large:ℝ) = 4*((n:ℝ)+1)*(1+B*(B*2+2))*(b:ℝ) →
          ∀ (origins : L₁ → Model) (o : L₁) (idx : Fin n → ℤ) (word : Letter →₀ ℤ),
          let z := nativeGridCenter (origins o) b idx
          let shifted := fun _ : L₁ => z
          let zero := fun _ : Fin n => (0:ℤ)
          let O := nativeGridPaletteWindow installed shifted large o zero
          nativeGridCenter (shifted o) large zero = z →
          (physicalGridSourceBody atlas c s shifted large o zero).Nonempty →
          word ∈ integerPrimaryWords (fourierCellPrimaryPalette installed U cover o O) degree →
          2 ≤ word.support.card →
                 (2 ≤ word.support.card →
                  let J₀ := fun a => fderiv ℝ (((site.chart (own a)):M→Model) ∘
                    ((site.chart (o)).symm:Model→M)) z
                  let ξ := chargedObservedFrequency site.chart geometry other (site.chart (o)) z
                  let key := fun k : Node => (Sum.inl (number k).val : ℕ⊕ℕ)
                  let hit := fun k : Node => ∃ y ∈ O, (site.chart (o)).symm y ∈
                    (site.chart (cover.source (number k))).symm '' cover.body (number k)
                  let wave := fun t : Bool => if t then state.amplitude^(exp₀+2*par.β) else state.amplitude^exp₀
                  let y := if ∃ l ∈ word.support, chargedBandAt fine l = true then exp₀+2*par.β else exp₀
                  ∃ sg : Fin 4 → Fin 3, ∃ letters : Fin 4 → Node,
                    (some sg,letters) ∈ registeredClusterTests zone ∧
                    let u := quarticOccurrenceWord sg letters
                    let fast := decide (∃ k ∈ u.support, fine (number k) = true)
                    u.support.image key = word.support ∧ (∀ k ∈ u.support, hit k) ∧
                    wave fast = state.amplitude^y ∧
                    ∃ a ∈ u.support,
                      let reference := ∑ k ∈ u.support,
                        ((u k:ℝ)*(wave fast/wave (fine (number k)))) • field a k
                      let actual := ∑ l ∈ word.support, ((word l:ℝ)*(state.amplitude^y/waves l)) • ξ l
                      ‖reference.comp (J₀ a) - actual‖ ≤ state.amplitude^par.detLoss ∧
                      ∃ visible : center a ∈ (R (tag a).val).packet.window,
                        let frame := (R (tag a).val).packet.actualKernelCoordinates (center a) visible
                        charge*state.amplitude^par.detLoss < |(materialGridCenterMatrix tensor dual basis
                          ((R (tag a).val).normal.row (center a)) frame reference).det|) →

          let x := if ∃ l ∈ word.support, chargedBandAt fine l = true then exp₀+2*par.β else exp₀
          let Δ := state.amplitude^par.detLoss/(C:ℝ)
          let ξ := chargedObservedFrequency site.chart geometry other (site.chart o) z
          let η := ∑ l ∈ word.support, ((word l:ℝ)*(state.amplitude^x/waves l)) • ξ l
          0 < Δ ∧ Δ ≤ 1 ∧ materialGridCenterCarrier installed o word x z = Complex.ofRealCLM.comp η ∧
          ∃ data : MaterialGridCarrierSource (q:=h) installed tensor dual basis rates budget J
              o word z (materialGridRadius n b) x Δ,
            data.nominal = η ∧
            2*Δ ≤ |(materialGridCenterMatrix tensor dual basis
              (physicalMaterialShapeRow tensor installed.slope (installed.G ∘ ((installed.chart o).symm:Model→M))
                data.frame data.strength z) data.referenceBasis η).det| ∧
            ∃ «D», MaterialGridWordReceipt installed tensor dual basis rates budget J
              origins b o idx word x Δ data «D» := by
  intro T
  obtain ⟨A,hA,P₀,hP,useHigher⟩ := registered_joined_mixed_inverse_higher tensor metric dual basis
    atlas windows J degree h orderPos limit C α₀ L₀ R₀ K value nonneg
  refine ⟨A,hA,P₀,hP,?_⟩
  intro cost rates budget
  obtain ⟨gain,nn,buy⟩ := useHigher
  refine ⟨gain,nn,?_⟩
  intro stage par c s small blocks g₁ F regular μ low hμ one state
  exact buy stage par c s small blocks g₁ F regular μ low hμ one state J le_rfl

#print axioms registered_joined_mixed_inverse

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
