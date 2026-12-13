import CriticalEmbedding.Feedback.ActualTableFailure
import CriticalEmbedding.Feedback.FineSums

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Module MeasureTheory Manifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint
  GlobalPolynomialEndpoint.UniformEndpoint AngularPolynomial HeldHomotopy KernelTransport
  FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
open Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline
  Incidence.DetectorElection Incidence.ActualCopies DenseFundedCharacters
  DenseRewrittenFunding FundedInertia Continuation DirectedMasterFunding
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.TerminalMetricBudget.InstalledPacket Installation.PulseStageMetricBudget
  Installation.TerminalShapeBudget Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint Endpoint.InvoicePrimitives Endpoint.GaussianPrimary Reference Convergence Convergence.Smoothing Correction.Phase1
  Correction.IntegerCarriers NewBatch01 NewBatch06 NewBatch09 SignedPencils
  SignedPencils.P03 SignedPencils.P04 SliceCoordinates
open scoped AtlasParameterInstances Classical ContDiff Topology BigOperators NNReal MeasureTheory Manifold
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
attribute [local instance 2500] registeredRootRiemannianENorm
set_option maxHeartbeats 42000000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000
section ActualTableFailure
open Endpoint.PrimaryGaussianTransport IsManifold
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram Installation.FirstJetClass
section ActualKeptPalette
open CriticalEmbedding.NewBatch01 Correction.IntegerCarriers
local notation "X" => CriticalEmbedding.E n
local notation "Model" => CriticalEmbedding.E n
local notation "Pos" => {s:ℝ//0<s}
section RegisteredFineShell
local notation "Y" => CriticalEmbedding.E (criticalDim n)
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 80000000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000
open Function Filter IsManifold GaussianPrimary Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch09 CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped Matrix ComplexOrder Matrix.Norms.Elementwise ComplexConjugate
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
open MeasureTheory Metric GaussianPrimary IsManifold CriticalEmbedding.NewBatch09
open scoped Classical MeasureTheory BigOperators
variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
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

section RegisteredReadPaid
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint.InvoicePrimitives SliceCoordinates DirectedMasterFunding
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped TensorProduct InnerProductSpace Matrix ComplexOrder Matrix.Norms.Elementwise ComplexConjugate LineDeriv
open Matrix Metric Filter GlobalEmbedding.Paper.SymmetricSquareNorms
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
set_option maxHeartbeats 180000000
set_option maxRecDepth 36000
set_option synthInstance.maxSize 4096

/-- Pass the step record of RegisteredPrimaryFieldsPriceAt directly.
The unused clauses of that record can be arbitrary propositions.
The same fixed price controls iteration and the four final readings. -/
theorem OriginalTerminalTemplates.originalOuterShell.registered_read_paid
    (shell : cbk.originalOuterShell) (J N : ℕ) (rect : Finset (ℕ × ℕ))
    (ids₀ : ℕ → ℕ → Finset (ℕ × ℕ)) (fee₀ : ℕ → ℕ → ℝ)
    (K Cχ cG G₀ upper inverse B₀ ρ₀ freq invoice : ℝ) :
    ∃ cap : ℝ, 0 ≤ cap ∧
    ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {tiny : δ₀ ≤ r} (bank : cbk.Anchors δ₀ positive tiny)
      {radius : ℝ} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
      (rooms : ∀ p : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner p) j₀ met
        (nativeRadialLaws (ordinaryLaw (owner p))) (nativeRadialBodies (ordinaryBody (owner p))) radius p)
      (part : ReachedGaussianPartition rooms),
      (∀ p, OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms p) true) →
      ∀ rate : ℝ, (∀ i : ↥part.labels, (rooms i.val).packet.PolynomialGaussianBounds radius rate freq) →
      ∀ (i : ↥part.labels) (j : Fin (rooms i.val).packet.count)
        (c : X) (hc : c ∈ closedBall (rooms i.val).center (part.width i.val))
        (t : nativeRadialBodies (ordinaryBody (owner i.val))
          ((rooms i.val).packet.sheet j) ((rooms i.val).packet.arity j)),
      let P := (rooms i.val).packet
      let N₁ := (rooms i.val).normal
      let ob := site.chart (owner i.val)
      let room : c ∈ P.window := (rooms i.val).subset ((part.buffer i.val).2 hc).1
      ∀ {J₀ : ℕ} {τ R₁ : ℝ}, PurchasedNormalRowBounds N₁ met J₀ P.window τ R₁ invoice →
      ∀ {ord : ℕ} {Z : Set X} {ℓ Δ R₀ F₀ E₀ : ℝ},
      PhysicalSourceRowGeometry N₁.stress site.slope (site.G ∘ (ob.symm : X → M)) N₁.frame
        (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E qFrame)) (P.window ∩ ob.target)
        Z ℓ Δ ord cG G₀ R₀ inverse F₀ E₀ →
      R₀*Δ ≤ upper → J+1 ≤ ord → ∀ lp : 0 < ℓ, ℓ ≤ 1 → 0 < cG →
      let width : {s : ℝ // 0<s} := ⟨ℓ,lp⟩
      ∀ {d₀ mesh : {s : ℝ // 0<s}} {r₁ : ℝ} {z : X},
      (d₀:ℝ) ≤ mesh → (mesh:ℝ) ≤ r₁ → (d₀:ℝ) ≤ ℓ →
      let U := ball z (2*r₁)
      U ⊆ P.window → U ⊆ Z →
      let field := P.original j
      let addr := (c,field.offset c+P.samplingRadius • t.val)
      let physical := field.angular.physical addr (field.inside c room t)
      let ξ := field.frequency addr
      let β := field.angular.right addr
      let V := (N₁.row c).ker
      let tests := fun i : Fin 2 => (⟨field.angular.left addr i,(physical.2.1 i).1⟩ : V)
      let basis := (P.registered_visit_basis c room).toBasis
      let evaluate := fun i => ContinuousLinearMap.apply ℝ ℂ (tests i)
      let re := (ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.reCLM
      let im := (ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.imCLM
      let pair := nativePhysicalPair N₁.stress (N₁.metric c) P.basis (N₁.row c)
        (fderiv ℝ N₁.row c) ξ β (field.angular.left addr)
      let W := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian addr)) pair.1
      let u := 1+ordinaryPrimitiveGramPrice 2 W
      let v := (1+ordinaryPhysicalRowPrice 2 W)^2
      ∀ {stage : ℕ} (par : PhysicalFeedbackParameters n stage) (h₀ gain : ℝ),
      0 < h₀ → h₀ ≤ 1 → 0 < ρ₀ → gain ≤ (N:ℝ)*par.β → 4*(ρ₀^N)⁻¹ ≤ B₀ →
      r₁ ≤ 4*ℓ → r₁ ≤ B₀*ℓ*h₀^gain →
      ∀ χ : X → ℝ, ForcingJet (J+1) mesh U U χ Cχ → 0 ≤ K →
      (∀ i, RegisteredOffsetExtension c U width J K (P.ordinaryOffsetSymbols j c t (basis i) 1)) →
      (∀ i, RegisteredOffsetExtension c U width J K (P.ordinaryOffsetSymbols j c t (basis i) (-1))) →
      (c ∉ U → ∀ y : X, c+(d₀:ℝ) • y ∈ tsupport χ → ρ₀*h₀^(-par.β) ≤ ‖y‖) →
      (∀ y : X, c+(d₀:ℝ) • y ∈ tsupport χ → ‖y‖ < ρ₀*h₀^(-par.β) →
        χ =ᶠ[𝓝 (c+(d₀:ℝ) • y)] fun _ => 1) →
      tsupport χ ⊆ U → HasCompactSupport χ →
      let gap := 2*(|spectralMinus (gramCross W) (gramDet W)| * h₀^par.η)
      let ids := registeredFineSlots ids₀
      let request := registeredPrimaryRequest ids (registeredPrimarySectionSlots ids) J
      ∀ (p : ℕ) (src dst : SchwartzMap X (V →L[ℝ] ℂ))
        (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X)),
      let input : Fin 2 → SchwartzMap X ℂ := if p = 0 then ![A,B] else
        fun l => SchwartzMap.postcompCLM (evaluate l) src
      let slots := if p = 0 then fun k l => ({(k,l)} : Finset (ℕ × ℕ)) else ids₀
      let fee := if p = 0 then fun _ _ => (1:ℝ) else fee₀
      let r₀ := SchwartzMap.postcompCLM re src
      let s₀ := SchwartzMap.postcompCLM im src
      let L₀ := mixedStressRangeSection N₁.stress (N₁.row c) ξ
      let H := P.ordinaryKernelAction j c t 2 A B
      let er := r₀-SchwartzMap.postcompCLM re H
      let ei := s₀-SchwartzMap.postcompCLM im H
      let invFee := ContinuousLinearMap.opNorm (E := StrongDual ℝ V)
        (F := StrongDual ℝ X) (σ₁₂ := RingHom.id ℝ) L₀
      ∀ {proj drift ground solve realEq imagEq sectionEq basisJet support rest : Prop},
      (proj ∧ drift ∧ ground ∧ solve ∧
        (∀ k l, SchwartzMap.seminorm ℂ k l A + SchwartzMap.seminorm ℂ k l B ≤
          fee k l*(if p = 0 then 1 else u)*(if p = 0 then 1 else v)*
            (1+(if p = 0 then 1 else gap)⁻¹)*
            ∑ i : Fin 2, ((slots k l).sup (schwartzSeminormFamily ℂ X ℂ)) (input i)) ∧
        realEq ∧ imagEq ∧ sectionEq ∧
        (∀ k l : ℕ,
          SchwartzMap.seminorm ℝ k l a ≤ |(2:ℝ)|⁻¹ * invFee * SchwartzMap.seminorm ℝ k l ei ∧
          SchwartzMap.seminorm ℝ k l b ≤ |(2:ℝ)|⁻¹ * invFee * SchwartzMap.seminorm ℝ k l er) ∧
        basisJet ∧ support ∧
        (∀ y q, dst y q = -P.ordinaryDoubleKernelRemainder j c y t q d₀ A B a b χ) ∧ rest) →
      ∀ {value : ℝ}, RegisteredFineReading request tests src value →
      (p = 0 → B = 0 ∧ (request.sup (schwartzSeminormFamily ℂ X ℂ)) A ≤ value) →
      rect.sup Prod.fst+N ≤ J → rect.sup Prod.snd ≤ J →
      let outgoing := cap*h₀^(-par.η)*h₀^gain*value
      let test := fun i => (rect.sup (schwartzSeminormFamily ℂ X ℂ)) (SchwartzMap.postcompCLM (evaluate i) dst)
      let realPart := (rect.sup (schwartzSeminormFamily ℝ X (StrongDual ℝ V))) (SchwartzMap.postcompCLM re dst)
      let imagPart := (rect.sup (schwartzSeminormFamily ℝ X (StrongDual ℝ V))) (SchwartzMap.postcompCLM im dst)
      RegisteredFineReading rect tests dst outgoing ∧
      (∀ i, test i ≤ outgoing) ∧ realPart ≤ outgoing ∧ imagPart ≤ outgoing := by
  classical
  obtain ⟨cap,nn,pay⟩ := OriginalTerminalTemplates.originalOuterShell.registered_paid_visit
    (parameter:=parameter) (cbk:=cbk) shell J N rect (registeredFineSlots ids₀) (registeredFineFee fee₀)
    (registered_fine_fee_nonneg fee₀) K Cχ cG G₀ upper inverse B₀ ρ₀ freq invoice
  refine ⟨cap,nn,?_⟩
  intro δ₀ positive tiny bank radius site owner rooms part trace rate early i j c hc t
    P N₁ ob room J₀ τ R₁ purchased ord Z ℓ Δ R₀ F₀ E₀ geo rows order lp small cg width
    d₀ mesh r₁ z fits within narrow U inside sample field addr physical ξ β V tests basis
    evaluate re im pair W u v stage par h₀ gain hp ha np buy price short fine χ cut hk
    pos neg far flat held compact gap ids request p src dst A B a b input slots fee r₀ s₀
    L₀ H er ei invFee proj drift ground solve realEq imagEq sectionEq basisJet support rest
    record value read seed moments orders outgoing test realPart imagPart
  obtain ⟨_,_,_,_,cost,_,_,_,paid,_,_,nextRead,_⟩ := record
  have gram : twoColumnGram W = phaseRowGram pair.1 pair.2 :=
    sqrtWeightedColumns_gram_eq_phaseRowGram (field.angular.hessian addr) pair.1 pair.2
      physical.2.2.1 physical.2.2.2.1 physical.2.2.2.2.1.posSemidef
  have definite : (twoColumnGram W).PosDef := gram.symm ▸ physical.2.2.2.2.2.2.1
  have pg : 0 < gap := mul_pos (by norm_num : (0:ℝ) < 2)
    (mul_pos (abs_pos.mpr (spectralMinus_neg (gramDet_pos_of_posDef W definite)).ne)
      (Real.rpow_pos_of_pos hp _))

  have tariff := (registered_fine_series_cost ids₀ fee₀ p A B input W pg cost).2.2
  have inputs := registered_fine_first_input request tests src A B p read seed
  obtain ⟨no,scalar,realPaid,imagPaid,rawScalar,rawReal,rawImag⟩ :=
    pay bank rooms part trace rate early i j c hc t purchased geo rows order lp small cg
      (d₀:=d₀) (mesh:=mesh) (r₁:=r₁) (z:=z) fits within narrow inside sample
      par h₀ gain hp ha np buy price short fine χ cut hk pos neg far flat held compact
      A B input L₀ r₀ s₀ a b tariff rfl paid value read.1 dst nextRead
      inputs read.2.2.1 read.2.2.2 moments orders
  exact ⟨⟨no,scalar,realPaid,imagPaid⟩,rawScalar,rawReal,rawImag⟩

#print axioms OriginalTerminalTemplates.originalOuterShell.registered_read_paid

/-- The centre of each charged lattice entry belongs to its own visible
zone. The ordinary spectral test and the radial trace therefore apply
to the same cubature node, including entries in the first band alone. -/
theorem OriginalTerminalTemplates.Anchors.registered_fine_sample
    {δ₀ : ℝ} {positive : 0 < δ₀} {tiny : δ₀ ≤ r} (bank : cbk.Anchors δ₀ positive tiny)
    {radius : ℝ} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
    (rooms : ∀ p : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner p) j₀ met
      (nativeRadialLaws (ordinaryLaw (owner p))) (nativeRadialBodies (ordinaryBody (owner p))) radius p)
    (part : ReachedGaussianPartition rooms)
    (trace : ∀ p, OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms p) true)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (step : Fin 2 → Pos)
    (arity : ∀ i : ↥part.labels, Fin (rooms i.val).packet.count → ℕ)
    (selected : ∀ i, (rooms i.val).packet.arity = fun j => arity i j+1)
    {degree slots : ℕ}
    (packets : ∀ b : Fin 2, ∀ v : Σ i : ↥part.labels, part.chargedGridIndex rooms i (step b),
      RadialFixedMomentPacket (arity v.1) degree slots)
    {halo : ℝ} (haloNN : 0 ≤ halo) :
    let Node := Σ b : Fin 2, Σ i : ↥part.labels, part.chargedGridIndex rooms i (step b) × Fin slots
    let center := fun a : Node => physicalLatticeSite (step a.1:ℝ) a.2.2.1.2.val
    let zone := chargedVisibleClusterZone site.chart (fun a : Node => owner a.2.1.val)
      center (fun a => (rooms a.2.1.val).packet.window) halo
    let ratio := fun a : Node => (rooms a.2.1.val).packet.fieldRatio a.2.2.1.1 (center a) ∘
      (rooms a.2.1.val).packet.key a.2.2.1.1 ∘ radialMomentCommonRead (rooms a.2.1.val).packet.sheet
        (rooms a.2.1.val).packet.arity (arity a.2.1) (selected a.2.1)
    let draw := fun a : Node => (packets a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
    (∀ a, a ∈ zone a → draw a ∉ Endpoint.spectralFailure (ratio a) (site.amplitude^par.η)) →
    ∀ a : Node,
      let i := a.2.1
      let j := a.2.2.1.1
      let c := center a
      let P := (rooms i.val).packet
      let N₁ := (rooms i.val).normal
      let t := P.key j (radialMomentCommonRead P.sheet P.arity (arity i) (selected i) (draw a))
      let field := P.original j
      let addr := (c,field.offset c+P.samplingRadius • t.val)
      let ξ := field.frequency addr
      c ∈ closedBall (rooms i.val).center (part.width i.val) ∧
      c ∈ P.window ∧
      Endpoint.SpectralSeparated (P.fieldRatio j c t) (site.amplitude^par.η) ∧
      Module.finrank ℝ (mixedStressPencil N₁.stress (N₁.row c) ξ).ker = 2 := by
  classical
  intro Node center zone ratio draw tested a i j c P N₁ t field addr ξ
  have hc : c ∈ closedBall (rooms i.val).center (part.width i.val) :=
    (mem_physicalLatticeSites _ (isCompact_closedBall _ _) (step a.1) _).mp a.2.2.1.2.property
  have room : c ∈ P.window := (rooms i.val).subset ((part.buffer i.val).2 hc).1
  let ob := site.chart (owner i.val)
  have target : c ∈ ob.target := N₁.inside (P.inDomain room)
  have self : a ∈ zone a := by
    unfold zone chargedVisibleClusterZone
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    change ob.symm c ∈ ob.source ∧ ob (ob.symm c) ∈ P.window ∧
      _root_.Dist.dist c (ob (ob.symm c)) ≤ halo
    rw [ob.right_inv target,dist_self]
    exact ⟨ob.map_target target,room,haloNN⟩
  exact ⟨hc,room,Endpoint.spectralSeparated_of_not_failure (tested a self),
    (trace i.val).sheet_kernel_dimension (anchors:=bank) (q:=parameter) j c room t⟩

#print axioms OriginalTerminalTemplates.Anchors.registered_fine_sample

/-- The harmonic clock absorbs the inverse square of the physical width.
Only the prepaid frequency and the requested derivative order remain. -/
def registeredFinePhasePrice (J : ℕ) (freq : ℝ) : ℝ :=
  let p := (max 1 (2*freq))^(J+1)
  ‖Complex.ofRealCLM‖*p + (2:ℝ)^(J+1)*p*‖Complex.I‖

theorem registered_fine_phase_price_nonneg (J : ℕ) (freq : ℝ) :
    0 ≤ registeredFinePhasePrice J freq := by
  have nn : (0:ℝ) ≤ max 1 (2*freq) := zero_le_one.trans (le_max_left _ _)
  have power := pow_nonneg nn (J+1)
  have two : 0 ≤ (2:ℝ)^(J+1) := by positivity
  exact add_nonneg (mul_nonneg (norm_nonneg Complex.ofRealCLM) power)
    (mul_nonneg (mul_nonneg two power) (norm_nonneg Complex.I))

theorem registered_fine_phase_jet (J : ℕ) (c : X) (d₀ : Pos)
    (ξ : StrongDual ℝ X) {freq : ℝ} (paid : ‖ξ‖ ≤ freq) (U Z : Set X) :
    let δₚ : Pos := ⟨(d₀:ℝ)^2,pow_pos d₀.property 2⟩
    let φ := fun _ : Unit => fun w => ξ (w-c)
    let wave := fun _ : Unit => (d₀:ℝ)^2
    let carrier := materialIntegerPhase (Finsupp.single () (2 : ℤ)) φ wave
    ForcingJet (J+1) δₚ U Z carrier (registeredFinePhasePrice J freq) := by
  intro δₚ φ wave carrier
  have clock : ((2:ℤ):ℝ)*(δₚ:ℝ) = 2*wave () := by
    change ((2:ℤ):ℝ)*(d₀:ℝ)^2 = 2*(d₀:ℝ)^2
    norm_num
  have sub : ContDiff ℝ ∞ (fun x : X => x-c) := contDiff_id.sub contDiff_const
  have smooth : ContDiffOn ℝ ∞ (φ ()) U := (ξ.contDiff.comp sub).contDiffOn
  have jet := ForcingJet.harmonic_affine_carrier () 2 (by decide) φ wave (J+1) δₚ
    clock ξ c (Ω:=U) (Z:=Z) smooth (fun _ _ => Filter.EventuallyEq.rfl)
  have twice : ‖(2:ℝ) • ξ‖ ≤ 2*freq := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left paid (by norm_num)
  have size : (max 1 ‖(2:ℝ) • ξ‖)^(J+1) ≤ (max 1 (2*freq))^(J+1) :=
    pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) (max_le_max le_rfl twice) _
  have two : 0 ≤ (2:ℝ)^(J+1) := by positivity
  exact jet.increase (add_le_add (mul_le_mul_of_nonneg_left size (norm_nonneg Complex.ofRealCLM))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left size two) (norm_nonneg Complex.I)))

#print axioms registeredFinePhasePrice
#print axioms registered_fine_phase_price_nonneg
#print axioms registered_fine_phase_jet

/-- A single right-column price works before the draw. The actual frequency,
the two right covectors and the carrier use the same angular address. -/
theorem OriginalTerminalTemplates.originalOuterShell.registered_fine_phase
    (shell : cbk.originalOuterShell) :
    ∃ right : ℝ, 0 < right ∧
    ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {tiny : δ₀ ≤ r} (bank : cbk.Anchors δ₀ positive tiny)
      {radius : ℝ} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
      (rooms : ∀ p : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner p) j₀ met
        (nativeRadialLaws (ordinaryLaw (owner p))) (nativeRadialBodies (ordinaryBody (owner p))) radius p)
      (part : ReachedGaussianPartition rooms),
      (∀ p, OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms p) true) →
      ∀ floor freq : ℝ, (∀ i : ↥part.labels,
        (rooms i.val).packet.PolynomialGaussianBounds radius floor freq) →
      ∀ (i : ↥part.labels) (j : Fin (rooms i.val).packet.count)
        (c : X) (hc : c ∈ closedBall (rooms i.val).center (part.width i.val))
        (t : nativeRadialBodies (ordinaryBody (owner i.val))
          ((rooms i.val).packet.sheet j) ((rooms i.val).packet.arity j)),
      let P := (rooms i.val).packet
      let field := P.original j
      let addr := (c,field.offset c+P.samplingRadius • t.val)
      let ξ := field.frequency addr
      let β := field.angular.right addr
      ‖ξ‖ ≤ freq ∧ ‖β‖ ≤ right ∧
      ∀ (J : ℕ) (d₀ : Pos) (U Z : Set X),
        let δₚ : Pos := ⟨(d₀:ℝ)^2,pow_pos d₀.property 2⟩
        let φ := fun _ : Unit => fun w => ξ (w-c)
        let wave := fun _ : Unit => (d₀:ℝ)^2
        let carrier := materialIntegerPhase (Finsupp.single () (2 : ℤ)) φ wave
        ForcingJet (J+1) δₚ U Z carrier (registeredFinePhasePrice J freq) := by
  obtain ⟨right,rp,paid⟩ := OriginalTerminalTemplates.originalOuterShell.pays_right
    (parameter:=parameter) (cbk:=cbk) shell
  refine ⟨right,rp,?_⟩
  intro δ₀ positive tiny bank radius site owner rooms part trace floor freq early i j c hc t
    P field addr ξ β
  have room : c ∈ P.window := (rooms i.val).subset ((part.buffer i.val).2 hc).1
  obtain ⟨hf,hb⟩ := P.registered_visit_symbols (early i) (rooms i.val).sample_eq.le
    (paid bank (rooms i.val) (trace i.val)) j c room t
  exact ⟨hf,hb,fun J d₀ U Z => registered_fine_phase_jet J c d₀ ξ hf U Z⟩

#print axioms OriginalTerminalTemplates.originalOuterShell.registered_fine_phase

/-- The schedule is fixed before the bank and every site. The same
sequence supplies the four observations and the exact lifted identity. -/
theorem OriginalTerminalTemplates.originalOuterShell.registered_fine_fields
    (shell : cbk.originalOuterShell) (std : eb = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    {stage J L₀ dim a₀ material degree : ℕ} {pow₀ : Pos}
    (par : PhysicalFeedbackParameters n stage)
    (schedule : L₀ = 2*nativeGridFeedbackDepth n stage+1)
    (floor freq Cχ cG G₀ B₀ ρ₀ B₁ invoice : ℝ)
    (lower : 0 < floor) (high : 0 ≤ freq) (cg : 0 < cG) (hg : 0 ≤ G₀)
    (np : 0 < ρ₀) (price : 4*(ρ₀^(registeredFineMoments par))⁻¹ ≤ B₀)
    (old err : Pos) :
    let upper := (∑ l : Fin qFrame, ‖physicalNormalColumnRead j₀ l‖)*B₁
    let inverse := 1+invoice
    let ids₀ := (exists_physical_double_rows_uniform_rectangle
      (n:=n) (M:=M) (Vg:=S) (qFrame:=qFrame)).choose
    let fee₀ := (exists_priced_registered_feedback_profiles_uniform
      (n:=n) (M:=M) (Vg:=S) (qFrame:=qFrame) floor freq lower high).choose
    let slots := registeredFineSlots ids₀
    let N := registeredFineMoments par
    let grade := fun p => registeredPrimaryOrder slots (registeredPrimarySectionSlots slots) N J (L₀+1-p)
    let need := registeredPrimaryOrder slots (registeredPrimarySectionSlots slots) N J (L₀+1+1)
    let rect := registeredPrimaryRectangles slots N J (L₀+1)
    let gain := 7*(blockExponent stage/5120)
    let C₀ := (↑((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => dim) (fun _ => pow₀)) : ℝ)
    let initial := ∑ q ∈ rect 0, registeredVacuumPrice n floor freq q.1 q.2
    RegisteredHermiteBudget ids₀ 7 J L₀ par dim pow₀ a₀ material degree →
    need+1 ≤ material →
    ∃ fee solution : Fin (L₀+1) → ℝ, (∀ p, 0 ≤ fee p) ∧ (∀ p, 0 ≤ solution p) ∧
    let limit := registeredGainCut old err ((∏ p, fee p)*initial)
    (limit:ℝ) ≤ old ∧
    ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {tiny : δ₀ ≤ r} (bank : cbk.Anchors δ₀ positive tiny)
      {radius : ℝ} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
      (rooms : ∀ p : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner p) j₀ met
        (nativeRadialLaws (ordinaryLaw (owner p))) (nativeRadialBodies (ordinaryBody (owner p))) radius p)
      (part : ReachedGaussianPartition rooms),
      (∀ p, OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms p) true) →
      (∀ i : ↥part.labels, (rooms i.val).packet.PolynomialGaussianBounds radius floor freq) →
      site.amplitude ≤ limit →
      ∀ (i : ↥part.labels) (j : Fin (rooms i.val).packet.count)
        (c : X) (hc : c ∈ closedBall (rooms i.val).center (part.width i.val))
        (t : nativeRadialBodies (ordinaryBody (owner i.val))
          ((rooms i.val).packet.sheet j) ((rooms i.val).packet.arity j)),
      let P := (rooms i.val).packet
      let N₁ := (rooms i.val).normal
      let ob := site.chart (owner i.val)
      let room : c ∈ P.window := (rooms i.val).subset ((part.buffer i.val).2 hc).1
      let field := P.original j
      let addr := (c,field.offset c+P.samplingRadius • t.val)
      let physical := field.angular.physical addr (field.inside c room t)
      let ξ := field.frequency addr
      let β := field.angular.right addr
      let V₀ := (N₁.row c).ker
      let tests := fun i : Fin 2 => (⟨field.angular.left addr i,(physical.2.1 i).1⟩ : V₀)
      let sym := mixedStressPencil N₁.stress (N₁.row c) ξ
      let h₀ := site.amplitude
      let vals := registeredFineValues fee h₀ par.η gain initial
      let Ω := P.window ∩ ob.target
      let G := site.reference ∘ (ob.symm : X → M)
      let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E qFrame)
      Endpoint.SpectralSeparated (P.fieldRatio j c t) (h₀^par.η) →
      Module.finrank ℝ sym.ker = 2 →
      ∀ {τ : ℝ} (w : Pos), (w:ℝ) = τ/128 → (w:ℝ) ≤ 1 →
      (rooms i.val).radius = τ/4 → part.width i.val = (rooms i.val).radius/2 →
      (∀ l ≤ material, PurchasedNormalRowBounds N₁ met l P.window τ B₁ invoice) →
      RegisteredOffsetMap (site.G ∘ (ob.symm : X → M)) need w (rooms i.val).active cG G₀ →
      (∀ x ∈ ob.target, Injective (fderiv ℝ G x)) →
      ∀ {d₀ mesh : Pos} {r₁ : ℝ} {z : X},
      (d₀:ℝ) ≤ mesh → (mesh:ℝ) ≤ r₁ → (d₀:ℝ) ≤ w →
      let U₀ := ball z (2*r₁)
      U₀ ⊆ closedBall (rooms i.val).center (part.width i.val) →
      r₁ ≤ 4*(w:ℝ) → r₁ ≤ B₀*(w:ℝ)*h₀^gain →
      ∀ χ : ℕ → X → ℝ, (∀ p, HasCompactSupport (χ p)) → (∀ p, tsupport (χ p) ⊆ U₀) →
      (∀ p, ContDiff ℝ ∞ (χ p)) →
      (∀ p, ForcingJet (grade p+1) mesh univ univ (χ p) Cχ ∧
        ForcingJet (grade p+1) mesh U₀ U₀ (χ p) Cχ) →
      (∀ p < L₀, ∀ x ∈ tsupport (χ p), χ (p+1) x = 1) →
      (c ∉ U₀ → ∀ (p : ℕ) (y : X), c+(d₀:ℝ) • y ∈ tsupport (χ p) → ρ₀*h₀^(-par.β) ≤ ‖y‖) →
      (∀ (p : ℕ) (y : X), c+(d₀:ℝ) • y ∈ tsupport (χ p) → ‖y‖ < ρ₀*h₀^(-par.β) →
        χ p =ᶠ[𝓝 (c+(d₀:ℝ) • y)] fun _ => 1) →
      ∃ (src : ℕ → SchwartzMap X (V₀ →L[ℝ] ℂ))
        (A B : ℕ → SchwartzMap X ℂ) (a b : ℕ → SchwartzMap X (StrongDual ℝ X)),
      src 0 = 0 ∧ B 0 = 0 ∧
      let raw := field.angular.hessian addr
      let Q := markHessianForm raw (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
      let chirp := markHessianForm raw (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM
      (∀ y, A 0 y = registeredPrimaryScale d₀ * (physicalSchwartzChirp 2 0 chirp y *
        (Real.exp (-Q y y) : ℂ))) ∧
      (∀ p y q, P.ordinaryKernelAction j c t 2 (A p) (B p) y q +
        Complex.I*2*((sym (a p y) q : ℂ)+Complex.I*(sym (b p y) q : ℂ)) = src p y q) ∧
      (∀ p y q, src (p+1) y q =
        -P.ordinaryDoubleKernelRemainder j c y t q d₀ (A p) (B p) (a p) (b p) (χ p)) ∧
      (∀ p : Fin (L₀+1+1),
        RegisteredFineReading (rect p) tests (src p.val) ((d₀:ℝ)^3*vals p.val) ∧
        RegisteredFineRaw (rect p) tests (src p.val) ((d₀:ℝ)^3*vals p.val)) ∧
      (∀ p : Fin (L₀+1), ∀ k ≤ grade p.val, RegisteredProfileCosts (grade p.val) k
        (A p.val) (B p.val) (a p.val) (b p.val) (solution p*h₀^(-par.η)*((d₀:ℝ)^3*vals p.val))) ∧
      vals (L₀+1)*h₀^(-(4*C₀*(par.β+par.η))) ≤ h₀^(2:ℝ)*(err:ℝ) ∧
      ForcingJet J d₀ U₀ U₀ (fun x => src (L₀+1) ((d₀:ℝ)⁻¹ • (x-c))) (2*((d₀:ℝ)^3*vals (L₀+1))) ∧
      let φ := fun _ : Unit => fun w => ξ (w-c)
      let wave := fun _ : Unit => (d₀:ℝ)^2
      let carrier := materialIntegerPhase (Finsupp.single () (2 : ℤ)) φ wave
      let cov := fun i => ordinaryReturnCovectors c d₀ β carrier (A i) (B i) (a i) (b i)
      ∃ U V : ℕ → M → Y,
        (∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (U i)) ∧ (∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (V i)) ∧
        (∀ i, tsupport (U i) ⊆ ob.symm '' tsupport (χ i)) ∧
        (∀ i, tsupport (V i) ⊆ ob.symm '' tsupport (χ i)) ∧
        (∀ i, RegisteredSlotRepresentatives N₁.stress (N₁.metric c) site.σ G N₁.frame str ob Ω (χ i)
          (cov i) carrier 0 0 (U i) (V i)) ∧
        let I := Finset.range (L₀+1)
        tsupport (∑ i ∈ I, U i) ⊆ ob.symm '' tsupport (χ L₀) ∧
        tsupport (∑ i ∈ I, V i) ⊆ ob.symm '' tsupport (χ L₀) ∧
        ContMDiff IM 𝓘(ℝ,Y) ∞ (∑ i ∈ I, U i) ∧ ContMDiff IM 𝓘(ℝ,Y) ∞ (∑ i ∈ I, V i) ∧
        ∀ x ∈ Ω, ∀ u w : X,
          let v := N₁.stress.symm (symmetricSquareProduct X u w)
          let proj := fun z => metricKernelProjection (N₁.metric z) (N₁.row z)
          let hom := fun i t => (homogeneousStress N₁.stress G (fun y ↦ χ i y • (cov i y).1) x t : ℂ) +
            Complex.I * (homogeneousStress N₁.stress G (fun y ↦ χ i y • (cov i y).2) x t : ℂ)
          let strain := fun f ↦ quarticPacketComponent ob u w (linearStrain (I := IM) site.σ site.reference f) x
          let back := (proj c).codRestrict (N₁.row c).ker
            (metricKernelProjection_mem (N₁.metric c) (N₁.positive c (P.inDomain room))
              (N₁.row c) (N₁.onto c (P.inDomain room)))
          ∀ m : ℕ,
          let q := back (registeredProjectionSeries (proj x - proj c) v m)
          let drift := -proj x ((⇑(proj x-proj c))^[m+1] v)
          (strain (∑ i ∈ I, U i) : ℂ) + Complex.I*(strain (∑ i ∈ I, V i) : ℂ) =
            2 * (-(carrier x * src (L₀+1) ((d₀:ℝ)⁻¹ • (x-c)) q) - ∑ i ∈ I, hom i drift) := by
  classical
  intro upper inverse ids₀ fee₀ slots N grade need rect gain C₀ initial budget bought
  let offsets := fun p : Fin (L₀+1) =>
    OriginalTerminalTemplates.originalOuterShell.registered_visit_offsets
      (parameter:=parameter) (cbk:=cbk) shell (grade p.val) B₁ invoice freq cG G₀ cg hg
  let visit := fun p : Fin (L₀+1) =>
    OriginalTerminalTemplates.originalOuterShell.registered_read_paid
      (parameter:=parameter) (cbk:=cbk) shell (grade p.val) N (rect p.succ)
      ids₀ fee₀ (offsets p).choose Cχ cG G₀ upper inverse B₀ ρ₀ freq invoice
  let profiles := fun p : Fin (L₀+1) =>
    OriginalTerminalTemplates.originalOuterShell.registered_profiles_cost
      (parameter:=parameter) (cbk:=cbk) shell (grade p.val) ids₀ fee₀ freq invoice
  let solution := fun p => (profiles p).choose
  let fee := fun p => (visit p).choose
  have nn : ∀ p, 0 ≤ fee p := fun p => (visit p).choose_spec.1
  refine ⟨fee,solution,nn,fun p => (profiles p).choose_spec.1,?_⟩
  intro limit
  refine ⟨(budget.fine_terminal schedule fee nn old err initial).1,?_⟩
  intro δ₀ positive tiny bank radius site owner rooms part trace early entered i j c hc t
    P N₁ ob room field addr physical ξ β V₀ tests sym h₀ vals Ω G str sel rank τ w width small
    rad kept purchased position immersion d₀ mesh r₁ z fits within
    narrow U₀ home short fine χ compact held reg cut nested far flat
  have inside : U₀ ⊆ P.window := fun _ hx =>
    (rooms i.val).subset ((part.buffer i.val).2 (home hx)).1
  have order (p : ℕ) : grade p+1 ≤ need :=
    ((registered_primary_profile_orders slots N J (L₀+1)).2.1 p).2
  have metric : ∀ x ∈ Ω, N₁.metric x = N₁.metric c := by
    intro x _
    have eq : N₁.metric = fun _ => met := (rooms i.val).metric_eq
    rw [eq]
  have atlas₀ : ob ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart (owner i.val)) (site.center (owner i.val)) site.scale
  have nz : site.σ ≠ 0 := mul_ne_zero site.scale.property.ne' site.slope_ne
  have basisEq : P.basis = eb := (trace i.val).basis_eq (anchors:=bank) (q:=parameter)
  have gaussian : P.PolynomialGaussianBounds P.samplingRadius floor freq := by
    change (rooms i.val).packet.PolynomialGaussianBounds (rooms i.val).packet.samplingRadius floor freq
    rw [(rooms i.val).sample_eq]
    exact early i
  let basis := (P.registered_visit_basis c room).toBasis
  have allFields := P.registered_primary_fields_prepaid (basisEq.trans std) j c room t basis
    atlas₀ site.smooth nz lower high (Real.rpow_pos_of_pos site.positive par.η) sel gaussian
  have fit : (w:ℝ) ≤ 2*τ := by linarith only [width,w.2]
  obtain ⟨domain,geo⟩ := registered_offset_owner_geometry (J:=need) (w:=w) (rooms i.val) fit
    (fun y hy => immersion y (N₁.inside hy)) (purchased (need+1) bought) position
  have sample : U₀ ⊆ (rooms i.val).active := fun _ hx => ((part.buffer i.val).2 (home hx)).1
  have unscaled := registered_visit_unscale_geometry (site:=site) (o:=owner i.val)
    (P.openWindow.inter ob.open_target) domain geo
  have actualCG : 0 < (site.scale:ℝ)^2*cG := mul_pos (pow_pos site.scale.property _) cg
  have each (p : ℕ) : grade p+1 ≤ need+1 := (order p).trans (Nat.le_succ _)
  obtain ⟨K₀,F₀',_,_,solve⟩ := allFields.2 χ compact grade
    (ord:=need+1) (Z:=(rooms i.val).active) (mesh:=mesh) (y₀:=z) (r:=2*r₁) (C:=Cχ)
    inside sample held metric unscaled each w.2 actualCG reg (fun p => (cut p).1) rank
  have smallD : (d₀:ℝ) ≤ 1 := narrow.trans small
  have center : z ∈ U₀ := mem_ball_self (by linarith only [mesh.2,within])
  obtain ⟨src,A,B,a,b,init,record,lifted⟩ := solve d₀ smallD z center (registeredPrimaryScale d₀)
  have seed := (record 0).2.2.1 rfl
  have vacuum := P.registered_primary_vacuum j c room t lower gaussian (registeredPrimaryScale d₀)
    (A 0) seed.2
  have start := registered_fine_vacuum_cubic (d:=d₀) seed.1 vacuum (rect 0)
  have path := (RegisteredHermiteBudget.fine_path_scaled (V:=V₀) budget schedule fee nn old err initial
    start.1).2 h₀ site.positive site.small entered ((d₀:ℝ)^3) (pow_nonneg d₀.2.le _) tests src A B init seed.1 start.2
  have paid :
      (∀ p : Fin (L₀+1+1),
        RegisteredFineReading (rect p) tests (src p.val) ((d₀:ℝ)^3*vals p.val) ∧
        RegisteredFineRaw (rect p) tests (src p.val) ((d₀:ℝ)^3*vals p.val)) ∧
      vals (L₀+1)*h₀^(-(4*C₀*(par.β+par.η))) ≤ h₀^(2:ℝ)*(err:ℝ) := by
    apply path
    intro p v prior first moments orders
    have localRows := purchased (grade p.val+1) ((order p.val).trans
      ((Nat.le_succ need).trans bought))
    have localMap : RegisteredOffsetMap (site.G ∘ (ob.symm : X → M)) (grade p.val) w
        (rooms i.val).active cG G₀ :=
      ⟨position.1,position.2.1,position.2.2.1,fun l hl =>
        position.2.2.2 l (hl.trans ((order p.val).trans (Nat.le_succ need)))⟩
    have ext := (offsets p).choose_spec.2 bank rooms part trace floor early i j c hc t
      w width small rad kept localRows localMap U₀ home
    exact (visit p).choose_spec.2 bank rooms part trace floor early i j c hc t
      localRows geo (le_of_eq (mul_one upper)) (each p.val) w.2 small cg
      (d₀:=d₀) (mesh:=mesh) (r₁:=r₁) (z:=z) fits within narrow inside sample
      par h₀ gain site.positive site.small np (registered_fine_moments par).le price short fine
      (χ p.val) (cut p.val).2 (offsets p).choose_spec.1
      (fun l => Classical.choice (ext l).1) (fun l => Classical.choice (ext l).2)
      (fun h => far h p.val) (flat p.val) (held p.val) (compact p.val)
      p.val (src p.val) (src (p.val+1)) (A p.val) (B p.val) (a p.val) (b p.val)
      (record p.val) prior first moments orders
  have last := registered_fine_terminal_source (ids:=slots) (N:=N) (J:=J) (ℓ:=L₀)
    (tests:=tests) (src:=src) (vals:=fun i => (d₀:ℝ)^3*vals i) paid.1
  refine ⟨src,A,B,a,b,init,seed.1,seed.2,fun p => (record p).2.2.2.1,?_,paid.1,?_,paid.2,
    last.2 c d₀ U₀ U₀,?_⟩
  · intro p
    exact (record p).2.2.2.2.2.2.2.2.2.2.2.1
  · intro p k hk
    refine (profiles p).choose_spec.2 bank rooms part trace floor early i j c hc t
      (purchased (need+1) bought) par h₀ site.positive site.small p.val
      (src p.val) (A p.val) (B p.val) (a p.val) (b p.val)
      (record p.val) (paid.1 p.castSucc).1 ?_ k hk
    intro h
    have zero : p = 0 := Fin.ext h
    subst p
    exact ⟨seed.1,start.2⟩
  · obtain ⟨U,V,sU,sV,kU,kV,reps,finish⟩ := lifted
    exact ⟨U,V,sU,sV,kU,kV,reps,finish L₀ nested⟩

#print axioms OriginalTerminalTemplates.originalOuterShell.registered_fine_fields


/-- The stress of the same lifted pair on its occupied cell. Neither
the profile sequence nor the terminal source is selected twice. -/
theorem OriginalTerminalTemplates.originalOuterShell.registered_fine_stress
    (shell : cbk.originalOuterShell) (std : eb = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    {stage J L₀ dim a₀ material degree : ℕ} {pow₀ : Pos}
    (par : PhysicalFeedbackParameters n stage)
    (schedule : L₀ = 2*nativeGridFeedbackDepth n stage+1)
    (floor freq Cχ cG G₀ B₀ ρ₀ B₁ invoice : ℝ)
    (lower : 0 < floor) (high : 0 ≤ freq) (cg : 0 < cG) (hg : 0 ≤ G₀)
    (np : 0 < ρ₀) (price : 4*(ρ₀^(registeredFineMoments par))⁻¹ ≤ B₀)
    (old err : Pos) :
    let upper := (∑ l : Fin qFrame, ‖physicalNormalColumnRead j₀ l‖)*B₁
    let inverse := 1+invoice
    let ids₀ := (exists_physical_double_rows_uniform_rectangle
      (n:=n) (M:=M) (Vg:=S) (qFrame:=qFrame)).choose
    let fee₀ := (exists_priced_registered_feedback_profiles_uniform
      (n:=n) (M:=M) (Vg:=S) (qFrame:=qFrame) floor freq lower high).choose
    let slots := registeredFineSlots ids₀
    let N := registeredFineMoments par
    let grade := fun p => registeredPrimaryOrder slots (registeredPrimarySectionSlots slots) N J (L₀+1-p)
    let need := registeredPrimaryOrder slots (registeredPrimarySectionSlots slots) N J (L₀+1+1)
    let rect := registeredPrimaryRectangles slots N J (L₀+1)
    let gain := 7*(blockExponent stage/5120)
    let C₀ := (↑((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => dim) (fun _ => pow₀)) : ℝ)
    let initial := ∑ q ∈ rect 0, registeredVacuumPrice n floor freq q.1 q.2
    RegisteredHermiteBudget ids₀ 7 J L₀ par dim pow₀ a₀ material degree →
    need+1 ≤ material →
    ∃ (limit : Pos) (fee solution : Fin (L₀+1) → ℝ),
    (∀ p, 0 ≤ fee p) ∧ (∀ p, 0 ≤ solution p) ∧ (limit:ℝ) ≤ old ∧
    ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {tiny : δ₀ ≤ r} (bank : cbk.Anchors δ₀ positive tiny)
      {radius : ℝ} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
      (rooms : ∀ p : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner p) j₀ met
        (nativeRadialLaws (ordinaryLaw (owner p))) (nativeRadialBodies (ordinaryBody (owner p))) radius p)
      (part : ReachedGaussianPartition rooms),
      (∀ p, OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms p) true) →
      (∀ i : ↥part.labels, (rooms i.val).packet.PolynomialGaussianBounds radius floor freq) →
      site.amplitude ≤ limit →
      ∀ (i : ↥part.labels) (j : Fin (rooms i.val).packet.count)
        (c : X) (hc : c ∈ closedBall (rooms i.val).center (part.width i.val))
        (t : nativeRadialBodies (ordinaryBody (owner i.val))
          ((rooms i.val).packet.sheet j) ((rooms i.val).packet.arity j)),
      let P := (rooms i.val).packet
      let N₁ := (rooms i.val).normal
      let ob := site.chart (owner i.val)
      let room : c ∈ P.window := (rooms i.val).subset ((part.buffer i.val).2 hc).1
      let field := P.original j
      let addr := (c,field.offset c+P.samplingRadius • t.val)
      let physical := field.angular.physical addr (field.inside c room t)
      let ξ := field.frequency addr
      let β := field.angular.right addr
      let V₀ := (N₁.row c).ker
      let tests := fun i : Fin 2 => (⟨field.angular.left addr i,(physical.2.1 i).1⟩ : V₀)
      let sym := mixedStressPencil N₁.stress (N₁.row c) ξ
      let h₀ := site.amplitude
      let vals := registeredFineValues fee h₀ par.η gain initial
      let Ω := P.window ∩ ob.target
      let G := site.reference ∘ (ob.symm : X → M)
      let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E qFrame)
      Endpoint.SpectralSeparated (P.fieldRatio j c t) (h₀^par.η) →
      ∀ {τ : ℝ} (w : Pos), (w:ℝ) = τ/128 → (w:ℝ) ≤ 1 →
      (rooms i.val).radius = τ/4 → part.width i.val = (rooms i.val).radius/2 →
      (∀ l ≤ material, PurchasedNormalRowBounds N₁ met l P.window τ B₁ invoice) →
      RegisteredOffsetMap (site.G ∘ (ob.symm : X → M)) need w (rooms i.val).active cG G₀ →
      (∀ x ∈ ob.target, Injective (fderiv ℝ G x)) →
      ∀ {d₀ mesh : Pos} {r₁ : ℝ} {z : X},
      (d₀:ℝ) ≤ mesh → (mesh:ℝ) ≤ r₁ → (d₀:ℝ) ≤ w →
      let U₀ := ball z (2*r₁)
      U₀ ⊆ closedBall (rooms i.val).center (part.width i.val) →
      r₁ ≤ 4*(w:ℝ) → r₁ ≤ B₀*(w:ℝ)*h₀^gain →
      ∀ χ : ℕ → X → ℝ, (∀ p, HasCompactSupport (χ p)) → (∀ p, tsupport (χ p) ⊆ U₀) →
      (∀ p, ContDiff ℝ ∞ (χ p)) →
      (∀ p, ForcingJet (grade p+1) mesh univ univ (χ p) Cχ ∧
        ForcingJet (grade p+1) mesh U₀ U₀ (χ p) Cχ) →
      (∀ p < L₀, ∀ x ∈ tsupport (χ p), χ (p+1) x = 1) →
      (c ∉ U₀ → ∀ (p : ℕ) (y : X), c+(d₀:ℝ) • y ∈ tsupport (χ p) → ρ₀*h₀^(-par.β) ≤ ‖y‖) →
      (∀ (p : ℕ) (y : X), c+(d₀:ℝ) • y ∈ tsupport (χ p) → ‖y‖ < ρ₀*h₀^(-par.β) →
        χ p =ᶠ[𝓝 (c+(d₀:ℝ) • y)] fun _ => 1) →
      ∃ (src : ℕ → SchwartzMap X (V₀ →L[ℝ] ℂ))
        (A B : ℕ → SchwartzMap X ℂ) (a b : ℕ → SchwartzMap X (StrongDual ℝ X)),
      src 0 = 0 ∧ B 0 = 0 ∧
      let raw := field.angular.hessian addr
      let Q := markHessianForm raw (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
      let chirp := markHessianForm raw (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM
      (∀ y, A 0 y = registeredPrimaryScale d₀ * (physicalSchwartzChirp 2 0 chirp y *
        (Real.exp (-Q y y) : ℂ))) ∧
      (∀ p y q, P.ordinaryKernelAction j c t 2 (A p) (B p) y q +
        Complex.I*2*((sym (a p y) q : ℂ)+Complex.I*(sym (b p y) q : ℂ)) = src p y q) ∧
      (∀ p y q, src (p+1) y q =
        -P.ordinaryDoubleKernelRemainder j c y t q d₀ (A p) (B p) (a p) (b p) (χ p)) ∧
      (∀ p : Fin (L₀+1+1),
        RegisteredFineReading (rect p) tests (src p.val) ((d₀:ℝ)^3*vals p.val) ∧
        RegisteredFineRaw (rect p) tests (src p.val) ((d₀:ℝ)^3*vals p.val)) ∧
      (∀ p : Fin (L₀+1), ∀ k ≤ grade p.val, RegisteredProfileCosts (grade p.val) k
        (A p.val) (B p.val) (a p.val) (b p.val) (solution p*h₀^(-par.η)*((d₀:ℝ)^3*vals p.val))) ∧
      let φ := fun _ : Unit => fun w => ξ (w-c)
      let wave := fun _ : Unit => (d₀:ℝ)^2
      let carrier := materialIntegerPhase (Finsupp.single () (2 : ℤ)) φ wave
      let cov := fun i => ordinaryReturnCovectors c d₀ β carrier (A i) (B i) (a i) (b i)
      ∃ U V : ℕ → M → Y,
        (∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (U i)) ∧ (∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (V i)) ∧
        (∀ i, tsupport (U i) ⊆ ob.symm '' tsupport (χ i)) ∧
        (∀ i, tsupport (V i) ⊆ ob.symm '' tsupport (χ i)) ∧
        (∀ i, RegisteredSlotRepresentatives N₁.stress (N₁.metric c) site.σ G N₁.frame str ob Ω (χ i)
          (cov i) carrier 0 0 (U i) (V i)) ∧
        let I := Finset.range (L₀+1)
        tsupport (∑ i ∈ I, U i) ⊆ ob.symm '' tsupport (χ L₀) ∧
        tsupport (∑ i ∈ I, V i) ⊆ ob.symm '' tsupport (χ L₀) ∧
        ContMDiff IM 𝓘(ℝ,Y) ∞ (∑ i ∈ I, U i) ∧ ContMDiff IM 𝓘(ℝ,Y) ∞ (∑ i ∈ I, V i) ∧
        let δₚ : Pos := ⟨(d₀:ℝ)^2,pow_pos d₀.property 2⟩
        let realStrain := linearStrain (I:=IM) site.σ site.reference (∑ i ∈ I, U i)
        let imagStrain := linearStrain (I:=IM) site.σ site.reference (∑ i ∈ I, V i)
        ∃ amount : ℝ, 0 ≤ amount ∧
          amount*h₀^(-(4*C₀*(par.β+par.η))) ≤ h₀^(2:ℝ)*(err:ℝ) ∧
          ∀ u v : X,
            let stress := N₁.stress.symm (symmetricSquareProduct X u v)
            ForcingJet J δₚ U₀ U₀ (fun x =>
              (quarticPacketComponent ob u v realStrain x : ℂ) +
              Complex.I*(quarticPacketComponent ob u v imagStrain x : ℂ))
              (2*((d₀:ℝ)^2*‖stress‖)*amount) := by
  classical
  intro upper inverse ids₀ fee₀ slots N grade need rect gain C₀ initial budget bought
  obtain ⟨fee,solution,nf,ns,prior,fields⟩ :=
    OriginalTerminalTemplates.originalOuterShell.registered_fine_fields
      (parameter:=parameter) (cbk:=cbk) (J:=J) (dim:=dim) (a₀:=a₀) (material:=material)
      (degree:=degree) (pow₀:=pow₀) shell std par schedule floor freq Cχ cG G₀ B₀ ρ₀ B₁ invoice
      lower high cg hg np price old err budget bought
  obtain ⟨Cproj,cp,projPay⟩ :=
    registered_fine_projection_window (M:=M) j₀ met qFrame J upper inverse
  obtain ⟨Ccenter,cc,centerPay⟩ :=
    registered_fine_projection_centers (n:=n) (M:=M) qFrame met invoice
  obtain ⟨right,_,phasePay⟩ :=
    OriginalTerminalTemplates.originalOuterShell.registered_fine_phase
      (parameter:=parameter) (cbk:=cbk) shell
  let D₀ := registeredFinePhasePrice J freq
  let terminal := registeredFineTerminalPrice J L₀ Cproj Ccenter D₀
  let charge := registeredFineDriftCharge j₀ J L₀ N Cχ Cproj Ccenter B₀ cG G₀ D₀ right ρ₀ solution
  have nc : ∀ p, 0 ≤ charge p :=
    registered_fine_drift_charge_nonneg j₀ J L₀ N Cχ Cproj Ccenter B₀ cG G₀ D₀ right ρ₀ solution ns
  have nt : 0 ≤ terminal := by
    have nd : 0 ≤ D₀ := registered_fine_phase_price_nonneg J freq
    unfold terminal registeredFineTerminalPrice
    positivity
  have start : 0 ≤ initial :=
    Finset.sum_nonneg fun q _ => registeredVacuumPrice_nonneg n floor freq q.1 q.2
  let earlyLimit := registeredGainCut old err ((∏ p, fee p)*initial)
  let unit := registeredFineValues fee 1 par.η gain initial
  let fixed := terminal*unit (L₀+1) + ∑ p : Fin (L₀+1), charge p*unit p.val
  let limit := registeredGainCut earlyLimit err fixed
  have total := budget.fine_sum schedule fee charge nf nc earlyLimit err initial terminal start nt
  refine ⟨limit,fee,solution,nf,ns,total.1.trans prior,?_⟩
  intro δ₀ positive tiny bank radius site owner rooms part trace early entered i j c hc t
    P N₁ ob room field addr physical ξ β V₀ tests sym h₀ vals Ω G str sel τ w width small
    rad kept purchased position immersion d₀ mesh r₁ z fits within
    narrow U₀ home short fine χ compact held reg cut nested far flat
  have rank : Module.finrank ℝ sym.ker = 2 :=
    (trace i.val).sheet_kernel_dimension (anchors:=bank) (q:=parameter) j c room t
  obtain ⟨src,A,B,a,b,init,zero,seed,solve,nextRead,path,profiles,_,_,U,V,sU,sV,kU,kV,reps,
      lastU,lastV,smoothU,smoothV,identity⟩ :=
    fields bank rooms part trace early (entered.trans total.1) i j c hc t sel rank
      w width small rad kept purchased position immersion
      (d₀:=d₀) (mesh:=mesh) (r₁:=r₁) (z:=z) fits within narrow home short fine
      χ compact held reg cut nested far flat
  refine ⟨src,A,B,a,b,init,zero,seed,solve,nextRead,path,profiles,U,V,sU,sV,kU,kV,reps,
    lastU,lastV,smoothU,smoothV,?_⟩
  let driftPrice := ∑ p : Fin (L₀+1),
    charge p*h₀^(-par.η)*vals p.val*(h₀^gain)^(L₀+1-p.val)
  let amount := terminal*vals (L₀+1) + driftPrice
  have nv (p : ℕ) (hp : p ≤ L₀+1) : 0 ≤ vals p := by
    have h := registered_fine_prefix fee nf h₀ par.η gain initial start p hp
    exact (mul_nonneg h.1 (pow_nonneg
      (mul_nonneg (Real.rpow_nonneg site.positive.le _) (Real.rpow_nonneg site.positive.le _)) p)).trans_eq
        h.2.symm
  have nd : 0 ≤ driftPrice :=
    Finset.sum_nonneg fun p _ => mul_nonneg
      (mul_nonneg (mul_nonneg (nc p) (Real.rpow_nonneg site.positive.le _)) (nv p.val p.isLt.le))
        (pow_nonneg (Real.rpow_nonneg site.positive.le _) _)
  refine ⟨amount,add_nonneg (mul_nonneg nt (nv _ le_rfl)) nd,
    (total.2 h₀ site.positive site.small entered).2,?_⟩
  have fit : (w:ℝ) ≤ 2*τ := by linarith only [width,w.2]
  have rows := purchased (need+1) bought
  obtain ⟨domain,geo⟩ := registered_offset_owner_geometry (J:=need) (w:=w) (rooms i.val) fit
    (fun y hy => immersion y (N₁.inside hy)) rows position
  have sample : U₀ ⊆ (rooms i.val).active := fun _ hx => ((part.buffer i.val).2 (home hx)).1
  have inside : U₀ ⊆ Ω := sample.trans domain
  have grades := registered_primary_profile_orders slots N J (L₀+1)
  have order : J+1 ≤ need+1 :=
    (Nat.succ_le_succ (grades.2.1 0).1).trans ((grades.2.1 0).2.trans (Nat.le_succ need))
  let proj := fun x => metricKernelProjection (N₁.metric x) (N₁.row x)
  have projJet : ForcingJet (J+1) w U₀ U₀ proj Cproj :=
    projPay (site:=site) (o:=owner i.val) P (rooms i.val).tensor_eq (rooms i.val).metric_eq
      domain geo (le_of_eq (mul_one upper)) order z r₁ (mesh.2.trans_le within) sample
  have frozen : ‖proj c‖ ≤ Ccenter := centerPay P c room (rooms i.val).metric_eq rows
  obtain ⟨_,rightPaid,phase⟩ := phasePay bank rooms part trace floor freq early i j c hc t
  let δₚ : Pos := ⟨(d₀:ℝ)^2,pow_pos d₀.property 2⟩
  let φ := fun _ : Unit => fun x => ξ (x-c)
  let wave := fun _ : Unit => (d₀:ℝ)^2
  let carrier := materialIntegerPhase (Finsupp.single () (2 : ℤ)) φ wave
  have osc : ForcingJet (J+1) δₚ U₀ U₀ carrier D₀ := phase J d₀ U₀ U₀
  let divided := site.G ∘ (ob.symm : X → M)
  have same : G = (site.scale:ℝ) • divided := by
    funext x
    exact (smul_inv_smul₀ site.scale.property.ne' (G x)).symm
  have ng : 0 ≤ gain := by
    have hp := blockExponent_pos stage
    unfold gain
    positivity
  have product (p : Fin (L₀+1)) : J+(L₀+1-p.val)*N ≤ grade p.val :=
    registered_fine_remaining_moments slots (registeredPrimarySectionSlots slots) N J (L₀+1-p.val)
  have priceEq :
      registeredFineDriftCharge N₁.stress J L₀ N Cχ Cproj Ccenter B₀ cG G₀ D₀ right ρ₀ solution =
        charge := by
    have tensor : N₁.stress = j₀ := (rooms i.val).tensor_eq
    rw [tensor] <;> rfl
  intro u v stress
  have first := (registered_fine_terminal_mode (ids:=slots) (N:=N) (J:=J) (m:=L₀)
    (K:=V₀) (tests:=tests) (src:=src) (value:=vals (L₀+1))
    (U:=U₀) (d:=d₀) (δ:=δₚ) isOpen_ball (path (Fin.last (L₀+1))).2
    (nv _ le_rfl) narrow small rfl proj c
    (metricKernelProjection_mem (N₁.metric c) (N₁.positive c (P.inDomain room))
      (N₁.row c) (N₁.onto c (P.inDomain room))) projJet frozen stress carrier osc).2
  have second := registered_fine_drift_sum N₁.stress G divided (site.scale:ℝ)
    site.scale.property.ne' same (d:=d₀) (δ:=δₚ) (u:=z) (c:=c) (r:=r₁) (mesh:=mesh)
    (J:=J) (m:=L₀) (N:=N) (η:=par.η) (gain:=gain) (τ:=par.β)
    geo inside sample order cg hg projJet frozen fits within narrow small fine rfl
    site.positive site.small np ng (registered_fine_moments par).le
    stress β rightPaid carrier osc χ A B a b far grade solution vals product (fun p => (cut p).2) profiles
  simp only [priceEq] at second
  exact registered_fine_stress_read (U:=U₀) isOpen_ball _ _ _ first second
    (fun x hx => identity x (inside hx) u v L₀)

#print axioms OriginalTerminalTemplates.originalOuterShell.registered_fine_stress


@[reducible] private local instance registeredHermiteFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance registeredHermiteFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

/-- Take either real component of the complex payment without increasing
its price. -/
private theorem registered_fine_split_strain (f g : X → ℝ)
    {O : Set X} (op : IsOpen O) {J : ℕ} {δₚ : Pos} {B : ℝ}
    (paid : ForcingJet J δₚ O O (fun x => (f x : ℂ) + Complex.I * (g x : ℂ)) B) :
    ForcingJet J δₚ O O f B ∧ ForcingJet J δₚ O O g B := by
  have re : ‖Complex.reCLM‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    rw [one_mul,Real.norm_eq_abs]
    exact Complex.abs_re_le_norm z
  have im : ‖Complex.imCLM‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    rw [one_mul,Real.norm_eq_abs]
    exact Complex.abs_im_le_norm z
  constructor
  · refine ForcingJet.congr op Subset.rfl
      ((ForcingJet.linear op Subset.rfl Complex.reCLM paid).increase
        (mul_le_of_le_one_left paid.budget.2.1 re)) ?_
    intro x _
    change f x = ((f x : ℂ) + Complex.I * (g x : ℂ)).re
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,zero_mul,mul_zero,sub_zero,add_zero]
  · refine ForcingJet.congr op Subset.rfl
      ((ForcingJet.linear op Subset.rfl Complex.imCLM paid).increase
        (mul_le_of_le_one_left paid.budget.2.1 im)) ?_
    intro x _
    change g x = ((f x : ℂ) + Complex.I * (g x : ℂ)).im
    simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,zero_mul,mul_zero,one_mul,add_zero,zero_add]

#print axioms registered_fine_split_strain

/-- Off the chart image of the support of the lifted correction, the
metric path has zero derivative on a neighbourhood of the observer. -/
private theorem registered_fine_strain_component_outer
    (ob : OpenPartialHomeomorph M X) (σ : ℝ) (F H : M → Y)
    (sf : ContMDiff IM 𝓘(ℝ,Y) ∞ F) (sh : ContMDiff IM 𝓘(ℝ,Y) ∞ H)
    {O : Set X} (op : IsOpen O) (sub : O ⊆ ob.target)
    (supp : tsupport H ⊆ ob.symm '' O)
    (u w : X) {J : ℕ} {δₚ : Pos} {B : ℝ}
    (jet : ForcingJet J δₚ O O (quarticPacketComponent ob u w
      (linearStrain (I:=IM) σ F H)) B) :
    ForcingJet J δₚ ob.target ob.target (quarticPacketComponent ob u w
      (linearStrain (I:=IM) σ F H)) B := by
  let f := quarticPacketComponent ob u w (linearStrain (I:=IM) σ F H)
  have dead (x : X) (hx : x ∈ ob.target) (out : x ∉ O) :
      f =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
    have off : ob.symm x ∉ tsupport H := by
      intro h
      obtain ⟨y,hy,eq⟩ := supp h
      have same : y = x := (ob.right_inv (sub hy)).symm.trans
        ((congrArg (fun q => ob q) eq).trans (ob.right_inv hx))
      exact out (same ▸ hy)
    have nearby : ∀ᶠ y in 𝓝 x, ob.symm y ∉ tsupport H :=
      (ob.symm.continuousOn.continuousAt (ob.open_target.mem_nhds hx)).preimage_mem_nhds
        ((isClosed_tsupport H).isOpen_compl.mem_nhds off)
    filter_upwards [nearby] with y hy
    have curve := quarticMetricPath_off_support F H (ob.symm y) hy
      (inverseChartTangent ob y u) (inverseChartTangent ob y w)
    rw [deriv_actual_metric_path F H sf sh] at curve
    change σ⁻¹ * metricCrossTerm (I:=IM) F H (ob.symm y)
      (inverseChartTangent ob y u) (inverseChartTangent ob y w) = 0
    rw [curve,mul_zero]
  have smooth : ContDiffOn ℝ ∞ f ob.target := by
    intro x hx
    by_cases h : x ∈ O
    · exact (jet.smooth.contDiffAt (op.mem_nhds h)).contDiffWithinAt
    · have constant : ContDiffAt ℝ ∞ f x :=
        contDiffAt_const.congr_of_eventuallyEq (dead x hx h)
      exact constant.contDiffWithinAt
  refine ⟨smooth,smooth.of_le (by simp),jet.budget.2.1,?_⟩
  intro k hk x hx
  by_cases h : x ∈ O
  · exact jet.budget.2.2 k hk x h
  change (δₚ:ℝ)^k * ‖iteratedFDeriv ℝ k f x‖ ≤ B
  rw [((dead x hx h).iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_fun_zero,
    Pi.zero_apply,norm_zero,mul_zero]
  exact jet.budget.2.1

#print axioms registered_fine_strain_component_outer

/-- Reuse the observer's matrix assembly on one tensor. In dimension
zero its assembly price vanishes even if the scalar coefficient has
no independent sign assumption. -/
private theorem registered_fine_strain_tensor (A : X → ChartForm X)
    {O : Set X} (op : IsOpen O) {J : ℕ} {δₚ : Pos} {bill : ℝ}
    (paid : ∀ u v : X, ForcingJet J δₚ O O (fun y => A y u v) (bill*‖u‖*‖v‖)) :
    ForcingJet J δₚ O O A (bill*registeredNodeAssemblyPrice n) := by
  have cost : |bill|*registeredNodeAssemblyPrice n = bill*registeredNodeAssemblyPrice n := by
    by_cases nh : n = 0
    · have zero : registeredNodeAssemblyPrice n = 0 := by
        rw [nh]
        simp [registeredNodeAssemblyPrice]
      rw [zero,mul_zero,mul_zero]
    · let i : Fin n := ⟨0,Nat.pos_of_ne_zero nh⟩
      let e := EuclideanSpace.basisFun (Fin n) ℝ
      have unit : ‖e i‖ = 1 := e.norm_eq_one i
      have nn : 0 ≤ bill := by
        simpa only [unit,mul_one] using (paid (e i) (e i)).budget.2.1
      rw [abs_of_nonneg nn]
  have assembled := registered_aggregate_matrix (fun _ : Fin 1 => A) (fun _ => 1)
    O op J δₚ |bill| (abs_nonneg _) (fun u v => by
      have up := (paid u v).increase (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self bill) (norm_nonneg u)) (norm_nonneg v))
      simpa only [Fin.sum_univ_one,one_mul,mul_assoc] using up)
  simpa only [Fin.sum_univ_one,one_smul,cost] using assembled

#print axioms registered_fine_strain_tensor

/-- Pay both lifted Hermite strains on the entire observer chart using
the last cutoff and the joint complex component estimate on its open
window. The two real component estimates retain the joint price. -/
theorem registered_fine_stress_outer
    (ob : OpenPartialHomeomorph M X) (σ : ℝ) (F : M → Y)
    (U V : ℕ → M → Y) (χ : ℕ → X → ℝ) (L₀ : ℕ)
    (sf : ContMDiff IM 𝓘(ℝ,Y) ∞ F)
    (su : ContMDiff IM 𝓘(ℝ,Y) ∞ (∑ i ∈ Finset.range (L₀+1), U i))
    (sv : ContMDiff IM 𝓘(ℝ,Y) ∞ (∑ i ∈ Finset.range (L₀+1), V i))
    (ku : tsupport (∑ i ∈ Finset.range (L₀+1), U i) ⊆ ob.symm '' tsupport (χ L₀))
    (kv : tsupport (∑ i ∈ Finset.range (L₀+1), V i) ⊆ ob.symm '' tsupport (χ L₀))
    {U₀ : Set X} (op : IsOpen U₀) (sub : U₀ ⊆ ob.target) (held : tsupport (χ L₀) ⊆ U₀)
    {J : ℕ} {δₚ : Pos} {E : ℝ} :
    let U₁ := ∑ i ∈ Finset.range (L₀+1), U i
    let V₁ := ∑ i ∈ Finset.range (L₀+1), V i
    let strain := fun (f : M → Y) (u w : X) =>
      quarticPacketComponent ob u w (linearStrain (I:=IM) σ F f)
    (∀ u w : X, ForcingJet J δₚ U₀ U₀
      (fun x => (strain U₁ u w x : ℂ) + Complex.I * (strain V₁ u w x : ℂ)) (E*‖u‖*‖w‖)) →
    (∀ u w : X, ForcingJet J δₚ ob.target ob.target (strain U₁ u w) (E*‖u‖*‖w‖) ∧
      ForcingJet J δₚ ob.target ob.target (strain V₁ u w) (E*‖u‖*‖w‖)) ∧
    ForcingJet J δₚ ob.target ob.target (chartTensorField ob (linearStrain (I:=IM) σ F U₁))
      (E*registeredNodeAssemblyPrice n) ∧
    ForcingJet J δₚ ob.target ob.target (chartTensorField ob (linearStrain (I:=IM) σ F V₁))
      (E*registeredNodeAssemblyPrice n) := by
  intro U₁ V₁ strain pair
  have components (u w : X) :
      ForcingJet J δₚ ob.target ob.target (strain U₁ u w) (E*‖u‖*‖w‖) ∧
      ForcingJet J δₚ ob.target ob.target (strain V₁ u w) (E*‖u‖*‖w‖) := by
    obtain ⟨a,b⟩ := registered_fine_split_strain (strain U₁ u w) (strain V₁ u w) op (pair u w)
    exact ⟨registered_fine_strain_component_outer ob σ F U₁ sf su op sub
        (ku.trans (image_mono held)) u w a,
      registered_fine_strain_component_outer ob σ F V₁ sf sv op sub
        (kv.trans (image_mono held)) u w b⟩
  exact ⟨components,
    registered_fine_strain_tensor (chartTensorField ob (linearStrain (I:=IM) σ F U₁))
      ob.open_target (fun u w => (components u w).1),
    registered_fine_strain_tensor (chartTensorField ob (linearStrain (I:=IM) σ F V₁))
      ob.open_target (fun u w => (components u w).2)⟩

#print axioms registered_fine_stress_outer

section RegisteredFineAssembly
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint.InvoicePrimitives SliceCoordinates DirectedMasterFunding
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped TensorProduct InnerProductSpace Matrix ComplexOrder Matrix.Norms.Elementwise ComplexConjugate LineDeriv
open Matrix Metric Filter GlobalEmbedding.Paper.SymmetricSquareNorms
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
set_option maxHeartbeats 60000000
set_option maxRecDepth 36000
set_option synthInstance.maxSize 4096

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The two lifts share a single stress reader. -/
def registeredFineSlotFactor (j₀ : W ≃ₗ[ℝ] SymmetricSquare X) : ℝ :=
  2*‖normalMeanStressReader j₀‖

theorem registered_fine_slot_nonneg (j₀ : W ≃ₗ[ℝ] SymmetricSquare X) :
    0 ≤ registeredFineSlotFactor j₀ :=
  mul_nonneg (by norm_num) (norm_nonneg _)

#print axioms registered_fine_slot_nonneg

/-- The fixed conversion to a chart tensor is independent of the mesh,
the cell and the amplitude. -/
def registeredFineAssemblyPrice (j₀ : W ≃ₗ[ℝ] SymmetricSquare X) : ℝ :=
  registeredFineSlotFactor j₀ * registeredNodeAssemblyPrice n

theorem registered_fine_assembly_nonneg (j₀ : W ≃ₗ[ℝ] SymmetricSquare X) :
    0 ≤ registeredFineAssemblyPrice j₀ :=
  mul_nonneg (registered_fine_slot_nonneg j₀) (registered_node_assembly_nonneg n)

#print axioms registered_fine_assembly_nonneg

/-- Fix the smaller tolerance before choosing the amplitude threshold.
This choice also covers the zero-dimensional case. -/
def registeredFineAssemblyTolerance (j₀ : W ≃ₗ[ℝ] SymmetricSquare X) (err : Pos) : Pos :=
  ⟨(err:ℝ)/(1 + registeredFineAssemblyPrice j₀),
    div_pos err.property (add_pos_of_pos_of_nonneg zero_lt_one (registered_fine_assembly_nonneg j₀))⟩

theorem registered_fine_strain_components (j₀ j : W ≃ₗ[ℝ] SymmetricSquare X)
    (same : j = j₀) (d₀ : Pos) {J : ℕ} {δₚ : Pos} {U₀ : Set X}
    (strain : X → X → X → ℂ) {amount : ℝ} (nn : 0 ≤ amount)
    (paid : ∀ u v : X, ForcingJet J δₚ U₀ U₀ (strain u v)
      (2*((d₀:ℝ)^2*‖j.symm (symmetricSquareProduct X u v)‖)*amount)) :
    let E := registeredFineSlotFactor j₀*(d₀:ℝ)^2*amount
    0 ≤ E ∧ ∀ u v : X, ForcingJet J δₚ U₀ U₀ (strain u v) (E*‖u‖*‖v‖) := by
  subst j
  intro E
  refine ⟨mul_nonneg (mul_nonneg (registered_fine_slot_nonneg j₀) (sq_nonneg _)) nn,?_⟩
  intro u v
  apply (paid u v).increase
  have slot := Endpoint.charged_pivot_slot_bound j₀ u v
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left slot (sq_nonneg (d₀:ℝ))) (show (0:ℝ) ≤ 2 by norm_num)) nn).trans_eq ?_
  dsimp only [E,registeredFineSlotFactor]
  ring

#print axioms registered_fine_strain_components

/-- Pay the original count exactly once, after both tensor assemblies.
The physical square stays in the final estimate. -/
theorem registered_fine_counted_price (j₀ : W ≃ₗ[ℝ] SymmetricSquare X)
    (d₀ err : Pos) {h₀ C₀ β η amount : ℝ} (hp : 0 < h₀)
    (paid : amount*h₀^(-(4*C₀*(β+η))) ≤
      h₀^(2:ℝ)*(registeredFineAssemblyTolerance j₀ err:ℝ)) :
    let E := registeredFineSlotFactor j₀*(d₀:ℝ)^2*amount
    (E*registeredNodeAssemblyPrice n)*h₀^(-(4*C₀*(β+η))) ≤
      h₀^(2:ℝ)*(err:ℝ)*(d₀:ℝ)^2 := by
  intro E
  let P := registeredFineAssemblyPrice j₀
  let small := registeredFineAssemblyTolerance j₀ err
  have np : 0 ≤ P := registered_fine_assembly_nonneg j₀
  have pos : 0 < 1+P := add_pos_of_pos_of_nonneg zero_lt_one np
  have normalized : P*(small:ℝ) ≤ (err:ℝ) := by
    refine (mul_le_mul_of_nonneg_right (show P ≤ 1+P from le_add_of_nonneg_left zero_le_one)
      small.property.le).trans_eq ?_
    change (1+P)*((err:ℝ)/(1+P)) = (err:ℝ)
    rw [mul_comm,div_mul_cancel₀ _ pos.ne']
  calc
    _ = (d₀:ℝ)^2*P*(amount*h₀^(-(4*C₀*(β+η)))) := by
      dsimp only [P,E,registeredFineAssemblyPrice]
      ring
    _ ≤ (d₀:ℝ)^2*P*(h₀^(2:ℝ)*(small:ℝ)) :=
      mul_le_mul_of_nonneg_left paid (mul_nonneg (sq_nonneg _) np)
    _ = h₀^(2:ℝ)*(P*(small:ℝ))*(d₀:ℝ)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left normalized (Real.rpow_nonneg hp.le _)) (sq_nonneg _)

#print axioms registered_fine_counted_price

/-- Apply the cell estimate with the smaller tolerance. The two chart
tensors have the same fee and the same open domain. -/
theorem registered_fine_counted_tensors
    (j₀ j : W ≃ₗ[ℝ] SymmetricSquare X) (same : j = j₀)
    (ob : OpenPartialHomeomorph M X) (σ : ℝ) (F : M → Y)
    (U V : ℕ → M → Y) (χ : ℕ → X → ℝ) (L₀ : ℕ)
    (sf : ContMDiff IM 𝓘(ℝ,Y) ∞ F)
    (su : ContMDiff IM 𝓘(ℝ,Y) ∞ (∑ i ∈ Finset.range (L₀+1), U i))
    (sv : ContMDiff IM 𝓘(ℝ,Y) ∞ (∑ i ∈ Finset.range (L₀+1), V i))
    (ku : tsupport (∑ i ∈ Finset.range (L₀+1), U i) ⊆ ob.symm '' tsupport (χ L₀))
    (kv : tsupport (∑ i ∈ Finset.range (L₀+1), V i) ⊆ ob.symm '' tsupport (χ L₀))
    {U₀ : Set X} (op : IsOpen U₀) (sub : U₀ ⊆ ob.target) (held : tsupport (χ L₀) ⊆ U₀)
    (d₀ err : Pos) {J : ℕ} {h₀ C₀ β η amount : ℝ} (hp : 0 < h₀) (nn : 0 ≤ amount)
    (paid : amount*h₀^(-(4*C₀*(β+η))) ≤
      h₀^(2:ℝ)*(registeredFineAssemblyTolerance j₀ err:ℝ)) :
    let δₚ : Pos := ⟨(d₀:ℝ)^2,pow_pos d₀.property 2⟩
    let realStrain := linearStrain (I:=IM) σ F (∑ i ∈ Finset.range (L₀+1), U i)
    let imagStrain := linearStrain (I:=IM) σ F (∑ i ∈ Finset.range (L₀+1), V i)
    (∀ u v : X, ForcingJet J δₚ U₀ U₀ (fun x =>
      (quarticPacketComponent ob u v realStrain x : ℂ) +
        Complex.I*(quarticPacketComponent ob u v imagStrain x : ℂ))
      (2*((d₀:ℝ)^2*‖j.symm (symmetricSquareProduct X u v)‖)*amount)) →
    ∃ fee : ℝ, 0 ≤ fee ∧
      fee*h₀^(-(4*C₀*(β+η))) ≤ h₀^(2:ℝ)*(err:ℝ)*(d₀:ℝ)^2 ∧
      ForcingJet J δₚ ob.target ob.target (chartTensorField ob realStrain) fee ∧
      ForcingJet J δₚ ob.target ob.target (chartTensorField ob imagStrain) fee := by
  intro δₚ realStrain imagStrain raw
  let strain := fun u v x => (quarticPacketComponent ob u v realStrain x : ℂ) +
    Complex.I*(quarticPacketComponent ob u v imagStrain x : ℂ)
  let E := registeredFineSlotFactor j₀*(d₀:ℝ)^2*amount
  have slots := registered_fine_strain_components j₀ j same d₀
    (J:=J) (δₚ:=δₚ) (U₀:=U₀) strain nn raw
  have full := registered_fine_stress_outer ob σ F U V χ L₀ sf su sv ku kv op sub held
    (J:=J) (δₚ:=δₚ) (E:=E) slots.2
  exact ⟨E*registeredNodeAssemblyPrice n,mul_nonneg slots.1 (registered_node_assembly_nonneg n),
    registered_fine_counted_price j₀ d₀ err hp paid,full.2⟩

#print axioms registered_fine_counted_tensors

/-- A finite family can have different individual fees. Only the count
and the common physical window are used for this last summation. -/
theorem registered_fine_assembly_sum {Idx : Type*} (S₀ : Finset Idx)
    (R T : Idx → X → ChartForm X) {O : Set X} (op : IsOpen O)
    (d₀ err : Pos) {J : ℕ} {h₀ C₀ β η : ℝ} (hp : 0 < h₀)
    (card : (S₀.card:ℝ) ≤ h₀^(-(4*C₀*(β+η)))) :
    let δₚ : Pos := ⟨(d₀:ℝ)^2,pow_pos d₀.property 2⟩
    let cap := h₀^(2:ℝ)*(err:ℝ)*(d₀:ℝ)^2
    (∀ i ∈ S₀, ∃ fee : ℝ, 0 ≤ fee ∧ fee*h₀^(-(4*C₀*(β+η))) ≤ cap ∧
      ForcingJet J δₚ O O (R i) fee ∧ ForcingJet J δₚ O O (T i) fee) →
    ForcingJet J δₚ O O (fun x => ∑ i ∈ S₀, R i x) cap ∧
    ForcingJet J δₚ O O (fun x => ∑ i ∈ S₀, T i x) cap := by
  intro δₚ cap each
  let count₀ := h₀^(-(4*C₀*(β+η)))
  have cp : 0 < count₀ := Real.rpow_pos_of_pos hp _
  have nc : 0 ≤ cap := mul_nonneg
    (mul_nonneg (Real.rpow_nonneg hp.le _) err.property.le) (sq_nonneg _)
  have bound (i : Idx) (hi : i ∈ S₀) :
      ForcingJet J δₚ O O (R i) (cap/count₀) ∧
      ForcingJet J δₚ O O (T i) (cap/count₀) := by
    obtain ⟨fee,_,price,re,im⟩ := each i hi
    have cost : fee ≤ cap/count₀ := (le_div_iff₀ cp).2 price
    exact ⟨re.increase cost,im.increase cost⟩
  have total : (∑ _i ∈ S₀, cap/count₀) ≤ cap := by
    rw [Finset.sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right card (div_nonneg nc cp.le)).trans_eq ?_
    change count₀*(cap/count₀) = cap
    rw [mul_comm,div_mul_cancel₀ _ cp.ne']
  exact ⟨(ForcingJet.sum op (Subset.rfl : O ⊆ O) S₀ R (fun _ => cap/count₀)
      (fun i hi => (bound i hi).1)).increase total,
    (ForcingJet.sum op (Subset.rfl : O ⊆ O) S₀ T (fun _ => cap/count₀)
      (fun i hi => (bound i hi).2)).increase total⟩

#print axioms registered_fine_assembly_sum

end RegisteredFineAssembly

end RegisteredReadPaid
end RegisteredFineShell
end ActualKeptPalette
end ActualTableFailure
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
