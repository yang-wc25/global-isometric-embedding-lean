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

end RegisteredReadPaid

end RegisteredFineShell

/-- Preserve every clause of the ordinary payment when extra numerical
bounds are recorded on its witnesses. -/
abbrev registeredKeptDegree
    (record : Option (∀ k, PhysicalFeedbackParameters n k → ℕ → Pos → ℕ → ℕ → ℕ → Prop))
    (k : ℕ) (par : PhysicalFeedbackParameters n k) (d : ℕ) (power : Pos)
    (a material degree : ℕ) (paid : Prop) : Prop :=
  match record with
  | none => paid
  | some read => paid ∧ read k par d power a material degree

set_option maxHeartbeats 42000000 in
/-- Take the degree receipt and the tail receipt of one and the same
table. No bound on the material order is inferred from angular degree. -/
theorem registered_guarded_stage
    {L : Type*} [Fintype L] [DecidableEq L] {atlas : BufferedScalarAtlas L n M}
    (geometry : MixedPriceGeometry atlas)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ Model))
    (basis : Module.Basis (Fin n) ℝ Model)
    (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (N J ℓ : ℕ → ℕ)
    (k m : ℕ) (early : Fin 3 → MixedInverseRates) (det : Fin 3 → Pos)
    (d : ℕ) (power : Pos) (a trunc extra material degree : ℕ) (required : ℝ) :
    let reserve := registeredPrimaryReserve ids (N k) (J k) (ℓ k+1)
    let top := fun i => registeredPrimaryOrder ids (registeredPrimarySectionSlots ids)
      (N i) (J i) (ℓ i+1+1)
    let par := registeredCalibratedStart (q:=criticalDim n-n) (registeredMaterialTensor n)
      dual basis geometry k m early (registeredReservedSeed det reserve) d power
    (9/8:ℝ) < par.β*((a:ℝ)+1) →
    registeredIntegralDepth n a (extra+a+5) trunc + 1 ≤ material →
    registeredStageDemand (some top) k required < ((degree+1:ℕ):ℝ)*par.β →
    RegisteredHermiteBudget ids (N k) (J k) (ℓ k) par d power a material degree := by
  intro reserve top par large depth gap
  let need := registeredPrimaryOrder ids (registeredPrimarySectionSlots ids) (N k) (J k) (ℓ k+1)
  have angular := registered_elected_degree_covers ids N J (fun i => ℓ i+1) k par degree required gap
  have mem : (need,need+1) ∈ registeredPrimaryRectangles ids (N k) (J k) (ℓ k+1) 0 :=
    Finset.mem_union_right _ (Finset.mem_Iic.mpr le_rfl)
  have degreeOK : need+1 ≤ degree := (angular.2.2 0 _ mem).2
  -- The count loss is definitionally independent of the late coefficients.
  have pay := registered_guarded_table_loss (q:=criticalDim n-n)
    (registeredMaterialTensor n) dual basis geometry ids (N k) (J k) (ℓ k) k m
    early early det d power 1 1 0 1 1 1 1
  have order : need ≤ a := pay.2.1 a large
  have low : registeredIntegralDepth n a (extra+a+5) (trunc-trunc) ≤
      registeredIntegralDepth n a (extra+a+5) trunc :=
    (registered_integral_depth_schedule n a (extra+a+5) trunc).2.2 trunc le_rfl
  rw [Nat.sub_self,registeredIntegralDepth] at low
  have fits : need+1 ≤ material := (Nat.succ_le_succ
    ((order.trans ((Nat.le_add_left a extra).trans (Nat.le_add_right _ 5))).trans low)).trans depth
  refine ⟨order,degreeOK,fits,?_,pay.1,pay.2.2⟩
  intro i
  have fit := (registered_primary_rectangles_fit ids (N k) (J k) (ℓ k)).2 i
  exact ⟨fit.2.2.1.trans fit.1,fit.2.2.2.1.trans fit.1⟩

#print axioms registered_guarded_stage

/-- Observing the actual primary at its own width uses the same four
count payments at every jet order. Only its finite coefficient changes. -/
theorem RegisteredHermiteBudget.primary_width
    {ids : ℕ → ℕ → Finset (ℕ × ℕ)} {N J ℓ k : ℕ} {par : PhysicalFeedbackParameters n k}
    {d : ℕ} {power : Pos} {a material degree : ℕ}
    (paid : RegisteredHermiteBudget ids N J ℓ par d power a material degree)
    (tags : ℕ) (sample shape freq chart : ℝ≥0) (r s : ℕ) (hs : s ≤ ℓ+1) :
    let rate := registeredPrimaryWidthRate (primaryGridCountRate n tags 2 2)
      sample shape freq chart r 0
    (registeredPrimaryReserve ids N J ℓ:ℝ)*par.β + (s:ℝ)*par.η +
      4*(rate.loss:ℝ)*(par.β+par.η) ≤ 1/160 := by
  intro rate
  let C := (n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => d) (fun _ => power)
  have le : rate.loss ≤ C := by
    dsimp only [rate]
    rw [registered_primary_width_loss]
    change (n:ℝ≥0)*2 ≤ (n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => d) (fun _ => power)
    exact le_add_of_nonneg_right (zero_le _)
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr le) (by norm_num : (0:ℝ) ≤ 4))
    (add_nonneg par.beta_pos.le par.eta_pos.le))).trans (paid.2.2.2.2.2 s hs)

#print axioms RegisteredHermiteBudget.primary_width

/-- At either receiving width the full velocity coefficient stays in
the constant, while all four velocity powers, moments and spectral
losses fit within the same purchased exponent. -/
theorem RegisteredHermiteBudget.velocity_product
    {ids : ℕ → ℕ → Finset (ℕ × ℕ)} {N J ℓ k : ℕ} {par : PhysicalFeedbackParameters n k}
    {d : ℕ} {power : Pos} {a material degree : ℕ}
    (paid : RegisteredHermiteBudget ids N J ℓ par d power a material degree)
    (tags : ℕ) (sample shape freq chart : ℝ≥0) (r s : ℕ) (hs : s ≤ ℓ+1)
    (R : Fin (ℓ+1) → ℝ) (p : Fin (ℓ+1) → ℕ) (h H δ : ℝ)
    (hp : 0 < h) (small : h ≤ 1) (hn : 0 ≤ H) (one : ∀ i, 1 ≤ R i)
    (orders : ∀ i, p i ≤ (registeredPrimaryRectangles ids N J ℓ i).sup Prod.fst)
    (step : ∀ i, ∀ b : ℕ, (R i)^b ≤ H^b*h^(-((b:ℝ)*par.β))) :
    let rate := registeredPrimaryWidthRate (primaryGridCountRate n tags 2 2)
      sample shape freq chart r 0
    (∏ i, (R i)^(p i))*(h^(-par.η))^s*(rate.value h δ (par.β+par.η) 0)^4 ≤
      H^(registeredPrimaryReserve ids N J ℓ)*h^(-(1:ℝ)/160)*(rate.coefficient:ℝ)^4 := by
  intro rate
  have moments := registered_slot_product_joint (registeredPrimaryRectangles ids N J ℓ) R p h H
    par.β par.η (rate.loss:ℝ) s hp small hn one orders step
    (paid.primary_width tags sample shape freq chart r s hs)
  have vel : (rate.value h δ (par.β+par.η) 0)^4 =
      (rate.coefficient:ℝ)^4*h^(-(4*(rate.loss:ℝ)*(par.β+par.η))) := by
    simp only [ForcingSeedRate.value,Nat.cast_zero,mul_zero,zero_div,Real.rpow_zero,mul_one]
    rw [mul_pow,← Real.rpow_mul_natCast hp.le]
    rw [show -(rate.loss:ℝ)*(par.β+par.η)*((4:ℕ):ℝ) =
      -(4*(rate.loss:ℝ)*(par.β+par.η)) by push_cast; ring]
  rw [vel,mul_comm ((rate.coefficient:ℝ)^4),← mul_assoc]
  exact mul_le_mul_of_nonneg_right moments (pow_nonneg rate.coefficient.property 4)

#print axioms RegisteredHermiteBudget.velocity_product

/-- The integral observation for the auxiliary block covers the Hermite
request and the spare derivative, with the whole original margin. -/
theorem RegisteredHermiteBudget.integral_observation
    {ids : ℕ → ℕ → Finset (ℕ × ℕ)} {N J ℓ k : ℕ} {par : PhysicalFeedbackParameters n k}
    {d : ℕ} {power : Pos} {a material degree : ℕ}
    (paid : RegisteredHermiteBudget ids N J ℓ par d power a material degree)
    {L : Type*} [Fintype L] {atlas : BufferedScalarAtlas L n M} {B : TransferBlock} {m : ℕ}
    (obs : CorrectionSourceObservation atlas B (max m (max 1 material+514))) :
    let need := registeredPrimaryOrder ids (registeredPrimarySectionSlots ids) N J (ℓ+1)
    ∀ j ≤ need+1+514, CorrectionSourceObservation atlas B j := by
  intro need j hj
  have fits : need+1 ≤ material := paid.2.2.1
  exact registered_integral_observation_lower obs
    (hj.trans ((Nat.add_le_add_right (fits.trans (le_max_right 1 material)) 514).trans
      (le_max_right _ _)))

#print axioms RegisteredHermiteBudget.integral_observation

/-- The elected Hermite budget pays for the additional projection
derivative, including the annular order N, on the same cell. -/
theorem RegisteredHermiteBudget.purchased_rows
    {ids : ℕ → ℕ → Finset (ℕ × ℕ)} {N J ℓ k : ℕ} {par : PhysicalFeedbackParameters n k}
    {d : ℕ} {power : Pos} {a material degree : ℕ}
    {F : M → CriticalEmbedding.E (criticalDim n)}
    {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ : ℝ}
    {D₁ : NormalMeanChart (StressCoordinateModel n) (criticalDim n-n) F e σ}
    {Z : Set (CriticalEmbedding.E n)} {y : CriticalEmbedding.E n} {t B I : ℝ}
    (budget : RegisteredHermiteBudget ids N J ℓ par d power a material degree)
    (paid : RegisteredMaterialWindow true D₁ Z y t t material B I)
    {w : Pos} (width : (w:ℝ) = t/128) :
    let need := registeredPrimaryOrder ids (registeredPrimarySectionSlots ids) N J (ℓ+1)
    let K := registeredMaterialInversePrice n material B I
    PurchasedNormalRowBounds D₁ (registeredStressCoordinateMetric n) (N+1) Z
      (128*(w:ℝ)) (B+1) K ∧
    ∀ j ≤ need, PurchasedNormalRowBounds D₁ (registeredStressCoordinateMetric n) (j+1) Z
      (128*(w:ℝ)) (B+1) K := by
  intro need K
  have enough : need+1 ≤ material := budget.2.2.1
  have lower : N ≤ need := (Nat.le_add_left _ _).trans (budget.2.2.2.1 0).1
  rw [show 128*(w:ℝ) = t by rw [width]; ring]
  exact ⟨paid.2.2.2 (N+1) ((Nat.succ_le_succ lower).trans enough),
    fun j hj => paid.2.2.2 (j+1) ((Nat.succ_le_succ hj).trans enough)⟩

#print axioms RegisteredHermiteBudget.purchased_rows

/-- Read all late projection jets on the installed material window. -/
theorem registered_fine_purchased_rows
    {k : ℕ} {P : PhysicalFeedbackParameters n k} {material : ℕ}
    {F : M → CriticalEmbedding.E (criticalDim n)}
    {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ : ℝ}
    {D₁ : NormalMeanChart (StressCoordinateModel n) (criticalDim n-n) F e σ}
    {Z : Set (CriticalEmbedding.E n)} {y : CriticalEmbedding.E n} {t B I : ℝ}
    (enough : registeredFineNeed (M:=M) P + 1 ≤ material)
    (paid : RegisteredMaterialWindow true D₁ Z y t t material B I)
    {w : Pos} (width : (w:ℝ) = t/128) :
    let need := registeredFineNeed (M:=M) P
    let K := registeredMaterialInversePrice n material B I
    ∀ j ≤ need, PurchasedNormalRowBounds D₁ (registeredStressCoordinateMetric n) (j+1) Z
      (128*(w:ℝ)) (B+1) K := by
  intro need K j hj
  rw [show 128*(w:ℝ) = t by rw [width]; ring]
  exact paid.2.2.2 (j+1) ((Nat.succ_le_succ hj).trans enough)

#print axioms registered_fine_purchased_rows

set_option maxHeartbeats 210000000 in
/-- The selected one-band grid pays for all mixed supports. The inverse
rates, kernels and angular threshold are fixed before the failed stage. -/
abbrev RegisteredRadialData.KeptPaletteRoomObstructionRows
    {metric : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (data : RegisteredRadialData metric distance) (book : data.RoomBook) (retainRows : Bool)
    (spatialLoss : ℕ → ℕ) (minimum : Option (ℕ → ℕ))
    (record : Option (∀ k, PhysicalFeedbackParameters n k → ℕ → Pos → ℕ → ℕ → ℕ → Prop)) : Prop :=
    let atlas := data.preferredAtlas
    let chart := fun i : ↥data.indices => i.val
    let r := data.radius
    let tol := data.tolerance
    ∃ Kright : ℝ, 0 < Kright ∧
    ∃ δ₁ : ℝ, ∃ hδ : 0 < δ₁, ∃ small : δ₁ ≤ r, ∃ bank : book.Anchors δ₁ hδ small,
    tol ≤ δ₁/8 ∧ bank.sampledBookPricesAt true true ∧
    ∃ physical > 0, ∃ γ:ℝ, ∃ hγ:0<γ, ∃ scalar > 0, ∃ geometry : MixedPriceGeometry atlas,
    (∀ i, originalCutoffBody atlas chart i ⊆ interior (geometry.window i)) ∧
    ∃ cap₂ > (0:ℝ), cap₂ ≤ 1 ∧
    OriginalTwoColumnSmoothing (q:=criticalDim n-n) metric atlas (registeredMaterialTensor n) tol cap₂ ∧
    ∃ δ₀ : ℝ, ∃ hδ₀ : 0 < δ₀, ∃ A : ℝ, ∃ hA : 1 ≤ A, ChargedAtlasComparisonNear atlas geometry δ₀ A ∧
    ∀ (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
      (basis : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
      (early : ℕ → Fin 3 → MixedInverseRates) (required : ℕ → ℝ),
    let det := fun (_ : ℕ) (_ : Fin 3) => (⟨1,one_pos⟩ : Pos)
    ∃ d : ℕ, ∃ power : {x:ℝ // 0<x},
    let p := fun k => nativeGridFeedbackDepth n k - 520
    let N := fun k => quarticFeedbackOrder (Checks.outputGrade (blockExponent (k+1))) (nativeGridFeedbackDepth n k)
    let parAt := fun k => registeredCalibratedStart (q:=criticalDim n-n) (registeredMaterialTensor n)
      dual basis geometry k (Checks.outputGrade (blockExponent (k+1))) (early k) (registeredReservedSeed (det k) (spatialLoss k)) d power
    let costs := fun k => registeredReservedSeed (det k) (spatialLoss k)

    ∃ q trunc material : ℕ → ℕ,
    (∀ k, (9/8:ℝ) < (parAt k).β*((q k:ℝ)+1) ∧
      RegisteredSourceFields retainRows (0 < trunc k)
        (registeredFineNeed (M:=M) (parAt k) + 1 ≤ q k) ∧
      registeredIntegralDepth n (q k) (N k+q k+5) (trunc k) + p k ≤ material k ∧
      registeredIntegralDepth n (q k) (N k+q k+5) (trunc k) + 1 ≤ material k) ∧
    let wanted := fun k => max 1 (material k)+514
    ∃ weightL α radius : ℝ, 0 < weightL ∧ 0 < α ∧ 0 < radius ∧
    radius ≤ 1 ∧ radius ≤ cap₂ ∧
    ∀ room : ℝ, ∀ positive : 0 < room, room ≤ radius →
    ∃ chosen : PhysicalTransferBlocks atlas, ObservedQuarticBlockPrices chosen registeredRoomComparison registeredRoomVelocity ∧
    (∀ k, CorrectionSourceObservation atlas (chosen.block k)
      (quarticFeedbackOrder (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k))) ∧
    ∃ aux : ℕ → TransferBlock,
    ∃ collar : PrefixChartCollars atlas data.inventory.beforePulse,
    ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch data.P),
    ∃ quote : bank.WeakMaterialQuote tol physical γ scalar
      ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade),
    RegisteredSourceFields retainRows (quote.AngularStageLaw (anchors:=bank) true)
      (∀ k, CorrectionSourceObservation atlas (registeredIntegralBlocks chosen.block aux k)
        (max (chosen.block (k+1)).grade (wanted k))) ∧ ∃ initialFee:ℝ,
    ∃ highSlow : ℕ → ℝ → ℝ → ℝ, (∀ k B I, 1 ≤ highSlow k B I) ∧

    (∀ k, parAt k = registeredCalibratedStart (q:=criticalDim n-n) (registeredMaterialTensor n)
      dual basis geometry k (chosen.block (k+1)).grade (early k) (registeredReservedSeed (det k) (spatialLoss k)) d power) ∧
    ∃ degrees : ℕ → ℕ, (∀ k, registeredKeptDegree record k (parAt k) d power (q k) (material k) (degrees k)
      (0 < degrees k ∧
      registeredStageDemand minimum k (required k) < ((degrees k+1:ℕ):ℝ)*(parAt k).β ∧
      (9/8:ℝ) < ((degrees k+1:ℕ):ℝ)*(parAt k).β ∧
      registeredIterateDegree (parAt k) (material k) 0 ≤ degrees k ∧
      (blockExponent k/2+2*(parAt k).β)*(n:ℝ) + (parAt k).β*((q k:ℝ)+1) ≤
        (parAt k).β*((degrees k:ℝ)+1))) ∧
    ∃ slots : ℕ → ℕ, ∃ reserve speeds : ℕ → ℝ,
    (∀ k, 0 < slots k ∧ 0 < reserve k ∧ 0 < speeds k ∧
      ∀ c ≤ ∑ i : (↥data.indices), Fintype.card (bank.Label i true), ∀ arity : Fin c → ℕ,
        (∀ j, arity j ≤ bank.momentArityBound) →
        RadialMomentStrata arity (degrees k) (slots k) (reserve k) ∧
        Real.sqrt ((radialMomentHaar arity).real univ)*Real.sqrt (slots k) ≤ speeds k) ∧
    let observer := fun k => quarticFeedbackBase (chosen.block (k+1)).grade
      (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc
    let orders := fun k => quarticFeedbackBase
      ((PaidMaterialGrades.fixedFlight n).grade k (chosen.block (k+1)).grade)
      (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc+3
    ∃ coord : ℝ, ∃ angular : ℕ → ℝ, bank.RadialAngularInventory degrees observer coord angular ∧

    ∃ bigCoord : ℝ, ∃ bigAngular : ℕ → ℝ, bank.RadialAngularInventory degrees material bigCoord bigAngular ∧
    let demandFee := fun k => (exists_physicalMixedSite_demand_forcingJet_bound (κ:=ℕ⊕ℕ)
      atlas (Checks.outputGrade (blockExponent k)) (material k)).choose

    let count₀ := ∑ o : (↥data.indices), Fintype.card (bank.Label o true)
    let M₀ : ℝ≥0 := ⟨bank.productMassFee,zero_le_one.trans bank.productMassFee_one⟩
    let value := radialMaterialValueFee n r quote.gaussianValue
    let rp : 0<quote.«λ» := quote.numbers.2.2.2.2.2.2.2.2.1
    let rawBound := max quote.M₀ (max (‖(registeredStressCoordinateMetric n).symm.toContinuousLinearMap‖*quote.K₀) 1)+1

    ∃ rightFee : ℕ→ℝ→ℝ, ∃ base gridLimit : ℕ→ℝ→ℕ→ℝ, ∃ nn : ∀ k z J, 0 ≤ gridLimit k z J,
    ∃ higher : ∀ k, 9/8 < (parAt k).β*((q k:ℝ)+1),
    let table := fun k B I z => registeredTableFee geometry (parAt k) (p k) (q k) (N k) (trunc k)
      (degrees k) count₀ r α z quote.«λ» value (bigAngular k) bigCoord rp M₀ scalar rawBound (γ/2)
      (highSlow k B I) (demandFee k) (half_pos hγ) (rightFee k z) (base k z) (gridLimit k z) (nn k z)
    let bills := fun (k:ℕ) (B I _s _j z:ℝ) => (table k B I z).charges
    let cutoff := fun k B I z => (registered_return_threshold (higher k) (table k B I z).remainder).choose
    let normalFee := fun k B I z => registeredNormalMotionPrice geometry count₀ (N k+q k+5) (q k)
      (observer k+2) quote.«λ» value M₀ z rawBound (γ/2) (highSlow k B I) (table k B I z).total B I rp (half_pos hγ)

    let tags := registeredCoarseCount n (3 * registeredAtlasMeshPrice atlas geometry) M (↥data.indices) count₀
    let massCap : ℝ≥0 := ⟨2*Real.sqrt M₀,by positivity⟩
    let intensity := fun k s j =>
      (⟨Real.sqrt ((M₀:ℝ)*physicalDensityPolynomialFee (p k) 0
        (quote.radialStageSourceFees geometry k (orders k) s j)),Real.sqrt_nonneg _⟩:ℝ≥0)
    let signal := fun k : ℕ => (2:ℝ)^k * materialNativeAmplitudePrice atlas geometry k *
      ((groundParameterMenu n quote.«λ» value rp).positionPrice k:ℝ)
    let tariffAt := fun k => registeredReturnTariff
      (quarticFeedbackOrder (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k))
      (signal (quarticFeedbackOrder (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k)+1)) value (Kright/α)
    let firstFee := fun k B I s j => registeredFirstSourcePrice (criticalDim n-n)
      (registeredMaterialTensor n) atlas geometry (p k) (observer k) count₀ quote.«λ» value M₀
      (radialMaterialJointFee n (orders k) r quote.gaussianValue j) rp B I
      (quote.radialStageSourceFees geometry k (orders k) s j)
    let pre := fun k B I s j z =>
      ((firstFee k B I s j).toNNReal:ℝ) + ((normalFee k B I z).toNNReal:ℝ)
    ∃ inverse : ℕ → ℝ → ℝ → Fin 3 → MixedInverseRates,
    ∃ kernel : ℕ → ℝ → ℝ → Fin 3 → MaterialGridKernelCosts,
    ∃ gain : ℕ → ℝ → ℝ → ℝ, (∀ k B I, 0 ≤ gain k B I) ∧
    ∀ K : ℝ, 0 ≤ K →
    ∀ (charges : RegisteredRadialCharges)
      (requests : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → RegisteredPhysicalQuote),
    let count := fun _ : ℕ => tags
    let quoteAt := fun k B I s j z =>
      { requests k B I s j z with
        inverse := inverse k B I
        kernel := kernel k B I
        pre := pre k B I s j z
        mass := massCap
        intensity := intensity k s j
        shape := (tariffAt k).toNNReal
        frequency := value.toNNReal
        tags := tags*slots k
        halo := 2
        radius := massCap * intensity k s j }
    ∀ (budgetAt : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
      (fourthCap : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → {v : ℝ // 0 < v}),
    ∃ (W : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
      (limit : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → {v : ℝ // 0 < v}),
    (∀ k B K slow joint higher, (limit k B K slow joint higher:ℝ) ≤ (fourthCap k B K slow joint higher:ℝ)) ∧
    (∀ k B I s j h, |budgetAt k B I s j h| ≤ |W k B I s j h|) ∧
    ∀ upperBound > (0:ℝ), ∃ mc : ℝ, ∃ hmc : 0 < mc, WeightMetricAllowance metric atlas mc ∧
    ∀ request : ℕ → ℝ, ∀ req : (∀ k, 0 < request k),
    let initial := weightInitialAllowance request mc
    let h₀ := installedQuarticAmplitude atlas chosen initial room positive
    0 < h₀ ∧ h₀ < 1 ∧ h₀ ≤ request 0 ∧ h₀ ≤ upperBound ∧
    ∃ (Fout : M → CriticalEmbedding.E (criticalDim n))
      (e : Installation.FiniteInstallationFamily.Scale) (widthSmall : (e:ℝ) ≤ 1)
      (slope : ℝ) (slopePos : 0 < slope) (slopeOne : slope ≤ 1)
      (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fout),
    ∃ rowCost inverseCost : ℕ → ℝ,
      rowCost 0 = max 1 (tol+quote.Kfast+quote.η) ∧ inverseCost 0 = quote.K ∧
    ∃ slow joint : ℕ → ℝ, (joint 0 = quote.initialJointFee ∧ slow 0 = quote.initialSlowFee) ∧
    ∃ integralPrice : ℕ → ℝ, integralPrice 0=initialFee ∧
    ∃ ceiling : ℕ → ℝ, (∀ k, 0 < ceiling k ∧ ceiling k ≤ 1 ∧
      ceiling k ≤ (limit k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k) : ℝ) ∧
      |W k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k)| * ceiling k ≤ 1) ∧
    ∃ slot : M → M, (∀ xm, slot xm ∈ rooms.centers) ∧
    ∀ centers : (↥data.indices) → CriticalEmbedding.E n,
    ∃ caps : ℕ → ℝ, (∀ k, 0 < caps k ∧ caps k ≤ initial k) ∧ caps 0 = initial 0 ∧
    installedQuarticAmplitude atlas chosen caps room positive = h₀ ∧
    (∀ k, k ≠ 0 → caps k ≤ ceiling k) ∧
    EndpointReferenceTable atlas chosen centers e Fout caps room positive ∧
    ∃ failed : RegisteredFailedStage atlas chosen centers e widthSmall metric Fout
        ((e:ℝ)*slope) fourthExitSlope h₀ room (finiteExitCap atlas chosen caps room positive),
    let stage := failed.stage
    let state := failed.state
    let k := stage
    let h := state.amplitude

    h ≤ (fourthCap k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k):ℝ) ∧

    h ≤ (cutoff k (rowCost k) (inverseCost k) (integralPrice k):ℝ) ∧
    RegisteredTailCharges.Paid (parAt k) (p k) (N k+q k+5) (trunc k) (material k) (degrees k)
      (hδ.le.trans small) (bills k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k)) h ∧
    (h ≤ (charges.cap atlas geometry (parAt k) (slow k) (joint k) (ceiling k):ℝ) ∧
      RegisteredFlightGain (parAt k) h ∧
      OriginalChargedRowReturnAt (parAt k) (commonMaterialDeterminantPrice (costs k).determinant) h ∧
      quote.RadialPrimaryBudget geometry (parAt k) (nativeGridFeedbackDepth n k-520) (observer k)
        (orders k) (degrees k) (slow k) (joint k) (angular k) coord (ceiling k) h) ∧
      h ≤ ceiling k ∧
      (∀ cost gain : ℝ, cost ≤ max 1 |W k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k)| →
        1/40 ≤ gain → cost*h^gain ≤ ceiling k) ∧
      RegisteredPhysicalQuote.PaidFailure (q:=criticalDim n-n) (registeredMaterialTensor n)
        dual basis geometry k (chosen.block (k+1)).grade (count k) (slots k) (det k) d power
        (parAt k) (quoteAt k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k))
        (rowCost k) (inverseCost k) (ceiling k) chosen centers e widthSmall metric Fout smooth
        slope slopePos slopeOne state (spatialLoss k) ∧
      PhysicalCorrectionOrderAt atlas centers e chosen.block metric Fout slope weightL α room stage
        (quarticFeedbackOrder (chosen.block (stage+1)).grade (nativeGridFeedbackDepth n stage)) state ∧
      PhysicalCorrectionOrderAt atlas centers e (registeredIntegralBlocks chosen.block aux) metric Fout
        slope weightL α room stage (max (chosen.block (stage+1)).grade (wanted stage)) state ∧
      ∀ (phase:(↥data.indices)→(ℕ⊕ℕ)→CriticalEmbedding.E n→ℝ) (wave:(↥data.indices)→(ℕ⊕ℕ)→ℝ),
      let par:=parAt stage
      let J:=orders stage
      let fee:=quote.radialStageSourceFees geometry stage J (slow stage) (joint stage)
      let site:=physicalMixedSite atlas geometry centers e widthSmall (chosen.block stage) metric Fout
        smooth slope slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wave
      let t:=(1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-(blockExponent stage/640-par.β))
      let own:=fun xm:M=>rooms.chart (slot xm)

      let baseWidth : {s:ℝ // 0<s} := ⟨Real.sqrt (h^blockExponent stage),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos state.positive _)⟩
      (∀ o, ForcingJet (material stage) baseWidth (site.chart o).target (site.obs o)
        (chartTensorField (site.chart o) site.demand.val) (demandFee stage)) ∧
      ∃ R : ∀ xm : M, OriginalSpatialSiteRoom (h:=criticalDim n-n)
        (Hh:=nominalUnitChartCore (f:=data.P) data.b data.inventory data.raw' data.z data.m data.ρ data.sf data.θ data.d data.ds data.ε 1 data.C data.code data.weight (fun _ _=>1)
          data.B' data.p (fun i x=>(data.fields.2.1 i x).2) (chart (own xm)) (registeredMaterialTensor n)
          metric (originalCutoffBody atlas chart (own xm)))
        site (own xm) (registeredMaterialTensor n) (registeredStressCoordinateMetric n)
        (nativeRadialLaws (fun _ k=>(volume:Measure (NativeMarkSource 96 k))))
        (nativeRadialBodies (fun _ k=>nativeSamplingUnitBall k)) (r*state.amplitude^par.β) xm,
      (∀ xm : M, ∀ z ∈ (R xm).normal.domain, Function.Injective
        (fderiv ℝ (site.reference ∘ ((site.chart (own xm)).symm : CriticalEmbedding.E n → M)) z)) ∧
      ∃ E₀:ReachedGaussianPartition R,E₀.width=(fun x=>(R x).radius/2) ∧
        E₀.PhysicalBumps R (t/128) ∧
        (∀order x,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
        (∀xm:M,(R xm).packet.count≤∑o:(↥data.indices),Fintype.card (bank.Label o true)) ∧

        (∀ xm : M, let A := R xm
          (∀ l ≤ material stage, A.packet.FrozenAngularJets (degrees stage+1+l) (bigAngular stage)) ∧
          ∃ a : Fin A.packet.count → ℕ, A.packet.arity = (fun j ↦ a j+1) ∧
            (‖(nativeMomentEuclidean (fun j ↦ a j+1)).toContinuousLinearMap‖ ≤ bigCoord ∧
             ‖(nativeMomentEuclidean (fun j ↦ a j+1)).symm.toContinuousLinearMap‖ ≤ bigCoord) ∧
            RadialMomentStrata a (degrees stage) (slots stage) (reserve stage) ∧
            Real.sqrt ((radialMomentHaar a).real univ)*Real.sqrt (slots stage) ≤ speeds stage ∧
            Nonempty (RadialFixedMomentPacket a (degrees stage) (slots stage))) ∧
        (∀xm:M,OriginalRadialRoomTrace (δ₁:=δ₁) bank (R xm) true ∧
          (PurchasedNormalRowBounds (R xm).normal (registeredStressCoordinateMetric n) J (R xm).packet.window t (rowCost stage) (inverseCost stage)) ∧
          RegisteredMaterialWindow retainRows (R xm).normal (R xm).packet.window (R xm).center
            t t (material stage) (rowCost stage) (inverseCost stage) ∧
          (∀ hw:0<t/128,∀ Z⊆(R xm).packet.window,
            (R xm).packet.JointCoefficientPrice (material stage) ⟨t/128,hw⟩ Z (integralPrice stage)) ∧
          ∀ (v:{s:ℝ // 0<s}), (v:ℝ)≤1 → (v:ℝ)≤2*t → ∀ Z ⊆ (R xm).packet.window,
            (R xm).packet.JointCoefficientPrice (material stage) v Z (integralPrice stage)) ∧
        ∃ hw:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
        1 ≤ slow stage ∧
        (∃ vMean:{s:ℝ // 0<s}, ∃ uMean:ℝ, ∀ xm : M, let A := R xm
          A.radius = t/4 ∧ Metric.closedBall A.center (2*A.radius) ⊆
            CenteredGaussianMenu.sourceInterior site (own xm) ∧ A.active ⊆ site.obs (own xm) ∧
          ∃ c : ℕ, ∃ f : Fin c ≃ Fin A.packet.count,
            c ≤ ∑ o : (↥data.indices), Fintype.card (bank.Label o true) ∧
            (∀ z ∈ A.active, ‖A.packet.templateRaw f z‖ ≤ max quote.M₀
              (max (‖(registeredStressCoordinateMetric n).symm.toContinuousLinearMap‖*quote.K₀) 1)+1) ∧
            (∀ z ∈ A.active, ∀ a : Fin c, ∀ u : CriticalEmbedding.E n, ‖u‖ = 1 →
              let p := A.packet.templateRaw f z a
              ∃ j, γ/2 ≤ inner ℝ (p.2.1 (p.1 j)) u) ∧
            WeightedJetBound J w A.active (A.packet.templateRaw f) (slow stage) ∧
            A.packet.PhysicalMeanPrice f site (own xm) J vMean scalar uMean true ∧
            WeightedJetBound (material stage) w A.active (A.packet.templateRaw f)
              (highSlow stage (rowCost stage) (inverseCost stage))) ∧
        (∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
          (R xm).packet.PolynomialGaussianBounds (r*state.amplitude^par.β) quote.«λ» (radialMaterialValueFee n r quote.gaussianValue) ∧
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤bank.productMassFee ∧
            ∀a,((R xm).packet.density a:ℝ)≤bank.productMassFee) ∧
          ∀Z⊆(R xm).packet.window,(R xm).packet.JointCoefficientPrice J w Z (radialMaterialJointFee n J r quote.gaussianValue (joint stage))) ∧

        (∀order:ℕ,
          let picked := table stage (rowCost stage) (inverseCost stage) (integralPrice stage)
          let x := blockExponent stage+2*par.β
          let band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β := Or.inr rfl
          let d₀ : {s:ℝ // 0<s} := ⟨Real.sqrt (site.amplitude^x),
            Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
          let τ := site.amplitude^par.β
          let step : {s:ℝ // 0<s} := ⟨(d₀:ℝ)*τ,mul_pos d₀.property (Real.rpow_pos_of_pos site.positive _)⟩
          ∃ arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ,
          ∃ selected : ∀ i, (R i.val).packet.arity = fun j => arity i j+1,
          (∀ i, RadialMomentStrata (arity i) (degrees stage) (slots stage) (reserve stage) ∧
            Real.sqrt ((radialMomentHaar (arity i)).real univ)*Real.sqrt (slots stage) ≤ speeds stage ∧
            Nonempty (RadialFixedMomentPacket (arity i) (degrees stage) (slots stage))) ∧
          ∃ traces : ∀ a : M, OriginalRadialRoomTrace (δ₁:=δ₁) bank (R a) true,
          let xAt := fun _ : Fin 2 => x
          let stepAt := fun _ : Fin 2 => step
          let price := chargedReferenceJacobianPrice atlas geometry
          let factor := 4*((n:ℝ)+1)*(1+A*(A*2+2))
          let C₁ := A*factor
          let e := blockExponent stage
          let h₀ := site.amplitude
          let span := (C₁+1)*(C₁*(2*(n+1:ℝ))+2*Real.sqrt (n:ℝ))
          let halo := span*h₀^(e/2-par.β)
          let big := factor*Real.sqrt (h₀^e)
          let dAt:=fun t:Fin 2=>(⟨Real.sqrt (h₀^(xAt t)),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩:{s:ℝ//0<s})
          let Sites:=fun t:Fin 2=>Σi:↥E₀.labels,E₀.chargedGridIndex R i (stepAt t)
          let Key:=Σt:Fin 2,Σi:↥E₀.labels,E₀.chargedGridIndex R i (stepAt t)×Fin (slots stage)
          let center:=fun a:Key=>physicalLatticeSite (stepAt a.1:ℝ) a.2.2.1.2.val
          let zone:=chargedVisibleClusterZone site.chart (fun a:Key=>own a.2.1.val) center
            (fun a:Key=>(R a.2.1.val).packet.window) halo
          let ownNode := fun a : Key => own a.2.1.val
          let ref := fun (a k : Key) => site.chart (ownNode k) ((site.chart (ownNode a)).symm (center a))
          let baseRadius := ((n:ℝ)+1)*Real.sqrt (h₀^e)
          let sheet := fun a : Key => (traces a.2.1.val).registered_sheet (anchors:=bank) a.2.2.1.1
          0 ≤ halo ∧ halo ≤ (w:ℝ) ∧ ∃ b : Pos, (b:ℝ) = big ∧
          (site.scale:ℝ)*(A*(2*baseRadius)+2*baseRadius) ≤ δ₀ ∧
          2*materialGridRadius n b ≤ site.atlas.radius ∧
          (site.scale:ℝ)*((2*(n+1:ℝ))*(b:ℝ)) ≤ δ₀ ∧ A*((2*(n+1:ℝ))*(b:ℝ)) ≤ 4*(w:ℝ) ∧
          ∃ coords : Key → Key → StrongDual ℝ Model ≃L[ℝ] StrongDual ℝ Model,
          let idv := ContinuousLinearEquiv.refl ℝ (StrongDual ℝ Model)
          let chartRead := fun a k => if a=k then idv else
            if ‖(coords a k).symm.toContinuousLinearMap‖ ≤ price then coords a k else idv
          let rf := fun a k => if ref a k ∈ (R k.2.1.val).packet.window then
            fun t : radialMomentBody (arity k.2.1) =>
              chartRead a k ((sheet k).momentFrequency (ref a k) (arity k.2.1) (selected k.2.1) t)
            else fun _ => 0
          let ticket := fun a : Key => a.2.2.1.1
          let ratio := fun a : Key => (R a.2.1.val).packet.fieldRatio (ticket a) (center a) ∘
            (R a.2.1.val).packet.key (ticket a) ∘ radialMomentCommonRead (R a.2.1.val).packet.sheet
              (R a.2.1.val).packet.arity (arity a.2.1) (selected a.2.1)
          let fine := fun _ : Key => true
          let waveAt := fun t : Bool => if t then h₀^(blockExponent stage+2*par.β) else h₀^(blockExponent stage)
          ∃ packets : ∀ t:Fin 2,∀ v:Sites t, RadialFixedMomentPacket (arity v.1) (degrees stage) (slots stage),
            let draw := fun a : Key ↦ (packets a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
            (∀ a, a∈zone a → draw a ∉ spectralFailure (ratio a) (h₀^par.η)) ∧
            (∀ (sg : Fin 4 → Fin 3) (letters : Fin 4 → Key),
              (some sg,letters) ∈ registeredClusterTests zone →
              let word := quarticOccurrenceWord sg letters
              let fast := decide (∃ l∈word.support,fine l=true)
              ∃ a∈word.support, ∃ visible : ref a a ∈ (R a.2.1.val).packet.window,
                let frame := (R a.2.1.val).packet.actualKernelCoordinates (ref a a) visible
                (gain stage (rowCost stage) (inverseCost stage))*h₀^par.detLoss < |(materialGridCenterMatrix (registeredMaterialTensor n) dual basis ((R a.2.1.val).normal.row (ref a a))
                  frame (∑ k∈word.support,((word k:ℝ)*(waveAt fast/waveAt (fine k))) • rf a k (draw k))).det| ) ∧
            let rules := fun (i:↥E₀.labels) (l:Fin (Fintype.card (E₀.chargedGridIndex R i step))) =>
              packets 0 ⟨i,(Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l⟩
            let atoms := fun i l => E₀.radialSiteMomentAtoms R order i (arity i) (selected i) (rules i l)
            let Family := ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
              GlobalSamplingPrimary ((R i.val).packet.commonBody) n M
            let grid := fun (prim : Family) (F : ℕ → ℝ) =>
              E₀.RegisteredMaskedGrid R order (p stage) scalar step atoms par band prim F
            let output := fun j:ℕ => if j = trunc stage then N stage+q stage+5
              else registeredIntegralDepth n (q stage) (N stage+q stage+5) (trunc stage-(j+1)) + q stage
            let O := fun i : ↥E₀.labels => (E₀.equation R i).domain
            let η := h^(blockExponent failed.stage/2)
            let F := fun k => registeredGaugeNodePrice k τ
              (registeredNodeSignalPrice site quote.«λ» value rp (k+1)) value (rightFee stage (integralPrice stage)/α)
            ∃ prim : Family, grid prim F ∧
            let seed := fun j : E₀.registeredSheetIndex R step =>
              E₀.registeredNormalizedColumn R d₀ (atoms j.1 j.2)
                (E₀.chargedGridPrimary R order (p stage) scalar par band j.1 d₀ step j.2) (prim j.1 j.2)
            let I₀ := E₀.registeredSheetIndex R step
            let loc := fun j : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R j.1 step)).symm j.2
            let c := fun j : I₀ => physicalLatticeSite (step:ℝ) (loc j).2.val
            let strength := fun j : I₀ => E₀.actualStrength R order (p stage) scalar j.1 (loc j).1 d₀ (c j)
            let row := fun j m (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) =>
              ((seed j).registeredSignedStage R E₀ order m).densityRead R E₀ order 1 0 i a
            let den := fun j m (i : I₀) => row j m i.1 (loc i).1 (c i)
            let response := fun i j => (d₀:ℝ)^2 * registeredSignedResponse (q stage) d₀ den i j
            let term := fun k : ℕ => ((registeredNeumannRow strength response)^k) (fun _ => 1)

            let bill := fun k => (((d₀:ℝ)^2)^k * picked.ticket k) * picked.charge k
            (∀ j, 1/2 ≤ strength j ∧ |strength j| ≤ picked.entry) ∧
            0 < η ∧ η < 1/2 ∧ (∀ i, ∑ j, |response i j| ≤ η * strength i) ∧
            (∀ k ≤ (trunc stage), ∀ i, WeightedJetBound (output k) baseWidth (O i)
              (fun z => ∑ j, term k j • (seed j).chartRead i z) (bill k)) ∧
            ∃ u : I₀ → ℝ, (∀ i, 0 < u i) ∧ (∀ i, |u i - 1| ≤ η/(1-η)) ∧
              (∀ i, u i * strength i = strength i - ∑ j, u j * response i j) ∧

              let T := E₀.registeredAggregateTarget R seed u
              let W := fun m => T.registeredWeightedStage R E₀ order d₀ m
              let δ : {s : ℝ // 0<s} := ⟨(d₀:ℝ)^2,pow_pos d₀.property _⟩
              (∀ i, WeightedJetBound (N stage+q stage+5) baseWidth (O i) (T.chartRead i) picked.total) ∧
              ∃ fields : Fin ((q stage)+1) → ↥E₀.labels → QuarticMeanField n M,
                (∀ j i, tsupport (fields j i).field ⊆ tsupport (E₀.amplitude R i)) ∧
                (∀ j, E₀.PlacedMaterialGerms R order 1 0
                  (T.registeredSignedStage R E₀ order j.val).tensorField (fields j)) ∧
                let normal := finiteNormalMean Finset.univ (fun j : Fin ((q stage)+1) =>
                  registeredSignedMeanScale ((d₀:ℝ)^j.val) (finiteNormalMean Finset.univ (fields j)))
                let fresh := fun i l => (prim i l).reweight (fun _ => u ⟨i,l⟩)
                let frozen := fun i => E₀.chargedGridPrimary R order (p stage) scalar par band i d₀ step
                (∀ i, u i ≤ 2) ∧
                (∀ o : ↥data.indices, ∀ z ∈ site.obs o, ∀ j ≤ observer stage+2,
                  (baseWidth:ℝ)^j * ‖iteratedFDeriv ℝ (j+1) ((registeredSignedMeanScale ((d₀:ℝ)^2) normal).field ∘
                    ((site.chart o).symm : CriticalEmbedding.E n → M)) z‖ ≤ h^(blockExponent stage/4)) ∧
                (∀ (other : (ℕ⊕ℕ)→M→ℝ) (later : (ℕ⊕ℕ)→ℝ),
                  let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms fresh (fun _=>(d₀:ℝ)^2),sampledPrimaryLabel⟩
                  let wave := chargedWaveRegister U.weight.count d₀ later
                  ∃src:Fin U.weight.count→FixedGaussianMaterial site,
                    let phase:=chargedPhaseRegister src other
                    let observed:=site.withMaterialPhases phase wave

                    let grade := (chosen.block (stage+1)).grade
                    let depth := nativeGridFeedbackDepth n stage
                    let reply := quoteAt stage (rowCost stage) (inverseCost stage)
                      (slow stage) (joint stage) (integralPrice stage)
                    let cost := registeredFirstMovement (registeredPhysicalAtomsFrom geometry stage grade tags
                      (slots stage) (registeredReservedSeed (det stage) (spatialLoss stage)) d power reply.pre reply.mass reply.intensity reply.shape reply.frequency)
                    let rates := fun i : Fin 3 => MaterialGridKernelCosts.rates basis (reply.inverse i)
                    let geo := E₀.chargedGridPhaseData R order step d₀ atoms
                    let groups := E₀.chargedGridRoom R order step atoms
                    Nonempty (MaterialGridMeanData (q:=criticalDim n-n) (registeredMaterialTensor n)
                      dual basis site phase wave stage grade rates cost U U U (0:Fin 2).castSucc) ∧
                      RegisteredSourceFields retainRows
                      (∀ j : Fin 3,
                      ∀y:ℝ,(y=blockExponent stage ∨ y=blockExponent stage+2*par.β)→∀o:(↥data.indices),∀z∈site.obs o,
                        let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
                        observed.observedVelocityWindow U o (quarticFeedbackSourceOrder grade depth j) v cost.primary (par.β+par.η) 0 z)
                      (∀ a transit : ℕ, ∀ y : ℝ,
                        (y = blockExponent stage ∨ y = blockExponent stage+2*par.β) →
                        (a ≤ transit + spatialLoss stage ∨ (transit = 0 ∧ y = x)) →
                        let chartFee := returnedVelocityChartPrice
                          (atlas.returnedVelocityTransition geometry.window geometry.closed geometry.inside a) a
                        let tariff := registeredReturnTariff a (signal (a+1)) value (Kright/α)
                        let rawCost := registeredPrimaryWidthRate
                          (primaryGridCountRate n (physicalMaterialOverlap (n:=n) M (↥data.indices)*count₀*(slots stage)) 2 2)
                          (reply.mass*reply.intensity) tariff.toNNReal value.toNNReal chartFee a transit
                        ∀ o : ↥data.indices, ∀ z ∈ site.obs o,
                          let v : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
                          observed.observedVelocityWindow U o a v rawCost (par.β+par.η) 0 z) ∧
                      ∃ cover : MixedPrimaryCover observed U,
                        E₀.ChargedBufferedLayout R cover src geo groups ∧
                      (∀ a,cover.body a ⊆ Metric.closedBall (E₀.chargedGridPhaseData R order step d₀ atoms a).2.1
                        (Real.sqrt (n:ℝ)*((d₀:ℝ)*(2/site.amplitude^par.β)))) ∧
                      (let Node := Σ i:↥E₀.labels,E₀.chargedGridIndex R i (step) × Fin (slots stage)
                      let emb : Node → Key := fun a => ⟨0,a⟩
                      let number : Node ≃ Fin U.weight.count :=
                        registered_actual_ticket (fun i => E₀.chargedGridIndex R i (step)) (slots stage)
                      let room := E₀.chargedGridRoom R order (step) (atoms)
                      let geometry := E₀.chargedGridPhaseData R order (step) (d₀) (atoms)
                      let draw := fun a : Key => (packets a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
                      let reach := Real.sqrt (n:ℝ)*((d₀:ℝ)*(2/h₀^par.β))
                      ((∀ a : Node,
                        room (number a) = a.1 ∧ (src (number a)).center = center (emb a) ∧
                        cover.body (number a) ⊆ Metric.closedBall (center (emb a)) reach ∧
                        center (emb a) ∈ Metric.closedBall (R a.1.val).center (E₀.width a.1.val) ∧
                        (geometry (number a)).1 = ownNode (emb a) ∧ ‖(geometry (number a)).2.2‖ ≤ value) ∧
                      ∀ (origins:(↥data.indices)→Model) (o:(↥data.indices)) (idx:Fin n→ℤ),
                        (physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty →
                        let z₀ := nativeGridCenter (origins o) b idx
                        let hit := fun a : Node => ∃ y ∈ nativeGridPaletteWindow site origins b o idx,
                          (site.chart o).symm y ∈ (site.chart (cover.source (number a))).symm '' cover.body (number a)
                        let J := fun a : Node => fderiv ℝ ((site.chart (ownNode (emb a)):M→Model) ∘ ((site.chart o).symm:Model→M)) z₀
                        ∀ a k, hit a → hit k →
                          emb k ∈ zone (emb a) ∧ ref (emb a) (emb a) = center (emb a) ∧
                          ‖(geometry (number k)).2.2.comp (J k) - (rf (emb a) (emb k) (draw (emb k))).comp (J a)‖ ≤ h₀^par.detLoss/4)) ∧
                        (∀ l,tsupport (U.weight.realField l) ∪ tsupport (U.weight.imagField l) ⊆
                          tsupport (E₀.amplitude R (groups l))) ∧
                        cover.countRate = cost.primaryCount.coefficient ∧
                        (cover.loss:ℝ) = (cost.primaryCount.loss:ℝ)*(par.β+par.η) ∧
                        (baseWidth:ℝ) ≤ 1 ∧
                        (∀ y : ℝ, y = blockExponent stage ∨ y = blockExponent stage+2*par.β →
                          Real.sqrt (site.amplitude^y) ≤ baseWidth) ∧
                        ∀ o : (↥data.indices) → X, ∃ box : Finset (Fin n → ℤ),
                        ∃ enough : ∀ a x, x ∈ tsupport (site.atlas.part a) →
                          gridCardinalStencil (nativeChart (site.chart a) (o a) baseWidth x) ⊆ box,
                        let cuts := (Finset.univ ×ˢ box : Finset ((↥data.indices) × (Fin n → ℤ)))
                        let part := physicalGridPartition site.atlas site.center site.scale o baseWidth box enough
                        let origin := fun c : ↥cuts ↦ c.val.1
                        let idx := fun c : ↥cuts ↦ c.val.2
                        let room := fun c : ↥cuts ↦ tsupport (part c)
                        let window := fun c : ↥cuts ↦ (site.chart (origin c)).symm ''
                          (nativeGridPaletteWindow site o baseWidth (origin c) (idx c) ∪
                            Metric.closedBall (nativeGridCenter (o (origin c)) baseWidth (idx c)) (materialGridRadius n baseWidth))
                        ∃ inside : ∀ c, tsupport (part c) ⊆ (observed.chart (origin c)).source,
                          (∀ c, room c ⊆ window c) ∧
                          ∀ (V Z : MixedPhysicalWeight (ℕ⊕ℕ) n M) (i : Fin 3)
                            (two : 1 ≤ i.val → V.hasLetterOrder 2) (three : 2 ≤ i.val → Z.hasLetterOrder 3),
                            let G := RegisteredGridSpectrum.on_rooms observed U V Z i cover.hasLetterOrder two three origin part inside
                            (∀ x, (G.partition.fintsupport x).card ≤ Fintype.card (↥data.indices) * 2^n) ∧
                            (∀ c, G.body c = physicalGridSourceBody site.atlas site.center site.scale o baseWidth (G.origin c) (idx c)) ∧
                            (∀ c, (G.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale o baseWidth (G.origin c) (idx c)) ∧
                            (∀ c, G.palette c = occupiedFeedbackPalette U V Z i (room c)) ∧
                            (∀ (v : Fin G.count → ℝ) (mean : QuarticMeanField n M)
                                (modes : Fin G.count → QuarticModeField n M),
                              (∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
                                let c := mixedGridCell G.labels a
                                RegisteredCutoffMode (observed.chart (origin c))
                                  (nativeGridCenter (o (origin c)) baseWidth (idx c)) (materialGridRadius n baseWidth) (modes a)) →
                              (∀ a, 2 ≤ (mixedGridLabel G.labels a).support.card →
                                tsupport (modes a).realField ∪ tsupport (modes a).imagField ⊆
                                  room (mixedGridCell G.labels a)) →
                              let out : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨QuarticWeight.fromComponents v mean modes,mixedGridLabel G.labels⟩
                              out.hasLetterOrder (i.val+2) ∧
                              out.carriedByRooms window (fun c => occupiedFeedbackPalette U V Z i (room c))) ∧
                            ((1 ≤ i.val → V.carriedByRooms window (fun c ↦ U.occupiedLetters (room c))) →
                             (2 ≤ i.val → Z.carriedByRooms window (fun c ↦ U.occupiedLetters (room c) ∪ V.occupiedLetters (room c))) →
                             RegisteredGridSpectrum.roomPaletteBound site phase wave G cover ∧
                             ∀ reserve : Fin 2 → ForcingSeedRate,
                              let book : NativeGridSeedCosts := {cost with mean := reserve}
                              let label := mixedGridLabel G.labels
                              let cell := mixedGridCell G.labels
                              let many := fun a : Fin G.count => 2 ≤ (label a).support.card
                              let ownerAt := fun a => G.origin (cell a)
                              let N := quarticFeedbackSourceOrder grade depth i
                              let rows := if i = 0 then quarticFeedbackBase grade depth 0+3+(depth-520) else N
                              let prices := book.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside
                                stage grade
                              let amounts := prepaidGridBook (κ:=(ℕ⊕ℕ)) («ι»:=(↥data.indices)) (q:=(criticalDim n-n)) (M:=M) (registeredMaterialTensor n) dual basis
                                grade depth (fun t => (rates t).buffered) prices (nativeGridCountRate (↥data.indices) n)
                              let τ := par.β+par.η
                              let velocity := fun (Y : MixedPhysicalWeight (ℕ⊕ℕ) n M) (rate : ForcingSeedRate) (prior : ℕ) =>
                                ∀ y : ℝ, y = (blockExponent stage) ∨ y = (blockExponent stage)+2*par.β → ∀ o z, z ∈ observed.obs o →
                                  let v : Pos := ⟨Real.sqrt (observed.amplitude^y), Real.sqrt_pos.mpr
                                    (Real.rpow_pos_of_pos observed.positive _)⟩
                                  observed.observedVelocityWindow Y o N v rate τ prior z
                              (1 ≤ i.val → velocity V (amounts.2 1) 1) →
                              (2 ≤ i.val → velocity Z (amounts.2 2) 2) →
                              ∃ shape : (↥cuts) → ((ℕ⊕ℕ) →₀ ℤ) → MixedIntegerWord (ℕ⊕ℕ) (↥data.indices) (StressCoordinateModel n) Model n (criticalDim n-n),
                                let base := mixedGridWord observed G.labels G.origin shape
                                let maskAt := fun (a : Fin G.count) (y : Model) =>
                                  G.partition (cell a) ((observed.chart (ownerAt a)).symm y)
                                (∀ a, many a →
                                  (rates i).buffered.words (registeredMaterialTensor n) dual basis
                                    ({(base a).blank with seed := 1} : MixedIntegerWord (ℕ⊕ℕ) (↥data.indices) (StressCoordinateModel n) Model n (criticalDim n-n))
                                    (observed.chart (ownerAt a)) observed.G observed.slope observed.amplitude rows) ∧
                                (∀ a, many a → (base a).domain ∩ tsupport (maskAt a) ⊆ (base a).outerBody) ∧
                                (∀ a, many a → (base a).samples = G.body (cell a)) ∧
                                (∀ a, many a → G.body (cell a) ⊆ (base a).domain) ∧
                                (∀ a, many a → (observed.chart (ownerAt a)).symm '' (base a).outerBody ⊆ observed.window (ownerAt a)) ∧
                                (∀ a, many a → (base a).exponent = (blockExponent stage) ∨ (base a).exponent = (blockExponent stage)+2*par.β) ∧
                                (∀ a, many a → observed.amplitude^par.detLoss ≤ (prices.det i:ℝ)*(base a).determinant) ∧
                                 ∀ a, many a → ∀ z ∈ (base a).samples ∩ tsupport (maskAt a),
                                   Nonempty (MixedCellPointTables (base a) observed U V Z i N (maskAt a)
                                     (prices.mask i) (amounts.2 0) (amounts.2 1) (amounts.2 2) τ z))) ∧
                ∀ o : (↥data.indices),
                  let ob := site.chart o
                  let changed := chartTensorField ob (E₀.registeredGridTensor R order step atoms fresh).val
                  let original := chartTensorField ob (E₀.registeredGridTensor R order step atoms frozen).val
                  let strain := chartTensorField ob (linearStrain (I:=IM) site.σ site.reference
                    (registeredSignedMeanScale ((d₀:ℝ)^2) normal).field)
                  let residual := fun z => (d₀:ℝ)^2 • ∑ m : Fin ((q stage)+1), ∑ i : ↥E₀.labels,
                    (W m.val).registeredOwnerDifference R E₀ order (p stage) ((q stage)-m.val) scalar
                      par band step i (atoms i) ob z
                  let leading := chartTensorField ob site.demand.val - chartTensorField ob
                    (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order (p stage) scalar d₀).field)
                  (∀ z ∈ site.obs o, ∀ j ≤ observer stage, ∀ a b : CriticalEmbedding.E n,
                    Nonempty (QuarticComponentJet (fun y => (leading y-changed y-strain y) a b)
                      z j (h^x) ((3*h^(9/8:ℝ))*(‖a‖*‖b‖)))) ∧
                  ForcingJet (N stage) δ ob.target (site.obs o) (changed - original + strain)
                    (h^(9/8:ℝ)) ∧
                  EqOn (changed - original + strain) residual ob.target ∧
                  ∀ k : ℕ, EqOn (iteratedFDerivWithin ℝ k (changed - original + strain) ob.target)
                    (iteratedFDerivWithin ℝ k residual ob.target) ob.target) ∧
        ∀order:ℕ,let target:=E₀.sharedTargets R order scalar
        let G:=E₀.gaussian R order
        (∀k≤J,∀i:↥E₀.labels,let O:=(E₀.equation R i).domain
          WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k • (target k).chartRead i z) (fee k).1 ∧
          ∀a,WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k •
            (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
        ∀p≤J,∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀d∈Icc (0:ℝ) (Real.sqrt (state.amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
          (1/2:ℝ)≤∑ k : Fin (p+1), d^k.val*(target k.val).intensities R E₀ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2

end ActualKeptPalette
end ActualTableFailure
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
