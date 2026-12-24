import CriticalEmbedding.Coefficients.NativeElectionRegisteredRoomCore
import CriticalEmbedding.Coefficients.NativeElectionRegisteredAddressPairs

/-!
# Decoupled Radial Room Trace Readings & Moment Word Prices (`NativeElectionRegisteredRoomTrace`)

Clean Part-2 slice importing verified `NativeMeasuredRadialTraceData` (`OriginalRadialRoomTrace`,
`radialMaterialJointFee`, `.to_unregistered`, `.basis_eq`) and `NativeElectionRegisteredAddressPairs`
(`directionAt`..`registered_mixed_sheet_cost`), providing ONLY the 10 remaining sheet-reading and
moment-word pricing declarations with zero overlap and zero dependence on `StressTests`,
`WeakMaterialQuote`, `QuotePrograms`, or `SignedHistory`.
-/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option maxHeartbeats 2400000
set_option profiler true
set_option profiler.threshold 500
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Set Function Filter Bundle Manifold Matrix Module GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Continuation
open scoped AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2 * Real.pi))
  infer_instance

open CategoryTheory MeasureTheory NativeStress
open scoped Manifold MeasureTheory
open _root_.CriticalEmbedding.Endpoint CriticalEmbedding.Reference Incidence.ActualCopies
  Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open Convergence Convergence.Smoothing Correction.Phase1 Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.FiniteStageMetricBudget GlobalEmbedding.Offline
open SignedPencils.P04 Installation.TerminalShapeBudget
open NewBatch01 NewBatch06 NewBatch09 Installation.PolarGap Correction.IntegerCarriers

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] NewBatch05.realAngleChartedSpace rewrittenPlaneFintype rewrittenFlagFintype
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

section HessianSpaces
variable (d : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]

private local instance firstRowGroup : NormedAddCommGroup (CriticalEmbedding.E d →L[ℝ] V) := inferInstance
private local instance firstRowSpace : NormedSpace ℝ (CriticalEmbedding.E d →L[ℝ] V) := inferInstance
private local instance secondRowGroup : NormedAddCommGroup (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E d →L[ℝ] V) := inferInstance
private local instance secondRowSpace : NormedSpace ℝ (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E d →L[ℝ] V) := inferInstance

end HessianSpaces
attribute [local instance 2400] firstRowGroup firstRowSpace secondRowGroup secondRowSpace

attribute [local irreducible]
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.nominalUnitChartCore
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.originalCutoffBody
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.nominalPacketShape
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.nominalPacketDerivative
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.freeMaterialPacket
  CriticalEmbedding.Coefficients.FlagStarRows.heldChartSquare
  CriticalEmbedding.Stress.referenceNormalFourColumns
  CriticalEmbedding.Coefficients.Continuation.retainedPlaneExponent
  CriticalEmbedding.Incidence.codeDimension
  CriticalEmbedding.Incidence.groupCount
  CriticalEmbedding.Incidence.siteColorBound
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.outputOrbitShape
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.outputOrbitJet
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.ReferenceOutputRoom.SamplingTemplate.nominatedShape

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
  [CompactSpace M] {pos : 0 < n}

private local instance oldNorm (x : M) :
    NormedAddCommGroup (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ, CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E n)))
private local instance oldSpace (x : M) :
    NormedSpace ℝ (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ, CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E n)))
private local instance oldFinite (x : M) :
    FiniteDimensional ℝ (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ, CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare (CriticalEmbedding.E n)))

variable («D» : NativeInventory 𝓘(ℝ, CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse + 1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse + 1) * colors n) → ℝ)
  {f : M → ReferenceAmbient n}
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) : M → Type _))

variable (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

variable (B : M × ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)

variable {«D» raw z m ρ sf θ d ds ε δ C code g weight weak fields}
variable {B spray q}

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
variable {atlas}
variable {qFrame : ℕ} (names : Fin qFrame ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n)))

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n / 20)
local notation "Arr" => FourColumnFamily n Amb
local notation "Nrm" => normalSpace (I := IM) f
local notation "Parameter" => (Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] Amb)) → ℝ)
local notation "Target" => CriticalEmbedding.E (criticalDim n)

section FirstReachedDensity

variable {names}

open scoped NNReal
open CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 GlobalEmbedding.Offline _root_.CriticalEmbedding.Endpoint GaussianPrimary
  Convergence.Smoothing Installation.TerminalShapeBudget Correction.Phase1 MeasureTheory Metric
variable {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
  {j₀:Vg≃ₗ[ℝ]SymmetricSquare (CriticalEmbedding.E n)} {basis₀:Basis (Fin n) ℝ (CriticalEmbedding.E n)} {met:Vg≃L[ℝ]StrongDual ℝ Vg}
  {eb:Basis (Fin n) ℝ (CriticalEmbedding.E n)} {chart:«ι»→M} {r:ℝ}
  {laws:(i:«ι»)→nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)→∀k,Measure (NativeMarkSource 96 k)}
  {bodies:(i:«ι»)→nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)→∀k,Set (NativeMarkSource 96 k)}
  {book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies r} {δ₁:ℝ} {δpos:0<δ₁} {δsmall:δ₁≤r}
  (anchors:book.Anchors δ₁ δpos δsmall)



/-- Transfer an event on a pair of independent sheets, including an event for
which only its outer measure has been estimated. -/
private theorem measured_radial_pair_preimage
    {X₁ Y₁ X₂ Y₂:Type*} [MeasurableSpace X₁] [MeasurableSpace Y₁]
    [MeasurableSpace X₂] [MeasurableSpace Y₂]
    (e₁:X₁≃ᵐY₁) (e₂:X₂≃ᵐY₂) {μ₁:Measure X₁} {μ₂:Measure X₂} {ν₁:Measure Y₁} {ν₂:Measure Y₂}
    [SFinite μ₁] [SFinite μ₂] [SFinite ν₁] [SFinite ν₂]
    (p₁:MeasurePreserving e₁ μ₁ ν₁) (p₂:MeasurePreserving e₂ μ₂ ν₂) (event:Set (Y₁×Y₂)) :
    (μ₁.prod μ₂).real ((e₁.prodCongr e₂) ⁻¹' event)=(ν₁.prod ν₂).real event := by
  have eqn:(μ₁.prod μ₂).map (e₁.prodCongr e₂)=ν₁.prod ν₂:=(p₁.prod p₂).map_eq
  rw [measureReal_def,measureReal_def,←eqn,(e₁.prodCongr e₂).map_apply]

open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 in
/-- Price the mixed determinant on the two actual sheet laws of any two
purchased rooms. Each trace fixes the same address and measure-preserving
reading that it uses to compare its Gaussian mark at the reference. -/
theorem OriginalTerminalTemplates.registered_room_pair_cost
    (windows:∀i side room,(book.template i side room).QuadraticWindows)
    (haar:∀i k l,(laws i k l).IsAddHaarMeasure) (compact:∀i k l,IsCompact (bodies i k l))
    (rp:0<r) (spatial:2≤n) :
    let Idx:=Σi:«ι»,Σside:Bool,Σroom:book.rooms i side,(book.template i side room).centers
    let templ:=fun u:Idx=>book.template u.1 u.2.1 u.2.2.1
    ∃ ε₀:ℝ,0<ε₀ ∧ ∃m dᵥ:ℕ,0<m ∧ 0<dᵥ ∧
    let exponent:=min (1/(2*(m:ℝ))) (1/(4*(n:ℝ)))
    0<exponent ∧ ∃β:Idx→Basis (Fin n) ℝ (StrongDual ℝ Model),
      ∃rowBasis:(u:Idx)→Basis (Fin n) ℝ ((templ u).nominatedShape u.2.2.2).ker,
      ∀inverseBound gain:ℝ,0≤ inverseBound→0≤gain→∃ fee>(0:ℝ),
      ∀stage:ℕ,∀par:PhysicalFeedbackParameters n stage,∀h:ℝ,0<h→h≤1→h^(par.η/2)<ε₀→
      let radius:=r*h^par.β
      ∀{site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {i₁ i₂:«ι»} {xm₁ xm₂:M}
        (R₁:OriginalSpatialSiteRoom (h:=qFrame) site i₁ j₀ met (nativeRadialLaws (laws i₁))
          (nativeRadialBodies (bodies i₁)) radius xm₁)
        (R₂:OriginalSpatialSiteRoom (h:=qFrame) site i₂ j₀ met (nativeRadialLaws (laws i₂))
          (nativeRadialBodies (bodies i₂)) radius xm₂)
        (tr₁:OriginalRadialRoomTrace (δ₁:=δ₁) anchors R₁ true)
        (tr₂:OriginalRadialRoomTrace (δ₁:=δ₁) anchors R₂ true) (j:Fin R₁.packet.count) (k:Fin R₂.packet.count),
      let A:=tr₁.registered_sheet (anchors:=anchors) j
      let B₂:=tr₂.registered_sheet (anchors:=anchors) k
      ∀z₁∈R₁.packet.window,∀z₂∈R₂.packet.window,
      ∀(L:StrongDual ℝ Model≃L[ℝ]StrongDual ℝ Model),‖L.symm.toContinuousLinearMap‖≤ inverseBound→
      ∀shift:StrongDual ℝ Model,∀c₁ c₂ ρ₀:ℝ,0<ρ₀→ρ₀≤|c₁|→ρ₀≤|c₂|→
        let raw₁:=frozen_mean_jet R₁.normal (A.frozen.mark,A.frozen.action) z₁
        let raw₂:=frozen_mean_jet R₂.normal (B₂.frozen.mark,B₂.frozen.action) z₂
        let idx:Idx:=⟨i₁,true,A.live.room,A.live.center⟩
        let rows : Fin n → Vg := fun l => rankQKernelGraph ((templ idx).nominatedShape A.live.center) raw₁.2.1 (rowBasis idx l)
        let α:=fun v:ℝ=>1+radius*(v+1/2)
        ((R₁.packet.sheetLaw j).prod (R₂.packet.sheetLaw k)).real {u |
          let u₁:=nativeRadialSourceSplit _ (A.take u.1).val
          let u₂:=nativeRadialSourceSplit _ (B₂.take u.2).val
          |(nativeRegisteredPencilMatrix j₀ (β idx) rows
            (shift+(α u₁.2*c₁) • A.live.directionAt (book:=book) raw₁ radius u₁.1+
              (α u₂.2*c₂) • L (B₂.live.directionAt (book:=book) raw₂ radius u₂.1))).det|≤gain*ρ₀^n*h^par.η} ≤
          fee*h^(exponent*par.η-2*(dᵥ:ℝ)*par.β) := by
  intro Idx templ
  have hcost := book.registered_mixed_sheet_cost windows haar compact rp spatial
  let ε := hcost.choose
  have hcost1 := hcost.choose_spec
  let m := hcost1.2.choose
  have hcost2 := hcost1.2.choose_spec
  let dᵥ := hcost2.choose
  have hcost3 := hcost2.choose_spec
  have hcost4 := hcost3.2.2
  let β := hcost4.2.choose
  have hcost5 := hcost4.2.choose_spec
  let basis := hcost5.choose
  have menu := hcost5.choose_spec
  refine ⟨ε, hcost1.1, m, dᵥ, hcost3.1, hcost3.2.1, hcost4.1, β, basis, ?_⟩
  intro inverseBound gain positive nonnegative
  have hmenu := menu inverseBound gain positive nonnegative
  refine ⟨hmenu.choose, hmenu.choose_spec.1, ?_⟩
  have prices := hmenu.choose_spec.2
  intro stage par h hp one small radius site i₁ i₂ xm₁ xm₂ R₁ R₂ tr₁ tr₂ j k A B₂
    z₁ h₁ z₂ h₂ L hL shift c₁ c₂ ρ₀ hρ ha hb raw₁ raw₂ idx rows α
  have fit₁:=A.reference z₁ h₁
  have fit₂:=B₂.reference z₂ h₂
  have paid:=prices i₁ i₂ true true A.live B₂.live L hL raw₁ raw₂ fit₁.1 fit₂.1
    fit₁.2.1 fit₂.2.1 stage par h hp one small shift c₁ c₂ ρ₀ hρ ha hb
  let K₁:=bodies i₁ (A.live.haarSheet (registry:=book)) (A.live.haarArity (registry:=book))
  let K₂:=bodies i₂ (B₂.live.haarSheet (registry:=book)) (B₂.live.haarArity (registry:=book))
  let μ₁:=laws i₁ (A.live.haarSheet (registry:=book)) (A.live.haarArity (registry:=book))
  let μ₂:=laws i₂ (B₂.live.haarSheet (registry:=book)) (B₂.live.haarArity (registry:=book))
  letI:μ₁.IsAddHaarMeasure:=haar _ _ _
  letI:μ₂.IsAddHaarMeasure:=haar _ _ _
  letI:(nativeRadialLaw μ₁).IsAddHaarMeasure:=nativeRadialLaw_haar μ₁
  letI:(nativeRadialLaw μ₂).IsAddHaarMeasure:=nativeRadialLaw_haar μ₂
  letI:IsFiniteMeasure (compactMaterialHaar (nativeRadialBody K₁) (nativeRadialLaw μ₁)):=
    (compactMaterialHaar_spec _ _ (nativeRadialBody_compact (compact _ _ _))).1
  letI:IsFiniteMeasure (compactMaterialHaar (nativeRadialBody K₂) (nativeRadialLaw μ₂)):=
    (compactMaterialHaar_spec _ _ (nativeRadialBody_compact (compact _ _ _))).1
  letI:(nativeRadialLaws (laws i₁) (R₁.packet.sheet j) (R₁.packet.arity j)).IsAddHaarMeasure:=R₁.haar j
  letI:(nativeRadialLaws (laws i₂) (R₂.packet.sheet k) (R₂.packet.arity k)).IsAddHaarMeasure:=R₂.haar k
  letI:IsFiniteMeasure (R₁.packet.sheetLaw j):=(compactMaterialHaar_spec _ _ (R₁.compact j)).1
  letI:IsFiniteMeasure (R₂.packet.sheetLaw k):=(compactMaterialHaar_spec _ _ (R₂.compact k)).1
  let bad:Set (nativeRadialBody K₁×nativeRadialBody K₂):={u |
    let u₁:=nativeRadialSourceSplit _ u.1.val
    let u₂:=nativeRadialSourceSplit _ u.2.val
    |(nativeRegisteredPencilMatrix j₀ (β idx) rows
      (shift+(α u₁.2*c₁) • A.live.directionAt (book:=book) raw₁ radius u₁.1+
        (α u₂.2*c₂) • L (B₂.live.directionAt (book:=book) raw₂ radius u₂.1))).det|≤gain*ρ₀^n*h^par.η}
  exact (measured_radial_pair_preimage A.take B₂.take A.law B₂.law bad).le.trans paid



section OriginalMomentWordPrices

open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 Metric MeasureTheory

variable {cbk:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb
    (fun _ _ k=>(volume:Measure (NativeMarkSource 96 k)))
    (fun _ _ k=>nativeSamplingUnitBall k) r}
    (bank:cbk.Anchors δ₁ δpos δsmall)
local notation "momentCore" idx:arg =>
  nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B q (fun a x=>(fields.2.1 a x).2) (chart idx) j₀ g (originalCutoffBody atlas chart idx)
local notation "ordinaryLaw" idx:arg => (fun (_:momentCore idx) k=>(volume:Measure (NativeMarkSource 96 k)))
local notation "ordinaryBody" idx:arg => (fun (_:momentCore idx) k=>nativeSamplingUnitBall k)

/-- Both surviving letters are read on the full, independent site moment laws. Their
integer coefficients retain the ratio of the two actual band wavelengths. -/
theorem OriginalTerminalTemplates.Anchors.registered_moment_word_cost
    (windows:∀i side room,(cbk.template i side room).QuadraticWindows)
    (rp:0<r) (spatial:2≤n) :
    let Idx:=Σi:«ι»,Σside:Bool,Σroom:cbk.rooms i side,(cbk.template i side room).centers
    let templ:=fun u:Idx=>cbk.template u.1 u.2.1 u.2.2.1
    ∃ ε₀:ℝ,0<ε₀ ∧ ∃m dᵥ:ℕ,0<m ∧ 0<dᵥ ∧
    let exponent:=min (1/(2*(m:ℝ))) (1/(4*(n:ℝ)))
    0<exponent ∧ ∃β:Idx→Basis (Fin n) ℝ (StrongDual ℝ Model),
      ∃rowBasis:(u:Idx)→Basis (Fin n) ℝ ((templ u).nominatedShape u.2.2.2).ker,
      ∀inverseBound gain:ℝ,0≤ inverseBound→0≤gain→∃ fee>(0:ℝ),
      ∀stage:ℕ,∀par:PhysicalFeedbackParameters n stage,∀h:ℝ,0<h→h≤1→h^(par.η/2)<ε₀→
      let radius:=r*h^par.β
      ∀{site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {i₁ i₂:«ι»} {xm₁ xm₂:M}
        (R₁:OriginalSpatialSiteRoom (h:=qFrame) site i₁ j₀ met (nativeRadialLaws (ordinaryLaw i₁))
          (nativeRadialBodies (ordinaryBody i₁)) radius xm₁)
        (R₂:OriginalSpatialSiteRoom (h:=qFrame) site i₂ j₀ met (nativeRadialLaws (ordinaryLaw i₂))
          (nativeRadialBodies (ordinaryBody i₂)) radius xm₂)
        (tr₁:OriginalRadialRoomTrace (δ₁:=δ₁) bank R₁ true)
        (tr₂:OriginalRadialRoomTrace (δ₁:=δ₁) bank R₂ true) (j:Fin R₁.packet.count) (k:Fin R₂.packet.count),
      let A:=tr₁.registered_sheet (anchors:=bank) j
      let B₂:=tr₂.registered_sheet (anchors:=bank) k
      ∀z₁∈R₁.packet.window,∀z₂∈R₂.packet.window,
      ∀(L:StrongDual ℝ Model≃L[ℝ]StrongDual ℝ Model),‖L.symm.toContinuousLinearMap‖≤ inverseBound→
      ∀(arity₁:Fin R₁.packet.count→ℕ) (arity₂:Fin R₂.packet.count→ℕ)
        (shape₁:R₁.packet.arity=fun j=>arity₁ j+1) (shape₂:R₂.packet.arity=fun j=>arity₂ j+1),
      ∀{Key:Type*} [DecidableEq Key] (word:Key→₀ℤ) (fine:Key→Bool),
        (∑l∈word.support,|(word l:ℝ)|)≤4 → ∀a∈word.support,∀b∈word.support,a≠b →
        let fast:=decide (∃l∈word.support,fine l=true)
        let wave:=fun t:Bool=>if t then h^(blockExponent stage+2*par.β) else h^(blockExponent stage)
        let coeff:=fun l=>(word l:ℝ)*(wave fast/wave (fine l))
        let raw₁:=frozen_mean_jet R₁.normal (A.frozen.mark,A.frozen.action) z₁
        let raw₂:=frozen_mean_jet R₂.normal (B₂.frozen.mark,B₂.frozen.action) z₂
        let idx:Idx:=⟨i₁,true,A.live.room,A.live.center⟩
        let rows : Fin n → Vg := fun l => rankQKernelGraph ((templ idx).nominatedShape A.live.center) raw₁.2.1 (rowBasis idx l)
        let angle₁:=radialMomentCommonRead R₁.packet.sheet R₁.packet.arity arity₁ shape₁
        let angle₂:=radialMomentCommonRead R₂.packet.sheet R₂.packet.arity arity₂ shape₂
        let f₁:=fun θ:radialMomentBody arity₁=>
          let u:=nativeRadialSourceSplit _ (A.take (R₁.packet.key j (angle₁ θ))).val
          (1+radius*(u.2+1/2)) • A.live.directionAt (book:=cbk) raw₁ radius u.1
        let f₂:=fun θ:radialMomentBody arity₂=>
          let u:=nativeRadialSourceSplit _ (B₂.take (R₂.packet.key k (angle₂ θ))).val
          (1+radius*(u.2+1/2)) • L (B₂.live.directionAt (book:=cbk) raw₂ radius u.1)
        ∀shift:StrongDual ℝ Model,
          ((radialMomentHaar arity₁).prod (radialMomentHaar arity₂)).real
            {x | |(nativeRegisteredPencilMatrix j₀ (β idx) rows
              (shift+coeff a • f₁ x.1+coeff b • f₂ x.2)).det|≤gain*h^par.detLoss} ≤
            ((radialOtherSheetMass arity₁ j).toReal*(radialOtherSheetMass arity₂ k).toReal)*
              (fee*h^(exponent*par.η-2*(dᵥ:ℝ)*par.β)) := by
  intro Idx templ
  have hcost :=
    OriginalTerminalTemplates.registered_room_pair_cost (book:=cbk) (anchors:=bank)
      windows (fun _ _ _=>inferInstance) (fun _ _ _=>nativeSamplingUnitBall_compact _) rp spatial
  let ε₀ := hcost.choose
  have hcost1 := hcost.choose_spec
  let m₀ := hcost1.2.choose
  have hcost2 := hcost1.2.choose_spec
  let d₀ := hcost2.choose
  have hcost3 := hcost2.choose_spec
  have hcost4 := hcost3.2.2
  let β₀ := hcost4.2.choose
  have hcost5 := hcost4.2.choose_spec
  let basis := hcost5.choose
  have menu := hcost5.choose_spec
  refine ⟨ε₀, hcost1.1, m₀, d₀, hcost3.1, hcost3.2.1, hcost4.1, β₀, basis, ?_⟩
  intro inverseBound gain nonneg gainNonnegative
  have hmenu := menu inverseBound gain nonneg gainNonnegative
  refine ⟨hmenu.choose, hmenu.choose_spec.1, ?_⟩
  have applyPrice := hmenu.choose_spec.2
  intro stage par h hp one thin radius site i₁ i₂ xm₁ xm₂ R₁ R₂ tr₁ tr₂ j k A B₂
    z₁ h₁ z₂ h₂ L hL arity₁ arity₂ shape₁ shape₂ Key inst word fine mass a ha b hb _different
    fast wave coeff raw₁ raw₂ idx rows angle₁ angle₂ f₁ f₂ shift
  let ρ₀:=h^(2*par.β)
  have magnitudes:=quartic_fastest_coefficients (e:=blockExponent stage) word fine hp one par.beta_pos.le mass
  have paid:=applyPrice stage par h hp one thin R₁ R₂ tr₁ tr₂ j k z₁ h₁ z₂ h₂ L hL
    shift (coeff a) (coeff b) ρ₀ (Real.rpow_pos_of_pos hp _) (magnitudes a ha).1 (magnitudes b hb).1
  let event:Set ((nativeRadialBodies (ordinaryBody i₁) (R₁.packet.sheet j) (R₁.packet.arity j))×
      (nativeRadialBodies (ordinaryBody i₂) (R₂.packet.sheet k) (R₂.packet.arity k))):={u |
    let u₁:=nativeRadialSourceSplit _ (A.take u.1).val
    let u₂:=nativeRadialSourceSplit _ (B₂.take u.2).val
    |(nativeRegisteredPencilMatrix j₀ (β₀ idx) rows
      (shift+((1+radius*(u₁.2+1/2))*coeff a) • A.live.directionAt (book:=cbk) raw₁ radius u₁.1+
        ((1+radius*(u₂.2+1/2))*coeff b) • L (B₂.live.directionAt (book:=cbk) raw₂ radius u₂.1))).det|≤
      gain*ρ₀^n*h^par.η}
  have proj:=material_radial_moment_pair_price R₁.packet.sheet R₂.packet.sheet
    R₁.packet.arity arity₁ R₂.packet.arity arity₂ shape₁ shape₂ j k event
  have power:gain*ρ₀^n*h^par.η=gain*h^par.detLoss:=by
    dsimp only [ρ₀,PhysicalFeedbackParameters.detLoss]
    rw [←Real.rpow_mul_natCast hp.le,mul_assoc,←Real.rpow_add hp]
    congr 2 <;> ring
  let key₁:=R₁.packet.key j ∘ angle₁
  let key₂:=R₂.packet.key k ∘ angle₂
  have same:{x:radialMomentBody arity₁×radialMomentBody arity₂ |
      |(nativeRegisteredPencilMatrix j₀ (β₀ idx) rows
        (shift+coeff a • f₁ x.1+coeff b • f₂ x.2)).det|≤gain*h^par.detLoss}=
      Prod.map key₁ key₂ ⁻¹' event:=by
    ext x
    simp only [event,Set.mem_preimage,Set.mem_setOf_eq,Prod.map_apply,f₁,f₂,smul_smul,
      mul_comm (coeff a),mul_comm (coeff b),power,key₁,key₂,Function.comp_apply]
  rw [same]
  exact proj.trans (mul_le_mul_of_nonneg_left paid
    (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))



end OriginalMomentWordPrices

end FirstReachedDensity

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
