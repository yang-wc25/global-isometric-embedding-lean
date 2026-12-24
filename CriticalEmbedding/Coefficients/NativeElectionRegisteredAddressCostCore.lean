import CriticalEmbedding.Coefficients.NativeElectionRegisteredAddressCore

/-!
# Decoupled Registered Address Pair Cost Core (`NativeElectionRegisteredAddressCostCore`)

Zero-`HessianTransport`, zero-`QuadraticInventory`, zero-`Fintype Idx` core proof of
`OriginalTerminalTemplates.registered_mixed_sheet_cost_of_inventories`:
- Replaces the 2D `Fintype (Idx × Idx)` / `Sigma.instFintype` sum with direct 1D
  `Finset.attach` bounds (`exists_finset_upper`) plus the uniform radial-power bound
  `(r ^ dim)⁻¹ ≤ max 1 ((r ^ dᵥ)⁻¹)` (`inv_pow_le_max_one`).
- Imports only verified `NativeElectionRegisteredAddressCore` (`51585199910`).
-/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option maxHeartbeats 1200000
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

section RegisteredAddressPairs

open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01

local notation "RegisteredOutput" => CriticalEmbedding.E qFrame
local notation "RegisteredJet" => ((HeldChartMark Model (n/20)×Vg)×(RegisteredOutput→L[ℝ]RegisteredOutput))×
  ((Vg→L[ℝ]RegisteredOutput)×(Model→L[ℝ]Vg→L[ℝ]RegisteredOutput))

private theorem exists_finset_upper {α : Type*} (s : Finset α) (f : s → ℝ)
    (hf : ∀ x : s, 0 ≤ f x) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : s, f x ≤ B :=
  ⟨∑ x ∈ s.attach, f x,
   Finset.sum_nonneg fun x _ => hf x,
   fun x => Finset.single_le_sum (fun y _ => hf y) (Finset.mem_attach s x)⟩

private theorem inv_pow_le_max_one {r₀ : ℝ} {k d₀ : ℕ} (hr : 0 < r₀) (hk : k ≤ d₀) :
    (r₀ ^ k)⁻¹ ≤ max 1 ((r₀ ^ d₀)⁻¹) := by
  rcases le_or_gt 1 r₀ with h1 | h1
  · exact (inv_le_one_of_one_le₀ (one_le_pow₀ h1)).trans (le_max_left _ _)
  · exact (inv_anti₀ (pow_pos hr d₀) (pow_le_pow_of_le_one hr.le h1.le hk)).trans (le_max_right _ _)

private theorem pair_ennreal_toReal_bound
    {m₀ n₀ dim dv : ℕ} (hm : 0 < m₀) (hn : 0 < n₀) (hdim : dim ≤ dv) (hd : 0 < dv)
    {h₀ r₀ β₀ η₀ C₀ factor₀ c₀ fee₀ : ℝ}
    (hp : 0 < h₀) (hone : h₀ ≤ 1) (hrp : 0 < r₀) (hβ : 0 ≤ β₀) (hη : 0 ≤ η₀)
    (hC : 0 ≤ C₀) (hfac : 0 ≤ factor₀) (hc₁ : c₀ ≤ 1 / (2 * (m₀ : ℝ))) (hc₂ : c₀ ≤ 1 / (4 * (n₀ : ℝ)))
    {ev m₁ m₂ : ENNReal} (hm₁ : m₁ ≠ ⊤) (hm₂ : m₂ ≠ ⊤)
    (hraw : ev ≤ m₁ * (ENNReal.ofReal (((r₀ * h₀ ^ β₀) ^ dim)⁻¹) *
        ENNReal.ofReal (C₀ * (h₀ ^ (η₀ / 2)) ^ ((m₀ : ℝ)⁻¹))) +
      (m₁ * m₂) * ENNReal.ofReal ((r₀ * h₀ ^ β₀)⁻¹ ^ 2 * factor₀ * h₀ ^ (η₀ / (4 * (n₀ : ℝ)))))
    (hmajor : (r₀ ^ dim)⁻¹ * (m₁.toReal * C₀) + r₀⁻¹ ^ 2 * (m₁.toReal * m₂.toReal * factor₀) ≤ fee₀) :
    ev.toReal ≤ fee₀ * h₀ ^ (c₀ * η₀ - 2 * (dv : ℝ) * β₀) := by
  have hpos : 0 < r₀ * h₀ ^ β₀ := mul_pos hrp (Real.rpow_pos_of_pos hp _)
  have hA : 0 ≤ m₁.toReal * C₀ := mul_nonneg ENNReal.toReal_nonneg hC
  have hB : 0 ≤ m₁.toReal * m₂.toReal * factor₀ :=
    mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hfac
  have hfin₁ : m₁ * (ENNReal.ofReal (((r₀ * h₀ ^ β₀) ^ dim)⁻¹) *
      ENNReal.ofReal (C₀ * (h₀ ^ (η₀ / 2)) ^ ((m₀ : ℝ)⁻¹))) ≠ ⊤ :=
    ENNReal.mul_ne_top hm₁ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  have hfin₂ : (m₁ * m₂) * ENNReal.ofReal ((r₀ * h₀ ^ β₀)⁻¹ ^ 2 * factor₀ * h₀ ^ (η₀ / (4 * (n₀ : ℝ)))) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hm₁ hm₂) ENNReal.ofReal_ne_top
  have hred := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin₁, hfin₂⟩) hraw
  rw [ENNReal.toReal_add hfin₁ hfin₂, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hpos.le _)),
    ENNReal.toReal_ofReal (mul_nonneg hC (Real.rpow_nonneg (Real.rpow_nonneg hp.le _) _)),
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (sq_nonneg _) hfac) (Real.rpow_nonneg hp.le _))] at hred
  have hana := mixed_radial_sublevel_power hm hn hdim hd hp hone hrp hβ hη hA hB hc₁ hc₂
  have hlhs :
      m₁.toReal * (((r₀ * h₀ ^ β₀) ^ dim)⁻¹ * (C₀ * (h₀ ^ (η₀ / 2)) ^ ((m₀ : ℝ)⁻¹))) +
        m₁.toReal * m₂.toReal * ((r₀ * h₀ ^ β₀)⁻¹ ^ 2 * factor₀ * h₀ ^ (η₀ / (4 * (n₀ : ℝ)))) =
      ((r₀ * h₀ ^ β₀) ^ dim)⁻¹ * (m₁.toReal * C₀) * (h₀ ^ (η₀ / 2)) ^ ((m₀ : ℝ)⁻¹) +
        (r₀ * h₀ ^ β₀)⁻¹ ^ 2 * (m₁.toReal * m₂.toReal * factor₀) * h₀ ^ (η₀ / (4 * (n₀ : ℝ))) := by ring
  exact hred.trans ((hlhs.le.trans hana).trans
    (mul_le_mul_of_nonneg_right hmajor (Real.rpow_nonneg hp.le _)))

/-- Decoupled core of `OriginalTerminalTemplates.registered_mixed_sheet_cost`:
given the quadratic sublevel inventory and Hessian transport floor at `inverseBound`,
produces the uniform positive fee without any `Fintype Idx` or `Idx × Idx` summation. -/
theorem OriginalTerminalTemplates.registered_mixed_sheet_cost_of_inventories
    (haar:∀i k l,(laws i k l).IsAddHaarMeasure) (compact:∀i k l,IsCompact (bodies i k l))
    (rp:0<r) (spatial:2≤n)
    {C ε₀:ℝ} {m dᵥ:ℕ} (hC:0<C) (hm:0<m) (hd:0<dᵥ)
    (qbound:∀i side room,∀k:(book.template i side room).centers,
      finrank ℝ (NativeMarkSource 96 ((book.template i side room).cell k).d)+1≤dᵥ ∧
      (book.template i side room).QuadraticCellPrice k C ε₀ m)
    (β:(Σi:«ι»,Σside:Bool,Σroom:book.rooms i side,(book.template i side room).centers)→
      Basis (Fin n) ℝ (StrongDual ℝ Model))
    (rowBasis:(u:Σi:«ι»,Σside:Bool,Σroom:book.rooms i side,(book.template i side room).centers)→
      Basis (Fin n) ℝ ((book.template u.1 u.2.1 u.2.2.1).nominatedShape u.2.2.2).ker)
    (inverseBound gain:ℝ) (hGain:0≤gain)
    {κ:ℝ} (hκ:0<κ)
    (pairs:∀(i₁ i₂:«ι») (s₁ s₂:Bool) (r₁:book.rooms i₁ s₁) (r₂:book.rooms i₂ s₂)
      (c₁:(book.template i₁ s₁ r₁).centers) (c₂:(book.template i₂ s₂ r₂).centers)
      (L:StrongDual ℝ Model≃L[ℝ]StrongDual ℝ Model),
      ‖L.symm.toContinuousLinearMap‖≤inverseBound →
      (book.template i₁ s₁ r₁).RegisteredHessianPrice c₁
        (β ⟨i₁,s₁,r₁,c₁⟩) (rowBasis ⟨i₁,s₁,r₁,c₁⟩)
        (((book.template i₂ s₂ r₂).source c₂.val).chart.trans L) κ) :
    let Idx:=Σi:«ι»,Σside:Bool,Σroom:book.rooms i side,(book.template i side room).centers
    let templ:=fun u:Idx=>book.template u.1 u.2.1 u.2.2.1
    let exponent:=min (1/(2*(m:ℝ))) (1/(4*(n:ℝ)))
    ∃ fee>(0:ℝ),
    ∀(i₁ i₂:«ι») (s₁ s₂:Bool) (a:book.Address i₁ s₁) (b:book.Address i₂ s₂)
      (L:StrongDual ℝ Model≃L[ℝ]StrongDual ℝ Model),‖L.symm.toContinuousLinearMap‖≤ inverseBound→
    ∀(jet₁ jet₂:RegisteredJet),Surjective jet₁.2.1→Surjective jet₂.2.1→
      _root_.Dist.dist jet₁ ((a.mark,a.action),a.nominalJetPair book)<r →
      _root_.Dist.dist jet₂ ((b.mark,b.action),b.nominalJetPair book)<r →
    ∀stage:ℕ,∀par:PhysicalFeedbackParameters n stage,∀h:ℝ,0<h→h≤1→h^(par.η/2)<ε₀→
    ∀shift:StrongDual ℝ Model,∀c₁ c₂ ρ₀:ℝ,0<ρ₀→ρ₀≤|c₁|→ρ₀≤|c₂|→
      let idx:Idx:=⟨i₁,s₁,a.room,a.center⟩
      let rows : Fin n → Vg := fun l => rankQKernelGraph ((templ idx).nominatedShape a.center) jet₁.2.1 (rowBasis idx l)
      let K:=bodies i₁ (a.haarSheet (registry:=book)) (a.haarArity (registry:=book))
      let L₂:=bodies i₂ (b.haarSheet (registry:=book)) (b.haarArity (registry:=book))
      let μ:=laws i₁ (a.haarSheet (registry:=book)) (a.haarArity (registry:=book))
      let ν:=laws i₂ (b.haarSheet (registry:=book)) (b.haarArity (registry:=book))
      let law₁:=compactMaterialHaar (nativeRadialBody K) (nativeRadialLaw μ)
      let law₂:=compactMaterialHaar (nativeRadialBody L₂) (nativeRadialLaw ν)
      let radius:=r*h^par.β
      let α:=fun t:ℝ=>1+radius*(t+1/2)
      (law₁.prod law₂).real {z:nativeRadialBody K×nativeRadialBody L₂ |
        let x:=nativeRadialSourceSplit _ z.1.val
        let y:=nativeRadialSourceSplit _ z.2.val
        |(nativeRegisteredPencilMatrix j₀ (β idx) rows
          (shift+(α x.2*c₁) • a.directionAt (book:=book) jet₁ radius x.1+
           (α y.2*c₂) • L (b.directionAt (book:=book) jet₂ radius y.1))).det|≤gain*ρ₀^n*h^par.η} ≤
        fee*h^(exponent*par.η-2*(dᵥ:ℝ)*par.β) := by
  intro Idx templ exponent
  have hn : 0 < n := by omega
  let massAt (i : «ι») (s : Bool) (room : book.rooms i s)
      (c : (book.template i s room).centers) : ℝ :=
    (laws i ⟨c.val.val.1, room.val.subset c.val.property.1⟩
      ((book.template i s room).cell c).d
      (bodies i ⟨c.val.val.1, room.val.subset c.val.property.1⟩
        ((book.template i s room).cell c).d)).toReal
  have massNN (i : «ι») (s : Bool) (room : book.rooms i s)
      (c : (book.template i s room).centers) : 0 ≤ massAt i s room c :=
    ENNReal.toReal_nonneg
  have hRoom (i : «ι») (s : Bool) (room : book.rooms i s) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ c : (book.template i s room).centers, massAt i s room c ≤ B :=
    exists_finset_upper ((book.template i s room).centers) (massAt i s room) (massNN i s room)
  choose B_room hB_room_nn hB_room using hRoom
  have hSide (i : «ι») (s : Bool) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ room : book.rooms i s, B_room i s room ≤ B :=
    exists_finset_upper (book.rooms i s) (B_room i s) (hB_room_nn i s)
  choose B_side hB_side_nn hB_side using hSide
  let B_chart (i : «ι») : ℝ := max (B_side i false) (B_side i true)
  have hB_chart_nn (i : «ι») : 0 ≤ B_chart i := le_trans (hB_side_nn i false) (le_max_left _ _)
  let M : ℝ := ∑ i : «ι», B_chart i
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun i _ => hB_chart_nn i
  have hM (i : «ι») (s : Bool) (room : book.rooms i s)
      (c : (book.template i s room).centers) : massAt i s room c ≤ M := by
    have h1 : massAt i s room c ≤ B_room i s room := hB_room i s room c
    have h2 : B_room i s room ≤ B_side i s := hB_side i s room
    have h3 : B_side i s ≤ B_chart i := by
      cases s
      · exact le_max_left _ _
      · exact le_max_right _ _
    have h4 : B_chart i ≤ M := Finset.single_le_sum (fun j _ => hB_chart_nn j) (Finset.mem_univ i)
    exact ((h1.trans h2).trans h3).trans h4
  let D : ℝ := max 1 ((r ^ dᵥ)⁻¹)
  have hD_nn : 0 ≤ D := le_trans zero_le_one (le_max_left _ _)
  let rem := CriticalEmbedding.NewBatch07.Sublevel.bivariateCoefficientLengthConstant n (1 + r) (1 + r)
  let factor := (rem * gain / κ) ^ (((2 * n : ℕ) : ℝ)⁻¹)
  have remPos : 0 < rem := CriticalEmbedding.NewBatch07.Sublevel.bivariateCoefficientLengthConstant_pos n
    (by linarith only [rp]) (by linarith only [rp])
  have factorNN : 0 ≤ factor := Real.rpow_nonneg (div_nonneg (mul_nonneg remPos.le hGain) hκ.le) _
  let fee : ℝ := 1 + D * (M * C) + r⁻¹ ^ 2 * (M * M * factor)
  have hfee : 0 < fee :=
    add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hD_nn (mul_nonneg hM_nn hC.le)))
      (mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hM_nn hM_nn) factorNN))
  refine ⟨fee, hfee, ?_⟩
  intro i₁ i₂ s₁ s₂ a b L hL jet₁ jet₂ sur₁ sur₂ close₁ close₂ stage par h hp one tested
    shift c₁ c₂ ρ₀ hρ ha hb idx rows K L₂ μ ν law₁ law₂ radius α
  letI : μ.IsAddHaarMeasure := haar _ _ _
  letI : ν.IsAddHaarMeasure := haar _ _ _
  have mf : μ K ≠ ⊤ := (show IsCompact K from compact _ _ _).measure_lt_top.ne
  have nf : ν L₂ ≠ ⊤ := (show IsCompact L₂ from compact _ _ _).measure_lt_top.ne
  have pos : 0 < radius := mul_pos rp (Real.rpow_pos_of_pos hp _)
  have small : radius ≤ r := mul_le_of_le_one_right rp.le (Real.rpow_le_one hp.le one par.beta_pos.le)
  have quad := qbound i₂ s₂ b.room b.center
  have dimBound : finrank ℝ (NativeMarkSource 96 (b.haarArity (registry := book))) ≤ dᵥ := by
    have hdim := quad.1
    change finrank ℝ (NativeMarkSource 96 (b.haarArity (registry := book))) + 1 ≤ dᵥ at hdim
    omega
  have raw := book.addressed_radial_pair_price a b jet₁ jet₂ sur₁ sur₂ close₁ close₂
    (β idx) (rowBasis idx) L hκ (pairs i₁ i₂ s₁ s₂ a.room b.room a.center b.center L hL)
    quad.2 haar compact spatial shift c₁ c₂ hp hρ pos small hGain ha hb tested
  have hμ : (μ K).toReal ≤ M := hM i₁ s₁ a.room a.center
  have hν : (ν L₂).toReal ≤ M := hM i₂ s₂ b.room b.center
  have hrad : (r ^ finrank ℝ (NativeMarkSource 96 (b.haarArity (registry := book))))⁻¹ ≤ D :=
    inv_pow_le_max_one rp dimBound
  have hterm1 : (r ^ finrank ℝ (NativeMarkSource 96 (b.haarArity (registry := book))))⁻¹ * ((μ K).toReal * C) ≤
      D * (M * C) :=
    mul_le_mul hrad (mul_le_mul_of_nonneg_right hμ hC.le)
      (mul_nonneg ENNReal.toReal_nonneg hC.le) hD_nn
  have hterm2 : r⁻¹ ^ 2 * ((μ K).toReal * (ν L₂).toReal * factor) ≤
      r⁻¹ ^ 2 * (M * M * factor) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right
        (mul_le_mul hμ hν ENNReal.toReal_nonneg hM_nn) factorNN)
      (sq_nonneg _)
  have hmajor : (r ^ finrank ℝ (NativeMarkSource 96 (b.haarArity (registry := book))))⁻¹ * ((μ K).toReal * C) +
      r⁻¹ ^ 2 * ((μ K).toReal * (ν L₂).toReal * factor) ≤ fee :=
    (add_le_add hterm1 hterm2).trans (by
      show D * (M * C) + r⁻¹ ^ 2 * (M * M * factor) ≤ 1 + D * (M * C) + r⁻¹ ^ 2 * (M * M * factor)
      exact add_le_add_right (le_add_of_nonneg_left zero_le_one) _)
  exact pair_ennreal_toReal_bound hm hn dimBound hd hp one rp par.beta_pos.le par.eta_pos.le
    hC.le factorNN (min_le_left _ _) (min_le_right _ _) mf nf raw hmajor

end RegisteredAddressPairs

end FirstReachedDensity

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
