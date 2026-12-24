import CriticalEmbedding.Coefficients.NativeMeasuredNormalCover
import CriticalEmbedding.Coefficients.NativeMeasuredHaarCoordinates

/-! Common tests for the signed columns and their angular derivatives. -/

noncomputable section

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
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
open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.InvoicePrimitives CriticalEmbedding.Reference Incidence.ActualCopies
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

private theorem clm_norm_sub_le_of_dist_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x y : E →L[ℝ] F} {a : ℝ} (hxy : _root_.Dist.dist x y ≤ a) :
    ‖x - y‖ ≤ a := by
  have hd : _root_.Dist.dist x y = ‖x - y‖ := dist_eq_norm x y
  exact hd.symm ▸ hxy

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

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ, CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse + 1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse + 1) * colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) : M → Type _))

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7 ≤ n)
  (height : M → CriticalEmbedding.E ((n - 2) * (n - 1) / 2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → ReferenceAmbient n) (χ : RetainedSite n («D».beforePulse + 1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

variable (hh : ContMDiff 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, CriticalEmbedding.E ((n - 2) * (n - 1) / 2)) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M × ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
  (u : M → ReferenceAmbient n)

variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}
variable (place : OriginalGraphAt g₀ g h₇ height s dist cb db lim f
  ((electedInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields (fun _ _ => 1) ratios rp rt strength).family (n := n) A)
  A price η u)

variable (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale)
  (pulseWidth : Installation.FiniteInstallationFamily.Scale)
variable (doors : ∀ j ≤ «D».beforePulse, ProjectionDoor (n := n)
  (realize (n := n) (innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight)
    (actualGraphColumns (innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight) f u (inventoryHeight «D» height) s
      place.immersive place.door weak (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x))
    (referenceGraph u (inventoryHeight «D» height) s) width
    (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp) j).F
  (realize (n := n) (innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight)
    (actualGraphColumns (innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight) f u (inventoryHeight «D» height) s
      place.immersive place.door weak (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x))
    (referenceGraph u (inventoryHeight «D» height) s) width
    (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp) (j + 1)).F)

variable (rawSmooth : ∀ i, ContMDiff 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, ℝ) ∞ (raw i))
  (core : RetainedSite n («D».beforePulse + 1) → Set M)
  (copies : ClosedCopyPrograms «D».name core d ds)
  (terminalWidth : Installation.FiniteInstallationFamily.Scale)

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
variable {atlas}
variable (U : PrefixChartCollars atlas «D».beforePulse)
variable (J : ℕ) (charge fund cap τ : ℝ)

private local instance normalComplete (x : M) : CompleteSpace (normalSpace (I := 𝓘(ℝ, CriticalEmbedding.E n)) f x) :=
  FiniteDimensional.complete ℝ _

variable {qFrame : ℕ} (names : Fin qFrame ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n)))
  (rooms : FundedPolarChartCover atlas U (referencePolarPatch f))
  (seeds : OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
    place.smooth hh place.immersive place.door rooms names)
variable {names}

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Nrm" => normalSpace (I := IM) f
local notation "Parameter" => (Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] Amb)) → ℝ)
local notation "orderₚ" => (materialPulseInterval 4).2.1.le
local notation "radius₁" => (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ))
local notation "innerData" => innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight
local notation "member₄" => (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x)
local notation "physicalHeight" => inventoryHeight «D» height
local notation "bCount" => «D».beforePulse
local notation "Target" => CriticalEmbedding.E (criticalDim n)

section OriginalFrozenTarget

section OriginalReferenceSampling

open Module CriticalEmbedding.NewBatch06 CriticalEmbedding.SignedPencils.P04 MeasureTheory.Measure
open scoped Matrix.Norms.Elementwise ENNReal

local notation "ObsRaw" => (CriticalEmbedding.E («D».beforePulse+1) × Amb)
local notation "ObsOut" => CriticalEmbedding.E qFrame

local notation "angleMark" e:arg x:arg => centeredMaterialAngle (masterSlowMap (fundedTorusAxis n) raw) (e:ℝ) x
local notation "realPhase" x:arg => (pulseWidth:ℝ)⁻¹*Recipe.pulsePhase innerData x
local notation "terminalMark" c:arg e:arg x:arg => ((extChartAt IM c) x,angleMark e x,nominalPulseRepresentative (realPhase x))
local notation "actualAngularKernel" e:arg x:arg =>
  materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f:=f) radius₁ B (materialRawDecode q)
    (x,physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) e x,
      incomingPulseMark innerData (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
        (referenceGraph u physicalHeight s)
        (realize (n:=n) innerData (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
          (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) bCount)
        (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
          place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1)
        (realize_carries innerData (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
          (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp)
          (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
            place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1) doors bCount) pulseWidth x)

section MeasuredNormalMean

open _root_.CriticalEmbedding.Endpoint

section FundedMeanColumns

open _root_.CriticalEmbedding.Endpoint GaussianPrimary GlobalEmbedding.Offline GlobalEmbedding.Upgrade Correction.Phase1
open scoped NNReal ENNReal

variable {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
  (j₀ : Vg ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)) (met : Vg ≃L[ℝ] StrongDual ℝ Vg) (eb : Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (chart : «ι»→M) (i : «ι»)
  {Fₙ : M → CriticalEmbedding.E (criticalDim n)} {eₙ : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {scaleₙ : ℝ}
  (N : NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ)
local notation "pencilShellAt" idx:arg =>
  nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q
    (fun h x => (fields.2.1 h x).2) (chart idx) j₀ g (originalCutoffBody atlas chart idx)
local notation "pencilShell" => pencilShellAt i

variable (laws : (i : «ι») → (nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q (fun h x => (fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)) → ∀ k,Measure (NativeMarkSource 96 k))
  (bodies : (i : «ι») → (nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q (fun h x => (fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)) → ∀ k,Set (NativeMarkSource 96 k))

section IndexedHaarPrices

variable {j₀ basis₀ met eb chart i laws bodies N} {r:ℝ}
  (book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies r)

local notation "pShape" h₀:arg => nominalPacketShape basis₀ «D» raw z m ρ sf θ d ds ε δ C code
  weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart h₀) j₀
local notation "pJet" h₀:arg => nominalPacketDerivative basis₀ «D» raw z m ρ sf θ d ds ε δ C code
  weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart h₀) j₀
local notation "value₁" h₀:arg => (fun p : HeldChartMark Model (n/20) × Vg => pShape h₀ (Prod.fst p))
local notation "jet₁" h₀:arg => (fun p : HeldChartMark Model (n/20) × Vg => pJet h₀ (Prod.fst p))


/-- Uniform signed margin for a full physical Haar column in its
perturbation tube, for the actual rectangular frame and stress. -/
def OriginalTerminalTemplates.JointHaarFloor (δ₁ strength₁ upper margin:ℝ) : Prop :=
  ∀ i side (a:book.Address i side),∀ (row:Vg→L[ℝ]ObsOut) (jet:Model→L[ℝ]Vg→L[ℝ]ObsOut),
    _root_.Dist.dist (row,jet) (a.nominalJetPair book)≤δ₁ →
    ∀ frame:ObsOut→L[ℝ]Target,‖frame‖≤upper →
      (∀ u:ObsOut,strength₁⁻¹*‖u‖≤‖frame u‖) → ∀ v:Vg,‖v-a.mark.2‖≤r →
        margin≤(if side then (1:ℝ) else -1)*(a.jointColumn (registry:=book))
          (((a.mark,a.action),(row,jet)),frame) v

def OriginalTerminalTemplates.WholeHaarFloor (δ₁ strength₁ upper margin:ℝ) : Prop :=
  ∀ i side (a:book.Address i side),∀ stem:(HeldChartMark Model (n/20) × Vg) × (ObsOut→L[ℝ]ObsOut),
    _root_.Dist.dist stem (a.mark,a.action)≤δ₁ → ∀ (row:Vg→L[ℝ]ObsOut) (jet:Model→L[ℝ]Vg→L[ℝ]ObsOut),
    _root_.Dist.dist (row,jet) (a.nominalJetPair book)≤δ₁ →
    ∀ frame:ObsOut→L[ℝ]Target,‖frame‖≤upper →
      (∀ u:ObsOut,strength₁⁻¹*‖u‖≤‖frame u‖) → ∀ v:Vg,‖v-a.mark.2‖≤r →
        margin≤(if side then (1:ℝ) else -1)*(a.jointColumn (registry:=book))
          ((stem,(row,jet)),frame) v

/-- Relative norm of a positive frozen-sheet column at the same physical
stress that selects the sheet. The frame may be arbitrarily ill-conditioned. -/
def OriginalTerminalTemplates.PositiveColumnRatio (δ₁ upper V:ℝ) : Prop :=
  ∀ i (a:book.Address i true),∀ stem:(HeldChartMark Model (n/20) × Vg) × (ObsOut→L[ℝ]ObsOut),
    _root_.Dist.dist stem (a.mark,a.action)≤δ₁ → ∀ (row:Vg→L[ℝ]ObsOut) (jet:Model→L[ℝ]Vg→L[ℝ]ObsOut),
    _root_.Dist.dist (row,jet) (a.nominalJetPair book)≤δ₁ → Surjective row →
    ∀ frame:ObsOut→L[ℝ]Target,‖frame‖≤upper → ∀ v:Vg,‖v-a.mark.2‖≤r →
      let col:=(a.jointColumn (registry:=book)) ((stem,(row,jet)),frame)
      ‖col‖≤V*(col v)

local notation "HaarStem" => (HeldChartMark Model (n/20) × Vg) × (ObsOut→L[ℝ]ObsOut)
local notation "HaarParameter" => (HaarStem × ((Vg→L[ℝ]ObsOut) ×
  (Model→L[ℝ]Vg→L[ℝ]ObsOut))) × (ObsOut→L[ℝ]Target)

/-- A statement on the full tube can be restricted after the reader price
is selected, before making the one finite choice of anchors. -/
def OriginalTerminalTemplates.WholeColumnTest (δ₁ upper:ℝ)
    (test:∀ (i:«ι») (side:Bool),book.Address i side→HaarParameter→Prop) : Prop :=
  ∀ i side (a:book.Address i side),∀ stem:HaarStem,
    _root_.Dist.dist stem (a.mark,a.action)≤δ₁ → ∀ (row:Vg→L[ℝ]ObsOut) (jet:Model→L[ℝ]Vg→L[ℝ]ObsOut),
    _root_.Dist.dist (row,jet) (a.nominalJetPair book)≤δ₁ →
    ∀ frame:ObsOut→L[ℝ]Target,‖frame‖≤upper → test i side a ((stem,(row,jet)),frame)

theorem OriginalTerminalTemplates.whole_column_restrict {δ₁ δ₂ upper:ℝ}
    {test:∀ (i:«ι») (side:Bool),book.Address i side→HaarParameter→Prop}
    (small:δ₂≤δ₁) (paid:book.WholeColumnTest δ₁ upper test) :
    book.WholeColumnTest δ₂ upper test :=
  fun i side a stem move row jet «near» => paid i side a stem (move.trans small) row jet («near».trans small)

def OriginalTerminalTemplates.AngularHaarBounds (δ₁ strength₁ upper M₀ γ:ℝ) : Prop :=
  book.WholeColumnTest δ₁ upper (fun _ side a host =>
    (∀ scale∈Icc 0 r,‖a.jointColumnAtScale (registry:=book) scale host‖≤M₀) ∧
    ((∀ v:ObsOut,strength₁⁻¹*‖v‖≤‖host.2 v‖) → ∀ scale∈Ioc 0 r,
      ∀ v:Vg,‖v-a.mark.2‖≤r →
        γ≤(if side then (1:ℝ) else -1)*a.jointColumnAtScale (registry:=book) scale host v))

/-- Norm of an iterated derivative with a fixed, shared choice of domain and range instances. -/
private abbrev haarTestDerivativeNorm {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (k : ℕ) (fn : X → Y) (x : X) : ℝ := ‖iteratedFDeriv ℝ k fn x‖

def OriginalTerminalTemplates.AngularHaarJets (δ₁ upper scale:ℝ) (J:ℕ) (price:ℝ) : Prop :=
  book.WholeColumnTest δ₁ upper (fun _ _ a host =>
    ∀ k≤J,haarTestDerivativeNorm k (a.jointColumnAtScale (registry:=book) scale) host≤price)

/-- The smallest eigenvalue is tested on every direction. The amplitude
may vanish, and the compact angular body is the one selected by the original cell. -/
def OriginalTerminalTemplates.GaussianBounds (δ₁ upper «λ» value:ℝ) : Prop :=
  book.WholeColumnTest δ₁ upper (fun i _ a host=>
    ∀ scale∈Icc 0 r,∀ θ∈bodies i (a.haarSheet (registry:=book)) (a.haarArity (registry:=book)),
      let raw:=a.gaussianRaw book (scale • θ,host)
      (∀ u:Model,«λ»*‖u‖^2≤raw.2.1 u u) ∧ ‖raw‖≤value)

def OriginalTerminalTemplates.GaussianJets (δ₁ upper:ℝ) (J:ℕ) (price:ℝ) : Prop :=
  book.WholeColumnTest δ₁ upper (fun i _ a host=>
    ∀ scale∈Icc 0 r,∀ θ∈bodies i (a.haarSheet (registry:=book)) (a.haarArity (registry:=book)),
      ∀ k≤J,haarTestDerivativeNorm k (a.gaussianRaw book) (scale • θ,host)≤price)


/-- The test uses exactly the two ambient vectors at the selected angular
point. The full output operator may have a small singular value elsewhere. -/
def OriginalTerminalTemplates.Address.GroundPairAtScale {side:Bool} (a:book.Address i side)
    (h:HaarParameter) (scale gain:ℝ) : Prop :=
  ∀ θ∈bodies i (a.haarSheet (registry:=book)) (a.haarArity (registry:=book)),
    let p:=a.gaussianRaw book (scale • θ,h)
    gain≤‖p.2.2.2.1‖^2+‖p.2.2.2.2‖^2

def OriginalTerminalTemplates.Address.GroundPairAt {side:Bool} (a:book.Address i side)
    (h:HaarParameter) (gain:ℝ) : Prop :=
  ∀ θ∈bodies i (a.haarSheet (registry:=book)) (a.haarArity (registry:=book)),
    let p:=a.gaussianRaw book (r • θ,h)
    gain≤‖p.2.2.2.1‖^2+‖p.2.2.2.2‖^2

/-- The only lower bound on the output in this implication is the
selected pair test. All other directions can be discarded by the frame. -/
def OriginalTerminalTemplates.TestedAngularHaarFloor (δ₁ upper gain margin:ℝ) : Prop :=
  ∀ i side (a:book.Address i side),∀ stem:HaarStem,
    _root_.Dist.dist stem (a.mark,a.action)≤δ₁ → ∀ (row:Vg→L[ℝ]ObsOut) (jet:Model→L[ℝ]Vg→L[ℝ]ObsOut),
    _root_.Dist.dist (row,jet) (a.nominalJetPair book)≤δ₁ → Surjective row →
    ∀ frame:ObsOut→L[ℝ]Target,‖frame‖≤upper → ∀ scale∈Ioc 0 r,
      a.GroundPairAtScale book ((stem,(row,jet)),frame) scale gain → ∀ v:Vg,‖v-a.mark.2‖≤r →
        margin≤(if side then (1:ℝ) else -1)*(a.jointColumnAtScale (registry:=book) scale) ((stem,(row,jet)),frame) v

def OriginalTerminalTemplates.TestedHaarFloor (δ₁ upper gain margin:ℝ) (angularScale:ℝ:=r) : Prop :=
  ∀ i side (a:book.Address i side),∀ stem:HaarStem,
    _root_.Dist.dist stem (a.mark,a.action)≤δ₁ → ∀ (row:Vg→L[ℝ]ObsOut) (jet:Model→L[ℝ]Vg→L[ℝ]ObsOut),
    _root_.Dist.dist (row,jet) (a.nominalJetPair book)≤δ₁ → Surjective row →
    ∀ frame:ObsOut→L[ℝ]Target,‖frame‖≤upper →
      a.GroundPairAtScale book ((stem,(row,jet)),frame) angularScale gain → ∀ v:Vg,‖v-a.mark.2‖≤r →
        margin≤(if side then (1:ℝ) else -1)*(a.jointColumnAtScale (registry:=book) angularScale) ((stem,(row,jet)),frame) v

end IndexedHaarPrices

end FundedMeanColumns
end MeasuredNormalMean
end OriginalReferenceSampling
end OriginalFrozenTarget

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
