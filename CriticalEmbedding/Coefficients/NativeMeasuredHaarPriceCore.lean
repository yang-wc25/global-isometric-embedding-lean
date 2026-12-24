import CriticalEmbedding.Coefficients.NativeMeasuredHaarCoordinates

/-! Joint and whole Haar prices at a common perturbation tolerance. -/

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
  {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) : M → Type _))
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)
  (B : M × ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)

variable {«D» raw z m ρ sf θ d ds ε δ C code seed g weight weak fields B spray q}

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
variable {atlas}

private local instance normalComplete (x : M) : CompleteSpace (normalSpace (I := 𝓘(ℝ, CriticalEmbedding.E n)) f x) :=
  FiniteDimensional.complete ℝ _

variable {qFrame : ℕ} (names : Fin qFrame ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n)))

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Amb" => ReferenceAmbient n
local notation "Parameter" => (Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] Amb)) → ℝ)
local notation "orderₚ" => (materialPulseInterval 4).2.1.le
local notation "radius₁" => (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ))
local notation "Target" => CriticalEmbedding.E (criticalDim n)

section OriginalFrozenTarget
section OriginalReferenceSampling

open Module CriticalEmbedding.NewBatch06 CriticalEmbedding.SignedPencils.P04 MeasureTheory.Measure
open scoped Matrix.Norms.Elementwise ENNReal

local notation "ObsOut" => CriticalEmbedding.E qFrame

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

variable (laws : (i : «ι») → (nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q (fun h x => (fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)) → ∀ k,Measure (NativeMarkSource 96 k))
  (bodies : (i : «ι») → (nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q (fun h x => (fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)) → ∀ k,Set (NativeMarkSource 96 k))

section IndexedHaarPrices

variable {names j₀ basis₀ met eb chart i laws bodies N} {r:ℝ}
  (book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies r)

local notation "pShape" h₀:arg => nominalPacketShape basis₀ «D» raw z m ρ sf θ d ds ε δ C code
  weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart h₀) j₀
local notation "pJet" h₀:arg => nominalPacketDerivative basis₀ «D» raw z m ρ sf θ d ds ε δ C code
  weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart h₀) j₀

/-- Norm of an iterated derivative with a fixed, shared choice of domain and range instances. -/
private abbrev haarPriceDerivativeNorm {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (k : ℕ) (fn : X → Y) (x : X) : ℝ := ‖iteratedFDeriv ℝ k fn x‖

/-- This price concerns derivatives in all joint parameters. It holds for
every allowed late stem even when several stems have the same early index. -/
def OriginalTerminalTemplates.JointHaarPrice (δ₁ framePrice:ℝ) (J:ℕ) (price:ℝ) : Prop :=
  ∀ i side (a:book.Address i side),∀ (row:Vg→L[ℝ]ObsOut) (jet:Model→L[ℝ]Vg→L[ℝ]ObsOut),
    _root_.Dist.dist (row,jet) (a.nominalJetPair book)≤δ₁ →
    ∀ frame:ObsOut→L[ℝ]Target,‖frame‖≤framePrice →
      let col := a.jointColumn (registry:=book)
      let at₁ := (((a.mark,a.action),(row,jet)),frame)
      ‖col at₁‖≤price ∧ ∀ k≤J,haarPriceDerivativeNorm k col at₁≤price

/-- A single aperture or all the positive apertures in its original window. -/
def MaterialAngularScales (select : Bool) (r : ℝ) (test : ℝ→Prop) : Prop :=
  match select with
  | false => test r
  | true => ∀ a∈Ioc 0 r,test a

theorem MaterialAngularScales.prove {select:Bool} {r:ℝ} {test:ℝ→Prop}
    (hr:0<r) (run:∀ a∈Ioc 0 r,(select=false → a=r) → test a) :
    MaterialAngularScales select r test := by
  cases select with
  | false => exact run r ⟨hr,le_rfl⟩ (fun _=>rfl)
  | true => exact fun a ha=>run a ha (by simp)

theorem MaterialAngularScales.take {select:Bool} {r:ℝ} {test:ℝ→Prop}
    (paid:MaterialAngularScales select r test) (a:ℝ) (ha:a∈Ioc 0 r)
    (fixed:select=false → a=r) : test a := by
  cases select with
  | false => simpa only [MaterialAngularScales, fixed rfl] using paid
  | true => exact paid a ha

/-- A minimum over the finite original chart, sign and room labels fixes
the perturbation tolerance before any terminal frame is chosen. The
sum of the finite positive prices bounds each column separately. -/
def OriginalTerminalTemplates.WholeHaarPrice (δ₁ framePrice:ℝ) (J:ℕ) (price:ℝ) (angularScale:ℝ:=r) : Prop :=
  ∀ i side (a:book.Address i side),∀ stem:(HeldChartMark Model (n/20) × Vg) × (ObsOut→L[ℝ]ObsOut),
    _root_.Dist.dist stem (a.mark,a.action)≤δ₁ → ∀ (row:Vg→L[ℝ]ObsOut) (jet:Model→L[ℝ]Vg→L[ℝ]ObsOut),
    _root_.Dist.dist (row,jet) (a.nominalJetPair book)≤δ₁ →
    ∀ frame:ObsOut→L[ℝ]Target,‖frame‖≤framePrice →
      let col := a.jointColumnAtScale (registry:=book) angularScale
      let at₁ := ((stem,(row,jet)),frame)
      ‖col at₁‖≤price ∧ ∀ k≤J,haarPriceDerivativeNorm k col at₁≤price

theorem OriginalTerminalTemplates.whole_haar_prices (hr:0<r)
    (positive:∀ w:Vg,w≠0→0<met w w)
    (cp:∀ i,ContinuousOn ((pShape i) ∘ (Prod.fst : HeldChartMark Model (n/20) × Vg → HeldChartMark Model (n/20))) (pencilShellAt i))
    (ca:∀ i,ContinuousOn ((pJet i) ∘ (Prod.fst : HeldChartMark Model (n/20) × Vg → HeldChartMark Model (n/20))) (pencilShellAt i))
    (haar:∀ i l k,(laws i l k).IsAddHaarMeasure) (compact:∀ i l k,IsCompact (bodies i l k))
    (framePrice:ℝ) :
    ∃ δ₁>0,δ₁≤r ∧ ∃ M₀>0,book.WholeHaarPrice δ₁ framePrice 0 M₀ ∧
      ∀ J:ℕ,∃ M₁>0,book.WholeHaarPrice δ₁ framePrice J M₁ := by
  classical
  let I := Σ i:«ι»,Σ s:Bool,book.rooms i s
  have each (j:I) := (book.template j.1 j.2.1 j.2.2).joint_haar_prices positive (cp j.1)
    (ca j.1) (haar j.1) (compact j.1) r hr le_rfl framePrice
  choose δ₀ pos₀ small₀ cost using each
  obtain ⟨b,posB,smallB⟩ := positive_floor_on_finset δ₀ pos₀ Finset.univ
  let δ₁ := min r b
  have prices (J:ℕ) : ∃ M₁>0,book.WholeHaarPrice δ₁ framePrice J M₁ := by
    choose p hp bounds using fun j:I=>cost j J
    let total := ∑ j:I,p j
    have nonneg : 0≤total := Finset.sum_nonneg (fun j _=>(hp j).le)
    have common (j:I) : p j≤1+total :=
      (Finset.single_le_sum (fun k _=>(hp k).le) (Finset.mem_univ j)).trans (by linarith)
    refine ⟨1+total,by linarith,?_⟩
    intro i side a stem move row jet «near» frame capped
    let j:I := ⟨i,side,a.room⟩
    let p₀ : a.room.val.core ×ˢ orthogonalOutputActions ObsOut :=
      ⟨(a.mark,a.action),a.inCore,a.orthogonal⟩
    have fits : _root_.Dist.dist (row,jet) (a.nominalJetPair book)≤δ₀ j :=
      «near».trans ((min_le_right _ _).trans (smallB j (Finset.mem_univ j)))
    have distRaw : _root_.Dist.dist (stem,(row,jet)) ((a.mark,a.action),a.nominalJetPair book)≤δ₀ j :=
      max_le (move.trans ((min_le_right _ _).trans (smallB j (Finset.mem_univ j)) )) fits
    have bound := bounds j a.center p₀ a.selected (stem,(row,jet)) distRaw frame capped
    exact ⟨bound.1.trans (common j),fun k hk=>(bound.2 k hk).trans (common j)⟩
  obtain ⟨M₀,positiveM,atZero⟩ := prices 0
  exact ⟨δ₁,lt_min hr posB,min_le_left _ _,M₀,positiveM,atZero,prices⟩


theorem OriginalTerminalTemplates.joint_haar_prices (hr:0<r)
    (positive:∀ w:Vg,w≠0→0<met w w)
    (cp:∀ i,ContinuousOn ((pShape i) ∘ (Prod.fst : HeldChartMark Model (n/20) × Vg → HeldChartMark Model (n/20))) (pencilShellAt i))
    (ca:∀ i,ContinuousOn ((pJet i) ∘ (Prod.fst : HeldChartMark Model (n/20) × Vg → HeldChartMark Model (n/20))) (pencilShellAt i))
    (haar:∀ i l k,(laws i l k).IsAddHaarMeasure) (compact:∀ i l k,IsCompact (bodies i l k))
    (framePrice:ℝ) :
    ∃ δ₁>0,δ₁≤r ∧ ∃ M₀>0,book.JointHaarPrice δ₁ framePrice 0 M₀ ∧
      ∀ J:ℕ,∃ M₁>0,book.JointHaarPrice δ₁ framePrice J M₁ := by
  obtain ⟨δ₁,hδ,small,M₀,positiveM,atZero,all⟩ :=
    book.whole_haar_prices hr positive cp ca haar compact framePrice
  have fixed {J:ℕ} {C:ℝ} (p:book.WholeHaarPrice δ₁ framePrice J C) :
      book.JointHaarPrice δ₁ framePrice J C :=
    fun i side a=>p i side a (a.mark,a.action) (by simpa using hδ.le)
  refine ⟨δ₁,hδ,small,M₀,positiveM,fixed atZero,?_⟩
  intro J
  obtain ⟨p,hp,bounds⟩ := all J
  exact ⟨p,hp,fixed bounds⟩

end IndexedHaarPrices
end FundedMeanColumns
end MeasuredNormalMean
end OriginalReferenceSampling
end OriginalFrozenTarget

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
