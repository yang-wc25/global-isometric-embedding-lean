import CriticalEmbedding.Coefficients.NativeMeasuredHaarField
import CriticalEmbedding.Coefficients.NativeMeasuredHaarAddressFields

/-! Uniform sublevel and registered Hessian estimates over the template family. -/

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
local notation "value₁" h₀:arg => (fun p : HeldChartMark Model (n/20) × Vg => pShape h₀ p.1)
local notation "jet₁" h₀:arg => (fun p : HeldChartMark Model (n/20) × Vg => pJet h₀ p.1)

/-- All charts, signs, and original ordinary cells use one exponent and
one material sublevel bound before any cubature degree is chosen. The
dimension allowance counts the independent radial coordinate on each
sheet as well as the coordinates of its original angular host. -/
theorem OriginalTerminalTemplates.quadratic_sublevel_inventory
    (haar : ∀ i l k,(laws i l k).IsAddHaarMeasure)
    (windows : ∀ i side room,(book.template i side room).QuadraticWindows) :
    ∃ C ε : ℝ, ∃ m dᵥ : ℕ, 0<C ∧ 0<ε ∧ ε≤1 ∧ 0<m ∧ 0<dᵥ ∧
      ∀ i side room,∀ k : (book.template i side room).centers,
        finrank ℝ (NativeMarkSource 96 ((book.template i side room).cell k).d)+1 ≤ dᵥ ∧
        (book.template i side room).QuadraticCellPrice k C ε m := by
  classical
  let Idx := Σ i : «ι»,Σ side : Bool,Σ room : book.rooms i side,(book.template i side room).centers
  let dim (u : Idx) := finrank ℝ (NativeMarkSource 96
    ((book.template u.1 u.2.1 u.2.2.1).cell u.2.2.2).d)+1
  have buy (u : Idx) := (book.template u.1 u.2.1 u.2.2.1).quadratic_cell_price
    (windows u.1 u.2.1 u.2.2.1) (haar u.1) u.2.2.2
  choose cost threshold order hC hε hm paid using buy
  obtain ⟨δ,hδ,below⟩ := positive_floor_on_finset threshold hε Finset.univ
  let cap := min δ 1
  let price := 1+∑ u : Idx,cost u
  let m := 1+∑ u : Idx,order u
  let dᵥ := 1+∑ u : Idx,dim u
  have total : 0≤∑ u : Idx,cost u := Finset.sum_nonneg fun u _ => (hC u).le
  refine ⟨price,cap,m,dᵥ,by dsimp [price]; linarith,lt_min hδ one_pos,min_le_right _ _,
    by dsimp [m]; omega,by dsimp [dᵥ]; omega,?_⟩
  intro i side room k
  let u : Idx := ⟨i,side,room,k⟩
  have boundDim : dim u≤∑ v : Idx,dim v := Finset.single_le_sum (fun v _ => Nat.zero_le _) (Finset.mem_univ u)
  have boundOrd : order u≤∑ v : Idx,order v := Finset.single_le_sum (fun v _ => Nat.zero_le _) (Finset.mem_univ u)
  have boundCost : cost u≤∑ v : Idx,cost v := Finset.single_le_sum (fun v _ => (hC v).le) (Finset.mem_univ u)
  refine ⟨(show dim u≤dᵥ by dsimp [dᵥ]; omega),?_⟩
  apply (paid u).weaken (hm u) (hC u).le (by dsimp [price]; linarith)
    ((min_le_left δ 1).trans (below u (Finset.mem_univ u))) (min_le_right δ 1)
  dsimp [m]
  omega

/-- All pairs of the original finite directional charts share a single
positive determinant coefficient floor. An empty index set requires no
choice of a particular sheet. Each first sheet keeps its kernel basis
as the second chart varies. -/
theorem OriginalTerminalTemplates.registered_hessian_inventory
    (windows:∀i side room,(book.template i side room).QuadraticWindows) :
    let Idx:=Σ i:«ι»,Σ side:Bool,Σ room:book.rooms i side,(book.template i side room).centers
    let templ:=fun u:Idx=>book.template u.1 u.2.1 u.2.2.1
    ∃β:Idx→Basis (Fin n) ℝ (StrongDual ℝ Model),
      ∃rows:(u:Idx)→Basis (Fin n) ℝ ((templ u).nominatedShape u.2.2.2).ker,
        ∃κ>0,∀u v:Idx,(templ u).RegisteredHessianPrice u.2.2.2 (β u) (rows u)
          ((templ v).source v.2.2.2.val).chart κ := by
  classical
  intro Idx templ
  have buy (u:Idx) := (templ u).registered_hessian_prices (windows _ _ _) u.2.2.2
  choose β rows price using buy
  have pair (uv:Idx×Idx) := price uv.1 ((templ uv.2).source uv.2.2.2.2.val).chart
  choose fee positive paid using pair
  obtain ⟨κ,hκ,sub⟩:=positive_floor_on_finset fee positive Finset.univ
  exact ⟨β,rows,κ,hκ,fun u v=>(paid (u,v)).weaken (sub (u,v) (Finset.mem_univ _))⟩

/-- Fix the original row and covector bases once, before taking the
bounds on the changes of material chart. Only the actual inverse norm
of the second covector change enters the common floor. -/
theorem OriginalTerminalTemplates.registered_hessian_transport_inventory
    (windows:∀i side room,(book.template i side room).QuadraticWindows) :
    let Idx:=Σ i:«ι»,Σ side:Bool,Σ room:book.rooms i side,(book.template i side room).centers
    let templ:=fun u:Idx=>book.template u.1 u.2.1 u.2.2.1
    ∃β:Idx→Basis (Fin n) ℝ (StrongDual ℝ Model),
      ∃rows:(u:Idx)→Basis (Fin n) ℝ ((templ u).nominatedShape u.2.2.2).ker,
        ∀A:ℝ,0≤A→∃κ>0,∀u v:Idx,∀L:StrongDual ℝ Model≃L[ℝ]StrongDual ℝ Model,
          ‖L.symm.toContinuousLinearMap‖≤A →
          (templ u).RegisteredHessianPrice u.2.2.2 (β u) (rows u)
            (((templ v).source v.2.2.2.val).chart.trans L) κ := by
  classical
  intro Idx templ
  have buy (u:Idx) := (templ u).registered_hessian_prices_transport (windows _ _ _) u.2.2.2
  choose β rows price using buy
  refine ⟨β,rows,?_⟩
  intro A nonneg
  have pair (uv:Idx×Idx) := price uv.1 ((templ uv.2).source uv.2.2.2.2.val).chart A nonneg
  choose fee positive paid using pair
  obtain ⟨κ,hκ,sub⟩:=positive_floor_on_finset fee positive Finset.univ
  exact ⟨κ,hκ,fun u v L hL=>(paid (u,v) L hL).weaken (sub (u,v) (Finset.mem_univ _))⟩

end IndexedHaarPrices
end FundedMeanColumns
end MeasuredNormalMean
end OriginalReferenceSampling
end OriginalFrozenTarget

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
