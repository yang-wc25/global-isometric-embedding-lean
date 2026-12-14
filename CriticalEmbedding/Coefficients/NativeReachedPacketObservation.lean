import CriticalEmbedding.Coefficients.NativePolarOperatorPrice
import CriticalEmbedding.Coefficients.NativeAmbientReaderRooms

/-! The reached-row specialization is the first use of the buffered Gaussian readers. -/

noncomputable section
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open NativeStress
open NativeStress.ElectedRows

open Bundle Manifold Set Function Matrix Module Filter MeasureTheory GlobalEmbedding.Paper
open FlagStarRows Continuation Incidence Incidence.OldRows Incidence.FundedInventory Incidence.FundedGraph
  Incidence.PhysicalRegister Incidence.SharpBaseline Incidence.MasterGroup Incidence.DetectorElection
  Incidence.FundedBaseline Incidence.ActualCopies DenseFundedCharacters DenseRewrittenFunding Stress
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.TerminalShapeBudget Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle AtlasParameterInstances

variable {n : ℕ} {pos : 0<n} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] {f : M → ReferenceAmbient n}

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Nrm" => normalSpace (I := IM) f

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ)
  (z : NativeInteger n pos Nmin) (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

private local instance reachedPacketObservationCompactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance relationsClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) :=
  Submodule.closed_of_finiteDimensional _

private local instance squareNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : NormedAddCommGroup (SymmetricSquare V) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)

local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
private local instance rowoldNorm (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance rowoldSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance rowoldFinite (x : M) : FiniteDimensional ℝ (Old x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))


open CriticalEmbedding.Endpoint Convergence NewBatch01 NewBatch06 NewBatch09 Correction.IntegerCarriers Reference
open Installation.NativeAccelerationJets

local notation "target₀" => upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))
local notation "layout₀" => CoupledQuint.measuring pos «D».name target₀ (paidSiteColor (n := n))
local notation "base₀" => fun (x : M) (i : Fin («D».beforePulse+1)) =>
  restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x
local notation "angles₀" s:max x:max => physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) s x


open CriticalEmbedding.Endpoint SignedPencils.P04 CriticalEmbedding.Coefficients.NativeStress.ElectedRows.PacketColumns
private local instance normalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _
section Complete

local notation "Rows" => Fin («D».beforePulse+1)
local notation "Rest" => Fin ((2*n-1)-n)
local notation "Target" => CriticalEmbedding.E ((2*n-1)+(«D».beforePulse+1))

variable (σ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (strength : ℝ) (weight : Fin 4 → M → ℝ)
  (u : M → ReferenceAmbient n) (height : M → CriticalEmbedding.E («D».beforePulse+1)) (h₀ : ℝ)
  (hu : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) ∞ u)
  (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E («D».beforePulse+1)) ∞ height)
  (hi : ∀ x, Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) u x))
  (door : ProjectionDoor (n := n) f u) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)
local notation "mem₄" => (fun (i : Fin 4) (x : M) _ => (And.left (And.right (And.right (And.right fields)))) i x)
local notation "bound₄" => (fun i x => And.right ((And.left (And.right fields)) i x))
local notation "unit₄" => And.left (And.right (And.right (And.right (And.right fields))))

local notation "data₁" => strengthRecipe (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) (fun i => donorFraction σ (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (Fin.castSucc i)) strength
local notation "graph₀" => Reference.referenceGraph u height h₀
local notation "graphCols" => actualGraphColumns data₁ f u height h₀ hi door weak mem₄
local notation "graphValid" => actualGraphColumns_valid data₁ f u height h₀ hu hh hi door weak mem₄ bound₄ unit₄

variable (radii : Fin «D».beforePulse → FiniteInstallationFamily.Scale) (slopes : Fin «D».beforePulse → ℝ) (rp : FiniteInstallationFamily.Scale) (up : ℝ)
local notation "states" => realize (n := n) data₁ graphCols graph₀ radii slopes rp up
variable (gap : ∀ j ≤ «D».beforePulse,
  let recipe := strengthRecipe (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) (fun i => donorFraction σ (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (Fin.castSucc i)) strength
  let columns := actualGraphColumns recipe f u height h₀ hi door weak (fun i x _ => fields.2.2.2.1 i x)
  let history := realize (n := n) recipe columns (Reference.referenceGraph u height h₀) radii slopes rp up
  ProjectionDoor (n := n) (history j).F (history (j+1)).F)
local notation "endState" => states («D».beforePulse+1)
local notation "endCarry" => realize_carries data₁ graphCols graph₀ radii slopes rp up graphValid gap («D».beforePulse+1)
local notation "prior" => states «D».beforePulse
local notation "pulse₁" => incomingPulseMark data₁ graphCols graph₀ prior graphValid
  (realize_carries data₁ graphCols graph₀ radii slopes rp up graphValid gap «D».beforePulse) rp
local notation "splitAt" => realizedTerminalSplit data₁ f u height h₀ hu hh hi door weak mem₄ bound₄ unit₄ radii slopes rp up gap
local notation "fraction" => fun i : Fin «D».beforePulse => donorFraction σ target₀ (Fin.castSucc i)

variable {q : ℕ} (names : Fin q ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
  (S : ∀ x, CriticalEmbedding.E q →ₗᵢ[ℝ] normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) (Reference.referenceGraph u height h₀) x)
  (basis : ∀ x, CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)
  (same : let recipe := strengthRecipe (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) (fun i => donorFraction σ (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (Fin.castSucc i)) strength
    let columns := actualGraphColumns recipe f u height h₀ hi door weak (fun i x _ => fields.2.2.2.1 i x)
    recipeInitialColumns names (Reference.referenceGraph u height h₀) S columns.weak = columns)
  (horizontal : ∀ x (j : Fin ((2*n-1)-n)), (S x ((EuclideanSpace.basisFun (Fin q) ℝ) (names.symm (.inr (.inr j))))).val =
    let recipe := strengthRecipe (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) (fun i => donorFraction σ (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (Fin.castSucc i)) strength
    graphSplitReader (actualGraphSlope u height h₀ hi x) (horizontalPolarReader f u door x)
        (WithLp.toLp 2 ((0 : CriticalEmbedding.E («D».beforePulse+1)),
          basis x (EuclideanSpace.basisFun (Fin ((2*n-1)-n)) ℝ j))))

local notation "carried" => recipeCarriedAxes graph₀ S endState endCarry
local notation "pulseVector" => fun x => pulseK data₁ graphCols prior (x,(rp:ℝ)⁻¹*FiniteInstallationFamily.Recipe.pulsePhase data₁ x)
local notation "fullFrame" inv:max point:max => recipeTerminalFrame names data₁ fraction inv point
  (fun y => carried (inv (point y))) pulseVector

local notation "ord₄" => le_of_lt (And.left (And.right (materialPulseInterval 4)))
local notation "time₁" => (fun x : M => physicalPulseCoordinate (And.left (And.right (materialPulseInterval 4))) (pulse₁ x))
local notation "Amb" => ReferenceAmbient n
local notation "Arr" => FourColumnFamily n Amb

variable (Radii : OldLine n → M → ℝ) (baseField : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
local notation "materialRad" => (fun (i : OldLine n) (v : M×ℝ) => Radii i (Prod.fst v))
variable (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun i (v : M×ℝ) => Radii i (Prod.fst v)) baseField)
  (parameter : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
  (ord : Fin «D».beforePulse → ℝ) (pulseRatio terminalRatio : ℝ)
local notation "electedField" => SliceCoordinates.electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code
  ord₄ materialRad baseField spray (frameRawDecode (n:=n) parameter) time₁
local notation "chartFourier" chartPoint:max => electedChartFourier «D» raw z m ρ sf θ d ds ε δ C code seed
  ord₄ materialRad baseField spray (frameRawDecode (n:=n) parameter) time₁ chartPoint
local notation "debit" => receiptInnerDebit «D» raw z m ρ sf θ d ds ε δ C code σ weight weak fields
  Radii ord pulseRatio terminalRatio strength


variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]
local notation "decode₀" => frameRawDecode (n := n) parameter
local notation "preCarry" => realize_carries data₁ graphCols graph₀ radii slopes rp up graphValid gap «D».beforePulse
local notation "obs" b:arg c:arg j:arg s:arg anchor:arg =>
  centeredShapeObservation b «D» raw z m ρ sf θ d ds ε δ C code materialRad baseField spray parameter c
    data₁ graphCols graph₀ prior graphValid preCarry rp j s anchor

section GaussianRows
open GlobalEmbedding.Upgrade CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open KernelTransport
open scoped Matrix.Norms.Elementwise
private local instance reachedGaussianFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "UnitMark" => (M × Icc (0:ℝ) 1) × AngularPolynomial.Torus (n/20)
local notation "Par" => (Fin (finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] Amb)) → ℝ)
local notation "Cov" => Model →L[ℝ] ℝ
variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × AngularPolynomial.Torus (n/20))}
  {P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f:=f)
    (le_of_lt (And.left (And.right (materialPulseInterval 4))))
    (fun i (v : M×ℝ) => Radii i (Prod.fst v)) baseField μ}
  {old : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
  {a₀ : CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))} {ha₀ : (old,a₀)∈P.rawSource}
  {imm : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)}
local notation "marked₀" => (a₀,Prod.snd (P.rawRead (old,a₀)))
local notation "cmp₀" => P.cubicCompression b old marked₀ (P.within_support (materialRawDecode old,a₀) ha₀) imm
local notation "forms₀" => materialCubicHeld (P.cubicOperator b marked₀)
local notation "reg₀" => Submodule.span ℝ (Set.range (P.cubicBeta marked₀))


/-- Apply the two actual continued right covectors of the winning group
to the complete reached spatial derivative. The raw parameter is literally
the chosen rotation parameter. Both the pulse and the angle come from the
same reached mark. -/
theorem MaterialKernelPatch.RawSignedProgram.priced_reached_rows
  {onto₀ : Surjective cmp₀} {stress₀ : (cmp₀).ker} {sign : ℝ}
  {plane : Submodule ℝ Cov} {pivot : CubicWitnessPivot Cov ℝ}
  {F₀ : RegularSignedGroupFamily forms₀ cmp₀ onto₀ stress₀ sign plane reg₀ pivot
    (P.cubicBeta marked₀) (P.cubicMask marked₀) n}
  (prog : P.RawSignedProgram b old a₀ ha₀ imm F₀)
    (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (c : M) (center : Model) (s : Installation.FiniteInstallationFamily.Scale) (y : Model)
    (hy : center+(s:ℝ) • y∈(extChartAt IM c).target) (price valPrice framePrice cap : ℝ)
    (hprice : 0≤price) (hval : 0≤valPrice) (hframe : 0≤framePrice)
    (readAll : ElectedFullJetReadAt («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
      (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
      (names:=names) (S:=S) (basis:=basis)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) j b c center s y hy price valPrice framePrice)
    (a : ChartSpace) (ξ : CubicKernelCoordinates (cmp₀).ker) (group : Fin (n/(17*96)))
    (original : prog.originalReaderBoundAt ((parameter,a),ξ) group cap)
    (location : let x := (extChartAt IM c).symm (center+(s:ℝ) • y)
      sprayMark ord₄ (μ a)=(x,angles₀ s x,pulse₁ x)) :
    ∃ hp : (parameter,a)∈P.rawSource,∀ l : Fin 2,
      let w := ((parameter,a),ξ)
      let e := P.gaussianNormalRead parameter a hp names (basis (μ a).1.1) (prog.u group w) (prog.right group w l)
      ElectedPricedJetReadAt («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
      (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
      (names:=names) (S:=S) (basis:=basis)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) j b c center s y hy e
        (cap*(price*((s:ℝ)+(s:ℝ)/(rp:ℝ))+(s:ℝ)*framePrice*valPrice)) := by
  rcases original with ⟨hp,prices⟩
  refine ⟨hp,?_⟩
  intro l w e
  let x := (extChartAt IM c).symm (center+(s:ℝ) • y)
  let carrier := fun v : M => completeObservationMap names (Nrm v) (basis v)
  have src : (μ a).1.1=x := congrArg (fun v : PaidMark n M (materialPulseLower 4) (materialPulseUpper 4) => v.1) location
  let actual := (chartOutputCovector e).comp (carrier (μ a).1.1)
  have valued := (prices l names (basis (μ a).1.1)).2 actual
    (fun z => completeObservationMap_row names (Nrm (μ a).1.1) (basis (μ a).1.1) e z)
  have bounded : ‖(chartOutputCovector e).comp (carrier x)‖≤cap := by
    calc
      _ = ‖actual‖ := congrArg (fun k : M => ‖(chartOutputCovector e).comp (carrier k)‖) src.symm
      _ ≤ cap := valued.2
  exact ElectedFullJetReadAt.priced («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
      (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
      (names:=names) (S:=S) (basis:=basis)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) j b c center s y hy price valPrice framePrice cap
    hprice hval hframe readAll e bounded

local notation "MovingMark" => MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code
  (f:=f) (lo:=materialPulseLower 4) (hi:=materialPulseUpper 4) materialRad baseField
local notation "CoreMark" => PaidMark n M (materialPulseLower 4) (materialPulseUpper 4)

local notation "fullAt" j:arg b:arg c:arg pt:arg s:arg y:arg hy:arg P:arg A:arg L:arg => ElectedFullJetReadAt («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
      (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
      (names:=names) (S:=S) (basis:=basis)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) j b c pt s y hy P A L
local notation "paidAt" j:arg b:arg c:arg pt:arg s:arg y:arg hy:arg e:arg k:arg => ElectedPricedJetReadAt («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
      (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
      (names:=names) (S:=S) (basis:=basis)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) j b c pt s y hy e k

/-- Read both winners on a given native unit stress through its actual
finite room. The same lifted point certifies the original spectral floor,
the stored jets, and the two priced full spatial readings. -/
theorem FiniteGaussianReaderRooms.reached_pair
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Par) (sign : ℝ) (order : ℕ)
    (r κ jets total : ℝ) (hr : 0≤r)
    (menu : FiniteGaussianReaderRooms b «D» raw z m ρ sf θ d ds ε δ C code g ord₄ materialRad baseField
      imm old parameter sign order r κ jets total)
    (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model) (c : M) (center : Model) (s : Installation.FiniteInstallationFamily.Scale) (y : Model)
    (hy : center+(s:ℝ) • y∈(extChartAt IM c).target) (price valPrice framePrice : ℝ)
    (hprice : 0≤price) (hval : 0≤valPrice) (hframe : 0≤framePrice)
    (full : fullAt j b c center s y hy price valPrice framePrice)
    (Y₀ : MovingMark) (unit : Y₀∈movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code
      (f:=f) (lo:=materialPulseLower 4) (hi:=materialPulseUpper 4) g materialRad baseField)
    (rawEq : Y₀.val.1=parameter)
    (physical : let x := (extChartAt IM c).symm (center+(s:ℝ) • y)
      (Y₀.val.2.1.proj,Y₀.val.2.2)=(x,angles₀ s x,pulse₁ x)) :
    ∃ (μ : ChartSpace → UnitMark)
      (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f:=f) ord₄ materialRad baseField μ)
      (a₀ : ChartSpace) (ha₀ : (old,a₀)∈P.rawSource),
    let m₀ := (a₀,(P.rawRead (old,a₀)).2)
    let cmp := P.cubicCompression b old m₀ (P.within_support (materialRawDecode (n := n) old,a₀) ha₀) imm
    ∃ (onto : Surjective cmp) (τ₀ : cmp.ker) (plane : Submodule ℝ Cov) (pivot : Fin (finrank ℝ Cov)),
      finrank ℝ plane=n/9 ∧
      ∃ (F : RegularSignedGroupFamily (X := CriticalEmbedding.E n →L[ℝ] ℝ) (E := Fin (n-1) → ℝ) (J := Fin (4*n)) (materialCubicHeld (P.cubicOperator b m₀)) cmp onto τ₀ sign plane
          (Submodule.span ℝ (Set.range (P.cubicBeta m₀))) (originalMaterialPivot (X := Cov) pivot) (P.cubicBeta m₀) (P.cubicMask m₀) n)
        (L : P.RawSignedProgram b old a₀ ha₀ imm (onto := onto) (τ := τ₀) (sign := sign) (plane := plane) (pivot := originalMaterialPivot (X := Cov) pivot) F) (i : Fin (n/(17*96))) (v : Fin 96 → ℝ)
        (K : Set ((Par×ChartSpace)×CubicKernelCoordinates cmp.ker))
        (low high : ℝ) (w : P.rawSource × CubicKernelCoordinates cmp.ker),
        κ≤low ∧ high≤jets ∧ IsCompact K ∧ K⊆L.region ∧ L.gaussianCoreReadings g i v K low ∧
        L.gaussianJetBounds (completeOutputOrder «D».beforePulse (n-1))
          (fun a => originalGaussianBasis (f:=f) imm (μ a).1.1) (fun a => originalGaussianTangent b (μ a).1.1)
          order K high ∧ (w.1.val,w.2)∈K ∧ P.movingStressMarkMap b old a₀ ha₀ imm w=Y₀ ∧
        ∃ hp : (parameter,w.1.val.2)∈P.rawSource,∀ l : Fin 2,
          let z₁ := ((parameter,w.1.val.2),w.2)
          let e := P.gaussianNormalRead parameter w.1.val.2 hp names (basis (μ w.1.val.2).1.1)
            (L.u i z₁) (L.right i z₁ l)
          paidAt j b c center s y hy e (total*(price*((s:ℝ)+(s:ℝ)/(rp:ℝ))+(s:ℝ)*framePrice*valPrice)) := by
  classical
  let count := menu.choose
  let O := menu.choose_spec.choose
  have paid := menu.choose_spec.choose_spec.1
  have cover := menu.choose_spec.choose_spec.2
  have «near» : Y₀.val.1∈Metric.closedBall parameter r := by
    rw [rawEq,Metric.mem_closedBall,dist_self]
    exact hr
  let k := (cover Y₀ unit «near»).choose
  have hk := (cover Y₀ unit «near»).choose_spec
  let low := (paid k).2.choose
  let high := (paid k).2.choose_spec.choose
  let cost := (paid k).2.choose_spec.choose_spec.choose
  have hlow := (paid k).2.choose_spec.choose_spec.choose_spec.1
  have hhigh := (paid k).2.choose_spec.choose_spec.choose_spec.2.1
  have hcost := (paid k).2.choose_spec.choose_spec.choose_spec.2.2.1
  have room := (paid k).2.choose_spec.choose_spec.choose_spec.2.2.2
  refine Exists.elim room (fun μ remaining0 => ?_)
  refine Exists.elim remaining0 (fun P remaining1 => ?_)
  refine Exists.elim remaining1 (fun a₀ remaining2 => ?_)
  refine Exists.elim remaining2 (fun ha₀ remaining3 => ?_)
  refine Exists.elim remaining3 (fun onto remaining4 => ?_)
  refine Exists.elim remaining4 (fun τ₀ remaining5 => ?_)
  refine Exists.elim remaining5 (fun plane remaining6 => ?_)
  refine Exists.elim remaining6 (fun pivot remaining7 => ?_)
  have dim := remaining7.1
  refine Exists.elim remaining7.2 (fun F remaining9 => ?_)
  refine Exists.elim remaining9 (fun L remaining10 => ?_)
  refine Exists.elim remaining10 (fun i remaining11 => ?_)
  refine Exists.elim remaining11 (fun v remaining12 => ?_)
  refine Exists.elim remaining12 (fun K remaining13 => ?_)
  have compact := remaining13.1
  have sub := remaining13.2.1
  have core := remaining13.2.2.1
  have jet := remaining13.2.2.2.1
  have bound := remaining13.2.2.2.2.1
  have hit := remaining13.2.2.2.2.2
  refine Exists.elim (hit Y₀ hk) (fun w witness => ?_)
  have hw := witness.1
  have eq := witness.2
  refine ⟨μ,P,a₀,ha₀,?_⟩
  refine ⟨onto,τ₀,plane,pivot,dim,?_⟩
  refine ⟨F,L,i,v,K,?_⟩
  refine ⟨low,high,w,hlow,hhigh,compact,sub,core,jet,hw,eq,?_⟩
  have indexEq : w.1.val.1=parameter := (congrArg (fun z : MovingMark => z.val.1) eq).trans rawEq
  have place : sprayMark ord₄ (μ w.1.val.2)=(Y₀.val.2.1.proj,Y₀.val.2.2) :=
    congrArg (fun z : MovingMark => (z.val.2.1.proj,z.val.2.2)) eq
  have inCore : ((parameter,w.1.val.2),w.2)∈K := by rw [←indexEq]; exact hw
  let hp := (bound _ inCore).choose
  have estimate := (bound _ inCore).choose_spec
  have common : L.originalReaderBoundAt ((parameter,w.1.val.2),w.2) i total := by
    refine ⟨hp,?_⟩
    intro l t j names frame e J actual
    have each := estimate l names frame
    refine ⟨each.1.trans hcost,?_⟩
    intro R hR
    have fee := each.2 R hR
    exact ⟨fee.1,fee.2.trans hcost⟩
  exact MaterialKernelPatch.RawSignedProgram.priced_reached_rows (prog:=L) (b:=b) («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
      (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
      (names:=names) (S:=S) (basis:=basis)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) j c center s y hy price valPrice framePrice total
    hprice hval hframe full w.1.val.2 w.2 i common (place.trans physical)

end GaussianRows
end Complete
#print axioms MaterialKernelPatch.RawSignedProgram.priced_reached_rows
#print axioms FiniteGaussianReaderRooms.reached_pair
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
