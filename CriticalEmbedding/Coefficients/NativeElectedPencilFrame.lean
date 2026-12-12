import CriticalEmbedding.Coefficients.NativeElectedKernelPencil

/-! The P03 pencil of the restored four-mode packet acts on precisely
the kernel of the physical terminal-frame contraction, at the actual
pulse time of the installed history and its actual torus phase. -/

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open NativeStress NativeStress.ElectedRows

open Bundle Manifold Set Function Matrix Module Filter MeasureTheory GlobalEmbedding.Paper
open FlagStarRows Continuation Incidence Incidence.OldRows Incidence.FundedInventory Incidence.FundedGraph
  Incidence.PhysicalRegister Incidence.SharpBaseline Incidence.MasterGroup Incidence.DetectorElection
  Incidence.FundedBaseline Incidence.ActualCopies DenseFundedCharacters DenseRewrittenFunding Stress
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.TerminalShapeBudget Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle AtlasParameterInstances

private theorem framePencilOfRank {X : Type*} {x y z : X} {Q : Prop}
    (P : X → Prop) (rank : x = y ∧ Q) (ambient : y = z) (pencil : P z) : P x ∧ Q :=
  ⟨(congrArg P (rank.1.trans ambient).symm).mp pencil, rank.2⟩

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

private local instance nativeElectedPencilFrameCompactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
section PencilFiberNorms
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance pencilRelationsClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) :=
  Submodule.closed_of_finiteDimensional _

private local instance pencilSquareNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : NormedAddCommGroup (SymmetricSquare V) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)

private local instance pencilOldNorm (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance pencilOldSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))

private local instance pencilOldFinite (x : M) : FiniteDimensional ℝ (Old x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

private abbrev pencilModelNorm : NormedAddCommGroup (SymmetricSquare Model) :=
  pencilSquareNorm (V := Model)
private abbrev pencilModelSpace : NormedSpace ℝ (SymmetricSquare Model) := inferInstance
private abbrev pencilModelFinite : FiniteDimensional ℝ (SymmetricSquare Model) := inferInstance
end PencilFiberNorms
attribute [local instance] pencilModelNorm pencilModelSpace pencilModelFinite
attribute [local instance] pencilOldNorm pencilOldSpace pencilOldFinite

local notation "target₀" => upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))
local notation "layout₀" => CoupledQuint.measuring pos «D».name target₀ (paidSiteColor (n := n))
local notation "base₀" => fun (x : M) (i : Fin («D».beforePulse+1)) =>
  restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x
local notation "angles₀" s:max x:max => physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) s x

open _root_.CriticalEmbedding.Endpoint SignedPencils.P04 CriticalEmbedding.Coefficients.NativeStress.ElectedRows.PacketColumns
private local instance pencilNormalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _

section Complete

local notation "Rows" => Fin («D».beforePulse+1)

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

local notation "data₁" => _root_.CriticalEmbedding.Endpoint.strengthRecipe (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) (fun i => donorFraction σ (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (Fin.castSucc i)) strength
local notation "graph₀" => Reference.referenceGraph u height h₀
local notation "graphCols" => actualGraphColumns data₁ f u height h₀ hi door weak mem₄
local notation "graphValid" => actualGraphColumns_valid data₁ f u height h₀ hu hh hi door weak mem₄ bound₄ unit₄

variable (radii : Fin «D».beforePulse → FiniteInstallationFamily.Scale) (slopes : Fin «D».beforePulse → ℝ) (rp : FiniteInstallationFamily.Scale) (up : ℝ)
local notation "states" => realize (n := n) data₁ graphCols graph₀ radii slopes rp up
variable (gap : ∀ j ≤ «D».beforePulse,
  let recipe := _root_.CriticalEmbedding.Endpoint.strengthRecipe (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) (fun i => donorFraction σ (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (Fin.castSucc i)) strength
  let columns := actualGraphColumns recipe f u height h₀ hi door weak (fun i x _ => fields.2.2.2.1 i x)
  let history := realize (n := n) recipe columns (Reference.referenceGraph u height h₀) radii slopes rp up
  ProjectionDoor (n := n) (history j).F (history (j+1)).F)
local notation "endState" => states («D».beforePulse+1)
local notation "endCarry" => realize_carries data₁ graphCols graph₀ radii slopes rp up graphValid gap («D».beforePulse+1)
local notation "prior" => states «D».beforePulse
local notation "pulse₁" => incomingPulseMark data₁ graphCols graph₀ prior graphValid
  (realize_carries data₁ graphCols graph₀ radii slopes rp up graphValid gap «D».beforePulse) rp
local notation "splitAt" => NativeStress.ElectedRows.PacketColumns.realizedTerminalSplit data₁ f u height h₀ hu hh hi door weak mem₄ bound₄ unit₄ radii slopes rp up gap
local notation "fraction" => fun i : Fin «D».beforePulse => donorFraction σ target₀ (Fin.castSucc i)

variable {q : ℕ} (names : Fin q ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
  (S : ∀ x, CriticalEmbedding.E q →ₗᵢ[ℝ] normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) (Reference.referenceGraph u height h₀) x)
  (basis : ∀ x, CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)
  (same : let recipe := _root_.CriticalEmbedding.Endpoint.strengthRecipe (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) (fun i => donorFraction σ (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (Fin.castSucc i)) strength
    let columns := actualGraphColumns recipe f u height h₀ hi door weak (fun i x _ => fields.2.2.2.1 i x)
    _root_.CriticalEmbedding.Endpoint.recipeInitialColumns names (Reference.referenceGraph u height h₀) S columns.weak = columns)
  (horizontal : ∀ x (j : Fin ((2*n-1)-n)), (S x ((EuclideanSpace.basisFun (Fin q) ℝ) (names.symm (.inr (.inr j))))).val =
    let recipe := _root_.CriticalEmbedding.Endpoint.strengthRecipe (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) (fun i => donorFraction σ (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (Fin.castSucc i)) strength
    graphSplitReader (actualGraphSlope u height h₀ hi x) (horizontalPolarReader f u door x)
        (WithLp.toLp 2 ((0 : CriticalEmbedding.E («D».beforePulse+1)),
          basis x (EuclideanSpace.basisFun (Fin ((2*n-1)-n)) ℝ j))))

local notation "carried" => _root_.CriticalEmbedding.Endpoint.recipeCarriedAxes graph₀ S endState endCarry
local notation "pulseVector" => fun x => pulseK data₁ graphCols prior (x,(rp:ℝ)⁻¹*FiniteInstallationFamily.Recipe.pulsePhase data₁ x)
local notation "fullFrame" inv:max point:max => _root_.CriticalEmbedding.Endpoint.recipeTerminalFrame names data₁ fraction inv point
  (fun y => carried (inv (point y))) pulseVector

local notation "ord₄" => le_of_lt (And.left (And.right (materialPulseInterval 4)))
local notation "time₁" => (fun x : M => physicalPulseCoordinate (And.left (And.right (materialPulseInterval 4))) (pulse₁ x))
local notation "Amb" => ReferenceAmbient n

variable (Radii : OldLine n → M → ℝ) (baseField : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
local notation "materialRad" => (fun (i : OldLine n) (v : M×ℝ) => Radii i (Prod.fst v))
variable (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun i (v : M×ℝ) => Radii i (Prod.fst v)) baseField)
  (parameter : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
  (ord : Fin «D».beforePulse → ℝ) (pulseRatio terminalRatio : ℝ)
local notation "rot₀" => materialRawDecode (n := n) parameter
local notation "chartFourier" chartPoint:max => electedChartFourier «D» raw z m ρ sf θ d ds ε δ C code seed
  ord₄ materialRad baseField spray rot₀ time₁ chartPoint
local notation "debit" => receiptInnerDebit «D» raw z m ρ sf θ d ds ε δ C code σ weight weak fields
  Radii ord pulseRatio terminalRatio strength

include same horizontal in
/-- Use the chosen rotation at the very scale, chart point and pulse
of this terminal history. Every nominated stress in the physical
kernel can be tested in the ordered pencil on either signed side. -/
theorem electedFrame_pencil (hf : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsolved : ContMDiff IM 𝓘(ℝ,Rows → ℝ) ∞ (solvedScalarFamily layout₀ ds base₀ ε))
    (hs : 1≤strength) (rangeσ : ∀ j, Set.range (σ j) ⊆ Icc 0 1)
    (marked : ∀ j, tsupport (d j) ⊆ interior {x | σ j x=1})
    (b : Basis (Fin n) ℝ Model)
    (metric : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b metric weight rad)
    (rot : OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε ord₄ materialRad baseField imm parameter)
    (c : M) (center : Model)
    (s : FiniteInstallationFamily.Scale) (y : Model) (hy : center+(s:ℝ) • y ∈ (extChartAt IM c).target) :
    let inv := (extChartAt IM c).symm
    let point := fun v : Model => center+(s:ℝ) • v
    let r := point y
    let x := inv r
    let hx : x ∈ (extChartAt IM c).source := (extChartAt IM c).map_target hy
    let mark : PaidMark n M (materialPulseLower 4) (materialPulseUpper 4) := (x,angles₀ s x,pulse₁ x)
    let T := chartFourier inv
    let H := materialChartDebit debit inv
    let L := fun v : Model => splitAt (inv v)
    let packet := NativeStress.ElectedRows.PacketColumns.carriedMainPacket T H L id
    let F := fullFrame inv point
    let full := installedFrameContraction b hx (fun v w =>
      F.model strength point y v w + F.reader strength y (packetAcceleration packet center s y v w))
    ElectedPencilAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) materialRad baseField b ord₄ imm parameter mark full.ker ∧
      Surjective full ∧ Module.finrank ℝ full.ker=n ∧
      ∃ lift : (Fin q → ℝ) →L[ℝ] Old x,∃ price>0,
        (∀ target,full (lift target)=target) ∧ ∀ target,‖lift target‖≤price*‖target‖ := by
  intro inv point r x hx mark T H L packet F full
  have rank := electedFrame_rank (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f)
    («D» := «D») (raw := raw) (z := z) (seed := seed)
    (m := m) (ρ := ρ) (sf := sf) (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code)
    (σ := σ) (strength := strength) (weight := weight) (u := u) (height := height) (h₀ := h₀)
    (hu := hu) (hh := hh) (hi := hi) (door := door) (weak := weak) (fields := fields)
    (radii := radii) (slopes := slopes) (rp := rp) (up := up) (gap := gap)
    (names := names) (S := S) (basis := basis) (same := same) (horizontal := horizontal)
    (Radii := Radii) (baseField := baseField) (spray := spray) (parameter := parameter)
    (ord := ord) (pulseRatio := pulseRatio) (terminalRatio := terminalRatio)
    hf hsolved hs rangeσ marked b metric imm rad geom (fun k => (rot.2.1 k).2) c center s y hy
  exact framePencilOfRank
    (ElectedPencilAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) materialRad baseField b ord₄ imm parameter mark)
    rank
    (electedSlice_ambient_kernel «D» raw z m ρ sf θ d ds ε δ C code (f := f) materialRad baseField
      (materialPulseInterval 4).2.1 spray rot₀ pulse₁ x (angles₀ s x))
    (OriginalFourRotation.pencil_at «D» raw z m ρ sf θ d ds ε δ C code (f := f) materialRad baseField b ord₄ imm
      parameter rot mark)

end Complete

#print axioms framePencilOfRank
#print axioms electedFrame_pencil
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
