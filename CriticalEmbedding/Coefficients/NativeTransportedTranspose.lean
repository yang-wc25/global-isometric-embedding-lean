import CriticalEmbedding.Coefficients.NativeRotatedResidualDerivative
import CriticalEmbedding.Coefficients.NativeNormalCoefficientVariation
import CriticalEmbedding.Coefficients.NativeElectedFrameRank
import CriticalEmbedding.Coefficients.NativeIncomingPulseSpeed
import CriticalEmbedding.Coefficients.NativeSmoothNormalCoefficients

/-! The original pulse speed is determined by the reference weights and
phase. The full transported normal equation therefore has a recovery
on the same reference packet before the responding graph is chosen. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.NativeStress

open Set Function Manifold CriticalEmbedding.Phase1 Installation Installation.FiniteInstallationFamily
open scoped Classical BigOperators ContDiff Topology InnerProductSpace

/-- Every feasible real weight vector attains the same scalar pulse
speed already in a fixed Euclidean plane. Its two testing vectors
can serve every profile because distinct windows have disjoint supports. -/
theorem weight_speed_between {k : ℕ} (w : Fin k → ℝ) (bound : ∀ i,|w i|≤1) (t : ℝ) :
    materialPulseLower k < Real.sqrt (pulseWeightSquare (w,t)) ∧
      Real.sqrt (pulseWeightSquare (w,t)) < materialPulseUpper k := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let p := b 0
  let v (_ : Fin k) := b 1
  have gram := orthonormal_iff_ite.mp b.orthonormal
  have hp : inner ℝ p p=1 := by simpa [p] using gram (0:Fin 2) 0
  have hv (i : Fin k) (_ : w i≠0) : inner ℝ p (v i)=0 ∧ inner ℝ (v i) (v i)=1 := by
    constructor
    · simpa [p,v] using gram (0:Fin 2) 1
    · simpa [v] using gram (1:Fin 2) 1
  have price := (exists_waveform_prices k).choose_spec.2.2.2 2 p w v hp bound hv t
  rw [←square_for_profile p w v t hp hv,Real.sqrt_sq (norm_nonneg _)]
  exact ⟨price.1,price.2.1⟩

/-- A genuine pulse mark in the previously reserved interval. All its
arguments are fixed independently of the ambient dimension and graph. -/
def weightPulseMark {k : ℕ} (w : Fin k → ℝ) (bound : ∀ i,|w i|≤1) (t : ℝ) :
    Icc (materialPulseLower k) (materialPulseUpper k) :=
  ⟨Real.sqrt (pulseWeightSquare (w,t)),(weight_speed_between w bound t).1.le,
    (weight_speed_between w bound t).2.le⟩

section History

variable {n N m k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]

theorem incomingPulseMark_eq_weights (data : Recipe M m k) (cols : InitialColumns M N m k)
    (F : M → CriticalEmbedding.E N) (st : State M N)
    (valid : cols.Valid (n := n) data F) (carry : Carries (n := n) F st) (rp : FiniteInstallationFamily.Scale)
    (bound : ∀ i x,|data.weight i x|≤1) :
    incomingPulseMark data cols F st valid carry rp =
      fun x => weightPulseMark (fun i => data.weight i x) (fun i => bound i x)
        ((rp:ℝ)⁻¹*data.pulsePhase x) := by
  funext x
  apply Subtype.ext
  let t := (rp:ℝ)⁻¹*data.pulsePhase x
  change ‖pulseK data cols st (x,t)‖=Real.sqrt (pulseWeightSquare (fun i => data.weight i x,t))
  rw [←incomingPulse_square data cols F st valid carry x t,Real.sqrt_sq (norm_nonneg _)]

end History

end CriticalEmbedding.Coefficients.NativeStress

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

private local instance transposeCompactAngle : CompactSpace Real.Angle := by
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
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))

private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

local notation "target₀" => upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))
local notation "layout₀" => CoupledQuint.measuring pos «D».name target₀ (paidSiteColor (n := n))
local notation "base₀" => fun (x : M) (i : Fin («D».beforePulse+1)) =>
  restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x
local notation "angles₀" s:max x:max => physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) s x


open Endpoint SignedPencils.P04 CriticalEmbedding.Coefficients.NativeStress.ElectedRows.PacketColumns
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
local notation "rot₀" => frameRawDecode (n := n) parameter
local notation "electedField" => SliceCoordinates.electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code
  ord₄ materialRad baseField spray rot₀ time₁
local notation "chartFourier" chartPoint:max => electedChartFourier «D» raw z m ρ sf θ d ds ε δ C code seed
  ord₄ materialRad baseField spray rot₀ time₁ chartPoint
local notation "debit" => receiptInnerDebit «D» raw z m ρ sf θ d ds ε δ C code σ weight weak fields
  Radii ord pulseRatio terminalRatio strength
local notation "prePulse" => (fun x : M => weightPulseMark (fun i => weight i x)
  (fun i => bound₄ i x) ((rp:ℝ)⁻¹*FiniteInstallationFamily.Recipe.pulsePhase data₁ x))
local notation "preTime" => (fun x : M => physicalPulseCoordinate (And.left (And.right (materialPulseInterval 4))) (prePulse x))
local notation "preCol" => SliceCoordinates.electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code
  ord₄ materialRad baseField spray rot₀ preTime

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxHeartbeats 120000 in
include same horizontal in
/-- The full installed frame (including the transported height and
weak columns) reads the same original stress as the early packet. Its
unique normal coefficients consequently obey the inverse-transpose
law in every other system of output coordinates. As for electedFrame_rank, the rotation enters only
through its surjectivity on each held kernel. -/
theorem electedFrame_reference_transpose (hf : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsolved : ContMDiff IM 𝓘(ℝ,Rows → ℝ) ∞ (solvedScalarFamily layout₀ ds base₀ ε))
    (hs : 1≤strength) (rangeσ : ∀ j, Set.range (σ j) ⊆ Icc 0 1)
    (marked : ∀ j, tsupport (d j) ⊆ interior {x | σ j x=1})
    (b : Basis (Fin n) ℝ Model)
    (metric : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b metric weight rad)
    (rot : ∀ k : PaidMark n M (materialPulseLower 4) (materialPulseUpper 4),
      Surjective (frameCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)
        materialRad baseField rot₀ k))
    (c : M) (center : Model)
    (s : FiniteInstallationFamily.Scale) (y : Model) (hy : center+(s:ℝ) • y ∈ (extChartAt IM c).target) :
    let inv := (extChartAt IM c).symm
    let point := fun v : Model => center+(s:ℝ) • v
    let r := point y
    let x := inv r
    let hx : x ∈ (extChartAt IM c).source := (extChartAt IM c).map_target hy
    let mark : PaidMark n M (materialPulseLower 4) (materialPulseUpper 4) := (x,angles₀ s x,prePulse x)
    let G := nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε mark
    let P : OldLine n → FourEnergy →ₗ[ℝ] Nrm x := fun l => (preCol l x).toLinearMap
    let R := originalFourierResidual (I:=IM) «D» raw z sf ds x P mark.2.1
    let T := chartFourier inv
    let H := materialChartDebit debit inv
    let L := fun v : Model => splitAt (inv v)
    let packet := carriedMainPacket T H L id
    let F := fullFrame inv point
    let full := installedFrameContraction b hx (fun v w =>
      F.model strength point y v w + F.reader strength y (packetAcceleration packet center s y v w))
    let early := (completePacketOperator names (basis x) G R).toContinuousLinearMap
    let late := full.toContinuousLinearMap
    late=early ∧ Surjective early ∧ ∀ (L : Old x →L[ℝ] ℝ),L∈(NativeNormalCoefficients.transposeReading late).range →
      let a := NativeNormalCoefficients.coefficients early L
      (∀ Q,∑ j,a j*late Q j=L Q) ∧
      (∀ e : Fin q → ℝ,(∀ Q,∑ j,e j*late Q j=L Q) → e=a) ∧
      ∀ Y : (Fin q → ℝ) ≃L[ℝ] (Fin q → ℝ),
        NativeNormalCoefficients.coefficients (Y.toContinuousLinearMap.comp late) L =
          NativeNormalCoefficients.pairedTranspose Y.symm.toContinuousLinearMap a := by
  intro inv point r x hx mark G P R T H L packet F full early late
  have pulseEq : pulse₁=prePulse :=
    incomingPulseMark_eq_weights data₁ graphCols graph₀ prior graphValid
      (realize_carries data₁ graphCols graph₀ radii slopes rp up graphValid gap «D».beforePulse) rp bound₄
  obtain ⟨shape,_⟩ := electedFrame_original_stress («D» := «D») (raw := raw) (z := z) (seed := seed)
    (m := m) (ρ := ρ) (sf := sf) (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code)
    (σ := σ) (strength := strength) (weight := weight) (u := u) (height := height) (h₀ := h₀)
    (hu := hu) (hh := hh) (hi := hi) (door := door) (weak := weak) (fields := fields)
    (radii := radii) (slopes := slopes) (rp := rp) (up := up) (gap := gap)
    (names := names) (S := S) (basis := basis) (same := same) (horizontal := horizontal)
    (Radii := Radii) (baseField := baseField) (spray := spray) (rotation := rot₀)
    (ord := ord) (pulseRatio := pulseRatio) (terminalRatio := terminalRatio)
    hf hsolved hs rangeσ marked b c center s y hy
  let referenceAt (p : M → Icc (materialPulseLower 4) (materialPulseUpper 4)) :=
    let τ := fun v => physicalPulseCoordinate (And.left (And.right (materialPulseInterval 4))) (p v)
    let field := SliceCoordinates.electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code ord₄ materialRad baseField spray rot₀ τ
    completePacketOperator names (basis x)
      (nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε (x,angles₀ s x,p x))
      (originalFourierResidual (I := IM) «D» raw z sf ds x (fun l => (field l x).toLinearMap) (angles₀ s x))
  have realised : full=referenceAt pulse₁ := shape
  rw [pulseEq] at realised
  have mapEq : full=completePacketOperator names (basis x) G R := realised
  have sameRead : late=early := by
    apply ContinuousLinearMap.ext
    intro Q
    exact LinearMap.congr_fun mapEq Q
  have held : ExactHeldMap n G := ((geom.choose_spec.2.2.1 mark).1).1
  have agree : R.domRestrict G.ker =
      (frameCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f) materialRad baseField rot₀ mark).toLinearMap :=
    electedSlice_compression «D» raw z m ρ sf θ d ds ε δ C code (materialPulseInterval 4).2.1
      materialRad baseField spray rot₀ prePulse x (angles₀ s x)
  have cover : Surjective (R.domRestrict G.ker) := by
    rw [agree]
    exact rot mark
  have onto : Surjective early := packetStratumRows_onto names (basis x) G R held.1 cover
  refine ⟨sameRead,onto,?_⟩
  rw [sameRead]
  intro L₀ admiss a
  exact ⟨NativeNormalCoefficients.coefficients_equation early onto L₀ admiss,
    fun e h => (NativeNormalCoefficients.coefficients_unique early onto L₀ e h).symm,
    fun Y => NativeNormalCoefficients.coefficients_change_of_output Y early onto L₀ admiss⟩

end Complete

#print axioms electedFrame_reference_transpose
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open NativeStress NativeStress.ElectedRows
open FlagStarRows Continuation Incidence Incidence.OldRows Incidence.FundedInventory Incidence.FundedGraph
  Incidence.PhysicalRegister Incidence.SharpBaseline Incidence.MasterGroup Incidence.DetectorElection
  Incidence.FundedBaseline Incidence.ActualCopies DenseFundedCharacters DenseRewrittenFunding Stress
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.TerminalShapeBudget Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open Endpoint SignedPencils.P04 CriticalEmbedding.Coefficients.NativeStress.ElectedRows.PacketColumns
open scoped AtlasParameterInstances

private theorem transpose_register_speed
    {E V P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace P] [ChartedSpace E P]
    [T2Space P] [IsManifold 𝓘(ℝ,E) ∞ P]
    {c x : P} (hx : x ∈ (extChartAt 𝓘(ℝ,E) c).source) (g : P → V)
    (hg : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ g) (v : E) :
    fderiv ℝ (g ∘ (extChartAt 𝓘(ℝ,E) c).symm) (extChartAt 𝓘(ℝ,E) c x) v =
      mvfderiv 𝓘(ℝ,E) g x ((chart_tangent_equiv hx).choose.symm v) := by
  let e := extChartAt 𝓘(ℝ,E) c
  let T := (chart_tangent_equiv hx).choose
  have diff : DifferentiableAt ℝ (g ∘ e.symm) (e x) :=
    (((hg.comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn).contDiffAt
      ((isOpen_extChartAt_target (I := 𝓘(ℝ,E)) c).mem_nhds (e.map_source hx))).differentiableAt (by simp)
  have he : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) e x :=
    mdifferentiableAt_extChartAt (by simpa only [extChartAt_source] using hx)
  have repr : (g ∘ e.symm) ∘ e =ᶠ[𝓝 x] g :=
    Filter.mem_of_superset (extChartAt_source_mem_nhds' hx) fun y hy => congrArg g (e.left_inv hy)
  have chain : mvfderiv 𝓘(ℝ,E) g x =
      (fderiv ℝ (g ∘ e.symm) (e x)).comp (mvfderiv 𝓘(ℝ,E) e x) := by
    have same : mvfderiv 𝓘(ℝ,E) ((g ∘ e.symm) ∘ e) x = mvfderiv 𝓘(ℝ,E) g x := by
      apply ContinuousLinearMap.ext
      intro w
      exact DFunLike.congr_fun (repr.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,V))) w
    rw [←same,mvfderiv_comp x diff.mdifferentiableAt he,mvfderiv_eq_fderiv] <;> rfl
  have tangent : mvfderiv 𝓘(ℝ,E) e x (T.symm v) = v :=
    (DFunLike.congr_fun (chart_tangent_equiv hx).choose_spec.symm (T.symm v)).trans (T.apply_symm_apply v)
  rw [chain,ContinuousLinearMap.comp_apply,tangent]

/-- For arbitrary material coordinates, without a rotation hypothesis,
the complete row map is onto exactly when its paid part and its restriction
to the original paid kernel are both onto. -/
theorem complete_packet_surjective_iff {h m₀ r : ℕ} {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (names : Fin h ≃ Fin m₀ ⊕ (Unit ⊕ Fin r)) (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W)
    (G : V →ₗ[ℝ] (Fin (m₀+1) → ℝ)) (R : V →ₗ[ℝ] W) :
    Surjective (completePacketOperator names basis G R) ↔
      Surjective G ∧ Surjective (R.domRestrict G.ker) := by
  constructor
  · intro onto
    have solve (y : Fin (m₀+1) → ℝ) (w : W) : ∃ v, G v = y ∧ R v = w := by
      obtain ⟨v,hv⟩ := onto (completePacketCoordinates names basis (y,w))
      have eq : (G v,R v) = (y,w) :=
        (completePacketCoordinates names basis).injective
          ((completePacketCoordinates_read names basis G R v).trans hv)
      exact ⟨v,congrArg Prod.fst eq,congrArg Prod.snd eq⟩
    constructor
    · intro y
      obtain ⟨v,hv,_⟩ := solve y 0
      exact ⟨v,hv⟩
    · intro w
      obtain ⟨v,hv,hw⟩ := solve 0 w
      exact ⟨⟨v,hv⟩,hw⟩
  · rintro ⟨paid,weak⟩
    intro target
    obtain ⟨⟨y,w⟩,ht⟩ := (completePacketCoordinates names basis).surjective target
    obtain ⟨v,hv⟩ := paid y
    obtain ⟨u,hu⟩ := weak (w - R v)
    change R u.val = w - R v at hu
    have eq : (G (u.val + v),R (u.val + v)) = (y,w) := by
      rw [map_add, show G u.val = 0 from u.property, zero_add, hv, map_add, hu, sub_add_cancel]
    refine ⟨u.val + v, ?_⟩
    exact (completePacketCoordinates_read names basis G R (u.val + v)).symm.trans
      ((congrArg (completePacketCoordinates names basis) eq).trans ht)

private theorem transpose_packet_iff {h m r : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r)) (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W)
    (G : V →ₗ[ℝ] (Fin (m+1) → ℝ)) (R : V →ₗ[ℝ] W) (L : V →ₗ[ℝ] ℝ) (paid : Surjective G) :
    let F := completePacketOperator names basis G R
    let e := NativeNormalCoefficients.coefficients F.toContinuousLinearMap L.toContinuousLinearMap
    (Surjective F ∧ ((∀ T : F.ker,L T.val=0) ↔
      (∀ T,∑ j,e j*F T j=L T) ∧
      (∀ T : G.ker,weakNormalCovector names basis e (R T.val)=L T.val) ∧
      ∀ e' : Fin h → ℝ,(∀ T,∑ j,e' j*F T j=L T) → e'=e)) ↔ Surjective (R.domRestrict G.ker) := by
  intro F e
  constructor
  · intro hsol
    exact ((complete_packet_surjective_iff names basis G R).mp hsol.1).2
  intro ontoR
  have onto : Surjective F := (complete_packet_surjective_iff names basis G R).mpr ⟨paid,ontoR⟩
  refine ⟨onto,?_,?_⟩
  · intro kernel
    obtain ⟨e',rep,one⟩ := (packetNormalCoefficient_iff F onto L).mpr kernel
    have same : e=e' := NativeNormalCoefficients.coefficients_unique F.toContinuousLinearMap onto
      L.toContinuousLinearMap e' rep
    rw [same]
    exact ⟨rep,(weakNormalCovector_unique names basis G R ontoR L e' rep).1,one⟩
  · rintro ⟨rep,-,-⟩ T
    rw [←rep T.val,show F T.val=0 from T.property]
    simp

private theorem read_estimate {X Z W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (a : Z →L[ℝ] ℝ) (b : W →L[ℝ] ℝ) (H J : X →L[ℝ] Z) (R T : X →L[ℝ] W)
    (Q : X) (s B₁ B₂ r : ℝ) (hH : ‖s • H-J‖≤s*B₁*r) (hR : ‖s • R-T‖≤s*B₂*r) :
    |s*(a (H Q)+b (R Q))-(a (J Q)+b (T Q))| ≤ s*(‖a‖*B₁+‖b‖*B₂)*r*‖Q‖ := by
  have eval₁ : a ((s • H-J) Q)=s*a (H Q)-a (J Q) := by
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,map_sub,map_smul,smul_eq_mul]
  have eval₂ : b ((s • R-T) Q)=s*b (R Q)-b (T Q) := by
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,map_sub,map_smul,smul_eq_mul]
  have first := (a.le_opNorm ((s • H-J) Q)).trans (mul_le_mul_of_nonneg_left
    (((s • H-J).le_opNorm Q).trans (mul_le_mul_of_nonneg_right hH (norm_nonneg Q))) (norm_nonneg a))
  have second := (b.le_opNorm ((s • R-T) Q)).trans (mul_le_mul_of_nonneg_left
    (((s • R-T).le_opNorm Q).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg Q))) (norm_nonneg b))
  calc
    _ = |a ((s • H-J) Q)+b ((s • R-T) Q)| := by rw [eval₁,eval₂]; congr 1; ring
    _ ≤ |a ((s • H-J) Q)|+|b ((s • R-T) Q)| := abs_add_le _ _
    _ ≤ _ := (add_le_add first second).trans_eq (by ring)


attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance packet_relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance packet_sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance packet_compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => (Fin (n/20) → Real.Angle)
local notation "Arr" => FourColumnFamily n Amb
private local instance packet_oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance packet_oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance packet_oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
private local instance packet_normalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _

open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "Label" => Fin (4*n)
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => SliceCoordinates.sprayLabel n

local notation "lo₄" => materialPulseLower 4
local notation "hi₄" => materialPulseUpper 4
local notation "width" => (And.left (And.right (materialPulseInterval 4)))
local notation "axis" => fundedTorusAxis n
local notation "Φ" => masterSlowMap axis raw
local notation "Hold" => nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε

/-- Chart speeds and intrinsic material speeds agree in the complete
original register. -/
theorem masterSpeed_in_chart (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (c x : M) (hx : x∈(extChartAt IM c).source) (v : Model) :
    fderiv ℝ (Φ ∘ (extChartAt IM c).symm) (extChartAt IM c x) v=
      mvfderiv IM Φ x ((chart_tangent_equiv hx).choose.symm v) := by
  exact transpose_register_speed hx Φ (masterSlowMap_smooth axis raw hf) v

variable (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : SliceCoordinates.NativePhysicalSprayAt (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    («D» := «D») (code := code) (f := f) raw z m ρ sf θ d ds ε δ C (le_of_lt (And.left (And.right (materialPulseInterval 4)))) radius B)
  (q : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)

local notation "A" => frameRawDecode (n := n) q
local notation "Col" => SliceCoordinates.electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code (le_of_lt (And.left (And.right (materialPulseInterval 4)))) radius B spray A

/-- Without fixing an elected rotation, full recovery at this mark is
equivalent to surjectivity of the material compression at this mark. -/
theorem physical_transpose_solution_iff (weight : Fin 4 → M → ℝ) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (p : M → Icc lo₄ hi₄) (x : M) (a : Angles) {h r : ℕ}
    (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r)) (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm x)
    (ξ η : TangentSpace IM x →L[ℝ] ℝ) :
    let t := fun y => physicalPulseCoordinate width (p y)
    let G := Hold (x,a,p x)
    let R := originalFourierResidual (I := IM) «D» raw z sf ds x (fun l => (Col t l x).toLinearMap) a
    let F := completePacketOperator names basis G R
    let L := packetPolarRow x ξ η
    let e := NativeNormalCoefficients.coefficients F.toContinuousLinearMap L.toContinuousLinearMap
    (Surjective F ∧ ((∀ T : F.ker,L T.val=0) ↔
      (∀ T,∑ j,e j*F T j=L T) ∧
      (∀ T : G.ker,weakNormalCovector names basis e (R T.val)=L T.val) ∧
      ∀ e' : Fin h → ℝ,(∀ T,∑ j,e' j*F T j=L T) → e'=e)) ↔
      Surjective (frameCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)
        radius B A (x,a,p x)) := by
  intro t G R F L e
  have held : ExactHeldMap n G := ((geom.choose_spec.2.2.1 (x,a,p x)).1).1
  have agree : R.domRestrict G.ker =
      (frameCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f) radius B A (x,a,p x)).toLinearMap :=
    electedSlice_compression «D» raw z m ρ sf θ d ds ε δ C code width radius B spray A p x a
  refine (transpose_packet_iff names basis G R L held.1).trans ?_
  rw [agree] <;> rfl

/-- Both readings act on a fixed reference space at the nominated
point. Projecting the horizontal part there extends the physical
covector without choosing a normal frame at any other point. -/
def physicalPaidReader {h m₀ r : ℕ} (names : Fin h ≃ Fin m₀ ⊕ (Unit ⊕ Fin r))
    (e : Fin h → ℝ) : EuclideanSpace ℝ (Fin (m₀+1)) →L[ℝ] ℝ :=
  (paidNormalCovector names e).toContinuousLinearMap.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m₀+1) => ℝ)).toContinuousLinearMap

def physicalWeakReader (x : M) {h m₀ r : ℕ} (names : Fin h ≃ Fin m₀ ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm x) (e : Fin h → ℝ) : Amb →L[ℝ] ℝ :=
  (weakNormalCovector names basis e).toContinuousLinearMap.comp (Nrm x).orthogonalProjectionOnto

theorem physicalWeakReader_on_normal (x : M) {h m₀ r : ℕ} (names : Fin h ≃ Fin m₀ ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm x) (e : Fin h → ℝ) (v : Nrm x) :
    physicalWeakReader (f := f) x names basis e (v:Amb) = weakNormalCovector names basis e v := by
  change weakNormalCovector names basis e ((Nrm x).orthogonalProjectionOnto v)=_
  rw [(Nrm x).orthogonalProjectionOnto_mem_subspace_eq_self v]

section Trace

variable {N : ℕ} (data : Recipe M «D».beforePulse 4) (cols : InitialColumns M N «D».beforePulse 4)
  (initial : M → CriticalEmbedding.E N) (st : State M N) (valid : cols.Valid (n := n) data initial)
  (carry : Carries (n := n) initial st) (rp : Installation.FiniteInstallationFamily.Scale) (c : M)

local notation "pulse" => incomingPulseMark data cols initial st valid carry rp
local notation "time" => (fun x : M => physicalPulseCoordinate width (pulse x))
local notation "chart" => extChartAt IM c
local notation "p₀" => (fun u : Model => (pulse ((chart).symm u)).val)
local notation "φ" => (Φ ∘ (chart).symm)
local notation "H" => nativeIntegerHeldChart (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    («D» := «D») (code := code) b c raw z m ρ θ d ds δ C ε
local notation "R" => rotatedChartResidual «D» raw z m ρ sf θ d ds ε δ C code (le_of_lt (And.left (And.right (materialPulseInterval 4)))) radius B spray A time b c

/-- The two slow errors in the complete elected frame, tested by the
same physical normal coefficient e. The price is set before the terminal
width. All normal frames and coordinate vectors occur after the point. -/
theorem physical_transpose_slow_price
    (hw : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data.weight i)) (hp : ContMDiff IM 𝓘(ℝ,ℝ) ∞ data.pulsePhase)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hd : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hs : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ (nativeWindowSolution «D» raw z m ρ θ ds ε))
    (K : Set M) (hK : IsCompact K) (subK : K⊆(chart).source) :
    ∃ B₁ B₂ : ℝ,0<B₁ ∧ 0<B₂ ∧ ∀ x∈K,∀ s : ℝ,0<s →
      ∀ (r h : ℕ) (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
        (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm x) (e : Fin h → ℝ)
        (Q : StressCoordinateModel n) (v : Model),
      let u := chart x
      let a := centeredMaterialAngle Φ s x
      let J := physicalPaidReader names e
      let T := physicalWeakReader (f := f) x names basis e
      let dG := fderiv ℝ (scaledMaterialTrace H φ p₀ s u a) u v
      let dR := fderiv ℝ (scaledMaterialTrace R φ (fun _ => 0) s u a) u v
      let fastG := fderiv ℝ H (u,a,p₀ u) (0,fderiv ℝ φ u v,0)
      let fastR := fderiv ℝ R (u,a,0) (0,fderiv ℝ φ u v,0)
      |s*(J (dG Q)+T (dR Q))-(J (fastG Q)+T (fastR Q))| ≤
        s*(‖J‖*B₁+‖T‖*B₂)*‖v‖*‖Q‖ := by
  obtain ⟨B₁,p₁,est₁⟩ := incoming_held_slow_bound «D» raw z m ρ θ d ds ε δ C code b c
    data cols initial st valid carry rp hw hp hf hd hs K hK subK
  have ht := normalizedIncoming_smooth «D» data cols initial st valid carry rp hw hp
  obtain ⟨B₂,p₂,est₂⟩ := rotatedResidual_slow_bound «D» raw z m ρ sf θ d ds ε δ C code (le_of_lt (And.left (And.right (materialPulseInterval 4)))) radius B spray
    A time b c hf hflag hsite ht K hK subK
  refine ⟨B₁,B₂,p₁,p₂,?_⟩
  intro x hx s hs' r h names basis e Q v u a J T dG dR fastG fastR
  exact read_estimate J T dG fastG dR fastR Q s B₁ B₂ ‖v‖ (est₁ x hx s hs' v) (est₂ x hx s hs' v)

/-- At every point the fast part in the preceding estimate is the
polarized cubic from the elected weak columns and the complete paid
master packet. The stress chart and both normal reads are those used
in the slow estimate. -/
theorem physical_transpose_fast_value
    (hw : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data.weight i)) (hp : ContMDiff IM 𝓘(ℝ,ℝ) ∞ data.pulsePhase)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hd : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hs : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ (nativeWindowSolution «D» raw z m ρ θ ds ε))
    (x : M) (hx : x∈(chart).source) (s : ℝ) {r h : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm x) (e : Fin h → ℝ) (Q : StressCoordinateModel n) (v : Model) :
    let u := chart x
    let a := centeredMaterialAngle Φ s x
    let angle := physicalTorusPhase Φ s x
    let «ω» := fderiv ℝ φ u v
    let tangent := (chart_tangent_equiv hx).choose.symm v
    let stress := originalStressFrame (I := IM) b c x hx Q
    let cg := fderiv ℝ H (u,a,p₀ u) (0,«ω»,0)
    let cr := fderiv ℝ R (u,a,0) (0,«ω»,0)
    physicalPaidReader names e (cg Q)+physicalWeakReader (f := f) x names basis e (cr Q) =
      paidNormalCovector names e (fastHeldRows «D» raw z d δ C code x stress angle «ω») +
      ∑ l,installedOptionalMask «D» sf ds l x * originalSquare (I := IM) x (terminalCovector «D» raw z x l) stress *
        terminalCovector «D» raw z x l tangent *
        weakNormalCovector names basis e (fastFourierColumn z (fun j => Col time j x) angle l) := by
  intro u a angle «ω» tangent stress cg cr
  have ht := normalizedIncoming_smooth «D» data cols initial st valid carry rp hw hp
  have lift : (fun j => (a j:Real.Angle))=angle := funext fun j => Real.Angle.coe_toReal _
  have rate : «ω»=mvfderiv IM Φ x tangent := masterSpeed_in_chart «D» raw hf c x hx v
  have pmark : p₀ u=(pulse x).val := congrArg (fun y => (pulse y).val) ((chart).left_inv hx)
  have paid (i : Fin («D».beforePulse+1)) : (cg Q) i=fastHeldRows «D» raw z d δ C code x stress angle «ω» i := by
    change (fderiv ℝ H (u,a,p₀ u) (0,«ω»,0)) Q i=_
    rw [pmark,←lift]
    exact held_chart_angular_read «D» raw z m ρ θ d ds ε δ C code b c hf hd hs (le_of_lt (And.left (And.right (materialPulseInterval 4)))) x hx (pulse x) a «ω» Q i
  have weak := rotatedResidual_angular_read «D» raw z m ρ sf θ d ds ε δ C code (le_of_lt (And.left (And.right (materialPulseInterval 4)))) radius B spray
    A time b c hf hflag hsite ht x hx a tangent Q
  simp only [←rate,lift] at weak
  change paidNormalCovector names e (fun i => cg Q i)+physicalWeakReader (f := f) x names basis e (cr Q)=_
  rw [funext paid]
  congr 1
  change physicalWeakReader (f := f) x names basis e ((fderiv ℝ R (u,a,0) (0,«ω»,0)) Q)=_
  have readNormal (w : Nrm x) :
      physicalWeakReader (f := f) x names basis e ((Nrm x).subtypeL w) =
        weakNormalCovector names basis e w :=
    physicalWeakReader_on_normal (f := f) x names basis e w
  rw [weak,readNormal,map_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [map_smul,smul_eq_mul]

end Trace

#print axioms transpose_register_speed
#print axioms transpose_packet_iff
#print axioms read_estimate

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
