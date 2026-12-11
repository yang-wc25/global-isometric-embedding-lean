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
law in every other system of output coordinates. As for electedFrame_rank, the rotation enters only\nthrough its surjectivity on each held kernel. -/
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
  have mapEq : full=completePacketOperator names (basis x) G R := realised.trans (congrArg referenceAt pulseEq)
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
