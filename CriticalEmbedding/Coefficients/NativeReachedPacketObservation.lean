import CriticalEmbedding.Coefficients.NativeCenteredPacketObservation
import CriticalEmbedding.Coefficients.NativeFourPartStressModel
import CriticalEmbedding.Coefficients.NativeElectedFrameRank

/-! The same full operator and reference-normal observation on the
actual scaled terminal chart, including the current incoming pulse. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open NativeStress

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

variable (D : NativeInventory IM M n pos) {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ)
  (z : NativeInteger n pos Nmin) (seed : UnitReferenceSeed (E := Model) f)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)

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
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))


open Endpoint Convergence NewBatch01 NewBatch06 NewBatch09 Correction.IntegerCarriers Reference
open Installation.NativeAccelerationJets

local notation "target₀" => upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n))
local notation "layout₀" => CoupledQuint.measuring pos D.name target₀ (paidSiteColor (n := n))
local notation "base₀" => fun (x : M) (i : Fin (D.beforePulse+1)) =>
  restoredScalarList pos (fundedTorusAxis n) z m D.name ρ θ raw i x
local notation "angles₀" s x => physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) s x


open Endpoint SignedPencils.P04
section Complete

local notation "Rows" => Fin (D.beforePulse+1)
local notation "Rest" => Fin ((2*n-1)-n)
local notation "Target" => CriticalEmbedding.E ((2*n-1)+(D.beforePulse+1))

variable (σ : RetainedSite n (D.beforePulse+1) → M → ℝ)
  (strength : ℝ) (weight : Fin 4 → M → ℝ)
  (u : M → ReferenceAmbient n) (height : M → CriticalEmbedding.E (D.beforePulse+1)) (h₀ : ℝ)
  (hu : ContMDiff IM 𝓘(ℝ,ReferenceAmbient n) ∞ u)
  (hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (D.beforePulse+1)) ∞ height)
  (hi : ∀ x, Injective (mfderiv IM 𝓘(ℝ,ReferenceAmbient n) u x))
  (door : ProjectionDoor (n := n) f u) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)
local notation "mem₄" => (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x)
local notation "bound₄" => (fun i x => (fields.2.1 i x).2)
local notation "unit₄" => fields.2.2.2.2.1

local notation "data₁" => innerPulseRecipe D raw z m ρ θ ds σ ε strength weight
local notation "graph₀" => Reference.referenceGraph u height h₀
local notation "graphCols" => actualGraphColumns data₁ f u height h₀ hi door weak mem₄
local notation "graphValid" => actualGraphColumns_valid data₁ f u height h₀ hu hh hi door weak mem₄ bound₄ unit₄
local notation "refMap" => graphRegisteredResidual data₁ f u height h₀ hu hh hi door weak mem₄

variable (radii : Fin D.beforePulse → Scale) (slopes : Fin D.beforePulse → ℝ) (rp : Scale) (up : ℝ)
local notation "states" => realize (n := n) data₁ graphCols graph₀ radii slopes rp up
variable (gap : ∀ j ≤ D.beforePulse, ProjectionDoor (n := n) (states j).F (states (j+1)).F)
local notation "endState" => states (D.beforePulse+1)
local notation "endCarry" => realize_carries data₁ graphCols graph₀ radii slopes rp up graphValid gap (D.beforePulse+1)
local notation "prior" => states D.beforePulse
local notation "pulse₁" => incomingPulseMark data₁ graphCols graph₀ prior graphValid
  (realize_carries data₁ graphCols graph₀ radii slopes rp up graphValid gap D.beforePulse) rp
local notation "splitAt" => realizedTerminalSplit data₁ f u height h₀ hu hh hi door weak mem₄ bound₄ unit₄ radii slopes rp up gap
local notation "fraction" => fun i : Fin D.beforePulse => donorFraction σ target₀ i.castSucc

variable {q : ℕ} (names : Fin q ≃ Fin D.beforePulse ⊕ (Unit ⊕ Rest))
  (S : ∀ x, CriticalEmbedding.E q →ₗᵢ[ℝ] normalSpace (I := IM) graph₀ x)
  (basis : ∀ x, CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x)
  (same : recipeInitialColumns names graph₀ S graphCols.weak = graphCols)
  (horizontal : ∀ x (j : Rest), (S x ((EuclideanSpace.basisFun (Fin q) ℝ) (names.symm (.inr (.inr j))))).val =
    (refMap x (basis x ((EuclideanSpace.basisFun Rest ℝ) j))).val)

local notation "carried" => recipeCarriedAxes graph₀ S endState endCarry
local notation "pulseVector" => fun x => pulseK data₁ graphCols prior (x,(rp:ℝ)⁻¹*data₁.pulsePhase x)
local notation "fullFrame" inv point => recipeTerminalFrame names data₁ fraction inv point
  (fun y => carried (inv (point y))) pulseVector

local notation "ord₄" => (materialPulseInterval 4).2.1.le
local notation "time₁" => (fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1 (pulse₁ x))
local notation "Amb" => ReferenceAmbient n
local notation "Arr" => FourColumnFamily n Amb

variable (Radii : OldLine n → M → ℝ) (baseField : M×ℝ → Arr)
local notation "materialRad" => (fun (i : OldLine n) (v : M×ℝ) => Radii i v.1)
variable (spray : NativePhysicalSprayAt D raw z m ρ sf θ d ds ε δ C code (f := f) ord₄ materialRad baseField)
  (parameter : Fin (finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] Amb)) → ℝ)
  (ord : Fin D.beforePulse → ℝ) (pulseRatio terminalRatio : ℝ)
local notation "electedField" => electedSliceColumn D raw z m ρ sf θ d ds ε δ C code
  ord₄ materialRad baseField spray (materialRawDecode parameter) time₁
local notation "chartFourier" π => electedChartFourier D raw z m ρ sf θ d ds ε δ C code seed
  ord₄ materialRad baseField spray (materialRawDecode parameter) time₁ π
local notation "debit" => electedInnerDebit D raw z m ρ sf θ d ds ε δ C code σ weight weak fields
  Radii ord pulseRatio terminalRatio strength


variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]
local notation "decode₀" => materialRawDecode (n := n) parameter
local notation "preCarry" => realize_carries data₁ graphCols graph₀ radii slopes rp up graphValid gap D.beforePulse
local notation "obs" b c j s anchor =>
  centeredShapeObservation b D raw z m ρ sf θ d ds ε δ C code materialRad baseField spray parameter c
    data₁ graphCols graph₀ prior graphValid preCarry rp j s anchor

include same horizontal in
/-- The named terminal model and the smooth observation have identical
kernels on a whole neighborhood. The factor at the base point is the
actual named frame on the original reference-normal subspace. -/
theorem elected_model_observation_germ (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsolved : ContMDiff IM 𝓘(ℝ,Rows → ℝ) ∞ (solvedScalarFamily layout₀ ds base₀ ε))
    (hs : 1≤strength) (rangeσ : ∀ h,range (σ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | σ h x=1})
    (b : Basis (Fin n) ℝ Model)
    (metric : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry D raw z seed m ρ sf θ d ds ε δ C code b metric weight rad)
    (rot : OriginalFourRotation b D raw z m ρ sf θ d ds δ C code ε ord₄ materialRad baseField imm parameter)
    (c : M) (center : Model) (s : Scale) (y : Model)
    (hy : center+(s:ℝ) • y ∈ (extChartAt IM c).target) :
    let inv := (extChartAt IM c).symm
    let point := fun v : Model => center+(s:ℝ) • v
    let x := inv (point y)
    let T := chartFourier inv
    let H := materialChartDebit debit inv
    let L := fun v : Model => splitAt (inv v)
    let packet := carriedMainPacket T H L id
    let F := fullFrame inv point
    let model := fun v : Model => terminalTensorStressRead j
      (F.model strength point v+readTensor (F.reader strength v) (packetAcceleration packet center s v))
    let observed := fun v : Model => obs b c j (s:ℝ) x (point v)
    let carrier := completeObservationMap names (Nrm x) (basis x)
    Surjective (model y) ∧ model y=carrier.comp (observed y) ∧
      ∀ᶠ v in 𝓝 y,(model v).ker=(observed v).ker := by
  classical
  intro inv point x T H L packet F model observed carrier
  let chart := extChartAt IM c
  let mark (v : Model) : PaidMark n M (materialPulseLower 4) (materialPulseUpper 4) :=
    (inv (point v),angles₀ s (inv (point v)),pulse₁ (inv (point v)))
  let G (v : Model) := nativeOriginalHeldOperator D raw z m ρ θ d ds δ C code ε (mark v)
  let R (v : Model) := originalFourierResidual D raw z sf ds (inv (point v))
    (fun l => (electedField l (inv (point v))).toLinearMap) (mark v).2.1
  let V (v : Model) := completePacketOperator names (basis (inv (point v))) (G v) (R v)
  have eqShape (v : Model) (hv : point v∈chart.target) :
      model v=chartNamedShape j (chart.map_target hv) (V v) := by
    apply ContinuousLinearMap.ext
    intro Q
    ext i
    exact elected_packet_tensor_original (D:=D) (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
      (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
      (names:=names) (S:=S) (basis:=basis) (same:=same) (horizontal:=horizontal)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (rotation:=decode₀)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio)
      j hf hsolved hs rangeσ marked b c center s v hv Q i
  have compare (v : Model) (hv : point v∈chart.target) :
      model v=(completeObservationMap names (Nrm (inv (point v))) (basis (inv (point v)))).comp (observed v) ∧
        (model v).ker=(observed v).ker := by
    rw [eqShape v hv]
    have window := centeredShapeObservation_named b D raw z m ρ sf θ d ds ε δ C code
      materialRad baseField spray parameter c data₁ graphCols graph₀ prior graphValid preCarry rp j
      (s:ℝ) x (inv (point v)) (chart.map_target hv) hf hsolved names (basis (inv (point v)))
    simpa only [chart.right_inv hv] using window
  have onto : Surjective (V y) := by
    apply completePacketOperator_onto names (basis x) (G y) (R y) ((geom.choose_spec.2.2.1 (mark y)).1).1
    have eq := electedSlice_compression D raw z m ρ sf θ d ds ε δ C code
      (materialPulseInterval 4).2.1 materialRad baseField spray decode₀ pulse₁ x (angles₀ s x)
    change (R y).domRestrict (G y).ker =
      (materialCompression D raw z m ρ sf θ d ds ε δ C code (f := f) materialRad baseField decode₀ (mark y)).toLinearMap at eq
    rw [eq]
    exact (rot.2.1 (mark y)).2
  have op : IsOpen (point ⁻¹' chart.target) :=
    (isOpen_extChartAt_target (I:=IM) c).preimage (continuous_const.add (continuous_const.smul continuous_id))
  exact ⟨(eqShape y hy).symm ▸ chartNamedShape_onto j (chart.map_target hy) (V y) onto,
    (compare y hy).1,(op.mem_nhds hy).mono fun v hv => (compare v hv).2⟩

end Complete
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
