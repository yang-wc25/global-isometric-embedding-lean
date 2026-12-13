import CriticalEmbedding.Coefficients.NativeElectedKernelPencil
import CriticalEmbedding.Coefficients.NativeElectedTransposeRead
import CriticalEmbedding.Coefficients.NativeNormalizedPacketPrice
import CriticalEmbedding.Coefficients.KernelJetTransport
import CriticalEmbedding.Coefficients.NativePolarSeedElection
import CriticalEmbedding.Coefficients.NativeFourPartStressModel
import CriticalEmbedding.Coefficients.NativeElectedFrameRank
import CriticalEmbedding.Coefficients.NativeElectedTerminalReceipt

/-! The same full operator and reference-normal observation on the
actual scaled terminal chart, including the current incoming pulse. -/

noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 120000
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

private theorem reachedReaderBound
    {S V W : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (read : W →L[ℝ] ℝ) (carrier : V →L[ℝ] W) (G A : S →L[ℝ] V) (Q : S)
    {realized : W} {fast price : ℝ}
    (idn : realized = carrier (G Q)) (frozen : read (carrier (A Q)) = fast)
    (fee : ‖G-A‖ ≤ price) :
    ‖read realized - fast‖ ≤ ‖read.comp carrier‖*price*‖Q‖ := by
  let reader := read.comp carrier
  let err := G-A
  have val : read realized - fast = reader (err Q) := by
    rw [idn, ← frozen]
    simp only [reader,err,ContinuousLinearMap.comp_apply,ContinuousLinearMap.sub_apply,map_sub]
  rw [val]
  calc
    _ ≤ ‖reader‖*‖err Q‖ := reader.le_opNorm _
    _ ≤ ‖reader‖*(‖err‖*‖Q‖) :=
      mul_le_mul_of_nonneg_left (err.le_opNorm _) (norm_nonneg _)
    _ ≤ ‖reader‖*(price*‖Q‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right fee (norm_nonneg _)) (norm_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm

private theorem reachedFrameError {read speed frame value s L P A v q : ℝ}
    (hr : 0 ≤ read) (hs : 0 ≤ s) (hL : 0 ≤ L) (hv : 0 ≤ v) (hq : 0 ≤ q)
    (hvalue : 0 ≤ value) (paid : speed ≤ P * v) (turn : frame ≤ L * v) (base : value ≤ A) :
    read * (speed * q + s * frame * (value * q)) ≤ read * (P + s * L * A) * v * q := by
  calc
    _ ≤ read * ((P * v) * q + s * (L * v) * (A * q)) := by
      apply mul_le_mul_of_nonneg_left _ hr
      apply add_le_add (mul_le_mul_of_nonneg_right paid hq)
      exact mul_le_mul (mul_le_mul_of_nonneg_left turn hs)
        (mul_le_mul_of_nonneg_right base hq) (mul_nonneg hvalue hq) (mul_nonneg hs (mul_nonneg hL hv))
    _ = _ := by ring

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
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) :=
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

include same horizontal in
/-- The named terminal model and the smooth observation have identical
kernels on a whole neighborhood. The factor at the base point is the
actual named frame on the original reference-normal subspace. -/
theorem elected_model_observation_germ_with_frame (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsolved : ContMDiff IM 𝓘(ℝ,Rows → ℝ) ∞ (solvedScalarFamily layout₀ ds base₀ ε))
    (hs : 1≤strength) (rangeσ : ∀ h,range (σ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | σ h x=1})
    (b : Basis (Fin n) ℝ Model)
    (metric : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b metric weight rad)
    (rot : ElectedFourRotation b «D» raw z m ρ sf θ d ds δ C code ε ord₄ materialRad baseField imm parameter)
    (c : M) (center : Model) (s : Installation.FiniteInstallationFamily.Scale) (y : Model)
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
    let observed := fun v : Model => (obs b c j (s:ℝ) x) (point v)
    let carrier := completeObservationMap names (Nrm x) (basis x)
    Surjective (model y) ∧ model y=carrier.comp (observed y) ∧
      (∀ᶠ v in 𝓝 y,(model v).ker=(observed v).ker) ∧
      ∀ᶠ v in 𝓝 y,model v=(completeObservationMap names (Nrm (inv (point v)))
        (basis (inv (point v)))).comp (observed v) := by
  classical
  intro inv point x T H L packet F model observed carrier
  let chart := extChartAt IM c
  let mark (v : Model) : PaidMark n M (materialPulseLower 4) (materialPulseUpper 4) :=
    (inv (point v),angles₀ s (inv (point v)),pulse₁ (inv (point v)))
  let G (v : Model) := nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε (mark v)
  let R (v : Model) := originalFourierResidual «D» raw z sf ds (inv (point v))
    (fun l => (electedField l (inv (point v))).toLinearMap) (mark v).2.1
  let V (v : Model) := packetStratumRows names (basis (inv (point v))) (G v) (R v)
  have eqShape (v : Model) (hv : point v∈chart.target) :
      model v=chartNamedShape j (chart.map_target hv) (V v) := by
    apply ContinuousLinearMap.ext
    intro Q
    ext i
    exact elected_packet_tensor_original («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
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
    have window := centeredShapeObservation_named b «D» raw z m ρ sf θ d ds ε δ C code
      materialRad baseField spray parameter c data₁ graphCols graph₀ prior graphValid preCarry rp j
      (s:ℝ) x (inv (point v)) (chart.map_target hv) hf hsolved names (basis (inv (point v)))
    have back : extChartAt IM c (inv (point v)) = point v := chart.right_inv hv
    simpa only [back] using! window
  have onto : Surjective (V y) := by
    apply packetStratumRows_onto names (basis x) (G y) (R y) ((geom.choose_spec.2.2.1 (mark y)).1).1.1
    have eq := electedSlice_compression «D» raw z m ρ sf θ d ds ε δ C code
      (materialPulseInterval 4).2.1 materialRad baseField spray decode₀ pulse₁ x (angles₀ s x)
    change (R y).domRestrict (G y).ker =
      (frameCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f) materialRad baseField decode₀ (mark y)).toLinearMap at eq
    rw [eq]
    exact (rot.2.1 (mark y)).2
  have op : IsOpen (point ⁻¹' chart.target) :=
    (isOpen_extChartAt_target (I:=IM) c).preimage
      (show ContDiff ℝ ∞ point from contDiff_const.add (contDiff_id.const_smul (s:ℝ))).continuous
  have active : ∀ᶠ v in 𝓝 y, point v ∈ chart.target := op.mem_nhds hy
  exact ⟨(eqShape y hy).symm ▸ chartNamedShape_onto j (chart.map_target hy) (V y) onto,
    (compare y hy).1,active.mono (fun v hv => (compare v hv).2),
    active.mono (fun v hv => (compare v hv).1)⟩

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
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b metric weight rad)
    (rot : ElectedFourRotation b «D» raw z m ρ sf θ d ds δ C code ε ord₄ materialRad baseField imm parameter)
    (c : M) (center : Model) (s : Installation.FiniteInstallationFamily.Scale) (y : Model)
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
    let observed := fun v : Model => (obs b c j (s:ℝ) x) (point v)
    let carrier := completeObservationMap names (Nrm x) (basis x)
    Surjective (model y) ∧ model y=carrier.comp (observed y) ∧
      ∀ᶠ v in 𝓝 y,(model v).ker=(observed v).ker := by
  have all := elected_model_observation_germ_with_frame («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
      (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
      (names:=names) (S:=S) (basis:=basis) (same:=same) (horizontal:=horizontal)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio)
      j hf hsolved hs rangeσ marked b metric imm rad geom rot c center s y hy
  exact ⟨all.1,all.2.1,all.2.2.1⟩

local notation "Y" => StressCoordinateModel n
local notation "Paid" => CriticalEmbedding.E («D».beforePulse+1)
local notation "Φ" => masterSlowMap (fundedTorusAxis n) raw
local notation "O₀" b:arg c:arg => originalHistoryPacket b «D» raw z m ρ sf θ d ds ε δ C code
  materialRad baseField spray parameter c data₁ graphCols graph₀ prior graphValid preCarry rp

/-- Exact angular read and error estimate on the kernel of the physical
terminal model at one material observation. -/
def ElectedKernelJetReadAt (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (b : Basis (Fin n) ℝ Model) (c : M) (center : Model) (s : Installation.FiniteInstallationFamily.Scale) (y : Model)
    (hy : center+(s:ℝ) • y ∈ (extChartAt IM c).target) (price : ℝ) : Prop :=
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
    let observed := fun v : Model => (obs b c j (s:ℝ) x) (point v)
    let carrier := completeObservationMap names (Nrm x) (basis x)
    let u₀ := (extChartAt IM c) x
    let a := centeredMaterialAngle Φ (s:ℝ) x
    let φ := Φ ∘ inv
    let angular := fun v : Model => (joinPacketOperators (P₀ := Paid) (W₀ := Amb) (chartMaterialStressFrame j b c).symm.toContinuousLinearMap) (fderiv ℝ ((O₀ b c) u₀) a (fderiv ℝ φ u₀ v))
    (∀ v : Model, (fderiv ℝ model y v).comp (model y).ker.subtypeL =
      carrier.comp ((fderiv ℝ observed y v).comp (model y).ker.subtypeL)) ∧
    ∀ (Q : (model y).ker) (v : Model) (e : Fin q → ℝ),
      let read := chartOutputCovector e
      let here := (extChartAt IM c).map_target hy
      let tangent := (chart_tangent_equiv here).choose.symm v
      let stress := (originalChartTensorEquiv j here).symm (Q:Fibre)
      let torus := fun i => (a i : Real.Angle)
      let fast := physicalFastCovector «D» raw z sf d ds δ C code x stress torus
        (fun l => electedField l x) names (basis x) e tangent
      read (carrier (angular v (Q:Fibre))) = fast ∧
        ‖read (fderiv ℝ model y v (Q:Fibre))-fast‖ ≤
          ‖read.comp carrier‖*(price*((s:ℝ)+(s:ℝ)/(rp:ℝ))*‖v‖)*‖(Q:Fibre)‖

include same horizontal in
/-- The terminal model jet is read first on its true kernel. The
constant is bought from the normalized observation estimate on the
original compact chart; the paid reader is held at the marked point. -/
theorem elected_model_kernel_jet_price_of_frame (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsolved : ContMDiff IM 𝓘(ℝ,Rows → ℝ) ∞ (solvedScalarFamily layout₀ ds base₀ ε))
    (hs : 1≤strength) (rangeσ : ∀ h,range (σ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | σ h x=1})
    (b : Basis (Fin n) ℝ Model)
    (metric : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b metric weight rad)
    (rot : ElectedFourRotation b «D» raw z m ρ sf θ d ds δ C code ε ord₄ materialRad baseField imm parameter)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (wSmooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ ((data₁).weight i))
    (pSmooth : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data₁).pulsePhase)
    (c : M) (K : Set M) (compact : IsCompact K) (sub : K⊆(extChartAt IM c).source) :
    ∃ price>0,∀ (center : Model) (s : Installation.FiniteInstallationFamily.Scale) (y : Model)
      (hy : center+(s:ℝ) • y ∈ (extChartAt IM c).target),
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
    let observed := fun v : Model => (obs b c j (s:ℝ) x) (point v)
    let carrier := completeObservationMap names (Nrm x) (basis x)
    let u₀ := (extChartAt IM c) x
    let a := centeredMaterialAngle Φ (s:ℝ) x
    let φ := Φ ∘ inv
    let angular := fun v : Model => (joinPacketOperators (P₀ := Paid) (W₀ := Amb) (chartMaterialStressFrame j b c).symm.toContinuousLinearMap) (fderiv ℝ ((O₀ b c) u₀) a (fderiv ℝ φ u₀ v))
    x∈K → (DifferentiableAt ℝ model y ∨ DifferentiableAt ℝ (fun v : Model =>
      (Nrm (inv (point v))).subtypeL.comp (basis (inv (point v))).toContinuousLinearEquiv.toContinuousLinearMap) y) →
      (∀ v : Model, (fderiv ℝ model y v).comp (model y).ker.subtypeL =
        carrier.comp ((fderiv ℝ observed y v).comp (model y).ker.subtypeL)) ∧
      ∀ (Q : (model y).ker) (v : Model) (e : Fin q → ℝ),
        let read := chartOutputCovector e
        let here := (extChartAt IM c).map_target hy
        let tangent := (chart_tangent_equiv here).choose.symm v
        let stress := (originalChartTensorEquiv j here).symm (Q:Fibre)
        let torus := fun i => (a i : Real.Angle)
        let fast := physicalFastCovector «D» raw z sf d ds δ C code x stress torus
          (fun l => electedField l x) names (basis x) e tangent
        read (carrier (angular v (Q:Fibre))) = fast ∧
          ‖read (fderiv ℝ model y v (Q:Fibre))-fast‖ ≤
            ‖read.comp carrier‖*(price*((s:ℝ)+(s:ℝ)/(rp:ℝ))*‖v‖)*‖(Q:Fibre)‖ := by
  classical
  obtain ⟨B₀,positive,purchased⟩ := normalizedObservation_ratio_price b «D» raw z m ρ sf θ d ds ε δ C code
    (data₁).weight (graphValid).weight_abs materialRad baseField spray parameter c j
    wSmooth (data₁).pulsePhase pSmooth hf hd hflag hsite hsolved K compact sub
  refine ⟨B₀,positive,?_⟩
  intro center s y hy inv point x T H L packet F model observed carrier u₀ a φ angular hx hregular
  have old := elected_model_observation_germ_with_frame («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
      (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
      (names:=names) (S:=S) (basis:=basis) (same:=same) (horizontal:=horizontal)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio)
      j hf hsolved hs rangeσ marked b metric imm rad geom rot c center s y hy
  change Surjective (model y) ∧ model y=carrier.comp (observed y) ∧
    (∀ᶠ v in 𝓝 y,(model v).ker=(observed v).ker) ∧ ∀ᶠ v in 𝓝 y,
      model v=(completeObservationMap names (Nrm (inv (point v))) (basis (inv (point v)))).comp
        (observed v) at old
  have centerEq : center+(s:ℝ) • y=u₀ := ((extChartAt IM c).right_inv hy).symm
  have pay := purchased _ data₁ rfl rfl graphCols graph₀ prior graphValid preCarry rp
    (s:ℝ) s.property x hx center y centerEq
  change DifferentiableAt ℝ observed y ∧ ∀ v : Model,
    ‖fderiv ℝ observed y v-angular v‖≤B₀*((s:ℝ)+(s:ℝ)/(rp:ℝ))*‖v‖ at pay
  have smooth : DifferentiableAt ℝ model y := by
    rcases hregular with h | h
    · exact h
    · have hc := completeObservationMap_differentiableAt names
        (fun v : Model => Nrm (inv (point v))) (fun v : Model => basis (inv (point v))) y h
      exact (hc.clm_comp pay.1).congr_of_eventuallyEq old.2.2.2
  have operator (v : Model) := kernel_fderiv_operator_transport model observed y
    smooth pay.1 old.1 (old.2.2.1.mono fun _ sameKernel => sameKernel.le) carrier old.2.1 v
  refine ⟨operator,?_⟩
  intro Q v e read here tangent stress torus fast
  have idn : fderiv ℝ model y v (Q:Fibre) = carrier (fderiv ℝ observed y v (Q:Fibre)) :=
    DFunLike.congr_fun (operator v) Q
  have fixedRead : read (carrier (angular v (Q:Fibre))) = fast :=
    frozenObservation_fast_covector b «D» raw z m ρ sf θ d ds ε δ C code materialRad baseField
      spray parameter c data₁ graphCols graph₀ prior graphValid preCarry rp j x here
      wSmooth hf hd hflag hsite hsolved names (basis x) e (Q:Fibre) a v
  exact ⟨fixedRead, reachedReaderBound read carrier (fderiv ℝ observed y v)
    (angular v) (Q:Fibre) idn fixedRead (pay.2 v)⟩

include same horizontal in
/-- The terminal model jet is read first on its true kernel. The
constant is bought from the normalized observation estimate on the
original compact chart; the paid reader is held at the marked point. -/
theorem elected_model_kernel_jet_price (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsolved : ContMDiff IM 𝓘(ℝ,Rows → ℝ) ∞ (solvedScalarFamily layout₀ ds base₀ ε))
    (hs : 1≤strength) (rangeσ : ∀ h,range (σ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | σ h x=1})
    (b : Basis (Fin n) ℝ Model)
    (metric : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b metric weight rad)
    (rot : ElectedFourRotation b «D» raw z m ρ sf θ d ds δ C code ε ord₄ materialRad baseField imm parameter)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (wSmooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ ((data₁).weight i))
    (pSmooth : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data₁).pulsePhase)
    (c : M) (K : Set M) (compact : IsCompact K) (sub : K⊆(extChartAt IM c).source) :
    ∃ price>0,∀ (center : Model) (s : Installation.FiniteInstallationFamily.Scale) (y : Model)
      (hy : center+(s:ℝ) • y ∈ (extChartAt IM c).target),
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
    let observed := fun v : Model => (obs b c j (s:ℝ) x) (point v)
    let carrier := completeObservationMap names (Nrm x) (basis x)
    let u₀ := (extChartAt IM c) x
    let a := centeredMaterialAngle Φ (s:ℝ) x
    let φ := Φ ∘ inv
    let angular := fun v : Model => (joinPacketOperators (P₀ := Paid) (W₀ := Amb) (chartMaterialStressFrame j b c).symm.toContinuousLinearMap) (fderiv ℝ ((O₀ b c) u₀) a (fderiv ℝ φ u₀ v))
    x∈K → DifferentiableAt ℝ model y →
      (∀ v : Model, (fderiv ℝ model y v).comp (model y).ker.subtypeL =
        carrier.comp ((fderiv ℝ observed y v).comp (model y).ker.subtypeL)) ∧
      ∀ (Q : (model y).ker) (v : Model) (e : Fin q → ℝ),
        let read := chartOutputCovector e
        let here := (extChartAt IM c).map_target hy
        let tangent := (chart_tangent_equiv here).choose.symm v
        let stress := (originalChartTensorEquiv j here).symm (Q:Fibre)
        let torus := fun i => (a i : Real.Angle)
        let fast := physicalFastCovector «D» raw z sf d ds δ C code x stress torus
          (fun l => electedField l x) names (basis x) e tangent
        read (carrier (angular v (Q:Fibre))) = fast ∧
          ‖read (fderiv ℝ model y v (Q:Fibre))-fast‖ ≤
            ‖read.comp carrier‖*(price*((s:ℝ)+(s:ℝ)/(rp:ℝ))*‖v‖)*‖(Q:Fibre)‖ := by
  obtain ⟨P,hP,h⟩ := elected_model_kernel_jet_price_of_frame («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
      (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
      (names:=names) (S:=S) (basis:=basis) (same:=same) (horizontal:=horizontal)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio)
      j hf hsolved hs rangeσ marked b metric imm rad geom rot hd hflag hsite wSmooth pSmooth c K compact sub
  refine ⟨P,hP,?_⟩
  intro center s y hy inv point x T H L packet F model observed carrier u₀ a φ angular hx smooth
  exact h center s y hy hx (Or.inl smooth)


/-- Exact frozen read and the full derivative estimate for every stress at the
actual marked physical recipe. -/
def ElectedFullJetReadAt (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (b : Basis (Fin n) ℝ Model) (c : M) (center : Model) (s : Installation.FiniteInstallationFamily.Scale) (y : Model)
    (hy : center+(s:ℝ) • y ∈ (extChartAt IM c).target) (price valuePrice framePrice : ℝ) : Prop :=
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
    let observed := fun v : Model => (obs b c j (s:ℝ) x) (point v)
    let carrier := completeObservationMap names (Nrm x) (basis x)
    let u₀ := (extChartAt IM c) x
    let a := centeredMaterialAngle Φ (s:ℝ) x
    let φ := Φ ∘ inv
    let angular := fun v : Model => (joinPacketOperators (P₀ := Paid) (W₀ := Amb) (chartMaterialStressFrame j b c).symm.toContinuousLinearMap) (fderiv ℝ ((O₀ b c) u₀) a (fderiv ℝ φ u₀ v))
    ∀ (Q : Fibre) (v : Model) (e : Fin q → ℝ),
      let read := chartOutputCovector e
      let here := (extChartAt IM c).map_target hy
      let tangent := (chart_tangent_equiv here).choose.symm v
      let stress := (originalChartTensorEquiv j here).symm Q
      let torus := fun i => (a i : Real.Angle)
      let fast := physicalFastCovector «D» raw z sf d ds δ C code x stress torus
        (fun l => electedField l x) names (basis x) e tangent
      read (carrier (angular v Q)) = fast ∧
        ‖read (fderiv ℝ model y v Q)-fast‖ ≤
          ‖read.comp carrier‖*(price*((s:ℝ)+(s:ℝ)/(rp:ℝ))+(s:ℝ)*framePrice*valuePrice)*‖v‖*‖Q‖

include same horizontal in
/-- The slow and value constants depend on the original compact material data.
The frame constant uses the elected frame on its own compact coordinate set.
All stress arguments can be evaluated at the same physical observation. -/
theorem elected_full_jet_at_purchased_frame (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsolved : ContMDiff IM 𝓘(ℝ,Rows → ℝ) ∞ (solvedScalarFamily layout₀ ds base₀ ε))
    (hs : 1≤strength) (rangeσ : ∀ h,range (σ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | σ h x=1})
    (b : Basis (Fin n) ℝ Model)
    (metric : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b metric weight rad)
    (rot : ElectedFourRotation b «D» raw z m ρ sf θ d ds δ C code ε ord₄ materialRad baseField imm parameter)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (wSmooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ ((data₁).weight i))
    (pSmooth : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data₁).pulsePhase)
    (c : M) (K : Set M) (compact : IsCompact K) (sub : K⊆(extChartAt IM c).source)
    (Z : Set Model) (compactZ : IsCompact Z)
    (regular : ∀ y∈Z,ContDiffAt ℝ ∞ (fun v : Model =>
      let x := (extChartAt IM c).symm v
      (Nrm x).subtypeL.comp (basis x).toContinuousLinearEquiv.toContinuousLinearMap) y) :
    let slowPurchase := normalizedObservation_ratio_price b «D» raw z m ρ sf θ d ds ε δ C code
      (data₁).weight (graphValid).weight_abs materialRad baseField spray parameter c j
      wSmooth (data₁).pulsePhase pSmooth hf hd hflag hsite hsolved K compact sub
    let valuePurchase := normalizedObservation_value_price b «D» raw z m ρ sf θ d ds ε δ C code
      (data₁).weight (graphValid).weight_abs materialRad baseField spray parameter c j
      wSmooth hf hd hflag hsite hsolved K compact sub
    let B := fun z : Model =>
      let x := (extChartAt IM c).symm z
      (Nrm x).subtypeL.comp (basis x).toContinuousLinearEquiv.toContinuousLinearMap
    let L := (compact_observationReframe_first (m:=«D».beforePulse) B Z compactZ regular).choose
    0<L ∧ ∀ (center : Model) (s : Installation.FiniteInstallationFamily.Scale) (y : Model)
      (hy : center+(s:ℝ) • y ∈ (extChartAt IM c).target),
      (extChartAt IM c).symm (center+(s:ℝ) • y)∈K → center+(s:ℝ) • y∈Z →
      ElectedFullJetReadAt («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
      (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
      (names:=names) (S:=S) (basis:=basis)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) j b c center s y hy slowPurchase.choose valuePurchase.choose L := by
  classical
  intro slowPurchase valuePurchase B L
  let inv := (extChartAt IM c).symm
  have hL : 0<L := (compact_observationReframe_first (m:=«D».beforePulse) B Z compactZ regular).choose_spec.1
  have late := (compact_observationReframe_first (m:=«D».beforePulse) B Z compactZ regular).choose_spec.2
  refine ⟨hL,?_⟩
  intro center s y hy hx hz
  unfold ElectedFullJetReadAt
  intro inv' point x T H split packet F model observed carrier u₀ a φ angular Q v e read here tangent stress torus fast
  have old := elected_model_observation_germ_with_frame («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
      (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
      (names:=names) (S:=S) (basis:=basis) (same:=same) (horizontal:=horizontal)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio)
      j hf hsolved hs rangeσ marked b metric imm rad geom rot c center s y hy
  change Surjective (model y) ∧ model y=carrier.comp (observed y) ∧
    (∀ᶠ v in 𝓝 y,(model v).ker=(observed v).ker) ∧ ∀ᶠ v in 𝓝 y,
      model v=(completeObservationMap names (Nrm (inv (point v))) (basis (inv (point v)))).comp
        (observed v) at old
  have centerEq : center+(s:ℝ) • y=u₀ := ((extChartAt IM c).right_inv hy).symm
  have paid := slowPurchase.choose_spec.2 _ data₁ rfl rfl graphCols graph₀ prior graphValid preCarry rp
    (s:ℝ) s.property x hx center y centerEq
  change DifferentiableAt ℝ observed y ∧ ∀ w : Model,‖fderiv ℝ observed y w-angular w‖≤
    slowPurchase.choose*((s:ℝ)+(s:ℝ)/(rp:ℝ))*‖w‖ at paid
  have obsBound := valuePurchase.choose_spec.2 _ data₁ rfl graphCols graph₀ prior graphValid preCarry
    rp (s:ℝ) x hx
  have zeroOrder : ‖observed y‖≤valuePurchase.choose := by
    change ‖(obs b c j (s:ℝ) x) (center+(s:ℝ) • y)‖≤_
    rw [centerEq]
    exact obsBound
  let Hc := fun z : Model => observationReframe (m:=«D».beforePulse) (B (point y)) (B z)
  have fixedCarrier : carrier.comp (Hc (point y))=carrier :=
    (completeObservationMap_reframe names (Nrm x) (Nrm x) (basis x) (basis x)).symm
  have sameFrame : ∀ᶠ z in 𝓝 y,model z=carrier.comp ((Hc (point z)).comp (observed z)) := by
    filter_upwards [old.2.2.2] with z equal
    calc
      model z = (completeObservationMap names (Nrm (inv (point z))) (basis (inv (point z)))).comp (observed z) := equal
      _ = (carrier.comp (Hc (point z))).comp (observed z) :=
        congrArg (fun V : (Paid×Amb) →L[ℝ] CriticalEmbedding.E q => V.comp (observed z))
          (completeObservationMap_reframe names (Nrm x) (Nrm (inv (point z))) (basis x) (basis (inv (point z))))
      _ = _ := rfl
  have turn := late (point y) hz
  have allRead := scaled_reframe_reading carrier Hc model observed center y (s:ℝ) s.property.le
    fixedCarrier sameFrame turn.1 paid.1 v Q read (angular v)
  have frozen : read (carrier (angular v Q))=fast :=
    frozenObservation_fast_covector b «D» raw z m ρ sf θ d ds ε δ C code materialRad baseField
      spray parameter c data₁ graphCols graph₀ prior graphValid preCarry rp j x here
      wSmooth hf hd hflag hsite hsolved names (basis x) e Q a v
  refine ⟨frozen,?_⟩
  rw [←frozen]
  exact allRead.trans (reachedFrameError (norm_nonneg _) s.property.le hL.le
    (norm_nonneg v) (norm_nonneg Q) (norm_nonneg (observed y)) (paid.2 v) (turn.2 v) zeroOrder)

include same horizontal in
/-- The slow and value constants depend on the original compact material data.
The frame constant uses the elected frame on its own compact coordinate set.
All stress arguments can be evaluated at the same physical observation. -/
theorem elected_full_jet_on_frame (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsolved : ContMDiff IM 𝓘(ℝ,Rows → ℝ) ∞ (solvedScalarFamily layout₀ ds base₀ ε))
    (hs : 1≤strength) (rangeσ : ∀ h,range (σ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | σ h x=1})
    (b : Basis (Fin n) ℝ Model)
    (metric : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b metric weight rad)
    (rot : ElectedFourRotation b «D» raw z m ρ sf θ d ds δ C code ε ord₄ materialRad baseField imm parameter)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (wSmooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ ((data₁).weight i))
    (pSmooth : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data₁).pulsePhase)
    (c : M) (K : Set M) (compact : IsCompact K) (sub : K⊆(extChartAt IM c).source)
    (Z : Set Model) (compactZ : IsCompact Z)
    (regular : ∀ y∈Z,ContDiffAt ℝ ∞ (fun v : Model =>
      let x := (extChartAt IM c).symm v
      (Nrm x).subtypeL.comp (basis x).toContinuousLinearEquiv.toContinuousLinearMap) y) :
    let slowPurchase := normalizedObservation_ratio_price b «D» raw z m ρ sf θ d ds ε δ C code
      (data₁).weight (graphValid).weight_abs materialRad baseField spray parameter c j
      wSmooth (data₁).pulsePhase pSmooth hf hd hflag hsite hsolved K compact sub
    let valuePurchase := normalizedObservation_value_price b «D» raw z m ρ sf θ d ds ε δ C code
      (data₁).weight (graphValid).weight_abs materialRad baseField spray parameter c j
      wSmooth hf hd hflag hsite hsolved K compact sub
    ∃ L>0,∀ (center : Model) (s : Installation.FiniteInstallationFamily.Scale) (y : Model)
      (hy : center+(s:ℝ) • y ∈ (extChartAt IM c).target),
      (extChartAt IM c).symm (center+(s:ℝ) • y)∈K → center+(s:ℝ) • y∈Z →
      ElectedFullJetReadAt («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
      (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
      (names:=names) (S:=S) (basis:=basis)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) j b c center s y hy slowPurchase.choose valuePurchase.choose L := by
  let B := fun z : Model =>
    let x := (extChartAt IM c).symm z
    (Nrm x).subtypeL.comp (basis x).toContinuousLinearEquiv.toContinuousLinearMap
  exact ⟨(compact_observationReframe_first (m:=«D».beforePulse) B Z compactZ regular).choose,
    elected_full_jet_at_purchased_frame («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
      (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
      (names:=names) (S:=S) (basis:=basis) (same:=same) (horizontal:=horizontal)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio)
      j hf hsolved hs rangeσ marked b metric imm rad geom rot hd hflag hsite wSmooth pSmooth c K compact sub
      Z compactZ regular⟩

/-- The full vector jet, with the same central paid-plus-normal observation
on every stress and every spatial direction. -/
def ElectedFullOperatorAt (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (b : Basis (Fin n) ℝ Model) (c : M) (center : Model) (s : Installation.FiniteInstallationFamily.Scale) (y : Model)
    (hy : center+(s:ℝ) • y ∈ (extChartAt IM c).target) (price valuePrice framePrice : ℝ) : Prop :=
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
    let observed := fun v : Model => (obs b c j (s:ℝ) x) (point v)
    let carrier := completeObservationMap names (Nrm x) (basis x)
    let u₀ := (extChartAt IM c) x
    let a := centeredMaterialAngle Φ (s:ℝ) x
    let φ := Φ ∘ inv
    let angular := ((joinPacketOperators (P₀ := Paid) (W₀ := Amb) (chartMaterialStressFrame j b c).symm.toContinuousLinearMap)).comp ((fderiv ℝ ((O₀ b c) u₀) a).comp (fderiv ℝ φ u₀))
    let fast := (ContinuousLinearMap.compL ℝ Fibre (Paid×Amb) (CriticalEmbedding.E q) carrier).comp angular
    ‖fderiv ℝ model y-fast‖≤completePacketOutputBound «D».beforePulse ((2*n-1)-n) *
      (price*((s:ℝ)+(s:ℝ)/(rp:ℝ))+(s:ℝ)*framePrice*valuePrice)

/-- Control the entire operator by the dimension-only norm of the central
carrier. All output covectors and all stress inputs take part in this
estimate, independently of the normal basis selected later. -/
theorem ElectedFullJetReadAt.complete_operator (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (b : Basis (Fin n) ℝ Model) (c : M) (center : Model) (s : Installation.FiniteInstallationFamily.Scale) (y : Model)
    (hy : center+(s:ℝ) • y∈(extChartAt IM c).target)
    (P A L : ℝ) (hP : 0≤P) (hA : 0≤A) (hL : 0≤L)
    (all : ElectedFullJetReadAt («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
      (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
      (names:=names) (S:=S) (basis:=basis)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) j b c center s y hy P A L) :
    ElectedFullOperatorAt («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
      (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
      (names:=names) (S:=S) (basis:=basis)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) j b c center s y hy P A L := by
  unfold ElectedFullOperatorAt
  intro inv point x T H split packet F model observed carrier u₀ a φ angular fast
  let fee := P*((s:ℝ)+(s:ℝ)/(rp:ℝ))+(s:ℝ)*L*A
  let budget := completePacketOutputBound «D».beforePulse ((2*n-1)-n)
  have hn : 0≤fee := add_nonneg (mul_nonneg hP
    (add_nonneg s.property.le (div_nonneg s.property.le rp.property.le))) (mul_nonneg (mul_nonneg s.property.le hL) hA)
  have hb : 0≤budget := (completePacketOutputBound_pos _ _).le
  apply (fderiv ℝ model y-fast).opNorm_le_bound (mul_nonneg hb hn)
  intro v
  apply ((fderiv ℝ model y-fast) v).opNorm_le_bound (mul_nonneg (mul_nonneg hb hn) (norm_nonneg _))
  intro Q
  have ss (h : Fin q→ℝ) : ‖(chartOutputCovector h) (fderiv ℝ model y v Q)-
      (chartOutputCovector h) (carrier (angular v Q))‖≤
      ‖(chartOutputCovector h).comp carrier‖*(fee*‖v‖*‖Q‖) := by
    have hh := all Q v h
    calc
      _ = ‖(chartOutputCovector h) (fderiv ℝ model y v Q)-
          physicalFastCovector «D» raw z sf d ds δ C code x
            ((originalChartTensorEquiv j ((extChartAt IM c).map_target hy)).symm Q)
            (fun i => (a i:Real.Angle)) (fun l => electedField l x) names (basis x) h
            ((chart_tangent_equiv ((extChartAt IM c).map_target hy)).choose.symm v)‖ := by
        rw [show (chartOutputCovector h) (carrier (angular v Q))=_ from hh.1]
      _ ≤ ‖(chartOutputCovector h).comp carrier‖*fee*‖v‖*‖Q‖ := hh.2
      _ = _ := by ring
  have measured := completeObservation_vector_bound names (Nrm x) (basis x)
    (fderiv ℝ model y v Q) (carrier (angular v Q)) (fee*‖v‖*‖Q‖)
    (mul_nonneg (mul_nonneg hn (norm_nonneg _)) (norm_nonneg _)) ss
  change ‖fderiv ℝ model y v Q-carrier (angular v Q)‖≤budget*fee*‖v‖*‖Q‖
  calc
    _ ≤ budget*(fee*‖v‖*‖Q‖) := by simpa only [budget,completeObservationBound_eq_output names] using measured
    _ = _ := by ring

/-- The original late row, with the early Gaussian covector norm already
absorbed into its price. -/
def ElectedPricedJetReadAt (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (b : Basis (Fin n) ℝ Model) (c : M) (center : Model) (s : Installation.FiniteInstallationFamily.Scale) (y : Model)
    (hy : center+(s:ℝ) • y ∈ (extChartAt IM c).target) (e : Fin q → ℝ) (cap : ℝ) : Prop :=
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
    let observed := fun v : Model => (obs b c j (s:ℝ) x) (point v)
    let carrier := completeObservationMap names (Nrm x) (basis x)
    let u₀ := (extChartAt IM c) x
    let a := centeredMaterialAngle Φ (s:ℝ) x
    let φ := Φ ∘ inv
    let angular := fun v : Model => (joinPacketOperators (P₀ := Paid) (W₀ := Amb) (chartMaterialStressFrame j b c).symm.toContinuousLinearMap) (fderiv ℝ ((O₀ b c) u₀) a (fderiv ℝ φ u₀ v))
    ∀ (Q : Fibre) (v : Model),
      let read := chartOutputCovector e
      let here := (extChartAt IM c).map_target hy
      let tangent := (chart_tangent_equiv here).choose.symm v
      let stress := (originalChartTensorEquiv j here).symm Q
      let torus := fun i => (a i : Real.Angle)
      let fast := physicalFastCovector «D» raw z sf d ds δ C code x stress torus
        (fun l => electedField l x) names (basis x) e tangent
      read (carrier (angular v Q)) = fast ∧
        ‖read (fderiv ℝ model y v Q)-fast‖ ≤
          cap*‖v‖*‖Q‖

/-- Choose the ratio before the frame price is known. Once the very
same frame is fixed, only the last absolute scale is reduced. -/
theorem original_packet_widths (M P A η : ℝ) (hM : 0≤M) (hP : 0≤P) (hA : 0≤A) (hη : 0<η) :
    ∃ ratio>0,∀ L : ℝ,0≤L → ∃ last>0,∀ (e rp : Installation.FiniteInstallationFamily.Scale),
      (e:ℝ)/(rp:ℝ)<ratio → (e:ℝ)<last →
      M*(P*((e:ℝ)+(e:ℝ)/(rp:ℝ))+(e:ℝ)*L*A)<η := by
  have early : 0<1+M*P := by positivity
  refine ⟨(η/2)/(1+M*P),div_pos (half_pos hη) early,?_⟩
  intro L hL
  have late : 0<1+M*P+M*L*A := by positivity
  refine ⟨(η/2)/(1+M*P+M*L*A),div_pos (half_pos hη) late,?_⟩
  intro e rp hratio hlast
  have r := (lt_div_iff₀ early).mp hratio
  have s := (lt_div_iff₀ late).mp hlast
  have en : 0≤(e:ℝ) := e.property.le
  have ratioNonneg : 0≤(e:ℝ)/(rp:ℝ) := div_nonneg en rp.property.le
  linarith only [show M*(P*((e:ℝ)+(e:ℝ)/(rp:ℝ))+(e:ℝ)*L*A)=
    (e:ℝ)/(rp:ℝ)*(1+M*P)+(e:ℝ)*(1+M*P+M*L*A)-(e:ℝ)/(rp:ℝ)-(e:ℝ) by ring,r,s,en,ratioNonneg]

/-- One early ratio serves all selected material charts and both Gaussian
signs. After the actual seed is fixed, the finite chart costs determine
the single absolute terminal width. -/
theorem finite_original_packet_widths {«ι» : Type*} [Fintype «ι»]
    (M η : ℝ) (P A : «ι»→ℝ) (hM : 0≤M) (hη : 0<η) (hP : ∀ i,0≤P i) (hA : ∀ i,0≤A i) :
    ∃ ratio>0,∀ L : «ι»→ℝ,(∀ i,0≤L i) → ∃ last>0,∀ (e rp : Installation.FiniteInstallationFamily.Scale),
      (e:ℝ)/(rp:ℝ)<ratio → (e:ℝ)<last → ∀ i,
      M*(P i*((e:ℝ)+(e:ℝ)/(rp:ℝ))+(e:ℝ)*L i*A i)<η := by
  classical
  let sumP := ∑ i,P i
  let sumA := ∑ i,A i
  have sp : 0≤sumP := Finset.sum_nonneg fun i _ => hP i
  have sa : 0≤sumA := Finset.sum_nonneg fun i _ => hA i
  have ps (i : «ι») : P i≤sumP := Finset.single_le_sum (f:=P) (fun j _ => hP j) (Finset.mem_univ i)
  have av (i : «ι») : A i≤sumA := Finset.single_le_sum (f:=A) (fun j _ => hA j) (Finset.mem_univ i)
  obtain ⟨r,hr,pay⟩ := original_packet_widths M sumP sumA η hM sp sa hη
  refine ⟨r,hr,?_⟩
  intro L hL
  let sumL := ∑ i,L i
  have sl : 0≤sumL := Finset.sum_nonneg fun i _ => hL i
  have ls (i : «ι») : L i≤sumL := Finset.single_le_sum (f:=L) (fun j _ => hL j) (Finset.mem_univ i)
  obtain ⟨last,hlast,cut⟩ := pay sumL sl
  refine ⟨last,hlast,?_⟩
  intro e rp he ht i
  apply lt_of_le_of_lt _ (cut e rp he ht)
  apply mul_le_mul_of_nonneg_left _ hM
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (ps i) (add_nonneg e.property.le (div_nonneg e.property.le rp.property.le))
  · exact mul_le_mul (mul_le_mul_of_nonneg_left (ls i) e.property.le)
      (av i) (hA i) (mul_nonneg e.property.le sl)

/-- The fixed material chart list buys the ratio once, before the
finite set of polar refinements or their frame prices is known. -/
theorem finite_original_packet_widths_on_menu {«ι» B : Type*} [Fintype «ι»]
    (M η : ℝ) (P A : «ι»→ℝ) (hM : 0≤M) (hη : 0<η) (hP : ∀ i,0≤P i) (hA : ∀ i,0≤A i) :
    ∃ ratio>0,∀ (rooms : Finset B) (chart : B→«ι») (L : B→ℝ),
      (∀ a∈rooms,0≤L a) → ∃ last>0,∀ (e rp : Installation.FiniteInstallationFamily.Scale),
      (e:ℝ)/(rp:ℝ)<ratio → (e:ℝ)<last → ∀ a∈rooms,
        M*(P (chart a)*((e:ℝ)+(e:ℝ)/(rp:ℝ))+(e:ℝ)*L a*A (chart a))<η := by
  classical
  let SP := ∑ i,P i
  let SA := ∑ i,A i
  have hp : 0≤SP := Finset.sum_nonneg fun i _ => hP i
  have ha : 0≤SA := Finset.sum_nonneg fun i _ => hA i
  have pp (i : «ι») : P i≤SP := Finset.single_le_sum (f:=P) (fun j _ => hP j) (Finset.mem_univ i)
  have aa (i : «ι») : A i≤SA := Finset.single_le_sum (f:=A) (fun j _ => hA j) (Finset.mem_univ i)
  obtain ⟨r,hr,pay⟩ := original_packet_widths M SP SA η hM hp ha hη
  refine ⟨r,hr,?_⟩
  intro rooms chart L hL
  let SL := ∑ a∈rooms,L a
  have hl : 0≤SL := Finset.sum_nonneg fun a ha => hL a ha
  obtain ⟨last,hlast,paid⟩ := pay SL hl
  refine ⟨last,hlast,?_⟩
  intro e rp ratio terminal a member
  apply lt_of_le_of_lt _ (paid e rp ratio terminal)
  apply mul_le_mul_of_nonneg_left _ hM
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (pp (chart a)) (add_nonneg e.property.le (div_nonneg e.property.le rp.property.le))
  · have less : L a≤SL := Finset.single_le_sum (f:=L) (fun a ha => hL a ha) member
    exact mul_le_mul (mul_le_mul_of_nonneg_left less e.property.le) (aa (chart a)) (hA _) (mul_nonneg e.property.le hl)

/-- Insert a bound on the actual central covector after measuring it on both
the paid and original ambient outputs. -/
theorem ElectedFullJetReadAt.priced (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (b : Basis (Fin n) ℝ Model) (c : M) (center : Model) (s : Installation.FiniteInstallationFamily.Scale) (y : Model)
    (hy : center+(s:ℝ) • y ∈ (extChartAt IM c).target)
    (P A L M : ℝ) (hP : 0≤P) (hA : 0≤A) (hL : 0≤L)
    (readAll : ElectedFullJetReadAt («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
      (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
      (names:=names) (S:=S) (basis:=basis)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) j b c center s y hy P A L)
    (e : Fin q → ℝ)
    (early : let x := (extChartAt IM c).symm (center+(s:ℝ) • y)
      ‖(chartOutputCovector e).comp (completeObservationMap names (Nrm x) (basis x))‖≤M) :
    ElectedPricedJetReadAt («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
      (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
      (names:=names) (S:=S) (basis:=basis)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) j b c center s y hy e
      (M*(P*((s:ℝ)+(s:ℝ)/(rp:ℝ))+(s:ℝ)*L*A)) := by
  unfold ElectedPricedJetReadAt
  intro inv point x T H split packet F model observed carrier u₀ a φ angular Q v read here tangent stress torus fast
  have all := readAll Q v e
  change read (carrier (angular v Q))=fast ∧
    ‖read (fderiv ℝ model y v Q)-fast‖≤
      ‖read.comp carrier‖*(P*((s:ℝ)+(s:ℝ)/(rp:ℝ))+(s:ℝ)*L*A)*‖v‖*‖Q‖ at all
  refine ⟨all.1,all.2.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_right early
  exact add_nonneg (mul_nonneg hP (add_nonneg s.property.le (div_nonneg s.property.le rp.property.le)))
    (mul_nonneg (mul_nonneg s.property.le hL) hA)



end Complete
#print axioms reachedReaderBound
#print axioms elected_model_observation_germ_with_frame
#print axioms elected_model_observation_germ
#print axioms elected_model_kernel_jet_price_of_frame
#print axioms elected_model_kernel_jet_price
#print axioms elected_full_jet_at_purchased_frame
#print axioms elected_full_jet_on_frame
#print axioms ElectedFullJetReadAt.complete_operator
#print axioms original_packet_widths
#print axioms finite_original_packet_widths
#print axioms finite_original_packet_widths_on_menu
#print axioms ElectedFullJetReadAt.priced

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
