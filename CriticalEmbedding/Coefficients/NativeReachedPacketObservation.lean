import CriticalEmbedding.Coefficients.NativeGaussianAmbientCoefficients
import CriticalEmbedding.Coefficients.NativeNormalizedPacketPrice
import CriticalEmbedding.Coefficients.KernelJetTransport
import CriticalEmbedding.Coefficients.NativePolarSeedElection
import CriticalEmbedding.Coefficients.NativeFourPartStressModel
import CriticalEmbedding.Coefficients.NativeElectedFrameRank
import CriticalEmbedding.Coefficients.NativeOriginalFourDirectionSelection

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
    (rot : OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε ord₄ materialRad baseField imm parameter)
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
    (rot : OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε ord₄ materialRad baseField imm parameter)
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
    (rot : OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε ord₄ materialRad baseField imm parameter)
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
    (rot : OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε ord₄ materialRad baseField imm parameter)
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
    (rot : OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε ord₄ materialRad baseField imm parameter)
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
    (rot : OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε ord₄ materialRad baseField imm parameter)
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
    let cmp := P.cubicCompression b old m₀ (P.within_support (materialRawDecode old,a₀) ha₀) imm
    ∃ (onto : Surjective cmp) (τ₀ : cmp.ker) (plane : Submodule ℝ Cov) (pivot : Fin (finrank ℝ Cov)),
      finrank ℝ plane=n/9 ∧
      ∃ (F : RegularSignedGroupFamily (materialCubicHeld (P.cubicOperator b m₀)) cmp onto τ₀ sign plane
          (Submodule.span ℝ (Set.range (P.cubicBeta m₀))) (originalMaterialPivot pivot) (P.cubicBeta m₀) (P.cubicMask m₀) n)
        (L : P.RawSignedProgram b old a₀ ha₀ imm F) (i : Fin (n/(17*96))) (v : Fin 96 → ℝ)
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
  obtain ⟨count,O,paid,cover⟩ := menu
  have «near» : Y₀.val.1∈Metric.closedBall parameter r := by
    rw [rawEq,Metric.mem_closedBall,dist_self]
    exact hr
  obtain ⟨k,hk⟩ := cover Y₀ unit «near»
  obtain ⟨_,low,high,cost,hlow,hhigh,hcost,room⟩ := paid k
  obtain ⟨μ,P,a₀,ha₀,onto,τ₀,plane,pivot,dim,F,L,i,v,K,compact,sub,core,jet,bound,hit⟩ := room
  obtain ⟨w,hw,eq⟩ := hit Y₀ hk
  refine ⟨μ,P,a₀,ha₀,onto,τ₀,plane,pivot,dim,F,L,i,v,K,low,high,w,
    hlow,hhigh,compact,sub,core,jet,hw,eq,?_⟩
  have indexEq : w.1.val.1=parameter := (congrArg (fun z : MovingMark => z.val.1) eq).trans rawEq
  have place : sprayMark ord₄ (μ w.1.val.2)=(Y₀.val.2.1.proj,Y₀.val.2.2) :=
    congrArg (fun z : MovingMark => (z.val.2.1.proj,z.val.2.2)) eq
  have inCore : ((parameter,w.1.val.2),w.2)∈K := by rw [←indexEq]; exact hw
  obtain ⟨hp,estimate⟩ := bound _ inCore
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

open Convergence.Smoothing

section ChartCutoffs
variable {«ι» : Type*} [Fintype «ι»]
  (atlas : BufferedScalarAtlas «ι» n M) (c : «ι»→M)

/-- The original cutoff support as material points in a prescribed chart,
fixed before a polar refinement is selected. -/
def originalCutoffBody (i : «ι») : Set M := (extChartAt IM (c i)).symm '' tsupport (atlas.cutoff i)

theorem originalCutoffBody_compact (i : «ι»)
    (valid : tsupport (atlas.cutoff i) ⊆ (extChartAt IM (c i)).target) :
    IsCompact (originalCutoffBody atlas c i) :=
  (atlas.compactCutoff i).image_of_continuousOn
    ((contMDiffOn_extChartAt_symm (I:=IM) (n:=∞) (c i)).continuousOn.mono valid)

theorem originalCutoffBody_source (i : «ι»)
    (valid : tsupport (atlas.cutoff i) ⊆ (extChartAt IM (c i)).target) :
    originalCutoffBody atlas c i⊆(extChartAt IM (c i)).source := by
  rintro _ ⟨z,hz,rfl⟩
  exact (extChartAt IM (c i)).map_target (valid hz)

/-- Choose one ratio from the fixed material chart supports and the
budget of the elected Gaussian menu. The polar cover and all its frame
prices are quantified after this choice. -/
theorem original_cutoff_ratio (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model) (b : Basis (Fin n) ℝ Model)
    (bounded : ∀ i x,|weight i x|≤1) (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hsol : ContMDiff IM 𝓘(ℝ,Rows → ℝ) ∞ (solvedScalarFamily layout₀ ds base₀ ε))
    (valid : ∀ i,tsupport (atlas.cutoff i)⊆(extChartAt IM (c i)).target)
    (M₀ η : ℝ) (hM : 0≤M₀) (hη : 0<η) :
    let rates := fun i => fundedObservationPrices b «D» raw z m ρ sf θ d ds ε δ C code weight bounded
      materialRad baseField spray parameter (c i) j smooth hf hd hflag hsite hsol (originalCutoffBody atlas c i)
      (originalCutoffBody_compact atlas c i (valid i)) (originalCutoffBody_source atlas c i (valid i))
    ∃ ratio>0,∀ (rooms : Finset M) (chart : M→«ι») (L : M→ℝ), (∀ a∈rooms,0≤L a) →
      ∃ last>0,∀ (s rp : Installation.FiniteInstallationFamily.Scale), (s:ℝ)/(rp:ℝ)<ratio → (s:ℝ)<last → ∀ a∈rooms,
        M₀*((rates (chart a)).1*((s:ℝ)+(s:ℝ)/(rp:ℝ))+(s:ℝ)*L a*(rates (chart a)).2)<η := by
  intro rates
  have positive (i : «ι») : 0<(rates i).1 ∧ 0<(rates i).2 :=
    fundedObservationPrices_positive b «D» raw z m ρ sf θ d ds ε δ C code weight bounded
      materialRad baseField spray parameter (c i) j smooth hf hd hflag hsite hsol (originalCutoffBody atlas c i)
      (originalCutoffBody_compact atlas c i (valid i)) (originalCutoffBody_source atlas c i (valid i))
  exact finite_original_packet_widths_on_menu (B:=M) M₀ η (fun i => (rates i).1) (fun i => (rates i).2)
    hM hη (fun i => (positive i).1.le) (fun i => (positive i).2.le)

end ChartCutoffs

section PolarRooms

local notation "H₀" => (n-2)*(n-1)/2
variable (materialHeight : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
  (heightSmooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ materialHeight)
  (h₇ : 7≤n) {«ι» : Type*} [Fintype «ι»] {atlas : BufferedScalarAtlas «ι» n M}
  {collar : PrefixChartCollars atlas «D».beforePulse}
  (rooms : FundedPolarChartCover atlas collar (referencePolarPatch f))
  (seeds : OriginalPolarSeeds «D» raw z m ρ θ ds σ ε strength weight weak fields
    u materialHeight h₀ h₇ hu heightSmooth hi door rooms names)
private theorem reachedHeightSmooth (h : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
    (hs : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ h) :
    ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E («D».beforePulse+1)) ∞ (HistoryCoordinates.inventoryHeight «D» h) :=
  (HistoryCoordinates.blockIndexIsometry
    (HistoryCoordinates.inventory_height_count «D»).symm).toContinuousLinearEquiv.contDiff.contMDiff.comp hs
local notation "materialHeight₀" => HistoryCoordinates.inventoryHeight «D» materialHeight
local notation "smoothHeight₀" => reachedHeightSmooth «D» materialHeight heightSmooth
local notation "polarGraph" => Reference.referenceGraph u materialHeight₀ h₀
local notation "polarCols" => actualGraphColumns data₁ f u materialHeight₀ h₀ hi door weak mem₄
local notation "polarStates" => realize (n:=n) data₁ polarCols polarGraph radii slopes rp up
variable (polarGap : ∀ k ≤ «D».beforePulse,
  let recipe := strengthRecipe (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight)
    (fun i => donorFraction σ (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (Fin.castSucc i)) strength
  let hgt := HistoryCoordinates.inventoryHeight «D» materialHeight
  let columns := actualGraphColumns recipe f u hgt h₀ hi door weak (fun i x _ => fields.2.2.2.1 i x)
  let history := realize (n := n) recipe columns (Reference.referenceGraph u hgt h₀) radii slopes rp up
  ProjectionDoor (n := n) (history k).F (history (k+1)).F)

/-- Every observation in the elected polar room uses the same frame as the
realized graph. Differentiability of the terminal model is supplied by the
embedded seed and the centered observation. -/
theorem elected_polar_model_kernel_jet_price (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsolved : ContMDiff IM 𝓘(ℝ,Rows → ℝ) ∞ (solvedScalarFamily layout₀ ds base₀ ε))
    (hs : 1≤strength) (rangeσ : ∀ h,range (σ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | σ h x=1})
    (b : Basis (Fin n) ℝ Model)
    (metric : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b metric weight rad)
    (rot : OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε ord₄ materialRad baseField imm parameter)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (wSmooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ ((data₁).weight i))
    (pSmooth : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data₁).pulsePhase)
    (c : M) (K : Set M) (compact : IsCompact K) (sub : K⊆(extChartAt IM c).source) (room : M) :
    ∃ price>0,∀ (center : Model) (s : Installation.FiniteInstallationFamily.Scale) (y : Model)
      (hy : center+(s:ℝ) • y ∈ (extChartAt IM c).target),
      let x := (extChartAt IM c).symm (center+(s:ℝ) • y)
      x∈K → x∈referencePolarPatch f (rooms.frame room) →
        ElectedKernelJetReadAt («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
          (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
          (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=materialHeight₀) (h₀:=h₀)
          (hu:=hu) (hh:=smoothHeight₀) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
          (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=polarGap)
          (names:=names) (S:=seeds.original room) (basis:=seeds.basis room)
          (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
          (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) j b c center s y hy price := by
  obtain ⟨P,hP,pay⟩ := elected_model_kernel_jet_price_of_frame («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=materialHeight₀) (h₀:=h₀)
      (hu:=hu) (hh:=smoothHeight₀) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=polarGap)
      (names:=names) (S:=seeds.original room) (basis:=seeds.basis room)
      (same:=seeds.original_columns room) (horizontal:=seeds.horizontal_read room)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio)
      j hf hsolved hs rangeσ marked b metric imm rad geom rot hd hflag hsite wSmooth pSmooth c K compact sub
  refine ⟨P,hP,?_⟩
  intro center s y hy x hx hp
  exact pay center s y hy hx (Or.inr (OriginalPolarSeeds.scaled_basis_differentiableAt «D» raw z m ρ θ ds σ ε strength weight weak fields u materialHeight h₀ h₇ hu heightSmooth hi door rooms names seeds
    href imm room c center (s:ℝ) y hy hp))

/-- On a compact portion of an elected polar room, the whole physical jet
has a uniform estimate at every stress. The two packet prices can be
purchased before the incoming pulse. The seed price multiplies the absolute
terminal width. -/
theorem elected_polar_model_full_jet_price (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsolved : ContMDiff IM 𝓘(ℝ,Rows → ℝ) ∞ (solvedScalarFamily layout₀ ds base₀ ε))
    (hs : 1≤strength) (rangeσ : ∀ h,range (σ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | σ h x=1})
    (b : Basis (Fin n) ℝ Model)
    (metric : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b metric weight rad)
    (rot : OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε ord₄ materialRad baseField imm parameter)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (wSmooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ ((data₁).weight i))
    (pSmooth : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data₁).pulsePhase)
    (c : M) (K : Set M) (compact : IsCompact K) (sub : K⊆(extChartAt IM c).source) (room : M)
    (Z : Set Model) (compactZ : IsCompact Z) (inChart : Z⊆(extChartAt IM c).target)
    (inRoom : ∀ u∈Z,(extChartAt IM c).symm u∈referencePolarPatch f (rooms.frame room)) :
    let slowPurchase := normalizedObservation_ratio_price b «D» raw z m ρ sf θ d ds ε δ C code
      (data₁).weight (actualGraphColumns_valid data₁ f u materialHeight₀ h₀ hu smoothHeight₀ hi door weak mem₄ bound₄ unit₄).weight_abs materialRad baseField spray parameter c j
      wSmooth (data₁).pulsePhase pSmooth hf hd hflag hsite hsolved K compact sub
    let valuePurchase := normalizedObservation_value_price b «D» raw z m ρ sf θ d ds ε δ C code
      (data₁).weight (actualGraphColumns_valid data₁ f u materialHeight₀ h₀ hu smoothHeight₀ hi door weak mem₄ bound₄ unit₄).weight_abs materialRad baseField spray parameter c j
      wSmooth hf hd hflag hsite hsolved K compact sub
    ∃ L>0,∀ (center : Model) (s : Installation.FiniteInstallationFamily.Scale) (y : Model)
      (hy : center+(s:ℝ) • y ∈ (extChartAt IM c).target),
      (extChartAt IM c).symm (center+(s:ℝ) • y)∈K → center+(s:ℝ) • y∈Z →
        ElectedFullJetReadAt («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
          (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
          (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=materialHeight₀) (h₀:=h₀)
          (hu:=hu) (hh:=smoothHeight₀) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
          (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=polarGap)
          (names:=names) (S:=seeds.original room) (basis:=seeds.basis room)
          (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
          (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) j b c center s y hy slowPurchase.choose valuePurchase.choose L := by
  exact elected_full_jet_on_frame («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=materialHeight₀) (h₀:=h₀)
      (hu:=hu) (hh:=smoothHeight₀) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=polarGap)
      (names:=names) (S:=seeds.original room) (basis:=seeds.basis room)
      (same:=seeds.original_columns room) (horizontal:=seeds.horizontal_read room)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio)
      j hf hsolved hs rangeσ marked b metric imm rad geom rot hd hflag hsite wSmooth pSmooth c K compact sub
      Z compactZ (fun y hy => OriginalPolarSeeds.basis_chart_smoothAt «D» raw z m ρ θ ds σ ε strength weight weak fields u materialHeight h₀ h₇ hu heightSmooth hi door rooms names seeds href imm room c y (inChart hy) (inRoom y hy))

/-- Use the prices for the literal elected weights and measuring phase.
No previous graph or scale occurs in either number. -/
theorem elected_polar_model_prepaid_jet_price (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsolved : ContMDiff IM 𝓘(ℝ,Rows → ℝ) ∞ (solvedScalarFamily layout₀ ds base₀ ε))
    (hs : 1≤strength) (rangeσ : ∀ h,range (σ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | σ h x=1})
    (b : Basis (Fin n) ℝ Model)
    (metric : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b metric weight rad)
    (rot : OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε ord₄ materialRad baseField imm parameter)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (c : M) (K : Set M) (compact : IsCompact K) (sub : K⊆(extChartAt IM c).source) (room : M)
    (Z : Set Model) (compactZ : IsCompact Z) (inChart : Z⊆(extChartAt IM c).target)
    (inRoom : ∀ u∈Z,(extChartAt IM c).symm u∈referencePolarPatch f (rooms.frame room)) :
    let rates := fundedObservationPrices b «D» raw z m ρ sf θ d ds ε δ C code weight
      (fun i x => (fields.2.1 i x).2) materialRad baseField spray parameter c j
      smoothWeight hf hd hflag hsite hsolved K compact sub
    ∃ L>0,∀ (center : Model) (s : Installation.FiniteInstallationFamily.Scale) (y : Model)
      (hy : center+(s:ℝ) • y ∈ (extChartAt IM c).target),
      (extChartAt IM c).symm (center+(s:ℝ) • y)∈K → center+(s:ℝ) • y∈Z →
        ElectedFullJetReadAt («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
          (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
          (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=materialHeight₀) (h₀:=h₀)
          (hu:=hu) (hh:=smoothHeight₀) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
          (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=polarGap)
          (names:=names) (S:=seeds.original room) (basis:=seeds.basis room)
          (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
          (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) j b c center s y hy rates.1 rates.2 L := by
  have smoothW : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ ((data₁).weight i) := smoothWeight
  have smoothP : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data₁).pulsePhase :=
    fundedObservationPhase_smooth «D» raw z m ρ θ ds ε hsolved
  exact elected_polar_model_full_jet_price («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
    (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
    (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (materialHeight:=materialHeight) (h₀:=h₀) (h₇:=h₇)
    (hu:=hu) (heightSmooth:=heightSmooth) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
    (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (polarGap:=polarGap)
    (names:=names) (rooms:=rooms) (seeds:=seeds) (Radii:=Radii) (baseField:=baseField) (spray:=spray)
    (parameter:=parameter) (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio)
    j href hf hsolved hs rangeσ marked b metric imm rad geom rot hd hflag hsite smoothW smoothP
    c K compact sub room Z compactZ inChart inRoom

section SeedFramePrice
variable {«D» raw z m ρ θ ds σ ε strength weight weak fields u materialHeight h₀ h₇ hu heightSmooth hi door rooms names}

/-- This price uses the elected original basis on the fixed material cut
and the late polar room. It takes no installation radii or previous states. -/
def OriginalPolarSeeds.positiveFramePrice
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (c : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (c i)) (a : M) : {L : ℝ // 0<L} :=
  let i := rooms.chart a
  let e := extChartAt IM (c i)
  let Z := Metric.closedBall (atlas.chart i a) (rooms.radius a/8)
  let B := fun z : Model => (Nrm (e.symm z)).subtypeL.comp
    (seeds.basis a (e.symm z)).toContinuousLinearEquiv.toContinuousLinearMap
  let smooth : ∀ z∈Z,ContDiffAt ℝ ∞ B z := by
    intro pt₁ hz
    have inside := rooms.supported a pt₁ (Metric.closedBall_subset_closedBall
      (by linarith only [rooms.positive a] : rooms.radius a/8≤rooms.radius a) hz)
    have hz' : pt₁∈e.target := by
      change pt₁∈(extChartAt IM (c i)).target
      rw [←charts i]
      exact collar.patch_target i inside.1
    have same : (atlas.chart i).symm pt₁=e.symm pt₁ :=
      congrArg (fun t : PartialEquiv M Model => t.symm pt₁) (charts i)
    exact OriginalPolarSeeds.basis_chart_smoothAt «D» raw z m ρ θ ds σ ε strength weight weak fields u materialHeight h₀ h₇ hu heightSmooth hi door rooms names seeds href imm a (c i) pt₁ hz' (same ▸ inside.2.2)
  let pay := compact_observationReframe_first (m:=«D».beforePulse) B Z (isCompact_closedBall _ _) smooth
  ⟨pay.choose,pay.choose_spec.1⟩

/-- The absolute-scale frame price, with the seed already fixed. -/
def OriginalPolarSeeds.framePrice
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (c : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (c i)) (a : M) : ℝ := (seeds.positiveFramePrice href imm c charts a).val

theorem OriginalPolarSeeds.framePrice_pos
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (c : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (c i)) (a : M) : 0<seeds.framePrice href imm c charts a :=
  (seeds.positiveFramePrice href imm c charts a).property

end SeedFramePrice

/-- Each actual closed eighth-radius polar ball uses the price of its
original full chart cutoff, and its own late seed derivative price. -/
theorem funded_polar_cutoff_full_jet_at_seed_price (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsolved : ContMDiff IM 𝓘(ℝ,Rows → ℝ) ∞ (solvedScalarFamily layout₀ ds base₀ ε))
    (hs : 1≤strength) (rangeσ : ∀ h,range (σ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | σ h x=1})
    (b : Basis (Fin n) ℝ Model)
    (metric : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b metric weight rad)
    (rot : OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε ord₄ materialRad baseField imm parameter)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (c : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (c i)) (a : M) :
    let i := rooms.chart a
    let e := extChartAt IM (c i)
    let valid : tsupport (atlas.cutoff i)⊆e.target := by
      change tsupport (atlas.cutoff i) ⊆ (extChartAt IM (c i)).target
      rw [←charts i]
      exact atlas.supportCutoff i
    let material := originalCutoffBody atlas c i
    let rates := fundedObservationPrices b «D» raw z m ρ sf θ d ds ε δ C code weight bound₄
      materialRad baseField spray parameter (c i) j smoothWeight hf hd hflag hsite hsolved material
      (originalCutoffBody_compact atlas c i valid) (originalCutoffBody_source atlas c i valid)
    let Z := Metric.closedBall (atlas.chart i a) (rooms.radius a/8)
    let L := seeds.framePrice href imm c charts a
    0<L ∧ ∀ (center : Model) (s : Installation.FiniteInstallationFamily.Scale) (y : Model) (hy : center+(s:ℝ) • y∈e.target),
      center+(s:ℝ) • y∈Z →
      ElectedFullJetReadAt («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=materialHeight₀) (h₀:=h₀)
      (hu:=hu) (hh:=smoothHeight₀) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=polarGap)
      (names:=names) (S:=seeds.original a) (basis:=seeds.basis a)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) j b (c i) center s y hy rates.1 rates.2 L := by
  intro i e valid material rates Z L
  have inside (z : Model) (hz : z∈Z) :=
    rooms.supported a z (Metric.closedBall_subset_closedBall
      (by linarith only [rooms.positive a] : rooms.radius a/8≤rooms.radius a) hz)
  have support (u : Model) (hu : u∈Z) : u∈tsupport (atlas.cutoff i) :=
    subset_tsupport _ ((inside u hu).2.1.trans_ne one_ne_zero)
  have opened : Z⊆e.target := fun z hz => valid (support z hz)
  have room (u : Model) (hu : u∈Z) : e.symm u∈referencePolarPatch f (rooms.frame a) := by
    have same : (atlas.chart i).symm u=e.symm u := congrArg (fun t : PartialEquiv M Model => t.symm u) (charts i)
    exact same ▸ (inside u hu).2.2
  have reg (pt₁ : Model) (hz : pt₁∈Z) := OriginalPolarSeeds.basis_chart_smoothAt «D» raw z m ρ θ ds σ ε strength weight weak fields u materialHeight h₀ h₇ hu heightSmooth hi door rooms names seeds href imm a (c i) pt₁ (opened hz) (room pt₁ hz)
  have paid := elected_full_jet_at_purchased_frame («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=materialHeight₀) (h₀:=h₀)
      (hu:=hu) (hh:=smoothHeight₀) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=polarGap)
      (names:=names) (S:=seeds.original a) (basis:=seeds.basis a)
      (same:=seeds.original_columns a) (horizontal:=seeds.horizontal_read a)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio)
      j hf hsolved hs rangeσ marked b metric imm rad geom rot hd hflag hsite
      (show ∀ k,ContMDiff IM 𝓘(ℝ,ℝ) ∞ ((data₁).weight k) from smoothWeight)
      (show ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data₁).pulsePhase from fundedObservationPhase_smooth «D» raw z m ρ θ ds ε hsolved)
      (c i) material (originalCutoffBody_compact atlas c i valid) (originalCutoffBody_source atlas c i valid)
      Z (isCompact_closedBall _ _) reg
  refine ⟨paid.1,?_⟩
  intro center s y hy hz
  exact paid.2 center s y hy ⟨_,support _ hz,rfl⟩ hz

/-- Each actual closed eighth-radius polar ball uses the price of its
original full chart cutoff, and its own late seed derivative price. -/
theorem funded_polar_cutoff_full_jet_price (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsolved : ContMDiff IM 𝓘(ℝ,Rows → ℝ) ∞ (solvedScalarFamily layout₀ ds base₀ ε))
    (hs : 1≤strength) (rangeσ : ∀ h,range (σ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | σ h x=1})
    (b : Basis (Fin n) ℝ Model)
    (metric : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b metric weight rad)
    (rot : OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε ord₄ materialRad baseField imm parameter)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (c : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (c i)) (a : M) :
    let i := rooms.chart a
    let e := extChartAt IM (c i)
    let valid : tsupport (atlas.cutoff i)⊆e.target := by
      change tsupport (atlas.cutoff i) ⊆ (extChartAt IM (c i)).target
      rw [←charts i]
      exact atlas.supportCutoff i
    let material := originalCutoffBody atlas c i
    let rates := fundedObservationPrices b «D» raw z m ρ sf θ d ds ε δ C code weight bound₄
      materialRad baseField spray parameter (c i) j smoothWeight hf hd hflag hsite hsolved material
      (originalCutoffBody_compact atlas c i valid) (originalCutoffBody_source atlas c i valid)
    let Z := Metric.closedBall (atlas.chart i a) (rooms.radius a/8)
    ∃ L>0,∀ (center : Model) (s : Installation.FiniteInstallationFamily.Scale) (y : Model) (hy : center+(s:ℝ) • y∈e.target),
      center+(s:ℝ) • y∈Z →
      ElectedFullJetReadAt («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=materialHeight₀) (h₀:=h₀)
      (hu:=hu) (hh:=smoothHeight₀) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=polarGap)
      (names:=names) (S:=seeds.original a) (basis:=seeds.basis a)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) j b (c i) center s y hy rates.1 rates.2 L := by
  exact ⟨seeds.framePrice href imm c charts a,
    funded_polar_cutoff_full_jet_at_seed_price («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
    (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
    (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (materialHeight:=materialHeight) (h₀:=h₀) (h₇:=h₇)
    (hu:=hu) (heightSmooth:=heightSmooth) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
    (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (polarGap:=polarGap)
    (names:=names) (rooms:=rooms) (seeds:=seeds) (Radii:=Radii) (baseField:=baseField) (spray:=spray)
    (parameter:=parameter) (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio)
    j href hf hsolved hs rangeσ marked b metric imm rad geom rot hd hflag hsite smoothWeight c charts a⟩

/-- Choose the terminal base after fixing the seed. The incoming width and
all absolute scales are quantified only after the common base cap. -/
theorem OriginalPolarSeeds.original_terminal_width (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model) (b : Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hsol : ContMDiff IM 𝓘(ℝ,Rows → ℝ) ∞ (solvedScalarFamily layout₀ ds base₀ ε))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (c : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (c i))
    (M₀ η : ℝ) (hM : 0≤M₀) (hη : 0<η) :
    let valid (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (c i)).target := by
      change tsupport (atlas.cutoff i) ⊆ (extChartAt IM (c i)).target
      rw [←charts i]
      exact atlas.supportCutoff i
    let rates := fun i => fundedObservationPrices b «D» raw z m ρ sf θ d ds ε δ C code weight bound₄
      materialRad baseField spray parameter (c i) j smoothWeight hf hd hflag hsite hsol (originalCutoffBody atlas c i)
      (originalCutoffBody_compact atlas c i (valid i)) (originalCutoffBody_source atlas c i (valid i))
    let early := original_cutoff_ratio («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
      (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=Radii)
      (baseField:=baseField) (spray:=spray) (parameter:=parameter) atlas c j b bound₄
      smoothWeight hf hd hflag hsite hsol valid M₀ η hM hη
    0<early.choose ∧ ∃ last>0,∀ (s rp : Installation.FiniteInstallationFamily.Scale),(s:ℝ)/(rp:ℝ)<early.choose → (s:ℝ)<last →
      ∀ a∈rooms.centers, M₀*((rates (rooms.chart a)).1*((s:ℝ)+(s:ℝ)/(rp:ℝ))+
        (s:ℝ)*seeds.framePrice href imm c charts a*(rates (rooms.chart a)).2)<η := by
  intro valid rates early
  exact ⟨early.choose_spec.1,early.choose_spec.2 rooms.centers rooms.chart
    (seeds.framePrice href imm c charts) (fun a _ => (seeds.framePrice_pos href imm c charts a).le)⟩

/-- Every physical point is evaluated in a member of the original funded
polar cover. The center and terminal scale can be arbitrary later
choices; they change only the coordinate representative of that point. -/
theorem funded_polar_material_full_jet (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsolved : ContMDiff IM 𝓘(ℝ,Rows → ℝ) ∞ (solvedScalarFamily layout₀ ds base₀ ε))
    (hs : 1≤strength) (rangeσ : ∀ h,range (σ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | σ h x=1})
    (b : Basis (Fin n) ℝ Model)
    (metric : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b metric weight rad)
    (rot : OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε ord₄ materialRad baseField imm parameter)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (c : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (c i))
    (x : M) :
    ∃ a∈rooms.centers,∀ (center : «ι»→Model) (s : Installation.FiniteInstallationFamily.Scale),∃ y : Model,
      let i := rooms.chart a
      let e := extChartAt IM (c i)
      let valid : tsupport (atlas.cutoff i)⊆e.target := by
        change tsupport (atlas.cutoff i) ⊆ (extChartAt IM (c i)).target
        rw [←charts i]
        exact atlas.supportCutoff i
      let rates := fundedObservationPrices b «D» raw z m ρ sf θ d ds ε δ C code weight bound₄
        materialRad baseField spray parameter (c i) j smoothWeight hf hd hflag hsite hsolved
        (originalCutoffBody atlas c i) (originalCutoffBody_compact atlas c i valid) (originalCutoffBody_source atlas c i valid)
      ∃ hy : center i+(s:ℝ) • y∈e.target,
      center i+(s:ℝ) • y=atlas.chart i x ∧ e.symm (center i+(s:ℝ) • y)=x ∧
      atlas.chart i x∈Metric.ball (atlas.chart i a) (rooms.radius a/8) ∧
      ElectedFullJetReadAt («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=materialHeight₀) (h₀:=h₀)
      (hu:=hu) (hh:=smoothHeight₀) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=polarGap)
      (names:=names) (S:=seeds.original a) (basis:=seeds.basis a)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) j b (c i) (center i) s y hy rates.1 rates.2 (seeds.framePrice href imm c charts a) := by
  obtain ⟨a,ha,source,core⟩ := rooms.covers x
  refine ⟨a,ha,?_⟩
  intro center s
  let i := rooms.chart a
  let y := (s:ℝ)⁻¹ • (atlas.chart i x-center i)
  have value : center i+(s:ℝ) • y=atlas.chart i x := by
    dsimp only [y]
    rw [smul_smul,mul_inv_cancel₀ s.property.ne',one_smul]
    abel
  refine ⟨y,?_⟩
  intro i' e valid rates
  have hy : center i+(s:ℝ) • y∈e.target := by
    change center i+(s:ℝ) • y∈(extChartAt IM (c i)).target
    rw [value,←charts i]
    exact (atlas.chart i).map_source source
  have coord : e.symm (center i+(s:ℝ) • y)=x := by
    change (extChartAt IM (c i)).symm (center i+(s:ℝ) • y)=x
    rw [value,←charts i]
    exact (atlas.chart i).left_inv source
  have pay := funded_polar_cutoff_full_jet_at_seed_price («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
    (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
    (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (materialHeight:=materialHeight) (h₀:=h₀) (h₇:=h₇)
    (hu:=hu) (heightSmooth:=heightSmooth) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
    (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (polarGap:=polarGap)
    (names:=names) (rooms:=rooms) (seeds:=seeds) (Radii:=Radii) (baseField:=baseField) (spray:=spray)
    (parameter:=parameter) (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio)
    j href hf hsolved hs rangeσ marked b metric imm rad geom rot hd hflag hsite smoothWeight c charts a
  refine ⟨hy,value,coord,core,pay.2 (center i) s y hy ?_⟩
  rw [value]
  exact Metric.ball_subset_closedBall core

/-- The full operator estimate and both original row estimates hold in
one polar room at the same material point before the late center and scale
are chosen. -/
theorem funded_polar_material_operator_price (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsolved : ContMDiff IM 𝓘(ℝ,Rows → ℝ) ∞ (solvedScalarFamily layout₀ ds base₀ ε))
    (hs : 1≤strength) (rangeσ : ∀ h,range (σ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | σ h x=1})
    (b : Basis (Fin n) ℝ Model)
    (metric : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b metric weight rad)
    (rot : OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε ord₄ materialRad baseField imm parameter)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (c : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (c i))
    (x : M) :
    ∃ a∈rooms.centers,∀ (center : «ι»→Model) (s : Installation.FiniteInstallationFamily.Scale),∃ y : Model,
      let i := rooms.chart a
      let e := extChartAt IM (c i)
      let valid : tsupport (atlas.cutoff i)⊆e.target := by
        change tsupport (atlas.cutoff i) ⊆ (extChartAt IM (c i)).target
        rw [←charts i]
        exact atlas.supportCutoff i
      let rates := fundedObservationPrices b «D» raw z m ρ sf θ d ds ε δ C code weight bound₄
        materialRad baseField spray parameter (c i) j smoothWeight hf hd hflag hsite hsolved
        (originalCutoffBody atlas c i) (originalCutoffBody_compact atlas c i valid) (originalCutoffBody_source atlas c i valid)
      ∃ hy : center i+(s:ℝ) • y∈e.target,
      center i+(s:ℝ) • y=atlas.chart i x ∧ e.symm (center i+(s:ℝ) • y)=x ∧
      atlas.chart i x∈Metric.ball (atlas.chart i a) (rooms.radius a/8) ∧
      ElectedFullJetReadAt («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=materialHeight₀) (h₀:=h₀)
      (hu:=hu) (hh:=smoothHeight₀) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=polarGap)
      (names:=names) (S:=seeds.original a) (basis:=seeds.basis a)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) j b (c i) (center i) s y hy rates.1 rates.2 (seeds.framePrice href imm c charts a) ∧
      ElectedFullOperatorAt («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=materialHeight₀) (h₀:=h₀)
      (hu:=hu) (hh:=smoothHeight₀) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=polarGap)
      (names:=names) (S:=seeds.original a) (basis:=seeds.basis a)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) j b (c i) (center i) s y hy rates.1 rates.2 (seeds.framePrice href imm c charts a) := by
  obtain ⟨a,ha,pay⟩ := funded_polar_material_full_jet («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
    (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
    (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (materialHeight:=materialHeight) (h₀:=h₀) (h₇:=h₇)
    (hu:=hu) (heightSmooth:=heightSmooth) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
    (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (polarGap:=polarGap)
    (names:=names) (rooms:=rooms) (seeds:=seeds) (Radii:=Radii) (baseField:=baseField) (spray:=spray)
    (parameter:=parameter) (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio)
    j href hf hsolved hs rangeσ marked b metric imm rad geom rot hd hflag hsite smoothWeight c charts x
  refine ⟨a,ha,?_⟩
  intro center s
  obtain ⟨y,hy,value,src,core,full⟩ := pay center s
  refine ⟨y,hy,value,src,core,full,?_⟩
  let i := rooms.chart a
  have valid : tsupport (atlas.cutoff i)⊆(extChartAt IM (c i)).target := by
    change tsupport (atlas.cutoff i) ⊆ (extChartAt IM (c i)).target
    rw [←charts i]
    exact atlas.supportCutoff i
  have pos := fundedObservationPrices_positive b «D» raw z m ρ sf θ d ds ε δ C code weight bound₄
    materialRad baseField spray parameter (c i) j smoothWeight hf hd hflag hsite hsolved
    (originalCutoffBody atlas c i) (originalCutoffBody_compact atlas c i valid) (originalCutoffBody_source atlas c i valid)
  exact ElectedFullJetReadAt.complete_operator («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=materialHeight₀) (h₀:=h₀)
      (hu:=hu) (hh:=smoothHeight₀) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=polarGap)
      (names:=names) (S:=seeds.original a) (basis:=seeds.basis a)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) j b (c i) (center i) s y hy _ _ _
    pos.1.le pos.2.le (seeds.framePrice_pos href imm c charts a).le full

/-- The finite Gaussian rows and the full shape operator use the same early
width. Its additional factor is determined by the original funded counts. -/
theorem full_packet_common_width {I B₀ : Type*} [Fintype I] (M₀ η : ℝ) (P A : I→ℝ)
    (hM : 0≤M₀) (hη : 0<η) (hP : ∀ i,0≤P i) (hA : ∀ i,0≤A i) :
    ∃ ratio>0,∀ (rooms : Finset B₀) (index : B₀→I) (L : B₀→ℝ), (∀ x∈rooms,0≤L x) →
      ∃ last>0,∀ s rp : Installation.FiniteInstallationFamily.Scale,(s:ℝ)/(rp:ℝ)<ratio → (s:ℝ)<last → ∀ x∈rooms,
        let fee := P (index x)*((s:ℝ)+(s:ℝ)/(rp:ℝ))+(s:ℝ)*L x*A (index x)
        M₀*fee<η ∧ completePacketOutputBound «D».beforePulse ((2*n-1)-n)*fee<η := by
  let carrier := completePacketOutputBound «D».beforePulse ((2*n-1)-n)
  let total := max M₀ carrier
  have ht : 0≤total := hM.trans (le_max_left _ _)
  obtain ⟨ratio,hr,pay⟩ := finite_original_packet_widths_on_menu (B:=B₀) total η P A ht hη hP hA
  refine ⟨ratio,hr,?_⟩
  intro rooms index L hL
  obtain ⟨last,hl,p⟩ := pay rooms index L hL
  refine ⟨last,hl,?_⟩
  intro s rp hs hlast x hx fee
  have cap : total*fee<η := p s rp hs hlast x hx
  have nonneg : 0≤fee := add_nonneg (mul_nonneg (hP _) (add_nonneg s.property.le (div_nonneg s.property.le rp.property.le)))
    (mul_nonneg (mul_nonneg s.property.le (hL x hx)) (hA _))
  exact ⟨(mul_le_mul_of_nonneg_right (le_max_left _ _) nonneg).trans_lt cap,
    (mul_le_mul_of_nonneg_right (le_max_right _ _) nonneg).trans_lt cap⟩

end PolarRooms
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
#print axioms MaterialKernelPatch.RawSignedProgram.priced_reached_rows
#print axioms FiniteGaussianReaderRooms.reached_pair
#print axioms originalCutoffBody_compact
#print axioms originalCutoffBody_source
#print axioms original_cutoff_ratio
#print axioms elected_polar_model_kernel_jet_price
#print axioms elected_polar_model_full_jet_price
#print axioms elected_polar_model_prepaid_jet_price
#print axioms OriginalPolarSeeds.framePrice_pos
#print axioms funded_polar_cutoff_full_jet_at_seed_price
#print axioms funded_polar_cutoff_full_jet_price
#print axioms OriginalPolarSeeds.original_terminal_width
#print axioms funded_polar_material_full_jet
#print axioms funded_polar_material_operator_price
#print axioms full_packet_common_width

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
