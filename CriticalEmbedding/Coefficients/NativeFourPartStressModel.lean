import CriticalEmbedding.Coefficients.NativeElectedFrame
import CriticalEmbedding.Endpoint.TerminalShapeCoordinates
import GlobalEmbedding.Paper.SymmetricSquareLinearMap
import GlobalEmbedding.Paper.SymmetricBilinearDescendEvaluation

/-! # The terminal stress model on the elected four-part material history -/

noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000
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

private local instance nativeFourPartStressModelCompactAngle : CompactSpace Real.Angle := by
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

section TensorRead

private theorem symmetric_square_inverse {U V : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] (e : U ≃ₗ[ℝ] V) :
    (symmetricSquareLinearMap e.symm.toLinearMap).comp (symmetricSquareLinearMap e.toLinearMap) =
      LinearMap.id := by
  have onTensor :
      ((symmetricSquareLinearMap e.symm.toLinearMap).comp (symmetricSquareLinearMap e.toLinearMap)).comp
        (symmetricSquareQuotient U) =
      (LinearMap.id : SymmetricSquare U →ₗ[ℝ] SymmetricSquare U).comp (symmetricSquareQuotient U) := by
    apply TensorProduct.ext'
    intro a b
    change symmetricSquareLinearMap e.symm.toLinearMap
      (symmetricSquareLinearMap e.toLinearMap (symmetricSquareProduct U a b))=symmetricSquareProduct U a b
    change symmetricSquareProduct U (e.symm (e a)) (e.symm (e b)) = symmetricSquareProduct U a b
    rw [e.symm_apply_apply, e.symm_apply_apply]
  apply LinearMap.ext
  intro z
  induction z using Submodule.Quotient.induction_on with
  | _ t => exact congrArg (fun L : U ⊗[ℝ] U →ₗ[ℝ] SymmetricSquare U => L t) onTensor

variable {Fibre : Type*} [NormedAddCommGroup Fibre] [NormedSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]

/-- A tensor in the original manifold fiber has its two slots pushed by
the actual derivative of this chart. Both directions descend through
the symmetric tensor quotient. -/
def originalChartTensorEquiv (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model) {c x : M}
    (hx : x∈(extChartAt IM c).source) : Old x ≃ₗ[ℝ] Fibre :=
  let e := (chart_tangent_equiv hx).choose.toLinearEquiv
  let square : SymmetricSquare (TangentSpace IM x) ≃ₗ[ℝ] SymmetricSquare Model :=
    { toLinearMap := symmetricSquareLinearMap e.toLinearMap
      invFun := symmetricSquareLinearMap e.symm.toLinearMap
      left_inv := fun a => DFunLike.congr_fun (symmetric_square_inverse e) a
      right_inv := fun a => DFunLike.congr_fun (symmetric_square_inverse e.symm) a }
  ((stressFiberEquiv IM M x).trans square).trans j.symm

theorem originalChartTensorEquiv_product (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    {c x : M} (hx : x∈(extChartAt IM c).source) (b : Basis (Fin n) ℝ Model) (i k : Fin n) :
    originalChartTensorEquiv j hx
      (stressProductProbe (I := IM) x (materialChartBasis b hx i) (materialChartBasis b hx k)) =
      j.symm (symmetricSquareProduct Model (b i) (b k)) := by
  let e := (chart_tangent_equiv hx).choose
  change j.symm (symmetricSquareLinearMap e.toLinearMap ((stressFiberEquiv IM M x)
    ((stressFiberEquiv IM M x).symm (symmetricSquareProduct (TangentSpace IM x)
      (e.symm (b i)) (e.symm (b k))))))=_
  rw [LinearEquiv.apply_symm_apply]
  change j.symm (symmetricSquareProduct Model (e (e.symm (b i))) (e (e.symm (b k))))=_
  rw [e.apply_symm_apply,e.apply_symm_apply]

variable {q p dimF : ℕ}

theorem stressRead_on_products (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model) (A : HeldShapeTensor n q)
    (symmetric : ∀ v w,A v w=A w v) (v w : Model) (i : Fin q) :
    terminalTensorStressRead j A (j.symm (symmetricSquareProduct Model v w)) i=(A v w) i := by
  rw [terminalTensorStressRead_coordinate,integerFeedbackStressRead_product]
  change (inner ℝ ((EuclideanSpace.basisFun (Fin q) ℝ) i) (A v w)+
    inner ℝ ((EuclideanSpace.basisFun (Fin q) ℝ) i) (A w v))/2=(A v w) i
  rw [symmetric w v,EuclideanSpace.basisFun_inner]
  ring

/-- The physical terminal contraction in material coordinates and the
double sum on the original fiber are equal for every original stress. -/
theorem original_frame_tensor_read (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model) {c x : M}
    (hx : x∈(extChartAt IM c).source) (b : Basis (Fin n) ℝ Model) (A : HeldShapeTensor n q)
    (symmetric : ∀ v w,A v w=A w v) (Q : Old x) (i : Fin q) :
    terminalTensorStressRead j A (originalChartTensorEquiv j hx Q) i =
      installedFrameContraction b hx (fun v w => A v w) Q i := by
  let L : Old x →ₗ[ℝ] (Fin q → ℝ) := (EuclideanSpace.equiv (Fin q) ℝ).toLinearEquiv.toLinearMap.comp
    ((terminalTensorStressRead j A).toLinearMap.comp (originalChartTensorEquiv j hx).toLinearMap)
  have eq := installedFrameContraction_eq b hx (fun v w => A v w) L (by
    intro a k h
    change (A (b a) (b k)) h = terminalTensorStressRead j A
      (originalChartTensorEquiv j hx (stressProductProbe (I := IM) x (materialChartBasis b hx a) (materialChartBasis b hx k))) h
    rw [originalChartTensorEquiv_product,stressRead_on_products j A symmetric])
  exact (congrArg (fun f : Old x →ₗ[ℝ] (Fin q → ℝ) => f Q i) eq).symm

theorem original_packet_symmetric {Reg Lab : Type*} [Fintype Lab]
    (P : MainPacket Reg Lab n dimF p) (c : Model) (s : FiniteInstallationFamily.Scale) (y v w : Model) :
    packetAcceleration P c s y v w=packetAcceleration P c s y w v := by
  classical
  simp only [packetAcceleration,ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  change fderiv ℝ (P.phase a.1) (c+(s:ℝ) • y) v • (fderiv ℝ (P.phase a.1) (c+(s:ℝ) • y) w • (_ : CriticalEmbedding.E p)) =
    fderiv ℝ (P.phase a.1) (c+(s:ℝ) • y) w • (fderiv ℝ (P.phase a.1) (c+(s:ℝ) • y) v • (_ : CriticalEmbedding.E p))
  rw [smul_comm]

theorem full_frame_tensor_symmetric {Reg Lab : Type*} [Fintype Lab]
    (F : OldFrame n p q) (C : ℝ) (point : Model→Model) (P : MainPacket Reg Lab n dimF p)
    (c : Model) (s : FiniteInstallationFamily.Scale) (y v w : Model) :
    F.model C point y v w+F.reader C y (packetAcceleration P c s y v w) =
      F.model C point y w v+F.reader C y (packetAcceleration P c s y w v) := by
  have hs : F.model C point y v w=F.model C point y w v := by
    ext i
    simp only [oldFrame_model_coordinate]
    ring
  rw [hs,original_packet_symmetric P c s y v w]

end TensorRead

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
  (rotation : Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)
  (ord : Fin «D».beforePulse → ℝ) (pulseRatio terminalRatio : ℝ)
local notation "electedField" => SliceCoordinates.electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code
  ord₄ materialRad baseField spray rotation time₁
local notation "chartFourier" chartPoint:max => electedChartFourier «D» raw z m ρ sf θ d ds ε δ C code seed
  ord₄ materialRad baseField spray rotation time₁ chartPoint
local notation "debit" => receiptInnerDebit «D» raw z m ρ sf θ d ds ε δ C code σ weight weak fields
  Radii ord pulseRatio terminalRatio strength

variable {Fibre : Type*} [NormedAddCommGroup Fibre] [NormedSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]

include same horizontal in
/-- Both components of the elected packet act on the same original
stress. The point is the actual affine chart mark and the pulse is
the one present after the installed ordinary stages. -/
theorem elected_packet_tensor_original (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model) (hf : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsolved : ContMDiff IM 𝓘(ℝ,Rows → ℝ) ∞ (solvedScalarFamily layout₀ ds base₀ ε))
    (hs : 1≤strength) (rangeσ : ∀ j, Set.range (σ j) ⊆ Icc 0 1)
    (marked : ∀ j, tsupport (d j) ⊆ interior {x | σ j x=1})
    (b : Basis (Fin n) ℝ Model) (c : M) (center : Model)
    (s : FiniteInstallationFamily.Scale) (y : Model) (hy : center+(s:ℝ) • y ∈ (extChartAt IM c).target) :
    let inv := (extChartAt IM c).symm
    let point := fun v : Model => center+(s:ℝ) • v
    let r := point y
    let x := inv r
    let hx : x ∈ (extChartAt IM c).source := (extChartAt IM c).map_target hy
    let mark : PaidMark n M (materialPulseLower 4) (materialPulseUpper 4) := (x,angles₀ s x,pulse₁ x)
    let G := nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε mark
    let P : OldLine n → FourEnergy →ₗ[ℝ] Nrm x := fun l => (electedField l x).toLinearMap
    let R := originalFourierResidual (I := IM) «D» raw z sf ds x P mark.2.1
    let T := chartFourier inv
    let H := materialChartDebit debit inv
    let L := fun v : Model => splitAt (inv v)
    let packet := carriedMainPacket T H L id
    let F := fullFrame inv point
    let tensor := F.model strength point y + readTensor (F.reader strength y) (packetAcceleration packet center s y)
    ∀ a : Fibre, ∀ i : Fin q, terminalTensorStressRead j tensor a i =
      completePacketOperator names (basis x) G R ((originalChartTensorEquiv j hx).symm a) i := by
  intro inv point r x hx mark G P R T H L packet F tensor a i
  have measured := electedFrame_original_stress («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
    (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
    (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
    (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
    (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
    (names:=names) (S:=S) (basis:=basis) (same:=same) (horizontal:=horizontal)
    (Radii:=Radii) (baseField:=baseField) (spray:=spray) (rotation:=rotation)
    (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio)
    hf hsolved hs rangeσ marked b c center s y hy
  let Q := (originalChartTensorEquiv j hx).symm a
  have hsymmetric : ∀ v w,tensor v w=tensor w v :=
    full_frame_tensor_symmetric F strength point packet center s y
  have read := original_frame_tensor_read j hx b tensor hsymmetric Q i
  have back : originalChartTensorEquiv j hx Q=a := (originalChartTensorEquiv j hx).apply_symm_apply a
  rw [back] at read
  exact read.trans (congrArg (fun l : Old x →ₗ[ℝ] (Fin q → ℝ) => l Q i) measured.1)

include same horizontal in
/-- The two full operators define identical first jets on the actual
chart. In particular the derivative includes the movement of the mark,
the incoming pulse, the eigenframe and the original tangent tensor. -/
theorem elected_packet_full_model_jet (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (hf : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsolved : ContMDiff IM 𝓘(ℝ,Rows → ℝ) ∞ (solvedScalarFamily layout₀ ds base₀ ε))
    (hs : 1≤strength) (rangeσ : ∀ h, Set.range (σ h) ⊆ Icc 0 1)
    (marked : ∀ h, tsupport (d h) ⊆ interior {x | σ h x=1})
    (b : Basis (Fin n) ℝ Model) (c : M) (center : Model) (s : FiniteInstallationFamily.Scale) :
    let inv := (extChartAt IM c).symm
    let point := fun v : Model => center+(s:ℝ) • v
    let T := chartFourier inv
    let H := materialChartDebit debit inv
    let L := fun v : Model => splitAt (inv v)
    let packet := carriedMainPacket T H L id
    let F := fullFrame inv point
    let model := fun y : Model => terminalTensorStressRead j
      (F.model strength point y + readTensor (F.reader strength y) (packetAcceleration packet center s y))
    let actual := fun y : Model => if hy : point y∈(extChartAt IM c).target then
      let x := inv (point y)
      let hx : x ∈ (extChartAt IM c).source := (extChartAt IM c).map_target hy
      let mark : PaidMark n M (materialPulseLower 4) (materialPulseUpper 4) := (x,angles₀ s x,pulse₁ x)
      let G := nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε mark
      let P : OldLine n → FourEnergy →ₗ[ℝ] Nrm x := fun l => (electedField l x).toLinearMap
      let R := originalFourierResidual (I := IM) «D» raw z sf ds x P mark.2.1
      (EuclideanSpace.equiv (Fin q) ℝ).symm.toContinuousLinearMap.comp
        (((completePacketOperator names (basis x) G R).comp (originalChartTensorEquiv j hx).symm.toLinearMap).toContinuousLinearMap)
      else 0
    EqOn (physicalShapeJetAt model) (physicalShapeJetAt actual) (point ⁻¹' (extChartAt IM c).target) := by
  intro inv point T H L packet F model actual
  have point_cont : Continuous point := by
    change Continuous (fun v : Model => center + (s : ℝ) • v)
    fun_prop
  have opened : IsOpen (point ⁻¹' (extChartAt IM c).target) :=
    (isOpen_extChartAt_target (I := IM) c).preimage point_cont
  have equal : EqOn model actual (point ⁻¹' (extChartAt IM c).target) := by
    intro y hy
    have inside : point y∈(extChartAt IM c).target := hy
    ext a i
    simp only [actual,dif_pos inside]
    exact elected_packet_tensor_original («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
      (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
      (names:=names) (S:=S) (basis:=basis) (same:=same) (horizontal:=horizontal)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (rotation:=rotation)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio)
      j hf hsolved hs rangeσ marked b c center s y inside a i
  exact fun y hy => Prod.ext (equal hy) ((equal.eventuallyEq_of_mem (opened.mem_nhds hy)).fderiv_eq)

end Complete
#print axioms elected_packet_full_model_jet
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
