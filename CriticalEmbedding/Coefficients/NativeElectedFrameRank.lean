import CriticalEmbedding.Coefficients.NativeElectedFrame
import CriticalEmbedding.Coefficients.NativeElectedPulseMean

/-! The weak component of the elected material packet is the physical
four-direction compression on the actual held kernel. Its surjectivity
and the held-row election give a right inverse and the dimension of the
kernel of the complete, transported old-frame operator. -/

noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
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

private local instance nativeElectedFrameRankCompactAngle : CompactSpace Real.Angle := by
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

section Rows

variable {q m r : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Solve all paid coordinates first and solve the remaining equations
using the original held kernel. No new perturbation of the paid rows
is introduced at this second step. -/
private theorem frameOperator_onto
    (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin r)) (b : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W)
    (G : V →ₗ[ℝ] (Fin (m+1) → ℝ)) (R : V →ₗ[ℝ] W)
    (hG : Surjective G) (hR : Surjective (R.domRestrict G.ker)) :
    Surjective (completePacketOperator names b G R) := by
  exact packetStratumRows_onto names b G R hG hR

/-- A genuine right inverse and a finite operator-norm bound, for the
whole physical reading including its pulse and weak columns. -/
private theorem frameOperator_rightInverse
    (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin r)) (b : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W)
    (G : V →ₗ[ℝ] (Fin (m+1) → ℝ)) (R : V →ₗ[ℝ] W)
    (hG : Surjective G) (hR : Surjective (R.domRestrict G.ker)) :
    let full := completePacketOperator names b G R
    ∃ lift : (Fin q → ℝ) →L[ℝ] V, ∃ price : ℝ, 0<price ∧
      (∀ y, full (lift y)=y) ∧ ∀ y, ‖lift y‖ ≤ price*‖y‖ := by
  intro full
  have onto := frameOperator_onto names b G R hG hR
  obtain ⟨L,hL⟩ := full.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  let lift := L.toContinuousLinearMap
  refine ⟨lift,‖lift‖+1,by positivity,?_,?_⟩
  · intro y
    exact LinearMap.congr_fun hL y
  · intro y
    exact (lift.le_opNorm y).trans (mul_le_mul_of_nonneg_right (by linarith : ‖lift‖≤‖lift‖+1) (norm_nonneg y))

private theorem frameOperator_rank
    (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin r)) (b : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W)
    (G : V →ₗ[ℝ] (Fin (m+1) → ℝ)) (R : V →ₗ[ℝ] W)
    (hG : Surjective G) (hR : Surjective (R.domRestrict G.ker)) :
    let full := completePacketOperator names b G R
    Module.finrank ℝ full.range=q ∧ Module.finrank ℝ full.ker+r=Module.finrank ℝ G.ker := by
  intro full
  have whole : full.range=⊤ := LinearMap.range_eq_top.mpr (frameOperator_onto names b G R hG hR)
  have paid : G.range=⊤ := LinearMap.range_eq_top.mpr hG
  have size := Fintype.card_congr names
  simp only [Fintype.card_fin,Fintype.card_sum,Fintype.card_unit] at size
  have total := full.finrank_range_add_finrank_ker
  have paidRankNullity := G.finrank_range_add_finrank_ker
  rw [whole,finrank_top,Module.finrank_fin_fun] at total
  rw [paid,finrank_top,Module.finrank_fin_fun] at paidRankNullity
  exact ⟨by rw [whole,finrank_top,Module.finrank_fin_fun],by omega⟩

end Rows

section Compression

variable {lo hi : ℝ}
local notation "UnitTime" => Icc (0 : ℝ) 1
local notation "Slow" => M × Icc lo hi
local notation "FrameRaw" => (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)
local notation "ℓ" => SliceCoordinates.sprayLabel n

private theorem frameOperatorCoordinates {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (T : FourEnergy →L[ℝ] V) :
    energyColumnOperator (SliceCoordinates.columnCoordinates T) = T := by
  apply ContinuousLinearMap.ext
  intro t
  exact LinearMap.congr_fun (energyColumnEquiv.symm_apply_apply T.toLinearMap) t

/-- Evaluate the normal spray at an actual pulse time, before restriction
to the normal space. This uses exactly the four harmonic energy columns. -/
abbrev frameSpray (radius : OldLine n → M×ℝ → ℝ)
    (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
    (q : FrameRaw) (y : Slow) (i : Fin (4*n)) :=
  referenceNormalSprayGlobalFamily (I := IM) f (Prod.fst : Slow → M)
    (fun l (s : Slow) => radius (ℓ l) (s.1,s.2.val)) (fun _ _ => (1:ℝ))
    (fun l (s : Slow) => energyColumnOperator (B (s.1,s.2.val) (ℓ l))) q y i

/-- The held-kernel compression, evaluated on the original material mark. -/
abbrev frameCompression (radius : OldLine n → M×ℝ → ℝ)
    (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
    (q : FrameRaw) (k : PaidMark n M lo hi) :=
  SliceCoordinates.heldCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (fun i => SliceCoordinates.columnCoordinates
      (frameSpray (f := f) radius B q (k.1,k.2.2) ((SliceCoordinates.sprayLabel n).symm i))) k

abbrev frameRawDecode : (Fin (Module.finrank ℝ FrameRaw) → ℝ) ≃L[ℝ] FrameRaw :=
  (Module.finBasis ℝ FrameRaw).equivFun.toContinuousLinearEquiv.symm

variable (width : lo<hi) (r : OldLine n → M×ℝ → ℝ)
  (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) width.le r B)
  (q : Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n) (pulse : M → Icc lo hi)

local notation "unitTime" => (fun x : M => physicalPulseCoordinate width (pulse x))
local notation "column" => SliceCoordinates.electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code width.le r B spray q unitTime

/-- At an actual, potentially varying pulse slice, projection in the
original material compression fixes every elected reference-normal
column. Consequently the two maps are equal on the original held kernel. -/
theorem electedSlice_compression (x : M) (angle : Fin (n/20) → Real.Angle) :
    let mark : PaidMark n M lo hi := (x,angle,pulse x)
    let G := nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε mark
    let R := originalFourierResidual (I:=IM) «D» raw z sf ds x (fun l => (column l x).toLinearMap) angle
    R.domRestrict G.ker =
      (frameCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f) r B q mark).toLinearMap := by
  intro mark G R
  have time : SliceCoordinates.sprayPulse lo hi width.le (unitTime x) = pulse x :=
    sprayPulse_physicalPulseCoordinate width (pulse x)
  let A (l : OldLine n) := frameSpray (f := f) r B q (x,pulse x) ((SliceCoordinates.sprayLabel n).symm l)
  have agrees (l : OldLine n) (t : FourEnergy) : A l t=(column l x t : ReferenceAmbient n) := by
    dsimp only [A]
    rw [← time]
    rfl
  have fixed (l : OldLine n) : (Nrm x).orthogonalProjectionOnto.comp
      (energyColumnOperator (SliceCoordinates.columnCoordinates (A l)))=column l x := by
    apply ContinuousLinearMap.ext
    intro t
    change (Nrm x).orthogonalProjectionOnto (energyColumnOperator (SliceCoordinates.columnCoordinates (A l)) t)=_
    rw [frameOperatorCoordinates,agrees]
    exact (Nrm x).orthogonalProjectionOnto_mem_subspace_eq_self (column l x t)
  apply LinearMap.ext
  intro t
  change originalFourierResidual (I:=IM) «D» raw z sf ds x (fun l => (column l x).toLinearMap) angle t.val =
    originalFourierResidual (I:=IM) «D» raw z sf ds x (fun l => ((Nrm x).orthogonalProjectionOnto.comp
      (energyColumnOperator (SliceCoordinates.columnCoordinates (A l)))).toLinearMap) angle t.val
  simp only [fixed]

end Compression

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

include same horizontal in
/-- The whole transported physical contraction has full row rank and
an n-dimensional kernel at every original positive-scale chart point.
The inverse solves the complete measured and horizontal output.
Only the pointwise surjectivity component of a four-direction rotation
is needed here. The remaining pivot and chart conclusions are unused. -/
theorem electedFrame_rank (hf : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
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
    let mark : PaidMark n M (materialPulseLower 4) (materialPulseUpper 4) := (x,angles₀ s x,pulse₁ x)
    let G := nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε mark
    let P : OldLine n → FourEnergy →ₗ[ℝ] Nrm x := fun l => (electedField l x).toLinearMap
    let R := originalFourierResidual (I:=IM) «D» raw z sf ds x P mark.2.1
    let T := chartFourier inv
    let H := materialChartDebit debit inv
    let L := fun v : Model => splitAt (inv v)
    let packet := carriedMainPacket T H L id
    let F := fullFrame inv point
    let full := installedFrameContraction b hx (fun v w =>
      F.model strength point y v w + F.reader strength y (packetAcceleration packet center s y v w))
    full.ker=G.ker⊓R.ker ∧ Surjective full ∧ Module.finrank ℝ full.ker=n ∧
      ∃ lift : (Fin q → ℝ) →L[ℝ] Old x,∃ price>0,
        (∀ target,full (lift target)=target) ∧ ∀ target,‖lift target‖≤price*‖target‖ := by
  intro inv point r x hx mark G P R T H L packet F full
  obtain ⟨shape,kernel⟩ := electedFrame_original_stress («D» := «D») (raw := raw) (z := z) (seed := seed)
    (m := m) (ρ := ρ) (sf := sf) (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code)
    (σ := σ) (strength := strength) (weight := weight) (u := u) (height := height) (h₀ := h₀)
    (hu := hu) (hh := hh) (hi := hi) (door := door) (weak := weak) (fields := fields)
    (radii := radii) (slopes := slopes) (rp := rp) (up := up) (gap := gap)
    (names := names) (S := S) (basis := basis) (same := same) (horizontal := horizontal)
    (Radii := Radii) (baseField := baseField) (spray := spray) (rotation := rot₀)
    (ord := ord) (pulseRatio := pulseRatio) (terminalRatio := terminalRatio)
    hf hsolved hs rangeσ marked b c center s y hy
  have whole : full=completePacketOperator names (basis x) G R := shape
  have held : ExactHeldMap n G := ((geom.choose_spec.2.2.1 mark).1).1
  have agree : R.domRestrict G.ker =
      (frameCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f) materialRad baseField rot₀ mark).toLinearMap :=
    electedSlice_compression «D» raw z m ρ sf θ d ds ε δ C code (materialPulseInterval 4).2.1
      materialRad baseField spray rot₀ pulse₁ x (angles₀ s x)
  have onto : Surjective (R.domRestrict G.ker) := by
    rw [agree]
    exact rot mark
  refine ⟨kernel,?_⟩
  rw [whole]
  have bill : Module.finrank ℝ G.ker = n + ((2*n-1)-n) := by
    rw [held.2.1]
    omega
  have dim : Module.finrank ℝ (completePacketOperator names (basis x) G R).ker + ((2*n-1)-n) =
      n + ((2*n-1)-n) :=
    (frameOperator_rank names (basis x) G R held.1 onto).2.trans bill
  exact ⟨frameOperator_onto names (basis x) G R held.1 onto,Nat.add_right_cancel dim,
    frameOperator_rightInverse names (basis x) G R held.1 onto⟩

end Complete

#print axioms electedSlice_compression
#print axioms electedFrame_rank

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
