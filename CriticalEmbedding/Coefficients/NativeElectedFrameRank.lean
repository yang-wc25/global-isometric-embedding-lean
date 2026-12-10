import CriticalEmbedding.Coefficients.NativeElectedFrame
import CriticalEmbedding.Coefficients.NativeFourPartStressModel
import CriticalEmbedding.Coefficients.OriginalPacketRankWindows

/-! The weak component of the elected material packet is the physical
four-direction compression on the actual held kernel. Its surjectivity
and the held-row election give a right inverse and the dimension of the
kernel of the complete, transported old-frame operator. -/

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


open Endpoint SignedPencils.P04
open SmallEndpoint Equatorial GlobalPolynomialEndpoint AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction

section Compression

variable {lo hi : ℝ} (width : lo<hi) (r : OldLine n → M×ℝ → ℝ)
  (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) width.le r B)
  (q : Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n) (pulse : M → Icc lo hi)

local notation "unitTime" => (fun x : M => physicalPulseCoordinate width (pulse x))
local notation "column" => electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code width.le r B spray q unitTime

/-- At an actual, potentially varying pulse slice, projection in the
original material compression fixes every elected reference-normal
column. Consequently the two maps are equal on the original held kernel. -/
theorem electedSlice_compression (x : M) (angle : Torus (n/20)) :
    let mark : PaidMark n M lo hi := (x,angle,pulse x)
    let G := nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε mark
    let R := originalFourierResidual (I := IM) «D» raw z sf ds x (fun l => (column l x).toLinearMap) angle
    R.domRestrict G.ker =
      (materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f) r B q mark).toLinearMap := by
  intro mark G R
  let y : M×Icc (0:ℝ) 1 := (x,unitTime x)
  have time : spraySlow width.le y=(x,pulse x) := Prod.ext rfl (sprayPulse_physicalPulseCoordinate width _)
  let A (l : OldLine n) := materialSpray (f := f) r B q (x,pulse x) ((sprayLabel n).symm l)
  have agrees (l : OldLine n) (t : FourEnergy) : A l t=(column l x t : ReferenceAmbient n) := by
    dsimp only [A]
    rw [← time, materialSpray_pullback] <;> rfl
  have fixed (l : OldLine n) : (Nrm x).orthogonalProjectionOnto.comp
      (energyColumnOperator (columnCoordinates (A l)))=column l x := by
    apply ContinuousLinearMap.ext
    intro t
    change (Nrm x).orthogonalProjectionOnto (energyColumnOperator (columnCoordinates (A l)) t)=_
    rw [operator_coordinates,agrees]
    exact (Nrm x).orthogonalProjectionOnto_mem_subspace_eq_self (column l x t)
  apply LinearMap.ext
  intro t
  change originalFourierResidual (I := IM) «D» raw z sf ds x (fun l => (column l x).toLinearMap) angle t.val =
    originalFourierResidual (I := IM) «D» raw z sf ds x (fun l => ((Nrm x).orthogonalProjectionOnto.comp
      (energyColumnOperator (columnCoordinates (A l)))).toLinearMap) angle t.val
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

local notation "data₁" => innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight
local notation "graph₀" => Reference.referenceGraph u height h₀
local notation "graphCols" => actualGraphColumns data₁ f u height h₀ hi door weak mem₄
local notation "graphValid" => actualGraphColumns_valid data₁ f u height h₀ hu hh hi door weak mem₄ bound₄ unit₄
local notation "refMap" => graphRegisteredResidual data₁ f u height h₀ hu hh hi door weak mem₄

variable (radii : Fin «D».beforePulse → FiniteInstallationFamily.Scale) (slopes : Fin «D».beforePulse → ℝ) (rp : FiniteInstallationFamily.Scale) (up : ℝ)
local notation "states" => realize (n := n) data₁ graphCols graph₀ radii slopes rp up
variable (gap : ∀ j ≤ «D».beforePulse,
  let recipe := innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight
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
  (same : let recipe := innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight
    let columns := actualGraphColumns recipe f u height h₀ hi door weak (fun i x _ => fields.2.2.2.1 i x)
    recipeInitialColumns names (Reference.referenceGraph u height h₀) S columns.weak = columns)
  (horizontal : ∀ x (j : Fin ((2*n-1)-n)), (S x ((EuclideanSpace.basisFun (Fin q) ℝ) (names.symm (.inr (.inr j))))).val =
    let recipe := innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight
    (graphRegisteredResidual recipe f u height h₀ hu hh hi door weak (fun i x _ => fields.2.2.2.1 i x) x
      (basis x ((EuclideanSpace.basisFun (Fin ((2*n-1)-n)) ℝ) j))).val)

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
variable (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun i (v : M×ℝ) => Radii i (Prod.fst v)) baseField)
  (parameter : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
  (ord : Fin «D».beforePulse → ℝ) (pulseRatio terminalRatio : ℝ)
local notation "rot₀" => materialRawDecode (n := n) parameter
local notation "electedField" => electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code
  ord₄ materialRad baseField spray rot₀ time₁
local notation "chartFourier" «π» => electedChartFourier «D» raw z m ρ sf θ d ds ε δ C code seed
  ord₄ materialRad baseField spray rot₀ time₁ «π»
local notation "debit" => electedInnerDebit «D» raw z m ρ sf θ d ds ε δ C code σ weight weak fields
  Radii ord pulseRatio terminalRatio strength

include same horizontal in
/-- The whole transported physical contraction has full row rank and
an n-dimensional kernel at every original positive-scale chart point.
The inverse solves the complete measured and horizontal output. -/
theorem electedFrame_rank (hf : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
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
    let G := nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε mark
    let P : OldLine n → FourEnergy →ₗ[ℝ] Nrm x := fun l => (electedField l x).toLinearMap
    let R := originalFourierResidual (I := IM) «D» raw z sf ds x P mark.2.1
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
      (materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f) materialRad baseField rot₀ mark).toLinearMap :=
    electedSlice_compression «D» raw z m ρ sf θ d ds ε δ C code (materialPulseInterval 4).2.1
      materialRad baseField spray rot₀ pulse₁ x (angles₀ s x)
  have onto : Surjective (R.domRestrict G.ker) := by
    rw [agree]
    exact (rot.2.1 mark).2
  refine ⟨kernel,?_⟩
  rw [whole]
  have dim := (completePacketOperator_rank names (basis x) G R held.1 onto).2
  rw [held.2.1] at dim
  exact ⟨completePacketOperator_onto names (basis x) G R held.1 onto,by omega,
    completePacketOperator_rightInverse names (basis x) G R held.1 onto⟩

end Complete

#print axioms electedSlice_compression
#print axioms electedFrame_rank

open Endpoint Convergence NewBatch01 NewBatch06 NewBatch09 Correction.IntegerCarriers Reference
open Installation.NativeAccelerationJets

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

local notation "data₁" => innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight
local notation "graph₀" => Reference.referenceGraph u height h₀
local notation "graphCols" => actualGraphColumns data₁ f u height h₀ hi door weak mem₄
local notation "graphValid" => actualGraphColumns_valid data₁ f u height h₀ hu hh hi door weak mem₄ bound₄ unit₄
local notation "refMap" => graphRegisteredResidual data₁ f u height h₀ hu hh hi door weak mem₄

variable (radii : Fin «D».beforePulse → FiniteInstallationFamily.Scale) (slopes : Fin «D».beforePulse → ℝ) (rp : FiniteInstallationFamily.Scale) (up : ℝ)
local notation "states" => realize (n := n) data₁ graphCols graph₀ radii slopes rp up
variable (gap : ∀ j ≤ «D».beforePulse,
  let recipe := innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight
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
  (same : let recipe := innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight
    let columns := actualGraphColumns recipe f u height h₀ hi door weak (fun i x _ => fields.2.2.2.1 i x)
    recipeInitialColumns names (Reference.referenceGraph u height h₀) S columns.weak = columns)
  (horizontal : ∀ x (j : Fin ((2*n-1)-n)), (S x ((EuclideanSpace.basisFun (Fin q) ℝ) (names.symm (.inr (.inr j))))).val =
    let recipe := innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight
    (graphRegisteredResidual recipe f u height h₀ hu hh hi door weak (fun i x _ => fields.2.2.2.1 i x) x
      (basis x ((EuclideanSpace.basisFun (Fin ((2*n-1)-n)) ℝ) j))).val)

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
variable (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun i (v : M×ℝ) => Radii i (Prod.fst v)) baseField)
  (rotation : Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)
  (ord : Fin «D».beforePulse → ℝ) (pulseRatio terminalRatio : ℝ)
local notation "electedField" => electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code
  ord₄ materialRad baseField spray rotation time₁
local notation "chartFourier" chartPoint:max => electedChartFourier «D» raw z m ρ sf θ d ds ε δ C code seed
  ord₄ materialRad baseField spray rotation time₁ chartPoint
local notation "debit" => electedInnerDebit «D» raw z m ρ sf θ d ds ε δ C code σ weight weak fields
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
  have opened : IsOpen (point ⁻¹' (extChartAt IM c).target) :=
    (isOpen_extChartAt_target c).preimage (continuous_const.add (continuous_const.smul continuous_id))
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
