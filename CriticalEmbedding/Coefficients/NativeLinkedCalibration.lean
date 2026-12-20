import CriticalEmbedding.Coefficients.NestedLinkedVertices
import CriticalEmbedding.Coefficients.NestedLinkedHomology
import CriticalEmbedding.Coefficients.NativeFullRoomBridge
import CriticalEmbedding.Coefficients.NativeRetainedResolutionNodes

/-! Specialize the abstract `LinkedCalibration` bundle once on the
actual matched-room and full-room calibrated families so downstream
comparison files do not pay for the vertex-reading wrappers. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option profiler true
set_option profiler.threshold 500
namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
open Set Function Filter Manifold Module
open scoped Topology Classical ContDiff
open Bundle GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped TensorProduct Bundle BigOperators InnerProductSpace

open Stress NativeStress AngularPolynomial HeldHomotopy ProbeRetraction FrozenNormal EnlargedEndpoint PolynomialEndpoint
open Incidence Incidence.OldRows Incidence.FundedGraph Incidence.PhysicalRegister Incidence.MasterGroup
  Incidence.OldClassification Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia Continuation
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped AtlasParameterInstances

section AbstractLinkedCalibration
open CategoryTheory CategoryTheory.Limits NestedNormalFlags NormalChains LocalRelativeHomology
  NormalHomologyCostalk SignedSubspaceChains SignedNormalChainComparison OriginalNormalProductComparison
  NormalThomCoverCone CostalkFlagProducts MatchedNormalCarriers MatchedRoomEntryTransport
  NestedEvaluationVertices

private theorem linkedCal_changeRoom (d₀ : ReadingSquare)
    (j : d₀.labels) (W' : Set d₀.Q)
    (hLarge : (largeNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms j).val.2 ⊆ W')
    (hW' : MapsTo d₀.f (smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms j).val.2 W')
    (x : (smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms j).val.1)
    (nW : W' ∈ 𝓝 (d₀.q (d₀.φ x.val))) :
    (integral d₀.k).map (NormalSlicePatches.onPatch (X := d₀.P) (Y := d₀.Q) (G := d₀.G) (H := d₀.H)
      (U := (smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms j).val.2) (V := W') d₀.f.hom d₀.pres hW')
      (CostalkFlagProducts.value d₀.G d₀.p d₀.k d₀.u x.val
        (smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms j).val.2 (d₀.nearA j x)) =
    CostalkFlagProducts.value d₀.H d₀.q d₀.k d₀.v (d₀.φ x.val) W' nW := by
  have hcomp :
      NormalSlicePatches.onPatch (X := d₀.P) (Y := d₀.Q) (G := d₀.G) (H := d₀.H)
        (U := (smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms j).val.2) (V := W') d₀.f.hom d₀.pres hW' =
      enterSmall d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms d₀.G d₀.H d₀.pres j ≫
        NormalHomologyCostalk.includePair (P := d₀.Q) d₀.H hLarge :=
    evaluationPairEq _ _ (TopCat.ext fun _ => rfl)
  have hstep :
      (integral d₀.k).map (enterSmall d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms d₀.G d₀.H d₀.pres j ≫
          NormalHomologyCostalk.includePair (P := d₀.Q) d₀.H hLarge)
        (CostalkFlagProducts.value d₀.G d₀.p d₀.k d₀.u x.val
          (smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms j).val.2 (d₀.nearA j x)) =
      NormalHomologyCostalk.inclusionMap (P := d₀.Q) d₀.H hLarge d₀.k
        ((integral d₀.k).map (enterSmall d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms d₀.G d₀.H d₀.pres j)
          (roomValue d₀.τ d₀.G d₀.p d₀.k d₀.u (smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms) d₀.nearA j x)) := by
    rw [(integral d₀.k).map_comp]
    rfl
  exact (congrArg (fun m => (integral d₀.k).map m
      (CostalkFlagProducts.value d₀.G d₀.p d₀.k d₀.u x.val
        (smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms j).val.2 (d₀.nearA j x))) hcomp).trans
    (hstep.trans ((congrArg (NormalHomologyCostalk.inclusionMap (P := d₀.Q) d₀.H hLarge d₀.k)
      (d₀.square j x)).trans
      (CostalkFlagProducts.include_value d₀.H d₀.q d₀.k d₀.v (d₀.φ x.val)
        (d₀.nearB j (enterLarge d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms j x)) nW hLarge)))

def transportRightOperator {d₀ : ReadingSquare}
    {Y₂ Q₂ : TopCat.{0}} {υ₂ : Y₂ ⟶ Y₂} {H₂ : Set Q₂}
    {q₂ : Y₂ ⟶ Q₂} {v₂ : (y : Y₂) → costalk H₂ (q₂ y) d₀.k}
    (br : ReadingSquareBridge d₀ Y₂ Q₂ υ₂ H₂ q₂ v₂)
    {W : Type} {hW : Preorder W}
    {B₁ : @OrderHom W (Carrier d₀.υ d₀.Q) hW _}
    {B₂ : @OrderHom W (Carrier υ₂ Q₂) hW _}
    (hB : HEq B₁ B₂)
    (right : ∀ w, Operator (SignedSubspaceChains.deck υ₂ (B₂ w).val.1 (B₂ w).property) d₀.k (region υ₂ H₂ (B₂ w)))
    (w : W) :
    Operator (SignedSubspaceChains.deck d₀.υ (B₁ w).val.1 (B₁ w).property) d₀.k (region d₀.υ d₀.H (B₁ w)) := by
  letI := hW
  rcases br with ⟨rfl, rfl, hυ, hH, hq, hv⟩
  cases hυ; cases hH; cases hq; cases hv; cases hB
  exact right w

theorem transportRightOperator_rfl {d₀ : ReadingSquare}
    {W : Type} {hW : Preorder W} {B₁ : @OrderHom W (Carrier d₀.υ d₀.Q) hW _}
    (right : ∀ w, Operator (SignedSubspaceChains.deck d₀.υ (B₁ w).val.1 (B₁ w).property) d₀.k (region d₀.υ d₀.H (B₁ w))) :
    transportRightOperator (⟨rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩ :
      ReadingSquareBridge d₀ d₀.Y d₀.Q d₀.υ d₀.H d₀.q d₀.v) (HEq.rfl : HEq B₁ B₁) right = right :=
  funext fun _ => rfl

def linkedCalibrationOfBridged {d₀ : ReadingSquare}
    (hSmall : d₀.readA)
    {Y₂ Q₂ : TopCat.{0}} {υ₂ : Y₂ ⟶ Y₂} {H₂ : Set Q₂}
    {q₂ : Y₂ ⟶ Q₂} {v₂ : (y : Y₂) → costalk H₂ (q₂ y) d₀.k}
    (br : ReadingSquareBridge d₀ Y₂ Q₂ υ₂ H₂ q₂ v₂)
    {L W : Type} {hL : Preorder L} {hW : Preorder W}
    {B₁ : @OrderHom W (Carrier d₀.υ d₀.Q) hW _}
    {B₂ : @OrderHom W (Carrier υ₂ Q₂) hW _}
    (hB : HEq B₁ B₂)
    {nb : ∀ w (y : (B₂ w).val.1), (B₂ w).val.2 ∈ 𝓝 (q₂ y.val)}
    {right : ∀ w, Operator (SignedSubspaceChains.deck υ₂ (B₂ w).val.1 (B₂ w).property) d₀.k (region υ₂ H₂ (B₂ w))}
    (rightReads : Calibrated υ₂ H₂ q₂ d₀.k v₂ B₂ nb right)
    (r : @OrderHom L d₀.labels hL _) (s : @OrderHom L W hL hW)
    (sends : ∀ l, MapsTo d₀.φ (smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms (r l)).val.1 (B₁ (s l)).val.1)
    (largeInB : ∀ l, (largeNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms (r l)).val.2 ⊆ (B₁ (s l)).val.2)
    (off : ∀ w (j : ℕ), d₀.k < j → IsZero (NormalChains.Group (region υ₂ H₂ (B₂ w)) j)) :
    @LinkedCalibration L d₀.labels W hL _ hW :=
  letI := hL
  letI := hW
  { X := d₀.X
    Y := d₀.Y
    P := d₀.P
    M := d₀.Q
    τ := d₀.τ
    υ := d₀.υ
    U := d₀.G
    G := d₀.H
    A := smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms
    B := B₁
    r := r
    s := s
    φ := d₀.φ
    inc := d₀.f
    good := d₀.pres
    commute := d₀.equiv
    sends := sends
    lands := fun l _ hx => largeInB l ((d₀.rooms (r l)).parameter_maps hx)
    invol := d₀.involA
    free := d₀.freeA
    c := d₀.k
    p := d₀.p
    q := d₀.q
    a := d₀.u
    b := d₀.v
    na := d₀.nearA
    nb := by
      rcases br with ⟨rfl, rfl, hυ, hH, hq, hv⟩
      cases hυ; cases hH; cases hq; cases hv; cases hB
      exact nb
    left := d₀.packetA.val
    right := transportRightOperator br hB right
    leftReads := hSmall
    rightReads := by
      rcases br with ⟨rfl, rfl, hυ, hH, hq, hv⟩
      cases hυ; cases hH; cases hq; cases hv; cases hB
      rw [transportRightOperator_rfl]
      exact rightReads
    changeRoom := fun l x hx =>
      linkedCal_changeRoom d₀ (r l) (B₁ (s l)).val.2 (largeInB l)
        (fun _ hy => largeInB l ((d₀.rooms (r l)).parameter_maps hy)) x hx
    off := by
      rcases br with ⟨rfl, rfl, hυ, hH, hq, hv⟩
      cases hυ; cases hH; cases hq; cases hv; cases hB
      exact off }

abbrev calLargeSystem {X P : TopCat.{0}} {τ : X ⟶ X} {«G» : Set P}
    {foot : X ⟶ P} {c : ℕ} {ν : (x : X) → costalk «G» (foot x) c}
    {I : Type} [Preorder I] {N : I →o Carrier τ P}
    {nbd : ∀ i (x : (N i).val.1), (N i).val.2 ∈ 𝓝 (foot x.val)}
    {op : ∀ i : I, Operator (SignedSubspaceChains.deck τ (N i).val.1 (N i).property) c (region τ «G» (N i))}
    (_ok : Calibrated τ «G» foot c ν N nbd op) :=
  NestedFlagHomotopies.System τ «G» N c

abbrev calLargeVertex {X P : TopCat.{0}} {τ : X ⟶ X} {«G» : Set P}
    {foot : X ⟶ P} {c : ℕ} {ν : (x : X) → costalk «G» (foot x) c}
    {I : Type} [Preorder I] {N : I →o Carrier τ P}
    {nbd : ∀ i (x : (N i).val.1), (N i).val.2 ∈ 𝓝 (foot x.val)}
    {op : ∀ i : I, Operator (SignedSubspaceChains.deck τ (N i).val.1 (N i).property) c (region τ «G» (N i))}
    (_ok : Calibrated τ «G» foot c ν N nbd op)
    (large : NestedFlagHomotopies.System τ «G» N c) : Prop :=
  ∀ k (v : Flag I 0), large.value 0 k (c + k) rfl v = ModuleCat.ofHom ((op (v 0)).value k)

private def transportLargeSystem {d₀ : ReadingSquare}
    {Y₂ Q₂ : TopCat.{0}} {υ₂ : Y₂ ⟶ Y₂} {H₂ : Set Q₂}
    {q₂ : Y₂ ⟶ Q₂} {v₂ : (y : Y₂) → costalk H₂ (q₂ y) d₀.k}
    (br : ReadingSquareBridge d₀ Y₂ Q₂ υ₂ H₂ q₂ v₂)
    {W : Type} {hW : Preorder W}
    {B₁ : @OrderHom W (Carrier d₀.υ d₀.Q) hW _}
    {B₂ : @OrderHom W (Carrier υ₂ Q₂) hW _}
    (hB : HEq B₁ B₂)
    (large : NestedFlagHomotopies.System υ₂ H₂ B₂ d₀.k) :
    letI := hW
    NestedFlagHomotopies.System d₀.υ d₀.H B₁ d₀.k := by
  letI := hW
  rcases br with ⟨rfl, rfl, hυ, hH, hq, hv⟩
  cases hυ; cases hH; cases hq; cases hv; cases hB
  exact large

private def evaluationsOfBridged {d₀ : ReadingSquare}
    (hSmall : d₀.readA)
    {Y₂ Q₂ : TopCat.{0}} {υ₂ : Y₂ ⟶ Y₂} {H₂ : Set Q₂}
    {q₂ : Y₂ ⟶ Q₂} {v₂ : (y : Y₂) → costalk H₂ (q₂ y) d₀.k}
    (br : ReadingSquareBridge d₀ Y₂ Q₂ υ₂ H₂ q₂ v₂)
    {L W : Type} {hL : Preorder L} {hW : Preorder W}
    {B₁ : @OrderHom W (Carrier d₀.υ d₀.Q) hW _}
    {B₂ : @OrderHom W (Carrier υ₂ Q₂) hW _}
    (hB : HEq B₁ B₂)
    {nb : ∀ w (y : (B₂ w).val.1), (B₂ w).val.2 ∈ 𝓝 (q₂ y.val)}
    {right : ∀ w, Operator (SignedSubspaceChains.deck υ₂ (B₂ w).val.1 (B₂ w).property) d₀.k (region υ₂ H₂ (B₂ w))}
    (rightReads : Calibrated υ₂ H₂ q₂ d₀.k v₂ B₂ nb right)
    (r : @OrderHom L d₀.labels hL _) (s : @OrderHom L W hL hW)
    (sends : ∀ l, MapsTo d₀.φ (smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms (r l)).val.1 (B₁ (s l)).val.1)
    (largeInB : ∀ l, (largeNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms (r l)).val.2 ⊆ (B₁ (s l)).val.2)
    (off : ∀ w (j : ℕ), d₀.k < j → IsZero (NormalChains.Group (region υ₂ H₂ (B₂ w)) j))
    (large : NestedFlagHomotopies.System υ₂ H₂ B₂ d₀.k)
    (vb : ∀ k (v : Flag W 0), large.value 0 k (d₀.k + k) rfl v = ModuleCat.ofHom ((right (v 0)).value k)) :
    letI := hL
    letI := hW
    (linkedCalibrationOfBridged hSmall br hB rightReads r s sends largeInB off).Evaluations := by
  letI := hL
  letI := hW
  refine ⟨d₀.systemA, transportLargeSystem br hB large, fun _ _ => rfl, ?_⟩
  rcases br with ⟨rfl, rfl, hυ, hH, hq, hv⟩
  cases hυ; cases hH; cases hq; cases hv; cases hB
  have hL_eq : transportLargeSystem (⟨rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩ :
      ReadingSquareBridge d₀ d₀.Y d₀.Q d₀.υ d₀.H d₀.q d₀.v) (HEq.rfl : HEq B₁ B₁) large = large := rfl
  rw [hL_eq, transportRightOperator_rfl]
  exact vb

private def linkedCalibrationWithEval {d₀ : ReadingSquare}
    (hSmall : d₀.readA)
    {Y₂ Q₂ : TopCat.{0}} {υ₂ : Y₂ ⟶ Y₂} {H₂ : Set Q₂}
    {q₂ : Y₂ ⟶ Q₂} {v₂ : (y : Y₂) → costalk H₂ (q₂ y) d₀.k}
    (br : ReadingSquareBridge d₀ Y₂ Q₂ υ₂ H₂ q₂ v₂)
    {L W : Type} {hL : Preorder L} {hW : Preorder W}
    {B₁ : @OrderHom W (Carrier d₀.υ d₀.Q) hW _}
    {B₂ : @OrderHom W (Carrier υ₂ Q₂) hW _}
    (hB : HEq B₁ B₂)
    {nb : ∀ w (y : (B₂ w).val.1), (B₂ w).val.2 ∈ 𝓝 (q₂ y.val)}
    {right : ∀ w, Operator (SignedSubspaceChains.deck υ₂ (B₂ w).val.1 (B₂ w).property) d₀.k (region υ₂ H₂ (B₂ w))}
    (rightReads : Calibrated υ₂ H₂ q₂ d₀.k v₂ B₂ nb right)
    (r : @OrderHom L d₀.labels hL _) (s : @OrderHom L W hL hW)
    (sends : ∀ l, MapsTo d₀.φ (smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms (r l)).val.1 (B₁ (s l)).val.1)
    (largeInB : ∀ l, (largeNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms (r l)).val.2 ⊆ (B₁ (s l)).val.2)
    (off : ∀ w (j : ℕ), d₀.k < j → IsZero (NormalChains.Group (region υ₂ H₂ (B₂ w)) j)) :
    letI := hL
    letI := hW
    Σ' (cal : LinkedCalibration L d₀.labels W),
      ∀ (large : NestedFlagHomotopies.System υ₂ H₂ B₂ d₀.k),
        (∀ k (v : Flag W 0), large.value 0 k (d₀.k + k) rfl v = ModuleCat.ofHom ((right (v 0)).value k)) →
        cal.Evaluations :=
  ⟨linkedCalibrationOfBridged hSmall br hB rightReads r s sends largeInB off,
   fun large vb => evaluationsOfBridged hSmall br hB rightReads r s sends largeInB off large vb⟩

end AbstractLinkedCalibration

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}

local notation "E₀" => CriticalEmbedding.E n
local notation "I₀" => 𝓘(ℝ,E₀)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore I₀ M)

section StressFiberNorms
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relationsClosed {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : IsClosed (symmetricSquareRelations U : Set (U ⊗[ℝ] U)) :=
  Submodule.closed_of_finiteDimensional _
private local instance squareNorm {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : NormedAddCommGroup (SymmetricSquare U) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations U)
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare E₀))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare E₀))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare E₀))
private abbrev linkedOperatorModelNorm : NormedAddCommGroup (SymmetricSquare E₀) :=
  squareNorm (U := E₀)
private abbrev linkedOperatorModelSpace : NormedSpace ℝ (SymmetricSquare E₀) := inferInstance
private abbrev linkedOperatorModelFinite : FiniteDimensional ℝ (SymmetricSquare E₀) := inferInstance
end StressFiberNorms

attribute [local instance] linkedOperatorModelNorm linkedOperatorModelSpace linkedOperatorModelFinite
attribute [local instance] oldNorm oldSpace oldFinite

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  (ε : ℝ) {lo hi : ℝ} {f : M → ReferenceAmbient n} (x : M) (s : Icc lo hi) {J : Type} [Fintype J]
  (c : J → Frequency (n/20) →₀ ℂ)

local notation "Nrm" => normalSpace (I := I₀) f
local notation "Pol" => (J → VectorBundleCore.Fiber (stressBundleCore I₀ M) x →L[ℝ] normalSpace (I := I₀) f x)
variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))

open MovingEquationChange MarkedDerivativeNaturality IncidenceOrientation MarkedNormalFrameReading
variable (R : OldLine n → ℝ) (hR : ∀ i,0<R i)
local notation "Sphere" => EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R
open NormalHomologyCostalk CostalkMapGerms ResidualSliceCostalk
local notation "except" => exceptionalOriginalSet (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) (P := Pol) «D» raw z m ρ sf θ d ds δ C ε x s c R (ContinuousLinearMap.id ℝ Pol)
local notation "remaining" => ({q : Sphere×Pol | (Subtype.val (Prod.fst q),Prod.snd q)∉except} : Set (Sphere×Pol))
local notation "ambientGood" => rectangleAmbientGood (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "trueGood" => ((Subtype.val : remaining → Sphere×Pol) ⁻¹' ambientGood)

open IntegralOrientationCover
local notation "cDim" => (n+1-n/20)

variable (hf : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
  (hs : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞
    (solvedScalarFamily (CoupledQuint.measuring pos «D».name
      (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
      (paidSiteColor (n := n))) ds (fun (point : M) (i : Fin («D».beforePulse+1)) =>
        restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i point) ε))
  (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
  (hn : 100≤n) (inj : Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)) (η : ℝ)
  (frames : NativeOptionalFramesOn (I := 𝓘(ℝ,CriticalEmbedding.E n)) (n := n) (M := M)
    (pos := pos) (Nmin := Nmin) (code := code) «D» raw z sf ds b m ρ θ d metric lo hi δ C ε η)

local notation "full" => NativeOptionalFramesOn.mark_orientation_atlas (M := M) (n := n) (pos := pos)
  (Nmin := Nmin) (lo := lo) (hi := hi) (f := f) (code := code)
  x «D» raw z m ρ sf θ d ds b metric ε δ C s hn inj η frames hf hs

open FlagStarRows.ClosedIncidence DiscriminantCostalkTransport NormalGermChainCarriers
  ResidualHomologyPatch SignedNormalChainComparison OriginalNormalProductComparison
open CategoryTheory MarkedSliceProduct
local notation "smallBad" => ({v : Sphere | (Subtype.val v,(0 : Pol))∈except} : Set Sphere)
local notation "retainedZeroSet" => ((smallBad)ᶜ : Set Sphere)
local notation "smallG" => rectangleZeroGood (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "smallGood" => ((Subtype.val : ↥retainedZeroSet → Sphere) ⁻¹' smallG)
open MarkedRectangleRestrictions MatchedNormalCarriers NormalSlicePatches
  CategoryTheory.Limits NormalHomologyDegrees LocalRelativeHomology NormalChains
local notation "inclP" => rectangleZeroInclusion (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "inclD" => calibrationInclusion (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "μ" => calibrationMark (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric inj η frames
local notation "ν" => ContinuousMap.comp μ inclD
local notation "φ" => TopCat.ofHom (globalLift full ν μ inclD (fun _ => rfl))
local notation "τ" => fullFlip full ν
local notation "υ" => fullFlip full μ

namespace MatchedEnergyRoom

set_option linter.unusedSectionVars false
attribute [local irreducible]
  discriminantMark
  NativeOptionalFramesOn.mark_orientation_atlas
  fullEnergyPrimitive
  exceptionalOriginalSet fullEnergyCompression energyColumnEquiv
  originalIntegerHeld originalMaskedOptional originalFourierResidual
  angularPolynomialValue solvedScalarFamily
  Module.finrank LinearMap.range Function.Surjective LinearEquiv.symm
open NestedEvaluationVertices
attribute [local instance 2200] operatorTangentNS operatorProductNS operatorTangentFinite operatorProductFinite
attribute [local instance 2300] operatorColumnInner
attribute [local irreducible] normalEnergyProduct normalEnergyRectangle

local notation "F" => rooms (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames

open SignedSubspaceChains SignedSingular NestedNormalFlags CostalkFlagProducts NormalThomCoverCone
  SignedNormalChainComparison OriginalNormalProductComparison SingularSubdivision.Realization

variable (P₀ : calibrationPatches (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R)
open NestedCarrierResolution
local notation "JJ" => FullEnergyRoomIndex (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "L" => FullLink (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "getM" => toMatched (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "getF" => toFullRoom (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
variable (S : FullRoomOrientation (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀)
local notation "off₂" => fullRoom_off (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "send₂" => evaluationSends (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "br" => fullRoomBridge (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S
local notation "carBr" => fullRoomCarrierBridge (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S
open NestedFlagTransport SignedNormalTotalHomotopy
local notation "JM" => MatchedNormalCarriers.Index τ υ φ inclP F

include S in
private def linkedCalibrationPack :
    Σ' (cal : LinkedCalibration L JM JJ),
      ∀ (large : calLargeSystem (fullRoom_calibrated (f := f) (lo := lo) (hi := hi) (code := code)
        «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S)),
      calLargeVertex (fullRoom_calibrated (f := f) (lo := lo) (hi := hi) (code := code)
        «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S) large →
      cal.Evaluations :=
  linkedCalibrationWithEval
    (small_reads (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S)
    br carBr
    (fullRoom_calibrated (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S)
    getM getF send₂ (fun l => l.property.1) off₂

include S in
/-- Specialize the calibrated pair once. The target label of a link can be
strictly larger than the original matched room. -/
def linkedCalibration : LinkedCalibration L JM JJ :=
  (linkedCalibrationPack (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S).1

include S in
/-- Attach a calibrated full flag system directly to `linkedCalibration`
in the same instance context, avoiding cross-module bridge unfolding. -/
def linkedCalibrationEvaluations
    (large : calLargeSystem (fullRoom_calibrated (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S))
    (vb : calLargeVertex (fullRoom_calibrated (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S) large) :
    LinkedCalibration.Evaluations (linkedCalibration (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S) :=
  (linkedCalibrationPack (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S).2 large vb

end MatchedEnergyRoom
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
