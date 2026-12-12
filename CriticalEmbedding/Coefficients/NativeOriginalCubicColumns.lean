import CriticalEmbedding.Coefficients.NativeSignedWeakReaders
import CriticalEmbedding.SignedPencils.P04.CubicSphereSubmersion

/-! The masked source columns of each physical cubic matrix evaluate at
the tangent vector obtained by contracting the corresponding original stress. -/

noncomputable section
set_option maxRecDepth 8192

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

section CubicEntries

open CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.SignedPencils.P04
open scoped Matrix.Norms.Elementwise

private theorem marked_column_entry {X κ : Type*} [AddCommGroup X] [Module ℝ X]
    (Q : κ → LinearMap.BilinForm ℝ X) (right : Fin 2 → X) (β : X) (mask : ℝ)
    (ν : Fin 2) (c a : κ) (tangent square : ℝ)
    (off : Q c β (right ν) = tangent) (diag : Q a β β = square) :
    (mask • markedCubicColumn Q right β) ν c a = mask * square * tangent := by
  change mask * (Q c β (right ν) * Q a β β) = _
  rw [off,diag,mul_comm tangent square,mul_assoc]

/-- Reindex the two slots before identifying the off-diagonal contraction
and the diagonal square. -/
private theorem marked_column_in_coordinates {X Y κ : Type*} [AddCommGroup X] [Module ℝ X]
    (Q : κ → LinearMap.BilinForm ℝ X) (right : Fin 2 → X) (β : X) (mask : ℝ)
    (ν : Fin 2) (c a : κ) (reindex : X → Y) (polar : κ → Y → Y → ℝ)
    (read : ∀ i u v, Q i u v = polar i (reindex u) (reindex v))
    (ξ : Y) (hit : reindex β = ξ) (tangent square : ℝ)
    (off : tangent = polar c ξ (reindex (right ν))) (diag : polar a ξ ξ = square) :
    (mask • markedCubicColumn Q right β) ν c a = mask * square * tangent := by
  refine marked_column_entry Q right β mask ν c a tangent square ?_ ?_
  · rw [read,hit,off]
  · rw [read,hit,diag]

private theorem masked_column_sum {E J G κ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype J] [Fintype G] [Fintype κ]
    (Λ : G × Fin 2 → Module.Dual ℝ E) (cols : G → J → Fin 2 → Matrix κ κ ℝ)
    (velocity : J → E) (i : G × Fin 2) (ν : Fin 2) (c a : κ)
    (mask square tangent : J → ℝ)
    (entry : ∀ j,cols i.1 j ν c a=mask j * square j * tangent j) :
    maskedCubicReadings Λ cols velocity i ν c a =
      ∑ j,mask j * Λ i (velocity j) * square j * tangent j := by
  let pieces (j : J) : (J → E) →L[ℝ] (Fin 2 → Matrix κ κ ℝ) :=
    ((Λ i).toContinuousLinearMap.comp (ContinuousLinearMap.proj j)).smulRight (cols i.1 j)
  change (∑ j,pieces j) velocity ν c a = _
  rw [ContinuousLinearMap.sum_apply]
  simp only [Finset.sum_apply,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  change Λ i (velocity j) * cols i.1 j ν c a = _
  rw [entry j]
  ring

end CubicEntries

set_option quotPrecheck false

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

private local instance nativeOriginalCubicColumnsCompactAngle : CompactSpace Real.Angle := by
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
local notation "angles₀" s x => physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) s x


open Endpoint SignedPencils.P04
open SmallEndpoint Equatorial GlobalPolynomialEndpoint AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction

open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch

local notation "Raw" => (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)
local notation "Parameter" => (Fin (finrank ℝ Raw) → ℝ)
local notation "Angles" => Torus (n/20)
local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "UnitMark" => ((M × Icc (0:ℝ) 1) × Angles)
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "Hold" => nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε
local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)

variable {lo hi : ℝ} (radius : OldLine n → M×ℝ → ℝ)
  (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

section Registered
attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance torusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

variable {«D» raw z m ρ sf θ d ds ε δ C code radius B}
variable {ord : lo≤hi} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) →
    (M × Icc (0:ℝ) 1) × Torus (n/20)}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
variable (b : Basis (Fin n) ℝ (CriticalEmbedding.E n))

local notation "Vel" => (Fin (4*n) → Nrm (Prod.fst (Prod.fst (μ (Prod.snd (MaterialKernelPatch.center P))))))
local notation "ModelKer" => LinearMap.ker (ContinuousLinearMap.toLinearMap
  (MaterialKernelPatch.compression P (MaterialKernelPatch.center P)))
local notation "Forms" s:arg => materialCubicHeld (P.cubicOperator b s)


local notation "Kmark" s:arg => sprayMark ord (μ (Prod.fst s))
local notation "C₀" q:arg s:arg hs:arg inj:arg => P.cubicCompression b q s hs inj


open scoped Matrix.Norms.Elementwise

/-- Contract one slot of the original stress with a physical
covector and use the canonical double-dual evaluation to return a
tangent vector. -/
def originalStressTangent (x : M) (Q : Old x) (η : TangentSpace IM x →L[ℝ] ℝ) : TangentSpace IM x :=
  let read := ((HeldPencil.bilinear (Stress.referenceNormalSprayStressQuadratic IM M x) Q).flip η).comp
    (LinearMap.toContinuousLinearMap : Module.Dual ℝ (TangentSpace IM x) ≃ₗ[ℝ] (TangentSpace IM x →L[ℝ] ℝ)).toLinearMap
  (Module.evalEquiv ℝ (TangentSpace IM x)).symm read

theorem originalStressTangent_read (x : M) (Q : Old x) (η ξ : TangentSpace IM x →L[ℝ] ℝ) :
    ξ (originalStressTangent x Q η) = originalPolarRow x ξ η Q := by
  let A := (LinearMap.toContinuousLinearMap : Module.Dual ℝ (TangentSpace IM x) ≃ₗ[ℝ] (TangentSpace IM x →L[ℝ] ℝ))
  let L := ((HeldPencil.bilinear (Stress.referenceNormalSprayStressQuadratic IM M x) Q).flip η).comp A.toLinearMap
  exact DFunLike.congr_fun ((Module.evalEquiv ℝ (TangentSpace IM x)).apply_symm_apply L) ξ.toLinearMap

theorem MaterialKernelPatch.cotangentReindex_beta (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (s : ChartSpace × Vel) (hs : s.1∈P.support) (j : Fin (4*n)) :
    P.cotangentReindex s hs (P.cubicBeta s j)=terminalCovector «D» raw z (μ s.1).1.1 (sprayLabel n j) :=
  materialCovectorInChart_pullback «D» raw z P.anchor _ (P.material_source s.1 hs) hf j

/-- Include the P03 held form into the original stress fiber even
when it lies outside the residual kernel. -/
def MaterialKernelPatch.heldTensor (s : ChartSpace × Vel) (hs : s.1∈P.support) :
    Forms s →ₗ[ℝ] Old (μ s.1).1.1 :=
  (Hold (Kmark s)).ker.subtype.comp ((P.heldCoord s.1 hs).toLinearMap.comp (P.formEquiv b s hs).symm.toLinearMap)

theorem MaterialKernelPatch.heldTensor_read (s : ChartSpace × Vel) (hs : s.1∈P.support) (w : Forms s) (a d : Cov) :
    w.val a d=originalPolarRow (μ s.1).1.1 (P.cotangentReindex s hs a) (P.cotangentReindex s hs d)
      (P.heldTensor b s hs w) :=
  P.toOriginalForm_apply b s hs w a d

/-- The row and column indices of the P04 table specify two original
stresses. The tangent slot belongs to the row, the diagonal square
belongs to the column, and each carries the original label. -/
theorem MaterialKernelPatch.actual_cubic_column (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (q : Parameter) (s : ChartSpace × Vel) (hs : s.1∈P.support)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,ReferenceAmbient n) f x))
    {N : ℕ} (Q : Fin N → (C₀ q s hs imm).ker) (right : Fin 2 → Cov)
    (j : Fin (4*n)) (ν : Fin 2) (c a : Fin N) :
    let x := (μ s.1).1.1
    let cov := terminalCovector «D» raw z x (sprayLabel n j)
    let Y := fun i => P.heldTensor b s hs (Q i).val
    let k := originalStressTangent x (Y c) (P.cotangentReindex s hs (right ν))
    (P.cubicMask s j • markedCubicColumn (fun i => kernelForm (Forms s) (C₀ q s hs imm) (Q i))
      right (P.cubicBeta s j)) ν c a =
      installedOptionalMask «D» sf ds (sprayLabel n j) x * originalSquare (I := IM) x cov (Y a) * cov k := by
  intro x cov Y k
  exact marked_column_in_coordinates (fun i => kernelForm (Forms s) (C₀ q s hs imm) (Q i))
    right (P.cubicBeta s j) (P.cubicMask s j) ν c a (P.cotangentReindex s hs)
    (fun i u v => originalPolarRow x u v (Y i))
    (fun i => P.heldTensor_read b s hs (Q i).val) cov (P.cotangentReindex_beta hf s hs j)
    (cov k) (originalSquare (I := IM) x cov (Y a))
    (originalStressTangent_read x (Y c) (P.cotangentReindex s hs (right ν)) cov)
    (DFunLike.congr_fun (originalPolarRow_diagonal x cov) (Y a))

/-- All four real components in every signed group are the original
material contractions of these tangent stresses. The velocity list
may be any list from the joint raw family or its derivative. -/
theorem MaterialKernelPatch.physical_cubic_readings (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (q : Parameter) (s : ChartSpace × Vel) (hs : s.1∈P.support)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,ReferenceAmbient n) f x)) (onto : Surjective (C₀ q s hs imm))
    (τ : (C₀ q s hs imm).ker) (sign : ℝ) (S : Set Cov) {N : ℕ}
    (g : Fin N → SignedGroupMark (Forms s) (C₀ q s hs imm) τ sign S (P.cubicBeta s) (P.cubicMask s) 96)
    (velocity : Fin (4*n) → Nrm (μ s.1).1.1) (i : Fin N × Fin 2) (ν : Fin 2) (c a : Fin 96) :
    let x := (μ s.1).1.1
    let Y := fun h => P.heldTensor b s hs ((g i.1).leftVector h).val
    let k := originalStressTangent x (Y c) (P.cotangentReindex s hs ((g i.1).rightPair ν).val)
    let cov := fun j => terminalCovector «D» raw z x (sprayLabel n j)
    let Λ := fun h : Fin N × Fin 2 => P.physicalWeakReading b q s hs imm onto (g h.1).u ((g h.1).rightPair h.2)
    let cols := fun h j => P.cubicMask s j • markedCubicColumn
      (fun k => kernelForm (Forms s) (C₀ q s hs imm) ((g h).leftVector k))
      (fun e => ((g h).rightPair e : Cov)) (P.cubicBeta s j)
    SignedPencils.P04.maskedCubicReadings Λ cols velocity i ν c a =
      ∑ j,installedOptionalMask «D» sf ds (sprayLabel n j) x * Λ i (velocity j) *
        originalSquare (I := IM) x (cov j) (Y a) * cov j k := by
  intro x Y k cov Λ cols
  exact masked_column_sum Λ cols velocity i ν c a
    (fun j => installedOptionalMask «D» sf ds (sprayLabel n j) x)
    (fun j => originalSquare (I := IM) x (cov j) (Y a)) (fun j => cov j k)
    (fun j => P.actual_cubic_column b hf q s hs imm (g i.1).leftVector
      (fun e => ((g i.1).rightPair e : Cov)) j ν c a)

end Registered
#print axioms originalStressTangent_read
#print axioms MaterialKernelPatch.cotangentReindex_beta
#print axioms MaterialKernelPatch.heldTensor_read
#print axioms MaterialKernelPatch.actual_cubic_column
#print axioms MaterialKernelPatch.physical_cubic_readings

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
