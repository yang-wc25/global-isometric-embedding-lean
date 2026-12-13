import CriticalEmbedding.Coefficients.NativeSignedWeakReaders
import CriticalEmbedding.Coefficients.NativeElectedKernelPencil

/-! Signed Schur groups in each original material fiber. The left
basis spans the entire polar annihilator at its selected covector.
The two associated weak covectors are read on the physical normal
space and represent the original polar rows on the held kernel. -/

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false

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
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

/-- The signed sheet, its exceptional charts and both independent families,
with the chart index in the universe of the material cotangent space. -/
private abbrev intrinsicCubicGroups {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {E : Type*} {J : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [Fintype J] (W : Submodule ℝ (LinearMap.BilinForm ℝ X))
    (C : W →ₗ[ℝ] E) (hC : Surjective C) (τ : C.ker) (sign : ℝ) (S : Set X)
    (β : J → X) (mask : J → ℝ) (n : ℕ) : Prop :=
  ∃ (Q : ExactSignedProjectiveSheet W C τ sign S 96) (I : Type) (_ : Countable I)
    (Z : IntrinsicCubicBadCharts W C β mask Q.φ Q.U I),
    Q.d=n/9-1-96*96 ∧
    ∃ v : Fin (n/(17*96)) → SignedGroupMark W C τ sign (Z.goodPart S) β mask 96,
      LinearIndependent ℝ (fun z : Fin (n/(17*96)) × Fin 96 => (v z.1).leftVector z.2) ∧
      LinearIndependent ℝ (fun z : Fin (n/(17*96)) × Fin 2 => (v z.1).reading hC z.2)

variable {n : ℕ} {pos : 0<n} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] {f : M → ReferenceAmbient n}

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Nrm" => normalSpace (I := IM) f

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ)
  (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

private local instance intrinsicSignedCompactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
section
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))
private local instance stressFiberNorm (k : ℕ) :
    NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
private local instance stressFiberSpace (k : ℕ) :
    NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
private local instance stressFiberFinite (k : ℕ) :
    FiniteDimensional ℝ (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
end
attribute [local instance] oldNorm oldSpace oldFinite stressFiberNorm stressFiberSpace stressFiberFinite

open SmallEndpoint Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
open Endpoint SignedPencils.P04
local notation "Raw" => (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)
local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Cov" => (Model →L[ℝ] ℝ)
variable {lo hi : ℝ} (radius : OldLine n → M×ℝ → ℝ)
  (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))

local notation "Hold" => nativeOriginalHeldOperator (I := IM) (M := M) (n := n) (pos := pos)
  (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation "Angles" => Torus (n/20)
local notation "UnitMark" => ((M × Icc (0:ℝ) 1) × Angles)
local notation "GroupIndex" => Fin (n/(17*96))
local notation "Cotangent" x:arg => (TangentSpace IM x →L[ℝ] ℝ)

/-- All rows in this record live over the specified original material
point. The right-hand equations characterize the weak reading on every
held stress, including stresses outside the final compressed kernel. -/
structure IntrinsicSignedGroupRows (x : M) (held kernel : Submodule ℝ (Old x))
    (residual : held → Nrm x) (τ : kernel) (sign : ℝ) where
  plane : Submodule ℝ (Cotangent x)
  plane_dim : finrank ℝ plane=n/9
  gauge : Module.Dual ℝ (Cotangent x)
  direction : GroupIndex → Cotangent x
  on_plane : ∀ j,direction j∈plane
  normalized : ∀ j,gauge (direction j)=1
  signed : ∀ j,0<sign*originalSquare (I := IM) x (direction j) τ.val
  leftPlane : GroupIndex → Submodule ℝ kernel
  leftBasis : ∀ j,Module.Basis (Fin 96) ℝ (leftPlane j)
  left_iff : ∀ j (T : kernel),T∈leftPlane j ↔ ∀ η : Cotangent x,
    packetPolarRow (n := n) (M := M) x (direction j) η T.val=0
  left_independent : LinearIndependent ℝ (fun j : GroupIndex × Fin 96 => (leftBasis j.1 j.2 : kernel))
  right : GroupIndex → Fin 2 → Cotangent x
  right_null : ∀ j i (T : kernel), packetPolarRow (n := n) (M := M) x (direction j) (right j i) T.val=0
  weak : GroupIndex → Fin 2 → Module.Dual ℝ (Nrm x)
  weak_independent : LinearIndependent ℝ (fun j : GroupIndex × Fin 2 => weak j.1 j.2)
  weak_reads : ∀ j i (T : held),weak j i (residual T)=packetPolarRow (n := n) (M := M) x (direction j) (right j i) T.val

section Registered
attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance torusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

variable {«D» raw z m ρ sf θ d ds ε δ C code radius B}
variable {ord : lo≤hi}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) →
    (M × Icc (0:ℝ) 1) × Torus (n/20)}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))

local notation "Vel" => (Fin (4*n) → Nrm (Prod.fst (Prod.fst (μ (Prod.snd (MaterialKernelPatch.center P))))))
local notation "Forms" s:arg => materialCubicHeld (MaterialKernelPatch.cubicOperator (b := b) (P := P) s)
local notation "Kmark" s:arg => sprayMark ord (μ (Prod.fst s))
local notation "C₀" q:arg s:arg hs:arg inj:arg =>
  MaterialKernelPatch.cubicCompression (P := P) (b := b) q s hs inj

local notation "AmbientKer" => materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f := f)
local notation "CotAt" s:arg => Cotangent (μ s.1).1.1

abbrev intrinsicSignedGroupFiber (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,ReferenceAmbient n) f x))
    (q : Parameter) (s : ChartSpace × Vel) (h : (q,s.1)∈P.rawSource) : Prop :=
  let W := Forms s
  let C' := C₀ q s (P.within_support (materialRawDecode (n := n) q,s.1) h) imm
  ∃ sur : Surjective C',∀ τ : C'.ker,τ≠0 → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
    ∃ (A : Submodule ℝ Cov) (j : Fin (finrank ℝ Cov)),finrank ℝ A=n/9 ∧
      intrinsicCubicGroups W C' sur τ sign (univ∩(A:Set Cov)∩{x | (Module.finBasis ℝ Cov).coord j x=1})
        (P.cubicBeta s) (P.cubicMask s) n

/-- For a compressed stress specified in physical coordinates, preserve
its sign on the projective sheet and transport the exact left spaces,
right directions and their independent weak readings together. -/
theorem MaterialKernelPatch.intrinsic_signed_group_rows
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,ReferenceAmbient n) f x))
    (q : Parameter) (s : ChartSpace × Vel) (hq : (q,s.1)∈P.rawSource)
    (groups : intrinsicSignedGroupFiber (P := P) (b := b) imm q s hq) :
    let k := Kmark s
    let res := MC radius B (materialRawDecode (n := n) q) k
    let K := AmbientKer radius B (materialRawDecode (n := n) q) k
    ∀ τ : K,τ≠0 → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
      Nonempty (IntrinsicSignedGroupRows (f := f) k.1 (Hold k).ker K res τ sign) := by
  intro k res K τ hτ sign hsign
  let hs := P.within_support (materialRawDecode (n := n) q,s.1) hq
  let C' := P.cubicCompression b q s hs imm
  let W := Forms s
  let cot := P.cotangentReindex s hs
  obtain ⟨e,pair,rightKernel,signed⟩ := P.compression_pencil_reads b q s hq imm
  let τ₀ : C'.ker := e.symm τ
  have hτ₀ : τ₀≠0 := by
    intro h
    exact hτ (by simpa [τ₀] using congrArg e h)
  obtain ⟨onto,allGroups⟩ := P.physical_signed_groups b imm q s hq groups
  obtain ⟨A,pivot,sheet,«ι»,countable,bad,g,dimA,_,indLeft,indWeak⟩ := allGroups τ₀ hτ₀ sign hsign
  let localLeft (j : GroupIndex) := leftAt W C' (g j).u
  let physicalLeft (j : GroupIndex) : Submodule ℝ K := (localLeft j).map e.toLinearMap
  let moveLeft (j : GroupIndex) : localLeft j ≃ₗ[ℝ] physicalLeft j :=
    (localLeft j).equivMapOfInjective e.toLinearMap e.injective
  let basis (j : GroupIndex) := (g j).leftBasis.map (moveLeft j)
  have basis_val (j : GroupIndex) (i : Fin 96) :
      (basis j i : K)=e ((g j).leftVector i) := by
    change (((g j).leftBasis.map (moveLeft j)) i : K)=_
    rw [Basis.map_apply] <;> rfl
  have polar (Q : C'.ker) (u v : Cov) :
      pencilAt W C' u v Q=packetPolarRow (n := n) (M := M) k.1 (cot u) (cot v) (e Q).val :=
    pair Q u v
  have memLeft (j : GroupIndex) (T : K) : T∈physicalLeft j ↔
      ∀ η : Cotangent k.1,packetPolarRow (n := n) (M := M) k.1 (cot (g j).u) η T.val=0 := by
    obtain ⟨Q,rfl⟩ := e.surjective T
    constructor
    · rintro ⟨Q',hQ',heq⟩ η
      have same : Q'=Q := e.injective heq
      subst Q'
      obtain ⟨v,rfl⟩ := cot.surjective η
      have null : (kernelForm W C').flip (g j).u Q=0 := hQ'
      exact (polar Q (g j).u v).symm.trans (DFunLike.congr_fun null v)
    · intro h
      refine ⟨Q,?_,rfl⟩
      change (kernelForm W C').flip (g j).u Q=0
      apply LinearMap.ext
      intro v
      exact (polar Q (g j).u v).trans (h (cot v))
  have left_ind : LinearIndependent ℝ (fun j : GroupIndex × Fin 96 => (basis j.1 j.2 : K)) := by
    simp only [basis_val]
    exact indLeft.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  let plane := A.map cot.toLinearMap
  let gauge : Module.Dual ℝ (Cotangent k.1) := ((Module.finBasis ℝ Cov).coord pivot).comp cot.symm.toLinearMap
  refine ⟨{
    plane := plane
    plane_dim := (A.equivMapOfInjective cot.toLinearMap cot.injective).finrank_eq.symm.trans dimA
    gauge := gauge
    direction := fun j => cot (g j).u
    on_plane := ?_
    normalized := ?_
    signed := fun j => (signed τ (g j).u sign).mp (g j).signed
    leftPlane := physicalLeft
    leftBasis := basis
    left_iff := memLeft
    left_independent := left_ind
    right := fun j i => cot ((g j).rightPair i).val
    right_null := ?_
    weak := fun j i => P.physicalWeakReading b q s hs imm onto (g j).u ((g j).rightPair i)
    weak_independent := indWeak
    weak_reads := ?_
  }⟩
  · intro j
    exact ⟨(g j).u,(g j).onSheet.1.1.2,rfl⟩
  · intro j
    change ((Module.finBasis ℝ Cov).coord pivot) (cot.symm (cot (g j).u))=1
    rw [cot.symm_apply_apply]
    exact (g j).onSheet.1.2
  · intro j i T
    exact (rightKernel (g j).u ((g j).rightPair i).val).mp ((g j).rightPair i).property T
  · intro j i T
    exact P.physicalWeakReading_apply b q s hs imm onto (g j).u ((g j).rightPair i) T

end Registered

section Cover
attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance intrinsicCoverChart (p : ℕ) :
    ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "AmbientKer" => materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation "UnitModel" => ModelWithCorners.prod IM (𝓡∂ 1)
local notation "MarkModel" => ModelWithCorners.prod UnitModel 𝓘(ℝ,Fin (n/20) → EuclideanSpace ℝ (Fin 1))

/-- The marked cover uses the exact sheet, rank and independence tests
from the weak-reader construction at every representative. -/
abbrev IntrinsicSignedGroupRotation (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ)
    (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,ReferenceAmbient n) f x)) (q : Parameter) : Prop :=
  ∃ (centers : Finset ((M×Angles)×M)) (U : (↥centers) → Set ChartSpace)
    (μ : (↥centers) → ChartSpace → UnitMark) (L : (↥centers) → Type) (_ : ∀ j,Countable (L j))
    (chart : ∀ j,L j → MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B (μ j)),
    (∀ j,IsOpen (U j) ∧ ContMDiffOn 𝓘(ℝ,ChartSpace) MarkModel ∞ (μ j) (U j)) ∧
    (∀ k : PaidMark n M lo hi,∃ j : ↥centers,∃ x∈U j,∃ i : L j,sprayMark ord (μ j x)=k ∧
      (q,x)∈(chart j i).rawSource) ∧
    ∀ (j : ↥centers) (i : L j) (x : ChartSpace) (h : (q,x)∈(chart j i).rawSource),
      intrinsicSignedGroupFiber (P := chart j i) (b := b) imm q (x,((chart j i).rawRead (q,x)).2) h

/-- The first quantifier ranges over the original compact material
marks. The stress in the second quantifier belongs to the original
compressed kernel at that very mark. Every chart used below belongs
to the finite atlas and countable family selected at the given raw
rotation. -/
theorem OriginalSignedGroupRotation.intrinsic_at
    (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) (ord : lo≤hi)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,ReferenceAmbient n) f x)) (q : Parameter)
    (elected : IntrinsicSignedGroupRotation «D» raw z m ρ sf θ d ds ε δ C code b ord radius B imm q)
    (k : PaidMark n M lo hi) :
    let K := AmbientKer radius B (materialRawDecode (n := n) q) k
    ∀ τ : K,τ≠0 → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
      Nonempty (IntrinsicSignedGroupRows (f := f) k.1 (Hold k).ker K (MC radius B (materialRawDecode (n := n) q) k) τ sign) := by
  obtain ⟨centers,U,μ,L,count,chart,_,cover,atPoint⟩ := elected
  obtain ⟨j,x,_,i,hit,hq⟩ := cover k
  subst k
  let P := chart j i
  let s := (x,(P.rawRead (q,x)).2)
  exact P.intrinsic_signed_group_rows b imm q s hq (atPoint j i x hq)

end Cover

#print axioms MaterialKernelPatch.intrinsic_signed_group_rows
#print axioms OriginalSignedGroupRotation.intrinsic_at

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
