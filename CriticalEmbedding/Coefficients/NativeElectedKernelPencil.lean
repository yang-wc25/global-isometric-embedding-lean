import CriticalEmbedding.Coefficients.NativeElectedFrameRank
import CriticalEmbedding.Coefficients.NativeRegisteredSchurTuples

/-! Original tensor representatives of the unsheared P03 pencil. The
same material, angle and pulse occur in the transferred terminal
frame, the residual compression and the chart pencil. -/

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

private local instance nativeElectedKernelPencilCompactAngle : CompactSpace Real.Angle := by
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

/-- The residual kernel included into the original physical tensor fiber. -/
def materialAmbientKernel (q : Raw) (k : PaidMark n M lo hi) : Submodule ℝ (Old k.1) :=
  (MC radius B q k).ker.map (Hold k).ker.subtype

private theorem restrict_kernel_map {X Y Z : Type*}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]
    (G : X →ₗ[ℝ] Y) (R : X →ₗ[ℝ] Z) :
    (R.domRestrict G.ker).ker.map G.ker.subtype = G.ker ⊓ R.ker := by
  ext Q
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨t.property,ht⟩
  · rintro ⟨hg,hr⟩
    exact ⟨⟨Q,hg⟩,hr,rfl⟩

/-- The complete frame kernel in material coordinates, before naming
the axes of the physical output. -/
theorem electedSlice_ambient_kernel (width : lo<hi)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) width.le radius B)
    (q : Raw) (pulse : M → Icc lo hi) (x : M) (angle : Angles) :
    let k : PaidMark n M lo hi := (x,angle,pulse x)
    let t := fun y => physicalPulseCoordinate width (pulse y)
    let col := electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code width.le radius B spray q t
    let R := originalFourierResidual «D» raw z sf ds x (fun l => (col l x).toLinearMap) angle
    (Hold k).ker⊓R.ker=materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code radius B q k := by
  intro k t col R
  have eq := electedSlice_compression «D» raw z m ρ sf θ d ds ε δ C code width radius B spray q pulse x angle
  change _=(MC radius B q k).toLinearMap.ker.map (Hold k).ker.subtype
  change R.domRestrict (Hold k).ker=(MC radius B q k).toLinearMap at eq
  rw [←eq,restrict_kernel_map]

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
local notation "Forms" s:arg => materialCubicHeld (MaterialKernelPatch.cubicOperator (b := b) (P := P) s)
local notation "AmbientKer" => materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f := f)

/-- Every tensor in the actual material kernel has a unique coordinate
in the elected ordered frame. Polarized and diagonal readings use
the physical tangent chart of this exact patch. -/
theorem MaterialKernelPatch.registered_original_kernel (q : Parameter) (s : ChartSpace × Vel)
    (hq : (q,s.1)∈P.rawSource) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,ReferenceAmbient n) f x)) :
    let k := sprayMark ord (μ s.1)
    let hs := P.within_support (materialRawDecode q,s.1) hq
    let cot := P.cotangentReindex s hs
    let T := P.registeredOrderedFrame b q s hq
    ∃ e : ModelKer ≃ₗ[ℝ] AmbientKer radius B (materialRawDecode q) k,
      (∀ t u v,(T t).val u v=HeldPencil.bilinear (Stress.referenceNormalSprayStressQuadratic IM M k.1)
        (e t).val (cot u) (cot v)) ∧
      ∀ t u,(T t).val u u=originalSquare (I := IM) k.1 (cot u) (e t).val := by
  intro k hs cot T
  let G := Hold k
  let C₀ := P.cubicCompression b q s hs imm
  let H := MC radius B (materialRawDecode q) k
  let read : Forms s ≃ₗ[ℝ] G.ker := (P.formEquiv b s hs).symm.trans (P.heldCoord s.1 hs)
  let output := G.ker.subtype.comp (read.toLinearMap.comp T)
  obtain ⟨mono,rangeT⟩ := P.registeredOrderedFrame_image b q s hq imm
  have rangeC : C₀.ker.map read.toLinearMap=H.ker := by
    rw [show C₀.ker=(P.formCompression b (materialRawDecode q) s hs).ker from P.cubicCompression_ker b q s hs imm]
    ext w
    constructor
    · rintro ⟨Q,hQ,rfl⟩
      exact hQ
    · intro hw
      refine ⟨read.symm w,?_,read.apply_symm_apply w⟩
      change H (read (read.symm w))=0
      rw [read.apply_symm_apply]
      exact hw
  have rangeO : output.range=AmbientKer radius B (materialRawDecode q) k := by
    change (G.ker.subtype.comp (read.toLinearMap.comp T)).range=H.ker.map G.ker.subtype
    rw [LinearMap.range_comp,LinearMap.range_comp,rangeT,rangeC]
  have inj : Injective output := Subtype.val_injective.comp (read.injective.comp mono)
  let e := (LinearEquiv.ofInjective output inj).trans (LinearEquiv.ofEq _ _ rangeO)
  have mixed (t : ModelKer) (u v : Cov) :
      (T t).val u v=HeldPencil.bilinear (Stress.referenceNormalSprayStressQuadratic IM M k.1)
        (e t).val (cot u) (cot v) :=
    P.toOriginalForm_apply b s hs (T t) u v
  refine ⟨e,mixed,?_⟩
  intro t u
  exact (mixed t u u).trans (HeldPencil.bilinear_diagonal _ _ _)

/-- The two right slots of the P03 operator and the signed diagonal
are evaluations on all and only the original material-kernel tensors. -/
theorem MaterialKernelPatch.compression_pencil_reads (q : Parameter) (s : ChartSpace × Vel)
    (hq : (q,s.1)∈P.rawSource) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,ReferenceAmbient n) f x)) :
    let k := sprayMark ord (μ s.1)
    let hs := P.within_support (materialRawDecode q,s.1) hq
    let C₀ := P.cubicCompression b q s hs imm
    let W := Forms s
    let K := AmbientKer radius B (materialRawDecode q) k
    let cot := P.cotangentReindex s hs
    ∃ e : C₀.ker ≃ₗ[ℝ] K,
      (∀ Q u v,pencilAt W C₀ u v Q=HeldPencil.bilinear (Stress.referenceNormalSprayStressQuadratic IM M k.1)
        (e Q).val (cot u) (cot v)) ∧
      (∀ u v,v∈(pencilAt W C₀ u).ker ↔ ∀ t : K,HeldPencil.bilinear
        (Stress.referenceNormalSprayStressQuadratic IM M k.1) t.val (cot u) (cot v)=0) ∧
      ∀ (t : K) (u : Cov) (sign : ℝ),0<sign*kernelForm W C₀ (e.symm t) u u ↔
        0<sign*originalSquare (I := IM) k.1 (cot u) t.val := by
  intro k hs C₀ W K cot
  let T := P.registeredOrderedFrame b q s hq
  obtain ⟨mono,image⟩ := P.registeredOrderedFrame_image b q s hq imm
  let chart : ModelKer ≃ₗ[ℝ] C₀.ker := (LinearEquiv.ofInjective T mono).trans (LinearEquiv.ofEq _ _ image)
  obtain ⟨frame,mixed,diag⟩ := P.registered_original_kernel b q s hq imm
  let e := chart.symm.trans frame
  have rep (Q : C₀.ker) : T (chart.symm Q)=Q.val :=
    congrArg Subtype.val (chart.apply_symm_apply Q)
  have pair (Q : C₀.ker) (u v : Cov) : pencilAt W C₀ u v Q=
      HeldPencil.bilinear (Stress.referenceNormalSprayStressQuadratic IM M k.1) (e Q).val (cot u) (cot v) := by
    change Q.val.val u v=_
    rw [←rep Q]
    exact mixed (chart.symm Q) u v
  refine ⟨e,pair,?_,?_⟩
  · intro u v
    constructor
    · intro hv t
      obtain ⟨Q,rfl⟩ := e.surjective t
      rw [←pair]
      exact DFunLike.congr_fun (show pencilAt W C₀ u v=0 from hv) Q
    · intro h
      apply LinearMap.ext
      intro Q
      exact (pair Q u v).trans (h (e Q))
  · intro t u sign
    obtain ⟨Q,rfl⟩ := e.surjective t
    rw [e.symm_apply_apply]
    have square := diag (chart.symm Q) u
    rw [rep Q] at square
    change (0<sign*Q.val.val u u) ↔ _
    rw [square]

end Registered

section Cover
attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance torusChartCover (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Patch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)
local notation "Marks" => PaidMark n M lo hi

/-- The chart is selected from the elected rotation at the specified
physical mark. Its velocity is the second component of the actual
raw graph. The comparisons evaluate the supplied original kernel. -/
def ElectedPencilAt (b : Basis (Fin n) ℝ Model) (ord : lo≤hi)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,ReferenceAmbient n) f x)) (q : Parameter)
    (k : Marks) (K : Submodule ℝ (Old k.1)) : Prop :=
  ∃ (μ : ChartSpace → UnitMark) (P : Patch ord radius B μ) (a : ChartSpace)
    (hq : (q,a)∈P.rawSource) (hit : sprayMark ord (μ a)=k),
    let s := (a,(P.rawRead (q,a)).2)
    let hs := P.within_support (materialRawDecode q,a) hq
    let W := materialCubicHeld (P.cubicOperator b s)
    let C₀ := P.cubicCompression b q s hs imm
    let cot := P.cotangentReindex s hs
    let Y := Eq.ndrec (motive := fun j : Marks => Submodule ℝ (Old j.1)) K hit.symm
    ∃ e : C₀.ker ≃ₗ[ℝ] Y,
      (∀ Q u v,pencilAt W C₀ u v Q=HeldPencil.bilinear (Stress.referenceNormalSprayStressQuadratic IM M (μ a).1.1)
        (e Q).val (cot u) (cot v)) ∧
      (∀ u v,v∈(pencilAt W C₀ u).ker ↔ ∀ t : Y,HeldPencil.bilinear
        (Stress.referenceNormalSprayStressQuadratic IM M (μ a).1.1) t.val (cot u) (cot v)=0) ∧
      ∀ (t : Y) (u : Cov) (sign : ℝ),0<sign*kernelForm W C₀ (e.symm t) u u ↔
        0<sign*originalSquare (I := IM) (μ a).1.1 (cot u) t.val

theorem OriginalFourRotation.pencil_at (b : Basis (Fin n) ℝ Model) (ord : lo≤hi)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,ReferenceAmbient n) f x)) (q : Parameter)
    (rot : OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε ord radius B imm q) (k : Marks) :
    ElectedPencilAt «D» raw z m ρ sf θ d ds ε δ C code radius B b ord imm q k
      (materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code radius B (materialRawDecode q) k) := by
  obtain ⟨centers,U,μ,L,charts,_,cover,_⟩ := rot.2.2
  obtain ⟨j,a,_,l,hit,hq⟩ := cover k
  subst k
  let P := charts j l
  exact ⟨μ j,P,a,hq,rfl,P.compression_pencil_reads b q (a,(P.rawRead (q,a)).2) hq imm⟩

end Cover

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
