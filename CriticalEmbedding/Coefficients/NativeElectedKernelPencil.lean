import CriticalEmbedding.Coefficients.NativeElectedFrameRank
import CriticalEmbedding.Coefficients.NativeRegisteredSchurTuples
import CriticalEmbedding.Coefficients.NativeOriginalFourDirectionSelection

/-! Original tensor representatives of the unsheared P03 pencil. The
same material, angle and pulse occur in the transferred terminal
frame, the residual compression and the chart pencil. -/

noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option quotPrecheck false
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

open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch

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

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

private theorem restrictedKernelImage {X Y Z : Type*}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]
    (G : X →ₗ[ℝ] Y) (R : X →ₗ[ℝ] Z) (H : G.ker →ₗ[ℝ] Z)
    (eq : R.domRestrict G.ker = H) :
    G.ker ⊓ R.ker = H.ker.map G.ker.subtype := by
  subst H
  exact (restrict_kernel_map G R).symm

/-- Register a frame by its image in the ambient space.  Both readings
are evaluated on the very same vector of the original held kernel. -/
private theorem registeredKernelReadings {A W V Z U : Type*}
    [AddCommGroup A] [Module ℝ A] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup Z] [Module ℝ Z]
    (G : Submodule ℝ V) (H : G →ₗ[ℝ] Z) (read : W ≃ₗ[ℝ] G)
    (T : A →ₗ[ℝ] W) (mono : Injective T) (image : ∀ w, w ∈ T.range ↔ H (read w) = 0)
    (row : W → U → U → ℝ) (pairing : V → U → U → ℝ) (square : V → U → ℝ)
    (mixed : ∀ t u v, row (T t) u v = pairing (read (T t)).val u v)
    (diag : ∀ w u, pairing w u u = square w u) :
    ∃ e : A ≃ₗ[ℝ] H.ker.map G.subtype,
      (∀ t u v, row (T t) u v = pairing (e t).val u v) ∧
      ∀ t u, row (T t) u u = square (e t).val u := by
  let output := G.subtype.comp (read.toLinearMap.comp T)
  have rangeO : output.range = H.ker.map G.subtype := by
    apply Submodule.ext
    intro v
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨read (T t),(image (T t)).mp ⟨t,rfl⟩,rfl⟩
    · rintro ⟨w,hw,rfl⟩
      have hm : read.symm w ∈ T.range :=
        (image (read.symm w)).mpr ((congrArg H (read.apply_symm_apply w)).trans hw)
      obtain ⟨t,ht⟩ := hm
      exact ⟨t,congrArg G.subtype ((congrArg read ht).trans (read.apply_symm_apply w))⟩
  have inj : Injective output := Subtype.val_injective.comp (read.injective.comp mono)
  let e := (LinearEquiv.ofInjective output inj).trans (LinearEquiv.ofEq _ _ rangeO)
  exact ⟨e,mixed,fun t u => (mixed t u u).trans (diag (read (T t)).val u)⟩

-- Express all three comparisons before transporting the material carrier.
private abbrev transportedKernelReadings {X Z V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    [AddCommGroup V] [Module ℝ V]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] Z)
    (K : Submodule ℝ V) (pairing : V → X → X → ℝ) (square : V → X → ℝ) : Prop :=
  ∃ e : C.ker ≃ₗ[ℝ] K,
    (∀ Q u v, pencilAt W C u v Q = pairing (e Q).val u v) ∧
    (∀ u v, v ∈ (pencilAt W C u).ker ↔ ∀ t : K, pairing t.val u v = 0) ∧
    ∀ (t : K) (u : X) (sign : ℝ), 0 < sign * kernelForm W C (e.symm t) u u ↔
      0 < sign * square t.val u

private theorem compressionPencilReadings {A X Z K : Type*}
    [AddCommGroup A] [Module ℝ A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z] [AddCommGroup K] [Module ℝ K]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] Z)
    (T : A →ₗ[ℝ] W) (image : Injective T ∧ T.range = C.ker)
    (pairing : K → X → X → ℝ) (square : K → X → ℝ)
    (readings : ∃ frame : A ≃ₗ[ℝ] K,
      (∀ t u v, (T t).val u v = pairing (frame t) u v) ∧
      ∀ t u, (T t).val u u = square (frame t) u) :
    ∃ e : C.ker ≃ₗ[ℝ] K,
      (∀ Q u v, pencilAt W C u v Q = pairing (e Q) u v) ∧
      (∀ u v, v ∈ (pencilAt W C u).ker ↔ ∀ t : K, pairing t u v = 0) ∧
      ∀ (t : K) (u : X) (sign : ℝ), 0 < sign * kernelForm W C (e.symm t) u u ↔
        0 < sign * square t u := by
  let chart : A ≃ₗ[ℝ] C.ker :=
    (LinearEquiv.ofInjective T image.1).trans (LinearEquiv.ofEq _ _ image.2)
  obtain ⟨frame,mixed,diag⟩ := readings
  let e := chart.symm.trans frame
  have rep (Q : C.ker) : T (chart.symm Q) = Q.val :=
    congrArg Subtype.val (chart.apply_symm_apply Q)
  have pair (Q : C.ker) (u v : X) : pencilAt W C u v Q = pairing (e Q) u v := by
    exact (congrArg (fun w : W => w.val u v) (rep Q).symm).trans (mixed (chart.symm Q) u v)
  refine ⟨e,pair,?_,?_⟩
  · intro u v
    constructor
    · intro hv t
      have zero : pencilAt W C u v = 0 := hv
      exact (congrArg (fun r => pairing r u v) (e.apply_symm_apply t).symm).trans
        ((pair (e.symm t) u v).symm.trans (DFunLike.congr_fun zero (e.symm t)))
    · intro h
      change pencilAt W C u v = 0
      exact LinearMap.ext fun Q => (pair Q u v).trans (h (e Q))
  · intro t u sign
    let Q := e.symm t
    have h : Q.val.val u u = square t u :=
      (congrArg (fun w : W => w.val u u) (rep Q).symm).trans
        ((diag (chart.symm Q) u).trans (congrArg (fun r => square r u) (e.apply_symm_apply t)))
    exact (congrArg (fun y : ℝ => 0 < sign * y) h).to_iff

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

private local instance nativeElectedKernelPencilCompactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
section StressFiberNorms
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance relationsClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) :=
  Submodule.closed_of_finiteDimensional _

private local instance squareNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : NormedAddCommGroup (SymmetricSquare V) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)

private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))

private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

private abbrev kernelModelNorm : NormedAddCommGroup (SymmetricSquare Model) :=
  squareNorm (V := Model)
private abbrev kernelModelSpace : NormedSpace ℝ (SymmetricSquare Model) := inferInstance
private abbrev kernelModelFinite : FiniteDimensional ℝ (SymmetricSquare Model) := inferInstance
end StressFiberNorms
attribute [local instance] kernelModelNorm kernelModelSpace kernelModelFinite
attribute [local instance] oldNorm oldSpace oldFinite

open Endpoint SignedPencils.P04
open SmallEndpoint Equatorial GlobalPolynomialEndpoint AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction

local notation "Raw" => (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)
local notation "Angles" => Torus (n/20)
local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "UnitMark" => ((M × Icc (0:ℝ) 1) × Angles)
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "Hold" => nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε
local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)

private theorem kernelDiagonal (x : M) (Q : Old x) (u : TangentSpace IM x →L[ℝ] ℝ) :
    HeldPencil.bilinear (Stress.referenceNormalSprayStressQuadratic IM M x) Q u u =
      NativeStress.originalSquare (I := IM) x u Q := by
  rw [NativeStress.originalSquare_apply]
  exact (HeldPencil.bilinear_diagonal (Stress.referenceNormalSprayStressQuadratic IM M x) Q u).trans
    ((Stress.referenceNormalSprayStressQuadratic_spec (I := IM) (M := M) x).2 Q u)

variable {lo hi : ℝ} (radius : OldLine n → M×ℝ → ℝ)
  (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))

/-- The residual kernel included into the original physical tensor fiber. -/
def materialAmbientKernel (q : Raw) (k : PaidMark n M lo hi) : Submodule ℝ (Old k.1) :=
  (MC radius B q k).ker.map (Hold k).ker.subtype

/-- The complete frame kernel in material coordinates, before naming
the axes of the physical output. -/
theorem electedSlice_ambient_kernel (width : lo<hi)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) width.le radius B)
    (q : Raw) (pulse : M → Icc lo hi) (x : M) (angle : Angles) :
    let k : PaidMark n M lo hi := (x,angle,pulse x)
    let t := fun y => physicalPulseCoordinate width (pulse y)
    let col := SliceCoordinates.electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code (f := f) width.le radius B spray q t
    let R := originalFourierResidual (I := IM) «D» raw z sf ds x (fun l => (col l x).toLinearMap) angle
    (Hold k).ker⊓R.ker=materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f := f) radius B q k := by
  intro k t col R
  have onHeld := electedSlice_compression (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) «D» raw z m ρ sf θ d ds ε δ C code width radius B spray q pulse x angle
  exact restrictedKernelImage (Hold k) R (MC radius B q k).toLinearMap onHeld

section Registered
attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance torusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

variable {«D» raw z m ρ sf θ d ds ε δ C code radius B}
variable {ord : lo≤hi} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) →
    (M × Icc (0:ℝ) 1) × Torus (n/20)}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))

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
    let hs := P.within_support (materialRawDecode (n := n) q,s.1) hq
    let cot := P.cotangentReindex s hs
    let T := P.registeredOrderedFrame b q s hq
    ∃ e : ModelKer ≃ₗ[ℝ] AmbientKer radius B (materialRawDecode (n := n) q) k,
      (∀ t u v,(T t).val u v=HeldPencil.bilinear (Stress.referenceNormalSprayStressQuadratic IM M k.1)
        (e t).val (cot u) (cot v)) ∧
      ∀ t u,(T t).val u u=originalSquare (I := IM) k.1 (cot u) (e t).val := by
  intro k hs cot T
  have image := P.registeredOrderedFrame_image b q s hq imm
  let read : Forms s ≃ₗ[ℝ] (Hold k).ker := (P.formEquiv b s hs).symm.trans (P.heldCoord s.1 hs)
  let H := (MC radius B (materialRawDecode (n := n) q) k).toLinearMap
  have rangeForm : T.range = (P.formCompression b (materialRawDecode (n := n) q) s hs).ker :=
    image.2.trans (P.cubicCompression_ker b q s hs imm)
  have rangeRead (w : Forms s) : w ∈ T.range ↔ H (read w) = 0 :=
    (congrArg (fun R : Submodule ℝ (Forms s) => w ∈ R) rangeForm).to_iff
  exact registeredKernelReadings (A := ↥(ModelKer)) (W := ↥(Forms s)) (V := Old k.1) (U := Cov)
    (Hold k).ker H read T image.1 rangeRead
    (fun Q u v => Q.val u v)
    (fun Q u v => HeldPencil.bilinear (Stress.referenceNormalSprayStressQuadratic IM M k.1)
      Q (cot u) (cot v))
    (fun Q u => originalSquare (I := IM) k.1 (cot u) Q)
    (fun t u v => P.toOriginalForm_apply b s hs (T t) u v)
    (fun Q u => kernelDiagonal k.1 Q (cot u))

/-- The two right slots of the P03 operator and the signed diagonal
are evaluations on all and only the original material-kernel tensors. -/
theorem MaterialKernelPatch.compression_pencil_reads (q : Parameter) (s : ChartSpace × Vel)
    (hq : (q,s.1)∈P.rawSource) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,ReferenceAmbient n) f x)) :
    let k := sprayMark ord (μ s.1)
    let hs := P.within_support (materialRawDecode (n := n) q,s.1) hq
    let C₀ := P.cubicCompression b q s hs imm
    let W := Forms s
    let K := AmbientKer radius B (materialRawDecode (n := n) q) k
    let cot := P.cotangentReindex s hs
    ∃ e : C₀.ker ≃ₗ[ℝ] K,
      (∀ Q u v,pencilAt W C₀ u v Q=HeldPencil.bilinear (Stress.referenceNormalSprayStressQuadratic IM M k.1)
        (e Q).val (cot u) (cot v)) ∧
      (∀ u v,v∈(pencilAt W C₀ u).ker ↔ ∀ t : K,HeldPencil.bilinear
        (Stress.referenceNormalSprayStressQuadratic IM M k.1) t.val (cot u) (cot v)=0) ∧
      ∀ (t : K) (u : Cov) (sign : ℝ),0<sign*kernelForm W C₀ (e.symm t) u u ↔
        0<sign*originalSquare (I := IM) k.1 (cot u) t.val := by
  intro k hs C₀ W K cot
  exact compressionPencilReadings (A := ↥(ModelKer)) (X := Cov) (K := ↥K)
    W C₀ (P.registeredOrderedFrame b q s hq)
    (P.registeredOrderedFrame_image b q s hq imm)
    (fun (t : K) u v => HeldPencil.bilinear (Stress.referenceNormalSprayStressQuadratic IM M k.1)
      t.val (cot u) (cot v))
    (fun (t : K) u => originalSquare (I := IM) k.1 (cot u) t.val)
    (P.registered_original_kernel b q s hq imm)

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
def ElectedPencilAt (b : Module.Basis (Fin n) ℝ Model) (ord : lo≤hi)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,ReferenceAmbient n) f x)) (q : Parameter)
    (k : Marks) (K : Submodule ℝ (Old k.1)) : Prop :=
  ∃ (μ : ChartSpace → UnitMark) (P : Patch ord radius B μ) (a : ChartSpace)
    (hq : (q,a)∈P.rawSource) (hit : sprayMark ord (μ a)=k),
    let s := (a,(P.rawRead (q,a)).2)
    let hs := P.within_support (materialRawDecode (n := n) q,a) hq
    let W := materialCubicHeld (MaterialKernelPatch.cubicOperator (b := b) (P := P) s)
    let C₀ := P.cubicCompression b q s hs imm
    let cot := P.cotangentReindex s hs
    let Y : Submodule ℝ (Old (sprayMark ord (μ a)).1) :=
      Eq.ndrec (motive := fun j : Marks => Submodule ℝ (Old j.1)) K hit.symm
    transportedKernelReadings (X := Cov) (V := Old (sprayMark ord (μ a)).1) W C₀ Y
      (fun t u v => HeldPencil.bilinear
        (Stress.referenceNormalSprayStressQuadratic IM M (sprayMark ord (μ a)).1)
        t (cot u) (cot v))
      (fun t u => originalSquare (I := IM) (sprayMark ord (μ a)).1 (cot u) t)

theorem OriginalFourRotation.pencil_at (b : Module.Basis (Fin n) ℝ Model) (ord : lo≤hi)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,ReferenceAmbient n) f x)) (q : Parameter)
    (rot : OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε ord radius B imm q) (k : Marks) :
    ElectedPencilAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) radius B b ord imm q k
      (materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f := f) radius B (materialRawDecode (n := n) q) k) := by
  obtain ⟨centers,U,μ,L,charts,facts⟩ := rot.2.2
  obtain ⟨j,a,_,l,hit,hq⟩ := facts.2.1 k
  let P := charts j l
  let result := fun t : Marks =>
    ElectedPencilAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) radius B b ord imm q t
      (materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f := f)
        radius B (materialRawDecode (n := n) q) t)
  refine (congrArg result hit).mp ?_
  exact ⟨μ j,P,a,hq,rfl,P.compression_pencil_reads b q (a,(P.rawRead (q,a)).2) hq imm⟩

end Cover

#print axioms restrict_kernel_map
#print axioms restrictedKernelImage
#print axioms registeredKernelReadings
#print axioms transportedKernelReadings
#print axioms compressionPencilReadings
#print axioms kernelDiagonal
#print axioms materialAmbientKernel
#print axioms electedSlice_ambient_kernel
#print axioms MaterialKernelPatch.registered_original_kernel
#print axioms MaterialKernelPatch.compression_pencil_reads
#print axioms ElectedPencilAt
#print axioms OriginalFourRotation.pencil_at
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
