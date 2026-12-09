import CriticalEmbedding.Coefficients.NativeElectedPencilFrame

/-! The unique original normal coefficients of right pencil directions.
These coefficients solve the transpose equation on every stress,
including stresses outside the kernel. -/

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

private local instance nativeElectedPencilLiftsCompactAngle : CompactSpace Real.Angle := by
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


private theorem functional_coordinate_sum {q : ℕ} (f : (Fin q → ℝ) →ₗ[ℝ] ℝ) (y : Fin q → ℝ) :
    f y=∑ i,f (Pi.single i 1)*y i := by
  classical
  have expand : (∑ i,y i • (Pi.single i 1 : Fin q → ℝ))=y := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    f y=f (∑ i,y i • (Pi.single i 1 : Fin q → ℝ)) := congrArg f expand.symm
    _=∑ i,f (Pi.single i 1)*y i := by simp only [map_sum,map_smul,smul_eq_mul,mul_comm]

/-- A functional on all stresses has a unique physical output vector
if and only if it annihilates the actual kernel. -/
theorem normalCoefficient_iff {V : Type*} [AddCommGroup V] [Module ℝ V] {q : ℕ}
    (F : V →ₗ[ℝ] (Fin q → ℝ)) (onto : Surjective F) (L : V →ₗ[ℝ] ℝ) :
    (∃! a : Fin q → ℝ,∀ t,∑ i,a i*F t i=L t) ↔ ∀ t : F.ker,L t.val=0 := by
  classical
  constructor
  · rintro ⟨a,rep,_⟩ t
    rw [←rep t.val,show F t.val=0 from t.property]
    simp
  · intro kill
    obtain ⟨J,inv⟩ := F.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
    have right (y : Fin q → ℝ) : F (J y)=y := DFunLike.congr_fun inv y
    let f := L.comp J
    let a (i : Fin q) := f (Pi.single i 1)
    have equation (t : V) : ∑ i,a i*F t i=L t := by
      have mem : t-J (F t)∈F.ker := by change F (t-J (F t))=0; rw [map_sub,right,sub_self]
      have zero := kill ⟨_,mem⟩
      change L (t-J (F t))=0 at zero
      rw [map_sub,sub_eq_zero] at zero
      exact (functional_coordinate_sum f (F t)).symm.trans zero.symm
    refine ⟨a,equation,?_⟩
    intro c hc
    funext i
    obtain ⟨t,ht⟩ := onto (Pi.single i (1:ℝ))
    have same := (hc t).trans (equation t).symm
    rw [ht] at same
    simpa [Pi.single_apply] using same

/-- The full tensor row for two intrinsic covectors, linear in the
original tensor. On the diagonal this is the native square reading. -/
def originalPolarRow (x : M) (ξ η : TangentSpace IM x →L[ℝ] ℝ) : Old x →ₗ[ℝ] ℝ :=
  (((HeldPencil.bilinear (Stress.referenceNormalSprayStressQuadratic IM M x)).flip ξ).flip η)

theorem originalPolarRow_diagonal (x : M) (ξ : TangentSpace IM x →L[ℝ] ℝ) :
    originalPolarRow x ξ ξ=(originalSquare (I := IM) x ξ).toLinearMap := by
  ext t
  exact HeldPencil.bilinear_diagonal _ t ξ

/-- Evaluation on a pure tangent square identifies the covector row
with the actual symmetric product of the two nominated covectors. -/
theorem originalPolarRow_product (x : M) (ξ η : TangentSpace IM x →L[ℝ] ℝ) (v : TangentSpace IM x) :
    originalPolarRow x ξ η (stressProductProbe x v v)=ξ v*η v := by
  let T := stressProductProbe (I := IM) x v v
  let B := HeldPencil.bilinear (Stress.referenceNormalSprayStressQuadratic IM M x) T
  have diag (a : TangentSpace IM x →L[ℝ] ℝ) : B a a=a v*a v :=
    (HeldPencil.bilinear_diagonal _ T a).trans (originalSquare_product x a v v)
  have both := diag (ξ+η)
  rw [map_add,LinearMap.add_apply,map_add,map_add,diag ξ,diag η] at both
  have symm : B η ξ=B ξ η := HeldPencil.bilinear_symm _ T η ξ
  change B ξ η=_
  change ξ v*ξ v+B ξ η+(B η ξ+η v*η v)=(ξ v+η v)*(ξ v+η v) at both
  rw [symm] at both
  nlinarith only [both]

theorem originalPolarRow_injective_right (x : M) (ξ : TangentSpace IM x →L[ℝ] ℝ) (hξ : ξ≠0) :
    Injective (originalPolarRow x ξ) := by
  intro η γ rows
  obtain ⟨u,hu⟩ : ∃ u : TangentSpace IM x,ξ u≠0 := by
    by_contra! h
    exact hξ (ContinuousLinearMap.ext h)
  have diag (v : TangentSpace IM x) : ξ v*η v=ξ v*γ v := by
    exact (originalPolarRow_product x ξ η v).symm.trans
      ((DFunLike.congr_fun rows (stressProductProbe x v v)).trans (originalPolarRow_product x ξ γ v))
  have eq (v : TangentSpace IM x) (hv : ξ v≠0) : η v=γ v := mul_left_cancel₀ hv (diag v)
  apply ContinuousLinearMap.ext
  intro v
  by_cases hv : ξ v=0
  · have hp : ξ (u+v)≠0 := by rwa [map_add,hv,add_zero]
    have h := eq (u+v) hp
    rw [map_add,map_add,eq u hu] at h
    exact add_left_cancel h
  · exact eq v hv

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

section Mark
attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance torusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Patch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)
local notation "Marks" => PaidMark n M lo hi

/-- At every original point covered by the elected frame pencil, the
right covectors are exactly those with a unique normal coefficient
in the actual complete output ordering. -/
theorem ElectedPencilAt.normal_coefficients (b : Basis (Fin n) ℝ Model) (ord : lo≤hi)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,ReferenceAmbient n) f x)) (q : Parameter)
    (k : Marks) {h : ℕ} (F : Old k.1 →ₗ[ℝ] (Fin h → ℝ)) (onto : Surjective F)
    (chart : ElectedPencilAt «D» raw z m ρ sf θ d ds ε δ C code radius B b ord imm q k F.ker) :
    ∃ (μ : ChartSpace → UnitMark) (P : Patch ord radius B μ) (a : ChartSpace)
      (hq : (q,a)∈P.rawSource) (hit : sprayMark ord (μ a)=k),
      let s := (a,(P.rawRead (q,a)).2)
      let hs := P.within_support (materialRawDecode q,a) hq
      let W := materialCubicHeld (P.cubicOperator b s)
      let C₀ := P.cubicCompression b q s hs imm
      let cot := P.cotangentReindex s hs
      let A := Eq.ndrec (motive := fun j : Marks => Old j.1 →ₗ[ℝ] (Fin h → ℝ)) F hit.symm
      ∀ u v : Cov,v∈(pencilAt W C₀ u).ker ↔
        ∃! e : Fin h → ℝ,∀ t,∑ i,e i*A t i=originalPolarRow (μ a).1.1 (cot u) (cot v) t := by
  obtain ⟨μ,P,a,hq,hit,e,mixed,right,pos⟩ := chart
  subst k
  refine ⟨μ,P,a,hq,rfl,?_⟩
  intro s hs W C₀ cot A u v
  exact (right u v).trans (normalCoefficient_iff F onto (originalPolarRow (μ a).1.1 (cot u) (cot v))).symm

end Mark

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
