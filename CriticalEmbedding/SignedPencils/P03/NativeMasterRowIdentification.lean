import CriticalEmbedding.SignedPencils.P03.PhysicalMasterTensorRows
import CriticalEmbedding.Coefficients.NativeBasicStressRank
import CriticalEmbedding.Coefficients.OriginalHeldPencil
import CriticalEmbedding.Endpoint.CanonicalHeldRows

/-!
# The coupled intrinsic master rows act on the original held kernel

The funded rank window records tangent bilinear tensors. The prescribed
metric window records a map out of the original stress fiber. Their
entries agree on every symmetric product, including the mixed entries
of all three harmonic modes. The same original held form therefore
satisfies the one- and two-direction bounds and the full and restricted
rank bounds of the elected positive window.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Set Submodule Bundle Manifold MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Coefficients.FlagStarRows CriticalEmbedding.Incidence
open CriticalEmbedding.Incidence.OldRows CriticalEmbedding.Incidence.OldClassification
open CriticalEmbedding.Incidence.FundedBaseline CriticalEmbedding.Incidence.MasterGroup
open CriticalEmbedding.Incidence.BaselineBlocks CriticalEmbedding.Incidence.FundedInventory
open CriticalEmbedding.Incidence.SharpBaseline CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.Incidence.PhysicalRegister CriticalEmbedding.Incidence.DetectorElection
open CriticalEmbedding.Coefficients.DenseFundedCharacters CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.Coefficients.RewrittenPrefix CriticalEmbedding.Coefficients.MaterialDirection
open CriticalEmbedding.Coefficients.FundedInertia
open CriticalEmbedding.Installation CriticalEmbedding.Installation.ElectedHarmonics
open CriticalEmbedding.Installation.MasterSeparationWindow
open scoped BigOperators Classical ContDiff Topology TensorProduct AtlasParameterInstances

set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

section Actual

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance nmri_inst1 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    IsClosed (symmetricSquareRelations E : Set (E ⊗[ℝ] E)) := Submodule.closed_of_finiteDimensional _

private local instance nmri_inst2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    NormedAddCommGroup (SymmetricSquare E) := Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations E)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] {n : ℕ} {pos : 0<n}

private local instance nmriTangentNorm (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  inferInstanceAs (NormedAddCommGroup E)
private local instance nmriTangentSpace (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  inferInstanceAs (NormedSpace ℝ E)
private local instance nmriTangentFinDim (x : M) : FiniteDimensional ℝ (TangentSpace I x) :=
  inferInstanceAs (FiniteDimensional ℝ E)

local notation "Vold" => (stressBundleCore I M).Fiber
private local instance nmri_inst3 (x : M) : NormedAddCommGroup (Vold x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare E))
private local instance nmri_inst4 (x : M) : NormedSpace ℝ (Vold x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare E))
private local instance nmri_inst5 (x : M) : FiniteDimensional ℝ (Vold x) :=
  Module.Finite.equiv (stressFiberEquiv I M x).symm

private local instance nmri_inst6 : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

private local instance nmri_inst7 (k : ℕ) : Fintype (RetainedPlanePoint k) := Fintype.ofFinite _
private local instance nmri_inst8 (k : ℕ) (hk : 0<k) : Fintype (RetainedFlag (RetainedPlanePoint k) (oldRetainedLines k hk)) :=
  Fintype.ofFinite _


/-- Changing only the names of output coordinates acts identically on
every element of the original kernel. -/
def reindexedPhysicalKernelEquiv {S J K : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] (e : K ≃ J) (L : S →ₗ[ℝ] (J → ℝ)) :
    L.ker ≃ₗ[ℝ] (reindexedPhysicalHeld e L).ker where
  toFun v := ⟨v.val,(reindexedPhysicalHeld_eq_zero_iff e L v.val).mpr v.property⟩
  invFun v := ⟨v.val,(reindexedPhysicalHeld_eq_zero_iff e L v.val).mp v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Measured coordinates of the original kernel of a material held map,
as opposed to those of an independently chosen square presentation. -/
def originalMeasuredFormEquiv {q : ℕ} (x : M) (b : Basis (Fin n) ℝ (TangentSpace I x))
    (e : Fin (verticalSlotCount n) ≃ Fin q) (L : Vold x →ₗ[ℝ] (Fin q → ℝ)) :
    L.ker ≃ₗ[ℝ] measuredHeldForms (physicalCovectorBasis b)
      (physicalMeasuredTable b (stressFiberEquiv I M x) (reindexedPhysicalHeld e L)) :=
  (reindexedPhysicalKernelEquiv e L).trans
    ((physicalHeldCoordinateEquiv b (stressFiberEquiv I M x) (reindexedPhysicalHeld e L)).trans
      (measuredHeldEquiv (physicalCovectorBasis b) _))

theorem originalMeasuredFormEquiv_diagonal {q : ℕ} (x : M) (b : Basis (Fin n) ℝ (TangentSpace I x))
    (e : Fin (verticalSlotCount n) ≃ Fin q) (L : Vold x →ₗ[ℝ] (Fin q → ℝ)) (v : L.ker)
    (ξ : StrongDual ℝ (TangentSpace I x)) :
    (originalMeasuredFormEquiv x b e L v).val ξ ξ=
      NativeStress.originalSquare (I := I) x ξ v := by
  let j := stressFiberEquiv I M x
  let t := physicalStressCoordinates b j v.val
  change materialStress n t ((physicalCovectorBasis b).equivFun ξ) ((physicalCovectorBasis b).equivFun ξ)=_
  erw [physicalCovectorBasis_read]
  rw [NativeStress.originalSquare_apply]
  have h := physical_square_coordinate_row b ξ t
  rw [materialSquareRow_apply] at h
  have ht : physicalCoefficientTensor b t=j v.val :=
    (physicalCoefficientTensorEquiv b).apply_symm_apply (j v.val)
  rw [ht] at h
  exact h.symm

/-- Equality of the full real bilinear forms in the two constructions.
Mixed values follow by polarization on the same cotangent fiber. -/
theorem originalMeasuredFormEquiv_val {q : ℕ} (x : M) (b : Basis (Fin n) ℝ (TangentSpace I x))
    (e : Fin (verticalSlotCount n) ≃ Fin q) (L : Vold x →ₗ[ℝ] (Fin q → ℝ)) (v : L.ker) :
    (originalMeasuredFormEquiv x b e L v).val=
      (NativeStress.originalHeldFormsEquiv x L v).val := by
  let A : LinearMap.BilinForm ℝ (StrongDual ℝ (TangentSpace I x)) := (originalMeasuredFormEquiv x b e L v).val
  let B : LinearMap.BilinForm ℝ (StrongDual ℝ (TangentSpace I x)) := (NativeStress.originalHeldFormsEquiv x L v).val
  have hd (ξ) : A ξ ξ=B ξ ξ :=
    (originalMeasuredFormEquiv_diagonal x b e L v ξ).trans (NativeStress.originalHeldForms_diagonal x L v ξ).symm
  apply LinearMap.ext
  intro ξ
  apply LinearMap.ext
  intro η
  have ha : A η ξ=A ξ η := by
    change materialStress n (physicalStressCoordinates b (stressFiberEquiv I M x) v.val) ((physicalCovectorBasis b).equivFun η) ((physicalCovectorBasis b).equivFun ξ) =
      materialStress n (physicalStressCoordinates b (stressFiberEquiv I M x) v.val) ((physicalCovectorBasis b).equivFun ξ) ((physicalCovectorBasis b).equivFun η)
    exact materialStress_symm _ _ _
  have hb : B η ξ=B ξ η := NativeStress.originalHeldForms_symm x L
    (NativeStress.originalHeldFormsEquiv x L v) η ξ
  have hp := hd (ξ+η)
  have hA1 : A (ξ+η) = A ξ + A η := map_add A ξ η
  have hA : A (ξ+η) (ξ+η) = A ξ ξ + A ξ η + A η ξ + A η η := by
    erw [hA1, LinearMap.add_apply, map_add, map_add]
    ring
  have hB1 : B (ξ+η) = B ξ + B η := map_add B ξ η
  have hB : B (ξ+η) (ξ+η) = B ξ ξ + B ξ η + B η ξ + B η η := by
    erw [hB1, LinearMap.add_apply, map_add, map_add]
    ring
  change A ξ η = B ξ η
  linarith [hp, hA, hB, ha, hb, hd ξ, hd η]

/-- Equality of submodules in the same real bilinear space. This allows
all residual operators, kernels and directions to use the D-window pencil
directly. -/
theorem measuredHeldForms_eq_nativeOriginal {q : ℕ} (x : M)
    (b : Basis (Fin n) ℝ (TangentSpace I x)) (e : Fin (verticalSlotCount n) ≃ Fin q)
    (L : Vold x →ₗ[ℝ] (Fin q → ℝ)) :
    measuredHeldForms (physicalCovectorBasis b)
      (physicalMeasuredTable b (stressFiberEquiv I M x) (reindexedPhysicalHeld e L))=
      NativeStress.originalHeldForms x L := by
  let A := originalMeasuredFormEquiv x b e L
  let B := NativeStress.originalHeldFormsEquiv x L
  apply le_antisymm
  · intro Q hQ
    obtain ⟨v,hv⟩ := A.surjective ⟨Q,hQ⟩
    have he : (A v).val=Q := congrArg Subtype.val hv
    rw [← he,originalMeasuredFormEquiv_val]
    exact (B v).property
  · intro Q hQ
    obtain ⟨v,hv⟩ := B.surjective ⟨Q,hQ⟩
    have he : (B v).val=Q := congrArg Subtype.val hv
    rw [← he,← originalMeasuredFormEquiv_val x b e L v]
    exact (A v).property

/-- Complex annihilator equations do not depend on the fixed vertical
ordering of the actual rows. -/
theorem native_held_reindex {q k : ℕ} (e : Fin k ≃ Fin q)
    (A : Fin q → Ambient n) (U : Submodule ℂ (Fin n → ℂ)) :
    MaterialDirection.held U (fun i => A (e i))=MaterialDirection.held U A := by
  ext Q
  rw [MaterialDirection.held_iff,MaterialDirection.held_iff]
  constructor
  · rintro ⟨hs,hu,h⟩
    exact ⟨hs,hu,fun j => by simpa only [e.apply_symm_apply] using h (e.symm j)⟩
  · rintro ⟨hs,hu,h⟩
    exact ⟨hs,hu,fun i => h (e i)⟩

variable (D : NativeInventory I M n pos) {Nmin : Fin 2 → ℕ}
    (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin) (m : MasterChoices n)
    (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) {lo hi : ℝ} (δ : ℝ)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)

local notation "Paid" => PaidMark n M lo hi
local notation "origB" => NativeStress.nativeOriginalHeldOperator D raw z m ρ θ d ds δ C code
local notation "actualΓ" => nativeCoupledGammaRows D raw z m ρ θ d ds δ C code

/-- The matrix of the original C05 row in any material tangent basis
is the one used in the coupled constraints of the D election. -/
theorem nativeMasterRowMatrix_entry (hr : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw j))
    (ε : ℝ) (p : Paid) (b : Basis (Fin n) ℝ (TangentSpace I p.1)) (j : Fin (D.beforePulse+1)) :
    physicalMasterRowMatrix b (stressFiberEquiv I M p.1) (origB ε p) j=
      bilinearCoordinates b (actualΓ ε p j) := by
  let axis := fundedTorusAxis n
  let foot : Paid → M := Prod.fst
  let A := CoupledQuint.measuring pos D.name (upperSiteLabel (p := D.beforePulse+1)
    (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
  let base (x : M) (i : Fin (D.beforePulse+1)) := restoredScalarList pos axis z m D.name ρ θ raw i x
  let angles (a l i) (v : Paid) := publicAngle axis z.elementary a l i v.2.1
  let pub := publicScalar axis z raw
  let recv := fundedReceiver D.name
  let det := restoredMasterCode z D.name recv (rowCode code)
  have hs (a l i) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (pub a l i) := linearMaterialPotential_smooth _ _ (fun _ => hr _)
  ext i k
  exact originalHeld_product foot angles pub A ds d base recv (paidPulse (Fin.last D.beforePulse)) δ C det
    (ε,p) (fun a l i => (hs a l i).mdifferentiableAt (by simp)) (b i) (b k) j

/-- Put the native rows in the vertical order used by the signed group
construction. Nothing is discarded, including at zero pulse amplitudes. -/
def nativeMeasuredTable (ε : ℝ) (p : Paid) (b : Basis (Fin n) ℝ (TangentSpace I p.1))
    (e : Fin (verticalSlotCount n) ≃ Fin (D.beforePulse+1)) :=
  physicalMeasuredTable b (stressFiberEquiv I M p.1) (reindexedPhysicalHeld e (origB ε p))

/-- Pairing on the exact D-window rows is evaluation of this measured
table at the very same coefficient vector. -/
theorem nativeMeasuredTable_pairing (hr : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw j))
    (ε : ℝ) (p : Paid) (b : Basis (Fin n) ℝ (TangentSpace I p.1))
    (e : Fin (verticalSlotCount n) ≃ Fin (D.beforePulse+1)) (t : PencilStressCoordinates n) (i) :
    MaterialDirection.pairing (complexHeldCoordinates b (actualΓ ε p) (e i))
      (measuredComplexMatrix (physicalCovectorBasis b) t)=
      (nativeMeasuredTable D raw z m ρ θ d ds δ C code ε p b e t i : ℂ) := by
  have he := physicalMasterRowMatrix_complex_pairing b (stressFiberEquiv I M p.1)
    (reindexedPhysicalHeld e (origB ε p)) t i
  rw [physicalMasterRowMatrix_reindexed,nativeMasterRowMatrix_entry D raw z m ρ θ d ds δ C code hr] at he
  exact he

/-- Every nonzero real coefficient in the actual held kernel gives a
nonzero complex matrix satisfying the original D-window equations. -/
theorem nativeMeasuredTable_complex_held (hr : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw j))
    (ε : ℝ) (p : Paid) (b : Basis (Fin n) ℝ (TangentSpace I p.1))
    (e : Fin (verticalSlotCount n) ≃ Fin (D.beforePulse+1))
    (t : (nativeMeasuredTable D raw z m ρ θ d ds δ C code ε p b e).ker) :
    measuredComplexMatrix (physicalCovectorBasis b) t.val ∈
      MaterialDirection.held ⊥ (complexHeldCoordinates b (actualΓ ε p)) := by
  rw [MaterialDirection.held_iff]
  refine ⟨measuredComplexMatrix_symm _ _,bot_le,?_⟩
  intro i
  obtain ⟨j,rfl⟩ := e.surjective i
  rw [nativeMeasuredTable_pairing D raw z m ρ θ d ds δ C code hr ε p b e t.val j]
  exact congrArg Complex.ofReal (congrFun t.property j)

variable (b₀ : Basis (Fin n) ℝ E) (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))

private local instance nmri_inst9 {X : Type*} [AddCommGroup X] [Module ℝ X] (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) :
    AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

/-- The measured form, its direction subspaces and its full and
restricted ranks in one original plateau chart. The restriction uses
the original basic-map matrix, also on its rank-loss stratum. -/
def nativeMeasuredPencilBounds (ε : ℝ) (p : Paid) (c : D.atlas.centers)
    (hx : p.1∈(extChartAt I (c : M)).source) (e : Fin (verticalSlotCount n) ≃ Fin (D.beforePulse+1)) : Prop :=
  let b := materialChartBasis b₀ hx
  let db := physicalCovectorBasis b
  let B := nativeMeasuredTable D raw z m ρ θ d ds δ C code ε p b e
  let W := measuredHeldForms db B
  W=NativeStress.originalHeldForms p.1 (origB ε p) ∧
    Function.Surjective (origB ε p) ∧ finrank ℝ W=2*n-1 ∧
    (∀ u : StrongDual ℝ (TangentSpace I p.1), u≠0 → finrank ℝ (W.subtype.flip u).ker≤n-1+13603*(Nat.sqrt n+1)) ∧
    (∀ u v : StrongDual ℝ (TangentSpace I p.1), LinearIndependent ℝ ![u,v] →
      finrank ℝ (doubleStressKernel W u v)≤13603*(Nat.sqrt n+1)) ∧
    (∀ a : RetainedBasicRegister, let P := nativeBasicFirstMatrix D raw p.1 b a
      P.rank=retainedBasicWidth n a ∨ P.rank=retainedBasicWidth n a-1) ∧
    ∀ w : W, w≠0 →
      97*n/100≤finrank ℝ (w.val.range) ∧ 49*n/50<finrank ℝ (w.val.range) ∧
        ∀ a : RetainedBasicRegister, let P := nativeBasicFirstMatrix D raw p.1 b a
          let Q := measuredComplexMatrix db ((measuredHeldEquiv db B).symm w).val
          9*P.rank<10*(basicStressRestriction (P.map (algebraMap ℝ ℂ)) Q).rank

/-- Transfer all three native predicates at the same mark into the
measured signed pencil. Their quantified complex matrices and their
entire list of held rows are used unchanged. -/
theorem nativeMeasuredPencilBounds_of_paid_mark (hr : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw j))
    (ε : ℝ) (p : Paid) (c : D.atlas.centers) (hp : D.atlas.bump c p.1=1)
    (hx : p.1∈(extChartAt I (c : M)).source) (e : Fin (verticalSlotCount n) ≃ Fin (D.beforePulse+1))
    (he : NativeExactHeldAt D raw z m ρ θ d ds b₀ g δ C code ε p)
    (hd : PlateauDirections D.atlas b₀ p.1 (actualΓ ε p))
    (hb : NativeBasicRankAt D raw b₀ p.1 (actualΓ ε p)) :
    nativeMeasuredPencilBounds D raw z m ρ θ d ds δ C code b₀ ε p c hx e := by
  let b := materialChartBasis b₀ hx
  let db := physicalCovectorBasis b
  let B := nativeMeasuredTable D raw z m ρ θ d ds δ C code ε p b e
  let W := measuredHeldForms db B
  let A := complexHeldCoordinates b (actualΓ ε p)
  let G (i : Fin (verticalSlotCount n)) := A (e i)
  have hdir : OneTwoBounds A := hd c hp hx
  have hg : OneTwoBounds G := by
    constructor
    · intro u hu
      rw [show MaterialDirection.held (span ℂ ({u} : Set (Fin n → ℂ))) G=_ from native_held_reindex e A _]
      exact hdir.1 u hu
    · intro u hu
      rw [show MaterialDirection.held (span ℂ (range u)) G=_ from native_held_reindex e A _]
      exact hdir.2 u hu
  have hdims := real_held_one_two_of_measured_complex db B G
    (nativeMeasuredTable_pairing D raw z m ρ θ d ds δ C code hr ε p b e)
    (13603*(Nat.sqrt n+1)) hg.1 hg.2
  have hW : W=NativeStress.originalHeldForms p.1 (origB ε p) :=
    measuredHeldForms_eq_nativeOriginal p.1 b e _
  have hdim : finrank ℝ W=2*n-1 := by
    rw [hW]
    exact NativeStress.native_original_pencil_dimension D raw z m ρ θ d ds b₀ g δ C code ε p he
  refine ⟨hW,he.1.1,hdim,hdims.1,hdims.2,fun a => (hb c hx a).1,?_⟩
  intro w hw
  let E₀ := measuredHeldEquiv db B
  let t := E₀.symm w
  let Q := measuredComplexMatrix db t.val
  have ht : (t : PencilStressCoordinates n)≠0 := by
    intro hz
    have ht0 : t=0 := Subtype.ext hz
    apply hw
    calc
      w = E₀ t := (E₀.apply_symm_apply w).symm
      _ = 0 := by rw [ht0,map_zero]
  have hnQ : Q≠0 := measuredComplexMatrix_ne_zero db ht
  have hQA : Q∈MaterialDirection.held ⊥ A :=
    nativeMeasuredTable_complex_held D raw z m ρ θ d ds δ C code hr ε p b e t
  have hform : pencilStressReading db t.val=w.val := congrArg Subtype.val (E₀.apply_symm_apply w)
  have hQR : Q.rank=finrank ℝ w.val.range := (measuredComplexMatrix_rank db t.val).trans
    (congrArg (fun f : LinearMap.BilinForm ℝ (StrongDual ℝ (TangentSpace I p.1)) => finrank ℝ f.range) hform)
  have hfull := (hb c hx RetainedBasicRegister.full).2 Q hnQ hQA
  exact ⟨hfull.1.trans_eq hQR,hfull.2.1.trans_eq hQR,fun a => ((hb c hx a).2 Q hnQ hQA).2.2⟩

/-- A single original funded window supplies these signed-pencil bounds
for *every* positive coupling in one interval and every marked pulse and
angle. The native chart covering produces the plateau at each point.
The same proof applies in any other plateau chart through that point. -/
theorem nativeBasicRankWindow_measured_pencil (hr : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw j))
    (e : Fin (verticalSlotCount n) ≃ Fin (D.beforePulse+1))
    (hw : NativeBasicRankWindow D raw z m ρ sf θ d ds b₀ g lo hi δ C code) :
    ∃ a : ℝ, 0<a ∧ ∀ ε∈Ioc 0 a, ∀ p : Paid,
      (∃ c : D.atlas.centers, D.atlas.bump c p.1=1 ∧
        ∃ hx : p.1∈(extChartAt I (c : M)).source,
          nativeMeasuredPencilBounds D raw z m ρ θ d ds δ C code b₀ ε p c hx e) ∧
      ∀ c : D.atlas.centers, D.atlas.bump c p.1=1 → ∀ hx : p.1∈(extChartAt I (c : M)).source,
          nativeMeasuredPencilBounds D raw z m ρ θ d ds δ C code b₀ ε p c hx e := by
  obtain ⟨_,_,a,_,ha,_,_,_,_,_,_,pay⟩ := hw
  refine ⟨a,ha,?_⟩
  intro ε hε p
  obtain ⟨⟨hmain,hdir⟩,hbasic⟩ := pay ε hε
  have allCharts (c : D.atlas.centers) (hc : D.atlas.bump c p.1=1)
      (hx : p.1∈(extChartAt I (c : M)).source) :=
    nativeMeasuredPencilBounds_of_paid_mark D raw z m ρ θ d ds δ C code b₀ g hr ε p c hc hx e
      (hmain.2.2.2 p) (hdir p) (hbasic p)
  obtain ⟨c,hx,hc⟩ := D.atlas.covers p.1
  exact ⟨⟨c,hc.eq_of_nhds,hx,allCharts c hc.eq_of_nhds hx⟩,allCharts⟩

/-- At the very same chart every residual kernel inherits the funded
whole-rank estimate. These are the one/two and whole-rank premises of
the signed patch theorem on its actual measured table. -/
theorem nativeMeasuredPencilBounds_residual {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (ε : ℝ) (p : Paid) (c : D.atlas.centers) (hx : p.1∈(extChartAt I (c : M)).source)
    (e : Fin (verticalSlotCount n) ≃ Fin (D.beforePulse+1))
    (h : nativeMeasuredPencilBounds D raw z m ρ θ d ds δ C code b₀ ε p c hx e) :
    let b := materialChartBasis b₀ hx
    let W := measuredHeldForms (physicalCovectorBasis b)
      (nativeMeasuredTable D raw z m ρ θ d ds δ C code ε p b e)
    (∀ u : StrongDual ℝ (TangentSpace I p.1), u≠0 → finrank ℝ (W.subtype.flip u).ker≤n-1+13603*(Nat.sqrt n+1)) ∧
    (∀ u v : StrongDual ℝ (TangentSpace I p.1), LinearIndependent ℝ ![u,v] →
      finrank ℝ (doubleStressKernel W u v)≤13603*(Nat.sqrt n+1)) ∧
    (∀ R : W →ₗ[ℝ] Y, ∀ τ : R.ker, τ≠0 →
      97*n/100≤finrank ℝ (SignedPencilScratch.kernelForm W R τ).range) := by
  intro b W
  obtain ⟨_,_,_,hone,htwo,_,hfull⟩ := h
  refine ⟨hone,htwo,?_⟩
  intro R τ hτ
  have hτ' : (τ : W)≠0 := fun h0 => hτ (Subtype.ext h0)
  exact (hfull (τ : W) hτ').1

/-- The existing funded inventory enumerates all vertical rows. Both
bijections come from the original natural-number counts. -/
def nativeMeasuredSlotOrder : Fin (verticalSlotCount n) ≃ Fin (D.beforePulse+1) :=
  (fundedVerticalIndex n).symm.trans (finCongr D.heldCount.symm)

/-- Begin with the original native D election. Keep its one chosen raw
parameter throughout all detector regions, strengths and subsequent
integer neighborhoods. Each chosen integer candidate has a positive
coupling interval on which the P03 measured bounds hold at every
original mark. -/
theorem elect_native_measured_signed_ranks
    (hn : nativeBasicRankThreshold≤n) (hd : finrank ℝ E=n)
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (f₀ : D.Inputs → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (Nmin : Fin 2 → ℕ) (lo hi : ℝ) (hl : 0<lo)
    (W₀ : Set (CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n)))
    (hopen : IsOpen W₀) (hne : W₀.Nonempty) :
    let b := (finBasis ℝ E).reindex (finCongr hd)
    ∃ C : Matrix (Fin (count n)) (Fin (colors n)) ℝ, CodeMinorsNonzero C ∧
      (∀ v, v≠0 → 13≤supportCard (C.mulVec v)) ∧
      ∃ w∈W₀, ∃ t : Fin (finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ,
        let raw := affineGlobalField D.atlas f₀ (D.jetCoordinates t)
        let base : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) :=
          ((w,fun _ => 1),initialMasterChoices n)
        ∀ region : Set (Fin ((D.beforePulse+1)*colors n) → ℝ), 0<volume region →
        ∃ ρ sf : OldLine n → M → ℝ, ∃ θ sw : Fin 2 → M → ℝ,
        ∃ d ds : RetainedSite n (D.beforePulse+1) → M → ℝ, ∃ code∈region,
          ∀ δ : ℝ, 0<δ → ∀ J : Set (AllCoordinates n pos (RemainingRegister n) (MasterRegister n)),
          IsOpen J → base∈J → ∃ z : NativeInteger n pos Nmin, ∃ m : MasterChoices n,
            ((z.normalized (fundedTorusAxis n),z.normalizedShift),m)∈J ∧
            NativeFourierCandidate D 35 f₀ t b g ρ sf θ sw d ds lo hi C code z m ∧
            NativeBasicRankWindow D raw z m ρ sf θ d ds b g lo hi δ C code ∧
            ∃ a : ℝ, 0<a ∧ ∀ ε∈Ioc 0 a, ∀ p : PaidMark n M lo hi,
              ∃ c : D.atlas.centers, D.atlas.bump c p.1=1 ∧ ∃ hx : p.1∈(extChartAt I (c : M)).source,
                nativeMeasuredPencilBounds D raw z m ρ θ d ds δ C code b ε p c hx (nativeMeasuredSlotOrder D) := by
  intro b
  obtain ⟨C,hC,dist,old,_,bank,_,_,w,hw,t,_,_,hregion⟩ :=
    D.elect_basic_rank_directions hn hd g f₀ hf Nmin lo hi hl W₀ hopen hne
  refine ⟨C,hC,dist,w,hw,t,?_⟩
  intro raw base region hr
  obtain ⟨ρ,_,sf,_,θ,_,sw,_,_,_,_,_,_,d,ds,_,_,_,code,hcode,_,pay⟩ := hregion region hr
  refine ⟨ρ,sf,θ,sw,d,ds,code,hcode,?_⟩
  intro δ hδ J hJ hbase
  obtain ⟨z,m,hm,hcand,hwindow,_⟩ := pay δ hδ J hJ hbase
  have hraw (i : D.Inputs) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i) :=
    (hf i).add (finiteJetField_contMDiff D.atlas (D.jetCoordinates t) i)
  obtain ⟨a,ha,hall⟩ := nativeBasicRankWindow_measured_pencil D raw z m ρ sf θ d ds δ C code b g
    hraw (nativeMeasuredSlotOrder D) hwindow
  exact ⟨z,m,hm,hcand,hwindow,a,ha,fun ε hε p => (hall ε hε p).1⟩

end Actual

end CriticalEmbedding.SignedPencils.P03
