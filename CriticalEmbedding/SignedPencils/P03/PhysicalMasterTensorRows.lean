import CriticalEmbedding.SignedPencils.P03.MeasuredDirectionKernel
import CriticalEmbedding.SignedPencils.P03.PhysicalRegisterSpan
import CriticalEmbedding.Coefficients.NativeStressKernel

/-!
# Matrices of the original held rows in a material tangent basis

Evaluate every held functional on the symmetric products of the actual
basis vectors. Contraction with the resulting matrices recovers the
entire measured operator. At an unerased row outside the measuring
blocks the solved field and its baseline have the same derivative.
The harmonic part vanishes there, so the recorded matrix is exactly the
weighted square used by the complex rank and real inertia arguments.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Set Submodule Bundle Manifold GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.Endpoint CriticalEmbedding.Phase1 CriticalEmbedding.Coefficients
open CriticalEmbedding.Coefficients.Continuation CriticalEmbedding.Incidence
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped ContDiff Topology BigOperators TensorProduct

section Matrix

variable {X S J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] {n : ℕ}

/-- Evaluate a functional on the original material fiber on each
ordered pure product. -/
def physicalRowMatrix (b : Basis (Fin n) ℝ X) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (ρ : S →ₗ[ℝ] ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i l => ρ (j.symm (symmetricSquareProduct X (b i) (b l)))

theorem physicalRowMatrix_isSymm (b : Basis (Fin n) ℝ X) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (ρ : S →ₗ[ℝ] ℝ) : (physicalRowMatrix b j ρ).IsSymm := by
  ext i l
  change ρ (j.symm (symmetricSquareProduct X (b l) (b i)))=_
  rw [symmetricSquareProduct_comm X (b l) (b i)] <;> rfl

/-- The complete list of matrices is extracted from one actual held
map, including its coupled and zero slots. -/
def physicalMasterRowMatrix (b : Basis (Fin n) ℝ X) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (held : S →ₗ[ℝ] (J → ℝ)) (k : J) : Matrix (Fin n) (Fin n) ℝ :=
  physicalRowMatrix b j ((LinearMap.proj k).comp held)

theorem physicalMasterRowMatrix_isSymm (b : Basis (Fin n) ℝ X) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (held : S →ₗ[ℝ] (J → ℝ)) (k : J) : (physicalMasterRowMatrix b j held k).IsSymm :=
  physicalRowMatrix_isSymm _ _ _

/-- Contracting an arbitrary physical row with the coefficient tensor
uses both ordered entries at an off-diagonal pair. -/
theorem physicalRowMatrix_contract (b : Basis (Fin n) ℝ X) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (ρ : S →ₗ[ℝ] ℝ) (q : PencilStressCoordinates n) :
    ρ (j.symm (physicalCoefficientTensor b q))=
      ∑ i, ∑ l, physicalRowMatrix b j ρ i l * materialStressEntries n q i l := by
  classical
  simp only [physicalCoefficientTensor,LinearMap.sum_apply,LinearMap.smulRight_apply,
    LinearMap.proj_apply,map_sum,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro l _
  exact mul_comm _ _

/-- Recording the matrices and contracting them gives back the physical
table as an equality of maps on the full coefficient space. -/
theorem physicalMeasuredTable_eq_recorded (b : Basis (Fin n) ℝ X) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (held : S →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)) :
    physicalMeasuredTable b j held=recordedMaterialTable (physicalMasterRowMatrix b j held) := by
  apply LinearMap.ext
  intro q
  funext k
  rw [recordedMaterialTable_apply]
  exact physicalRowMatrix_contract b j ((LinearMap.proj k).comp held) q

/-- The complex trace pairings used by the funded dimension bounds now
refer to the actual measured table, without a matrix compatibility input. -/
theorem physicalMasterRowMatrix_complex_pairing (b : Basis (Fin n) ℝ X)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (held : S →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (q : PencilStressCoordinates n) (k : Fin (verticalSlotCount n)) :
    MaterialDirection.pairing ((physicalMasterRowMatrix b j held k).map Complex.ofReal)
      (measuredComplexMatrix (physicalCovectorBasis b) q)=
        (physicalMeasuredTable b j held q k : ℂ) := by
  rw [physicalMeasuredTable_eq_recorded]
  exact measuredComplexMatrix_recorded_pairing (physicalCovectorBasis b) _ q k

/-- The tensor-coordinate identity for a physical covector square,
including for zero covectors and dimension zero. -/
theorem physical_square_coordinate_row (b : Basis (Fin n) ℝ X)
    (ξ : StrongDual ℝ X) (q : PencilStressCoordinates n) :
    supportedRankCovectorSquare ξ.toLinearMap (physicalCoefficientTensor b q)=
      dotProduct (materialSquareRow (physicalCovectorCoordinates b ξ)) q := by
  rw [materialSquareRow_apply]
  change _=coordinateStress n (materialStressEntries n q)
    (physicalCovectorCoordinates b ξ) (physicalCovectorCoordinates b ξ)
  simp only [physicalCoefficientTensor,LinearMap.sum_apply,LinearMap.smulRight_apply,
    LinearMap.proj_apply,map_sum,map_smul,supportedRankCovectorSquare_product,smul_eq_mul,
    coordinateStress_apply] <;> rfl

/-- The original row of a measured table determines an intrinsic
measured square of the physical covector whenever its matrix is its
nonzero weighted outer product. -/
theorem physical_isMeasuredSquare_of_matrix (b : Basis (Fin n) ℝ X) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (held : S →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)) (k : Fin (verticalSlotCount n))
    (c : ℝ) (hc : c≠0) (ξ : StrongDual ℝ X)
    (h : ∀ i l, physicalMasterRowMatrix b j held k i l=c*(ξ (b i)*ξ (b l))) :
    IsMeasuredSquare (physicalCovectorBasis b) (physicalMeasuredTable b j held) ξ := by
  apply isMeasuredSquare_of_materialRow (physicalCovectorBasis b) _ ξ k c hc
  intro q
  rw [physicalMeasuredTable_eq_recorded,physicalCovectorBasis_read]
  exact recordedMaterialTable_square _ k c (physicalCovectorCoordinates b ξ) h q

/-- The original material kernel in both funded direction estimates
uses the basis dual to the physical basis on which the rows were read. -/
theorem physical_held_one_two_of_master_matrices (b : Basis (Fin n) ℝ X)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (held : S →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)) (fee : ℕ)
    (h₁ : ∀ u : Fin n → ℂ, u≠0 →
      finrank ℂ (MaterialDirection.held (span ℂ ({u} : Set (Fin n → ℂ)))
        (fun i => (physicalMasterRowMatrix b j held i).map Complex.ofReal))≤n-1+fee)
    (h₂ : ∀ u : Fin 2 → Fin n → ℂ, LinearIndependent ℂ u →
      finrank ℂ (MaterialDirection.held (span ℂ (range u))
        (fun i => (physicalMasterRowMatrix b j held i).map Complex.ofReal))≤fee) :
    let W := measuredHeldForms (physicalCovectorBasis b) (physicalMeasuredTable b j held)
    (∀ x : StrongDual ℝ X, x≠0 → finrank ℝ (W.subtype.flip x).ker≤n-1+fee) ∧
      ∀ x y : StrongDual ℝ X, LinearIndependent ℝ ![x,y] → finrank ℝ (doubleStressKernel W x y)≤fee := by
  rw [physicalMeasuredTable_eq_recorded]
  exact recorded_real_held_one_two (physicalCovectorBasis b) _ fee h₁ h₂

/-- The coefficient and incidence inventories order the same physical
rows differently. This reindexing retains every row exactly once. -/
def reindexedPhysicalHeld {A : Type*} (e : A ≃ J) (held : S →ₗ[ℝ] (J → ℝ)) :
    S →ₗ[ℝ] (A → ℝ) := LinearMap.pi fun k => (LinearMap.proj (e k)).comp held

@[simp] theorem reindexedPhysicalHeld_apply {A : Type*} (e : A ≃ J) (held : S →ₗ[ℝ] (J → ℝ))
    (t : S) (a : A) : reindexedPhysicalHeld e held t a=held t (e a) := rfl

theorem reindexedPhysicalHeld_eq_zero_iff {A : Type*} (e : A ≃ J)
    (held : S →ₗ[ℝ] (J → ℝ)) (t : S) : reindexedPhysicalHeld e held t=0 ↔ held t=0 := by
  constructor
  · intro h
    funext a
    obtain ⟨k,rfl⟩ := e.surjective a
    exact congrFun h k
  · intro h
    funext a
    exact congrFun h (e a)

theorem physicalMasterRowMatrix_reindexed {A : Type*} (b : Basis (Fin n) ℝ X)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (e : A ≃ J) (held : S →ₗ[ℝ] (J → ℝ)) (a : A) :
    physicalMasterRowMatrix b j (reindexedPhysicalHeld e held) a=physicalMasterRowMatrix b j held (e a) :=
  rfl

/-- The genuine slot count agrees with the count in the funded
one- and two-direction election in all large dimensions. -/
def materialHeldSlotEquiv {q : ℕ} (hn : fixedDimensionThreshold≤n) (hn₂ : 2≤n)
    (hq : q=(n-1).choose 2) : Fin (verticalSlotCount n) ≃ Fin q :=
  finCongr (by
    rw [measured_vertical_count_eq_physical hn hn₂,hq,Nat.choose_two_right]
    rw [show n-1-1=n-2 by omega]
    exact congrArg (fun a : ℕ => a/2) (Nat.mul_comm _ _))

end Matrix

section Original

set_option quotPrecheck false
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance pmtrRelClosed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : IsClosed (symmetricSquareRelations E : Set (E ⊗[ℝ] E)) :=
  Submodule.closed_of_finiteDimensional _

private local instance pmtrSqNorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : NormedAddCommGroup (SymmetricSquare E) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations E)

variable {E H M Mark Site Color : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] [TopologicalSpace Mark] [CompactSpace Mark] [Fintype Site]
    {n q k m : ℕ}

private local instance pmtrTangentNormed (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  inferInstanceAs (NormedAddCommGroup E)
private local instance pmtrTangentSpace (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  inferInstanceAs (NormedSpace ℝ E)
private local instance pmtrTangentFinite (x : M) : FiniteDimensional ℝ (TangentSpace I x) :=
  inferInstanceAs (FiniteDimensional ℝ E)

local notation "Old" => (stressBundleCore I M).Fiber

private local instance pmtrOldNorm (x : M) : NormedAddCommGroup ((stressBundleCore I M).Fiber x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare E))

private local instance pmtrOldSpace (x : M) : NormedSpace ℝ ((stressBundleCore I M).Fiber x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare E))

private local instance pmtrOldFinite (x : M) : FiniteDimensional ℝ ((stressBundleCore I M).Fiber x) :=
  Module.Finite.equiv (stressFiberEquiv I M x).symm

/-- A square in the original stress fiber has the expected coefficient
matrix in any basis of the same tangent fiber. -/
theorem originalSquare_matrix (x : M) (b : Basis (Fin n) ℝ (TangentSpace I x))
    (ξ : StrongDual ℝ (TangentSpace I x)) (i l : Fin n) :
    physicalRowMatrix b (stressFiberEquiv I M x) (NativeStress.originalSquare x ξ).toLinearMap i l=
      ξ (b i)*ξ (b l) := by
  change NativeStress.originalSquare x ξ ((stressFiberEquiv I M x).symm
    (symmetricSquareProduct (TangentSpace I x) (b i) (b l)))=_
  rw [NativeStress.originalSquare_apply,LinearEquiv.apply_symm_apply,supportedRankCovectorSquare_product] <;> rfl

variable (foot : Mark → M) (layout : MeasuringLayout Site Color (Fin q))
    (sw donor : Site → M → ℝ) (base : M → Fin q → ℝ) (recv : Fin q → Fin 2)
    (diag : ℝ × Mark → Fin q → ℝ) (δ : ℝ) (code : Matrix (Fin k) (Fin m) ℝ)
    (detector : Fin q → Fin m → ℝ)
    (Harm : (z : ℝ × Mark) → Fin 2 → Fin k → (stressBundleCore I M).Fiber (foot z.2) →L[ℝ] ℝ)

local notation "held" => NativeStress.originalHeld (I := I) foot layout sw donor base recv diag δ code detector Harm
local notation "solvedJetAt" z:arg a:arg => mvfderiv I (fun y => solvedScalarFamily layout sw base z.1 y a) (foot z.2)
local notation "fiber" z:arg => stressFiberEquiv I M (foot z.2)

/-- Compute every entry of the actual held map, with its donor
amplitude, coded harmonic sum and physical solved derivative. -/
theorem originalHeld_matrix (z : ℝ × Mark) (b : Basis (Fin n) ℝ (TangentSpace I (foot z.2)))
    (a : Fin q) (i l : Fin n) :
    physicalMasterRowMatrix b (fiber z) (held z).toLinearMap a i l=
      diag z a*((solvedJetAt z a) (b i)*(solvedJetAt z a) (b l))+
        (δ*siteAmplitude layout.target donor a (foot z.2))*
          ∑ h, code.mulVec (detector a) h*physicalRowMatrix b (fiber z) (Harm z (recv a) h).toLinearMap i l := by
  change (held z) ((fiber z).symm (symmetricSquareProduct _ (b i) (b l))) a=_
  simp only [NativeStress.originalHeld,ContinuousLinearMap.pi_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,smul_eq_mul]
  rw [NativeStress.originalSquare_apply,LinearEquiv.apply_symm_apply,supportedRankCovectorSquare_product] <;> rfl

/-- An actual row off the active target image has exactly its solved
square. The other physical rows may carry arbitrary harmonic tensors. -/
theorem originalHeld_matrix_outside_active (z : ℝ × Mark) (b : Basis (Fin n) ℝ (TangentSpace I (foot z.2)))
    (a : Fin q) (ha : a∉(activeSiteNames donor (foot z.2)).image layout.target) (i l : Fin n) :
    physicalMasterRowMatrix b (fiber z) (held z).toLinearMap a i l=
      diag z a*((solvedJetAt z a) (b i)*(solvedJetAt z a) (b l)) := by
  classical
  rw [originalHeld_matrix]
  simp only [siteAmplitude_eq_zero_off_targets layout.target donor (foot z.2) a ha,
    mul_zero,zero_mul,add_zero]

/-- Unassigned slots agree with the baseline as scalar functions
on the whole material space at the given solved coupling. Thus their
derivatives agree even at selector transitions. -/
theorem solved_first_unassigned (ε : ℝ)
    (hf : ∀ y : M, couplingOperator (layout.operator sw) (ε,y)
      (solvedScalarFamily layout sw base ε y)=base y)
    (a : Fin q) (ha : layout.slot a=none) (x : M) :
    mvfderiv I (fun y => solvedScalarFamily layout sw base ε y a) x=
      mvfderiv I (fun y => base y a) x := by
  have he : (fun y : M => solvedScalarFamily layout sw base ε y a)=(fun y => base y a) :=
    funext fun y => layout.solved_unassigned_row sw (base y) (solvedScalarFamily layout sw base ε y)
      ε y (hf y) a ha
  rw [he]

/-- This baseline square supplies a row of the original matrix at the
actual positive coupling as well as at coupling zero. -/
theorem originalHeld_unassigned_baseline_matrix (z : ℝ × Mark)
    (b : Basis (Fin n) ℝ (TangentSpace I (foot z.2)))
    (hf : ∀ y : M, couplingOperator (layout.operator sw) (z.1,y)
      (solvedScalarFamily layout sw base z.1 y)=base y)
    (a : Fin q) (hs : layout.slot a=none)
    (ha : a∉(activeSiteNames donor (foot z.2)).image layout.target) (i l : Fin n) :
    let ξ := mvfderiv I (fun y => base y a) (foot z.2)
    physicalMasterRowMatrix b (fiber z) (held z).toLinearMap a i l=
      diag z a*(ξ (b i)*ξ (b l)) := by
  intro ξ
  calc
    _ = diag z a*((solvedJetAt z a) (b i)*(solvedJetAt z a) (b l)) :=
      originalHeld_matrix_outside_active foot layout sw donor base recv diag δ code detector Harm z b a ha i l
    _ = _ := by rw [solved_first_unassigned (I := I) layout sw base z.1 hf a hs]

/-- Every true optional row is a square of the derivative of the very
same named scalar. The score uses the ordered material tensor. -/
theorem originalOptional_material_score (opt : RetainedOldLineName n → M → ℝ) (z : ℝ × Mark)
    (b : Basis (Fin d) ℝ (TangentSpace I (foot z.2))) (a : RetainedOldLineName n)
    (t : PencilStressCoordinates d) :
    NativeStress.originalOptional foot opt z a ((physicalStressCoordinates b (fiber z)).symm t)=
      dotProduct (materialSquareRow (physicalCovectorCoordinates b (mvfderiv I (opt a) (foot z.2)))) t := by
  change NativeStress.originalSquare _ _ ((fiber z).symm (physicalCoefficientTensor b t))=_
  rw [NativeStress.originalSquare_apply,LinearEquiv.apply_symm_apply]
  exact physical_square_coordinate_row b _ t

/-- The unassigned physical square is an intrinsic held square of the
baseline covector, after the fixed bijection of row names. -/
theorem originalHeld_isMeasuredSquare_unassigned (z : ℝ × Mark)
    (b : Basis (Fin n) ℝ (TangentSpace I (foot z.2))) (e : Fin (verticalSlotCount n) ≃ Fin q)
    (hf : ∀ y : M, couplingOperator (layout.operator sw) (z.1,y)
      (solvedScalarFamily layout sw base z.1 y)=base y)
    (a : Fin q) (hs : layout.slot a=none)
    (ha : a∉(activeSiteNames donor (foot z.2)).image layout.target) (hd : diag z a≠0) :
    IsMeasuredSquare (physicalCovectorBasis b)
      (physicalMeasuredTable b (fiber z) (reindexedPhysicalHeld e (held z).toLinearMap))
      (mvfderiv I (fun y => base y a) (foot z.2)) := by
  apply physical_isMeasuredSquare_of_matrix b (fiber z) _ (e.symm a) (diag z a) hd
  intro i l
  rw [physicalMasterRowMatrix_reindexed,e.apply_symm_apply]
  exact originalHeld_unassigned_baseline_matrix foot layout sw donor base recv diag δ code detector Harm
    z b hf a hs ha i l

variable (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (b₀ : Basis (Fin n) ℝ E) (hfoot : Continuous foot)

local notation "New" => (NativeStress.core (I := I) b₀ foot hfoot).Fiber
local notation "Nfiber" z:arg => NativeStress.fiberEquiv (I := I) b₀ foot hfoot z

/-- Coordinates on the very fiber on which the C05 prescribed-metric
floor was proved. -/
def nativePhysicalStressCoordinates (z : ℝ × Mark) (b : Basis (Fin n) ℝ (TangentSpace I (foot z.2))) :
    New z ≃ₗ[ℝ] PencilStressCoordinates n :=
  (Nfiber z).toLinearEquiv.trans (physicalStressCoordinates b (fiber z))

/-- In the original C05 norm the score is literally the covector square
on the ordered coefficient tensor. Both the assigned pulse and material
mark are kept in this equality. -/
theorem native_optional_coordinate_score (opt : RetainedOldLineName n → M → ℝ) (z : ℝ × Mark)
    (b : Basis (Fin n) ℝ (TangentSpace I (foot z.2))) (a : RetainedOldLineName n) (t : New z) :
    NativeStress.originalOptional foot opt z a ((Nfiber z) t)=
      dotProduct (materialSquareRow (physicalCovectorCoordinates b (mvfderiv I (opt a) (foot z.2))))
        (nativePhysicalStressCoordinates foot b₀ hfoot z b t) := by
  let j := physicalStressCoordinates b (fiber z)
  have h := originalOptional_material_score (I := I) foot opt z b a (j ((Nfiber z) t))
  rw [show (physicalStressCoordinates b (fiber z)).symm (j ((Nfiber z) t))=(Nfiber z) t from
    j.symm_apply_apply _] at h
  exact h

/-- The held kernel, including all coupled rows, is unchanged under the
coordinate maps used in the original floor. -/
theorem native_held_coordinate_zero (z : ℝ × Mark) (b : Basis (Fin n) ℝ (TangentSpace I (foot z.2)))
    (e : Fin (verticalSlotCount n) ≃ Fin q) (t : New z) :
    physicalMeasuredTable b (fiber z) (reindexedPhysicalHeld e (held z).toLinearMap)
      (nativePhysicalStressCoordinates foot b₀ hfoot z b t)=0 ↔ held z ((Nfiber z) t)=0 := by
  let j := physicalStressCoordinates b (fiber z)
  change reindexedPhysicalHeld e (held z).toLinearMap (j.symm (j ((Nfiber z) t)))=0 ↔ _
  rw [j.symm_apply_apply]
  exact reindexedPhysicalHeld_eq_zero_iff e _ _

/-- One closed subinterval of the installed C05 window gives the
original masked norm floor in material coordinates and every surviving
unassigned baseline square, simultaneously for all marks and all tangent
bases. The coordinate and prescribed norms are linked by the native
fiber metric, so no chart-dependent loss enters the estimate. -/
theorem physicalWindow_original_matrix_scores
    (opt : RetainedOldLineName n → M → ℝ) (mask : ℝ × Mark → RetainedOldLineName n → ℝ)
    (e : Fin (verticalSlotCount n) ≃ Fin q) :
    letI : RiemannianBundle New := ⟨(NativeStress.continuousMetric g b₀ foot hfoot).toRiemannianMetric⟩
    PhysicalWindow (I := I) layout sw base
      (coupledPhysicalHeld (n := n) foot (NativeStress.reading (I := I) b₀ foot hfoot)
        layout sw donor base recv diag δ code detector (NativeStress.pullbackHarmonics b₀ foot hfoot Harm))
      (physicalOptionalReading (n := n) foot (NativeStress.reading (I := I) b₀ foot hfoot) opt) mask →
    ∃ a κ : ℝ, 0<a ∧ 0<κ ∧ ∀ ε : ℝ, |ε|≤a → ∀ p : Mark,
      let z := (ε,p)
      ∀ b : Basis (Fin n) ℝ (TangentSpace I (foot p)),
      let B := physicalMeasuredTable b (fiber z) (reindexedPhysicalHeld e (held z).toLinearMap)
      let F := nativePhysicalStressCoordinates foot b₀ hfoot z b
      (∀ s : Finset (RetainedOldLineName n), s.card=(31*n+9)/10 → ∀ t : New z, B (F t)=0 →
        κ*‖t‖^2 ≤ ∑ i∈s, (mask z i*dotProduct
          (materialSquareRow (physicalCovectorCoordinates b (mvfderiv I (opt i) (foot p)))) (F t))^2) ∧
      ∀ j : Fin q, layout.slot j=none → j∉(activeSiteNames donor (foot p)).image layout.target →
        diag z j≠0 → IsMeasuredSquare (physicalCovectorBasis b) B (mvfderiv I (fun y => base y j) (foot p)) := by
  letI : RiemannianBundle New := ⟨(NativeStress.continuousMetric g b₀ foot hfoot).toRiemannianMetric⟩
  intro hw
  obtain ⟨s',κ,hs',hκ,hscore⟩ := NativeStress.physicalWindow_original_floors g b₀ foot hfoot
    layout sw donor base recv diag δ code detector Harm opt mask hw
  obtain ⟨_,_,r,_,hr,_,_,_,_,_,hsolve⟩ := hw
  refine ⟨min r s',κ,lt_min hr hs',hκ,?_⟩
  intro ε hε p z b B F
  have hεs := hε.trans (min_le_right r s')
  have hεr := hε.trans (min_le_left r s')
  constructor
  · intro s hs t ht
    have hheld := (native_held_coordinate_zero foot layout sw donor base recv diag δ code detector
      Harm b₀ hfoot z b e t).mp ht
    have hz := hscore ε hεs p s hs ((Nfiber z) t) hheld
    rw [← NativeStress.norm_sq_original_metric g b₀ foot hfoot z t] at hz
    calc
      κ*‖t‖^2 ≤ ∑ i∈s, (mask z i*NativeStress.originalOptional foot opt z i ((Nfiber z) t))^2 := hz
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [native_optional_coordinate_score foot b₀ hfoot opt z b i t]
  · intro j hs ha hj
    exact originalHeld_isMeasuredSquare_unassigned foot layout sw donor base recv diag δ code detector
      Harm z b e (hsolve ε hεr).2.1 j hs ha hj

/-- A character of the actual elected basic register gives the exact
optional score on its coefficient tensor. The first derivatives in the
score and in the physical covector square are derivatives of the same
scalar fields. -/
theorem original_character_square_score {Names J : Type*} [Fintype Names] [Fintype J]
    (pot : Names → M → ℝ) (reg : Fin (n/20) ↪ Names) (A : Matrix J (Fin (n/20)) ℤ)
    (x : M) (hg : ∀ i, MDifferentiableAt I 𝓘(ℝ,ℝ) (pot (reg i)) x)
    (b : Basis (Fin n) ℝ (TangentSpace I x)) (a : J) (t : PencilStressCoordinates n) :
    let jet := fun i => (pot (reg i) x,physicalCovectorCoordinates b (mvfderiv I (pot (reg i)) x))
    let χ := fun y => dotProduct (fun i => (A a i : ℝ)) (fun i => pot (reg i) y)
    dotProduct (materialSquareRow (physicalCovectorCoordinates b (mvfderiv I χ x))) t=
      dotProduct (optionalCharacterRows A id jet a) t := by
  intro jet χ
  let idCo := LinearEquiv.refl ℝ (StrongDual ℝ (TangentSpace I x))
  have h := actualRegister_measured_square (basic := reg) (g := pot) x hg idCo A (physicalCovectorBasis b) a t
  dsimp only [idCo, LinearEquiv.refl_apply] at h
  rw [measuredSquareRow_apply, pencilStressReading_apply] at h
  simp only [physicalCovectorBasis_read] at h
  rw [materialSquareRow_apply]
  exact h

/-- Substitute actual integral characters into a floor on any finite
surviving list. This is the jet-score inequality used by the two-sign
election on the original native fiber. -/
theorem physical_character_list_floor {Names J V : Type*} [Fintype Names] [Fintype J]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (pot : Names → M → ℝ) (reg : Fin (n/20) ↪ Names) (A : Matrix J (Fin (n/20)) ℤ)
    (x : M) (hg : ∀ i, MDifferentiableAt I 𝓘(ℝ,ℝ) (pot (reg i)) x)
    (b : Basis (Fin n) ℝ (TangentSpace I x)) (F : V ≃ₗ[ℝ] PencilStressCoordinates n)
    (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (mask : J → ℝ) (s : Finset J) (κ : ℝ)
    (hfloor : let χ := fun a y => dotProduct (fun i => (A a i : ℝ)) (fun i => pot (reg i) y)
      ∀ t : V, B (F t)=0 → κ*‖t‖^2≤∑ a∈s, (mask a*dotProduct
        (materialSquareRow (physicalCovectorCoordinates b (mvfderiv I (χ a) x))) (F t))^2) :
    let jet := fun i => (pot (reg i) x,physicalCovectorCoordinates b (mvfderiv I (pot (reg i)) x))
    ∀ t : V, B (F t)=0 → κ*‖t‖^2≤∑ a∈s, (mask a*dotProduct (optionalCharacterRows A id jet a) (F t))^2 := by
  intro jet t ht
  let χ (a : J) := fun y => dotProduct (fun i => (A a i : ℝ)) (fun i => pot (reg i) y)
  calc
    κ*‖t‖^2≤∑ a∈s, (mask a*dotProduct (materialSquareRow
      (physicalCovectorCoordinates b (mvfderiv I (χ a) x))) (F t))^2 := hfloor t ht
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [show dotProduct (materialSquareRow (physicalCovectorCoordinates b (mvfderiv I (χ a) x))) (F t)=
        dotProduct (optionalCharacterRows A id jet a) (F t) from
          original_character_square_score pot reg A x hg b a (F t)]

end Original

end CriticalEmbedding.SignedPencils.P03
