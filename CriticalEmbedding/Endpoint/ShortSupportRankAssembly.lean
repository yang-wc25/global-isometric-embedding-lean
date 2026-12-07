import CriticalEmbedding.Endpoint.MaterialProviderAssembly
import CriticalEmbedding.Endpoint.FundedRowRealization
import CriticalEmbedding.Incidence.MaterialTableElection
import CriticalEmbedding.Incidence.FundedBaselineFaithful
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Rank of the actual square atoms of a retained table

A funded measurement is a square of one first, including the shifted and
quintuple measurements. Only the count of *all* nonzero atom weights,
after combining repeated names, bounds its synthesized rank this way.
The count of unrelated coefficients alone does not give a constant
rank bound. The registered test through rank 10000 therefore finishes
every table using at most that many atoms or occupied row coordinates.
-/

noncomputable section

namespace CriticalEmbedding.Endpoint

open Matrix Set MeasureTheory Manifold Module Incidence Coefficients Coefficients.Continuation
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

section Atoms

variable {r v k n : ℕ}

/-- Elementary square atoms, before the material columns are sampled.
Rows may use the same atom with different signed weights, so cancellation
is computed on the complete formal combination. -/
def materialAtomRows (first : Fin k → Fin v → ℝ) (weight : Matrix (Fin r) (Fin k) ℝ)
    (i : Fin r) : Matrix (Fin v) (Fin v) ℝ :=
  ∑ j, weight i j • fundedOuter (first j) (first j)

/-- The coefficient of a named atom after taking the actual row relation.
The transpose is the same convention used for the true score relation. -/
def materialAtomWeight (weight : Matrix (Fin r) (Fin k) ℝ) (c : Fin r → ℝ) : Fin k → ℝ :=
  weight.transpose.mulVec c

def nonzeroAtomCount (u : Fin k → ℝ) : ℕ := Fintype.card {j : Fin k // u j ≠ 0}

theorem nonzeroAtomCount_le (u : Fin k → ℝ) : nonzeroAtomCount u ≤ k := by
  simpa only [nonzeroAtomCount,Fintype.card_fin] using
    (Fintype.card_le_of_injective (fun j : {i : Fin k // u i ≠ 0} ↦ j.val) Subtype.val_injective)

/-- A single rank-one atom is an actual matrix outer product, even for a
dependent or zero jet. -/
theorem fundedOuter_rank_le_one {a b : ℕ} (x : Fin a → ℝ) (y : Fin b → ℝ) :
    (fundedOuter x y).rank ≤ 1 := Matrix.rank_vecMulVec_le x y

theorem FundedMeasurement.rank_le_one {O : Type*} (slot : FundedMeasurement n) (shift : FundedShift n ℝ)
    (name : Fin v → FundedVertex n O) : (slot.matrix shift name).rank ≤ 1 :=
  fundedOuter_rank_le_one _ _

/-- Factor the entire synthesized matrix through the diagonal of the
nonzero effective atom weights. The two outside factors use exactly
the coefficient firsts of the nominated rows. -/
theorem materialAtomRows_factor (first : Fin k → Fin v → ℝ) (weight : Matrix (Fin r) (Fin k) ℝ)
    (c : Fin r → ℝ) :
    let C : Matrix (Fin v) (Fin k) ℝ := fun i j ↦ first j i
    fundedFormalCombination (materialAtomRows first weight) c =
      C * Matrix.diagonal (materialAtomWeight weight c) * C.transpose := by
  intro C
  ext i l
  change (∑ h, c h • (∑ j, weight h j • fundedOuter (first j) (first j))) i l = _
  rw [Matrix.mul_apply]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,fundedOuter_apply,
    Matrix.transpose_apply]
  simp only [Finset.mul_sum,Matrix.mul_diagonal,materialAtomWeight,Matrix.mulVec,dotProduct,
    Matrix.transpose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro h _
  dsimp [C]
  ring

theorem materialAtomRows_rank_le (first : Fin k → Fin v → ℝ) (weight : Matrix (Fin r) (Fin k) ℝ)
    (c : Fin r → ℝ) :
    (fundedFormalCombination (materialAtomRows first weight) c).rank ≤
      nonzeroAtomCount (materialAtomWeight weight c) := by
  let C : Matrix (Fin v) (Fin k) ℝ := fun i j ↦ first j i
  let u := materialAtomWeight weight c
  rw [materialAtomRows_factor]
  exact ((Matrix.rank_mul_le_left (C * Matrix.diagonal u) C.transpose).trans
    (Matrix.rank_mul_le_right C (Matrix.diagonal u))).trans_eq (Matrix.rank_diagonal u)

/-- The diagonal recipe is the original list of outer products, without
any transfer to an independent family. -/
theorem materialAtomRows_one (first : Fin r → Fin v → ℝ) :
    materialAtomRows first (1 : Matrix (Fin r) (Fin r) ℝ) = fun i ↦ fundedOuter (first i) (first i) := by
  funext i
  classical
  simp [materialAtomRows,Matrix.one_apply]

theorem fundedOuterList_rank_le (first : Fin r → Fin v → ℝ) (c : Fin r → ℝ) :
    (fundedFormalCombination (fun i ↦ fundedOuter (first i) (first i)) c).rank ≤ nonzeroAtomCount c := by
  have h := materialAtomRows_rank_le first (1 : Matrix (Fin r) (Fin r) ℝ) c
  simpa only [materialAtomRows_one,materialAtomWeight,Matrix.transpose_one,Matrix.one_mulVec] using h

theorem fundedMeasurementList_rank_le {O : Type*} (slot : Fin r → FundedMeasurement n)
    (shift : FundedShift n ℝ) (name : Fin v → FundedVertex n O) (c : Fin r → ℝ) :
    (fundedFormalCombination (fun i ↦ (slot i).matrix shift name) c).rank ≤ nonzeroAtomCount c :=
  fundedOuterList_rank_le (fun i ↦ (slot i).coefficient shift name) c

/-- A bounded coordinate witness gives another independent way to pay the
rank, even when its list uses more than 10000 firsts or repeated atoms.
Only coordinates carrying a nonzero formal row are counted. -/
def actualRowSupport (D : Matrix (Fin v) (Fin v) ℝ) : Finset (Fin v) :=
  Finset.univ.filter fun i ↦ D.row i ≠ 0

theorem rank_le_actualRowSupport (D : Matrix (Fin v) (Fin v) ℝ) : D.rank ≤ (actualRowSupport D).card := by
  apply D.rank_le_card_of_support_subset
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩

/-- Compute a coordinate cover from support information for individual
rows. A material score relation need not be known in advance. -/
theorem rowSupport_combination_subset
    (row : Fin r → Matrix (Fin v) (Fin v) ℝ) (cover : Fin r → Finset (Fin v))
    (hrow : ∀ i j, j ∉ cover i → row i j = 0) (c : Fin r → ℝ) :
    actualRowSupport (fundedFormalCombination row c) ⊆
      (Finset.univ.filter fun i ↦ c i ≠ 0).biUnion cover := by
  classical
  intro j hj
  by_contra hout
  have nz := (Finset.mem_filter.mp hj).2
  apply nz
  funext l
  change (∑ i, c i • row i) j l = 0
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hc : c i = 0
  · simp [hc]
  · have off : j ∉ cover i := fun h ↦ hout (Finset.mem_biUnion.mpr
      ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩,h⟩)
    rw [show row i j l = 0 from congrFun (hrow i j off) l,mul_zero]

end Atoms

section Donors

variable {n m : ℕ}

/-- Distinct original pair donors have distinct private elementary
coordinates, without any numerical shift assumption. -/
def donorPrivateCoordinates {O : Type*} (a b : Fin 2) (pair : Fin m ↪ FundedPrimaryPair n) :
    Fin m ↪ FundedVertex n O :=
  ⟨fun i ↦ .pairPrivate a b (pair i),fun i j h ↦ by
    have he : pair i = pair j := by injection h
    exact pair.injective he⟩

theorem donor_private_coefficient {O : Type*} (a b : Fin 2) (pair : Fin m ↪ FundedPrimaryPair n)
    (shift : FundedShift n ℝ) (i j : Fin m) :
    (FundedMeasurement.donor a b (pair i)).coefficient shift (donorPrivateCoordinates (O := O) a b pair) j =
      if j = i then 1 else 0 := by
  change (if (donorPrivateCoordinates (O := O) a b pair) j = (donorPrivateCoordinates a b pair) i
    then (1 : ℝ) else 0) = _
  simp only [(donorPrivateCoordinates (O := O) a b pair).injective.eq_iff]

/-- On its private principal block the actual donor combination is exactly
a diagonal matrix, for any number of donors and all signed coefficients. -/
theorem donor_principal_combination {O : Type*} (a b : Fin 2) (pair : Fin m ↪ FundedPrimaryPair n)
    (shift : FundedShift n ℝ) (c : Fin m → ℝ) :
    fundedFormalCombination (fun i ↦ (FundedMeasurement.donor a b (pair i)).matrix shift
      (donorPrivateCoordinates (O := O) a b pair)) c = Matrix.diagonal c := by
  ext j l
  change (∑ i, c i • (FundedMeasurement.donor a b (pair i)).matrix shift
    (donorPrivateCoordinates (O := O) a b pair)) j l = _
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,FundedMeasurement.matrix,
    fundedOuter_apply,donor_private_coefficient]
  rw [Finset.sum_eq_single j]
  · by_cases h : j = l
    · subst l
      simp
    · simp [h,Ne.symm h,Matrix.diagonal_apply]
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

theorem donor_principal_rank {O : Type*} (a b : Fin 2) (pair : Fin m ↪ FundedPrimaryPair n)
    (shift : FundedShift n ℝ) (c : Fin m → ℝ) :
    (fundedFormalCombination (fun i ↦ (FundedMeasurement.donor a b (pair i)).matrix shift
      (donorPrivateCoordinates (O := O) a b pair)) c).rank = nonzeroAtomCount c := by
  rw [donor_principal_combination,Matrix.rank_diagonal]
  rfl

/-- There are at least 10001 different pair donors already in one copy
on the absolute material tail. For each group use its two distinct
singleton primaries as one unordered pair. -/
theorem materialProvider_many_groups (hn : materialProviderThreshold ≤ n) : 10001 ≤ fundedGroups n := by
  have high := (fixedDimensionThreshold_covers ((le_max_left _ _).trans hn)).1
  let q := 2 ^ retainedPlaneExponent n
  have plane : 4*n ≤ q^2+q+1 := retainedPlaneExponent_spec n
  have hq : 10001 ≤ q := by
    by_contra! h
    have hs : q^2 ≤ 10000^2 := Nat.pow_le_pow_left (by omega) 2
    omega
  dsimp [fundedGroups,fundedColors,retainedOldDegree]
  dsimp [q] at hq
  omega

def distinctGroupDonors (r : ℕ) (hr : r ≤ fundedGroups n) : Fin r ↪ FundedPrimaryPair n := by
  let group (i : Fin r) : Fin (fundedGroups n) := ⟨i.val,lt_of_lt_of_le i.isLt hr⟩
  let pair (i : Fin r) : FundedPrimaryPair n :=
    ⟨{(group i,0),(group i,1)},by simp⟩
  refine ⟨pair,?_⟩
  intro i j h
  have hmem : (group i, (0 : Fin 3)) ∈ (pair j).val := by rw [← h]; simp [pair]
  have eq : group i = group j := by simpa [pair] using hmem
  exact Fin.ext (congrArg (fun k : Fin (fundedGroups n) ↦ k.val) eq)

/-- A short unrelated support can coexist with a 10001-dimensional
formal donor matrix. This algebraic example concerns the inputs to the
incidence argument and does not assume a vanishing sampled Gram matrix. -/
theorem short_unrelated_support_large_donor_rank {O : Type*} (hn : materialProviderThreshold ≤ n)
    (a b : Fin 2) (shift : FundedShift n ℝ) :
    ∃ pair : Fin 10001 ↪ FundedPrimaryPair n, let c : Fin 10001 → ℝ := fun _ ↦ 1
      unrelatedCount ∅ c ≤ 3*n ∧
      (fundedFormalCombination (fun i ↦ (FundedMeasurement.donor a b (pair i)).matrix shift
        (donorPrivateCoordinates (O := O) a b pair)) c).rank = 10001 := by
  let pair := distinctGroupDonors 10001 (materialProvider_many_groups hn)
  refine ⟨pair,?_⟩
  constructor
  · simp [unrelatedCount]
  · rw [donor_principal_combination]
    change (Matrix.diagonal (fun _ : Fin 10001 ↦ (1 : ℝ))).rank = 10001
    rw [Matrix.diagonal_one,Matrix.rank_one,Fintype.card_fin]

end Donors

section Measured

variable {n a r v d : ℕ}

/-- Promote real square-atom measurements to the rank input in the
registered-plane consumer. The budget counts actual nonzero atom weights
or actual occupied elementary coordinates. Both alternatives can allow
more than 10000 named rows in the original table. -/
def measuredScoreRows_of_square_support {k : ℕ}
    (R : Matrix (Fin r) (Fin d) ℝ) (P : Matrix (Fin a) (Fin v) ℝ) (star : Fin v → Finset (Fin v))
    (first : Fin k → Fin v → ℝ) (coeff : Matrix (Fin r) (Fin k) ℝ)
    (faith : Function.Injective (fundedFormalCombination (materialAtomRows first coeff)))
    (support : ∀ h i j, j ∉ star i → materialAtomRows first coeff h i j = 0)
    (restrict : (Fin d → ℝ) →ₗ[ℝ] Matrix (Fin a) (Fin a) ℝ)
    (reading : ∀ i, restrict (R i) = P * materialAtomRows first coeff i * P.transpose)
    (unrelated : Finset (Fin r)) (weight : Fin r → ℝ)
    (available : ∀ c ∈ R.transpose.mulVecLin.ker, unrelatedCount unrelated (fun i ↦ weight i*c i) ≤ 3*n →
      nonzeroAtomCount (materialAtomWeight coeff c) ≤ 10000 ∨
        (actualRowSupport (fundedFormalCombination (materialAtomRows first coeff) c)).card ≤ 10000) :
    MeasuredScoreRows R P star n where
  row := materialAtomRows first coeff
  symmetric := by
    intro h
    ext i j
    simp only [materialAtomRows,Matrix.transpose_apply,Matrix.sum_apply,Matrix.smul_apply,
      smul_eq_mul,fundedOuter_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  support := support
  faithful := faith
  restrict := restrict
  reading := reading
  unrelated := unrelated
  weight := weight
  bounded := by
    intro c hc count
    rcases available c hc count with small | small
    · exact (materialAtomRows_rank_le first coeff c).trans small
    · exact (rank_le_actualRowSupport _).trans small

/-- For a bounded list of genuine squares the rank estimate does not
require information on its kernel, coefficient signs, or independence
of the measured firsts. -/
def measuredScoreRows_of_square_list (hr : r ≤ 10000)
    (R : Matrix (Fin r) (Fin d) ℝ) (P : Matrix (Fin a) (Fin v) ℝ) (star : Fin v → Finset (Fin v))
    (first : Fin r → Fin v → ℝ)
    (faith : Function.Injective (fundedFormalCombination (fun i ↦ fundedOuter (first i) (first i))))
    (support : ∀ h i j, j ∉ star i → first h i * first h j = 0)
    (restrict : (Fin d → ℝ) →ₗ[ℝ] Matrix (Fin a) (Fin a) ℝ)
    (reading : ∀ i, restrict (R i) = P * fundedOuter (first i) (first i) * P.transpose)
    (unrelated : Finset (Fin r)) (weight : Fin r → ℝ) :
    MeasuredScoreRows R P star n where
  row i := fundedOuter (first i) (first i)
  symmetric i := by ext j l; exact mul_comm _ _
  support := support
  faithful := faith
  restrict := restrict
  reading := reading
  unrelated := unrelated
  weight := weight
  bounded c _ _ := (fundedOuterList_rank_le first c).trans ((nonzeroAtomCount_le c).trans hr)

end Measured

section FaithfulSublists

open Incidence.FundedBaseline Incidence.MasterGroup Incidence.OldRows

variable {V : Type*} [Fintype V] {q d v : ℕ}

/-- Reindexing all formal coordinates and taking an arbitrary sublist of
distinct retained names preserve the faithfulness of the original real
formal table. No conditions on the sampled material jets are involved. -/
theorem faithful_named_sublist (B : Fin q → Matrix V V ℝ) (faith : Function.Injective (combinationLinearMap B))
    (pick : Fin d ↪ Fin q) (names : Fin v ≃ V) :
    Function.Injective (fundedFormalCombination (fun i ↦ (B (pick i)).submatrix names names)) := by
  have full : LinearIndependent ℝ B := by
    apply linearIndependent_iff_injective_fintypeLinearCombination.mpr
    intro x y h
    apply faith
    change (∑ i, x i • B i) = ∑ i, y i • B i
    simpa only [Fintype.linearCombination_apply] using h
  have sub := full.comp pick pick.injective
  let e := Matrix.reindexLinearEquiv ℝ ℝ names.symm names.symm
  have ren := sub.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  have inj := linearIndependent_iff_injective_fintypeLinearCombination.mp ren
  intro x y hxy
  apply inj
  simp only [Fintype.linearCombination_apply]
  change (∑ i, x i • (B (pick i)).submatrix names names) = ∑ i, y i • (B (pick i)).submatrix names names
  exact hxy

variable {L A I Q T : Type*} {inc : L → A → Prop}
  [Fintype L] [Fintype A] [Fintype I] [Fintype Q] [Fintype T] [Fintype (Edge inc)]
  {m n ar b : ℕ}

/-- Use the proved real formal faithfulness on the original zero-strength
baseline, including the true disabled-bank replacement names. The bound
and symmetry come from the actual outer squares. The remaining physical
input is the identification of the scored rows with the registered
congruences, together with their stated elementary support. -/
def measured_funded_baseline_sublist (layout : Fin 2 → Layout (Fin (m+12)) Q T)
    (enabled : Fin 2 → Prop) (shift : Edge inc → ℝ) (hs : ∀ e, shift e ≠ 0)
    (order : Fin q ≃ FullName (Name inc I) Q T) (pick : Fin d ↪ Fin q) (hd : d ≤ 10000)
    (name : Fin v ≃ FullVertex (OldVertices L A I Q T) (Fin (m+12)) Q T)
    (R : Matrix (Fin d) (Fin b) ℝ) (P : Matrix (Fin ar) (Fin v) ℝ) (star : Fin v → Finset (Fin v))
    (restrict : (Fin b → ℝ) →ₗ[ℝ] Matrix (Fin ar) (Fin ar) ℝ) :
    let φ := fun i j ↦ tableFirst layout enabled (FundedBaseline.old shift) (FundedBaseline.fallback shift)
      (order (pick i)) (name j)
    (∀ h i j, j ∉ star i → φ h i * φ h j = 0) →
    (∀ i, restrict (R i) = P * fundedOuter (φ i) (φ i) * P.transpose) →
    MeasuredScoreRows R P star n := by
  intro φ support reading
  let B := fun i : Fin q ↦ Funded.covectorSquare
    (tableFirst layout enabled (FundedBaseline.old shift) (FundedBaseline.fallback shift) (order i))
  have faithful : Function.Injective (combinationLinearMap B) :=
    FundedBaseline.fullTable_faithful layout enabled shift hs order
  exact measuredScoreRows_of_square_list hd R P star φ (faithful_named_sublist B faithful pick name)
    support restrict reading ∅ (fun _ ↦ 1)

/-- Direct fixed-plane consequence for the bounded zero-strength baseline
sublist. The preceding construction proves real faithfulness and the
10000 cutoff in this sublist; the entire matrix is eligible for the
bounded register election, independently of unrelated or marked charts. -/
theorem sparse_funded_baseline_sublist (layout : Fin 2 → Layout (Fin (m+12)) Q T)
    (enabled : Fin 2 → Prop) (shift : Edge inc → ℝ) (hs : ∀ e, shift e ≠ 0)
    (order : Fin q ≃ FullName (Name inc I) Q T) (pick : Fin d ↪ Fin q) (hd : d ≤ 10000)
    (name : Fin v ≃ FullVertex (OldVertices L A I Q T) (Fin (m+12)) Q T)
    (R : Matrix (Fin d) (Fin b) ℝ) (P : Matrix (Fin ar) (Fin v) ℝ) (star : Fin v → Finset (Fin v))
    (restrict : (Fin b → ℝ) →ₗ[ℝ] Matrix (Fin ar) (Fin ar) ℝ) {Δ : ℕ}
    (degree : ∀ i, (star i).card ≤ Δ+1)
    (registered : ∀ D : Matrix (Fin v) (Fin v) ℝ, D.IsSymm → D ≠ 0 →
      (∀ i j, j ∉ star i → D i j = 0) → 3 ≤ D.rank → D.rank ≤ 10000 → P * D * P.transpose ≠ 0) :
    let φ := fun i j ↦ tableFirst layout enabled (FundedBaseline.old shift) (FundedBaseline.fallback shift)
      (order (pick i)) (name j)
    (∀ h i j, j ∉ star i → φ h i * φ h j = 0) →
    (∀ i, restrict (R i) = P * fundedOuter (φ i) (φ i) * P.transpose) →
    SparseSpecialSynthesis R v Δ := by
  intro φ support reading
  let T := measured_funded_baseline_sublist (n := ar) layout enabled shift hs order pick hd
    name R P star restrict support reading
  apply T.sparse_of_registered_tests degree registered
  intro c _ count
  change 3*ar < unrelatedCount ∅ (fun i ↦ (1 : ℝ)*c i) at count
  simp [unrelatedCount] at count

end FaithfulSublists

section NamedScoreTables

open Incidence.LargeSupport

variable {E H M N Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [Fintype N]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {p f k m n : ℕ}

/-- Recover the zero-strength, zero-nuisance slice of the actual whole
M1 equation from the linear reading of each scored row. The reading is
fixed before the coefficient vector. It may include the expansion back
from independent symmetric stress coordinates. -/
theorem named_baseline_test_zero {b : ℕ} (F : NamedMaterialFamily n (f+1) k m E N Y)
    (y : Y) (z : ScalarJets N E) (R : Matrix (Fin (f+1)) (Fin b) ℝ)
    (read : (Fin b → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)
    (reading : ∀ i, read (R i) =
      F.D y i • fundedOuter (F.firsts y z i) (F.firsts y z i))
    (c : Fin (f+1) → ℝ) (hc : c ∈ R.transpose.mulVecLin.ker) :
    F.test y z c 0 = 0 := by
  let B := fun i ↦ F.D y i • fundedOuter (F.firsts y z i) (F.firsts y z i)
  have each (i) : read (R i) = (1 : Matrix (Fin n) (Fin n) ℝ) * B i * (1 : Matrix (Fin n) (Fin n) ℝ).transpose := by
    simpa [B] using reading i
  have h := sampled_gram_zero_of_score_relation R B (1 : Matrix (Fin n) (Fin n) ℝ) read each c hc
  have hb : combination (fun i => Funded.covectorSquare (F.firsts y z i)) (fun i => F.D y i*c i) = 0 := by
    simpa [combination,fundedFormalCombination,B,Funded.covectorSquare,fundedOuter,smul_smul,mul_comm] using h
  change combination (fun i => Funded.covectorSquare (F.firsts y z i)) (fun i => F.D y i*c i) +
    ∑ a, combination (F.H (y,companionRead F.names z) a) (F.C.mulVec ((0 : Fin 2 → Fin m → ℝ) a)) = 0
  rw [hb,zero_add]
  apply Finset.sum_eq_zero
  intro a _
  rw [show F.C.mulVec ((0 : Fin 2 → Fin m → ℝ) a) = 0 by simp]
  unfold combination
  apply Finset.sum_eq_zero
  intro i _
  exact zero_smul ℝ _

/-- The count on every true baseline relation, at one already designated
scalar parameter. The nuisance mark and support cover in M1 are supplied
by the named family, also for a funded producer's `Inputs.family`. -/
def NamedBaselineShortRelations (F : NamedMaterialFamily n (f+1) k m E N Y)
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (base : M) (u : Fin p → ℝ) : Prop :=
  ∀ y ∈ F.host, let z := markedAffineAtlasJets A coords f₀ base F.foot (u,y)
    ∀ {b : ℕ} (R : Matrix (Fin (f+1)) (Fin b) ℝ)
      (read : (Fin b → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ),
      (∀ i, read (R i) = F.D y i • fundedOuter (F.firsts y z i) (F.firsts y z i)) →
      ∀ c ∈ R.transpose.mulVecLin.ker, unrelatedCount F.unrelated (fun i => F.D y i*c i) ≤ 3*n

theorem ae_named_baseline_short_relations (F : NamedMaterialFamily n (f+1) k m E N Y)
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (base : M)
    (foot : MapsTo F.foot F.host (extChartAt I base).target) (hn : 0 < n)
    (dim : Module.finrank ℝ Y + f + 2*m < (n+1).choose 2) :
    ∀ᵐ u ∂(volume : Measure (Fin p → ℝ)), NamedBaselineShortRelations F A coords f₀ base u := by
  filter_upwards [F.ae_no_large_material_null A coords f₀ hf base foot hn dim] with u avoids
  intro y hy
  dsimp only
  intro b R read reading c hc
  by_contra! count
  exact avoids y hy c count 0 (named_baseline_test_zero F y _ R read reading c hc)

/-- Actual Gram-plane and whole-material restrictions of the same
relation. The coordinate or atom witness is only needed on the short
branch. In this branch it replaces a bound on the rank of the unknown
formal kernel element. -/
theorem NamedBaselineShortRelations.sparse_of_atom_witness
    {F : NamedMaterialFamily n (f+1) k m E N Y} {A : FiniteJetAtlas I M}
    {coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N} {f₀ : N → M → ℝ} {base : M} {u : Fin p → ℝ}
    (h : NamedBaselineShortRelations F A coords f₀ base u) (y : Y) (hy : y ∈ F.host)
    {ar b v s Δ : ℕ} (R : Matrix (Fin (f+1)) (Fin b) ℝ) (P : Matrix (Fin ar) (Fin v) ℝ)
    (star : Fin v → Finset (Fin v)) (hstar : ∀ i, (star i).card ≤ Δ+1)
    (first : Fin s → Fin v → ℝ) (coeff : Matrix (Fin (f+1)) (Fin s) ℝ)
    (faith : Function.Injective (fundedFormalCombination (materialAtomRows first coeff)))
    (support : ∀ j i l, l ∉ star i → materialAtomRows first coeff j i l = 0)
    (restrict : (Fin b → ℝ) →ₗ[ℝ] Matrix (Fin ar) (Fin ar) ℝ)
    (planeRead : ∀ i, restrict (R i) = P * materialAtomRows first coeff i * P.transpose)
    (wholeRead : (Fin b → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)
    (actual : let z := markedAffineAtlasJets A coords f₀ base F.foot (u,y)
      ∀ i, wholeRead (R i) = F.D y i • fundedOuter (F.firsts y z i) (F.firsts y z i))
    (witness : ∀ c ∈ R.transpose.mulVecLin.ker, unrelatedCount F.unrelated (fun i ↦ F.D y i*c i) ≤ 3*n →
      nonzeroAtomCount (materialAtomWeight coeff c) ≤ 10000 ∨
        (actualRowSupport (fundedFormalCombination (materialAtomRows first coeff) c)).card ≤ 10000)
    (registered : ∀ D : Matrix (Fin v) (Fin v) ℝ, D.IsSymm → D ≠ 0 →
      (∀ i j, j ∉ star i → D i j = 0) → 3 ≤ D.rank → D.rank ≤ 10000 → P * D * P.transpose ≠ 0) :
    SparseSpecialSynthesis R v Δ := by
  let T := measuredScoreRows_of_square_support R P star first coeff faith support restrict planeRead
    F.unrelated (F.D y) witness
  apply T.sparse_of_registered_tests hstar registered
  intro c hc count
  exact (not_lt_of_ge (h y hy R wholeRead actual c hc)) count

end NamedScoreTables

#print axioms fundedMeasurementList_rank_le
#print axioms short_unrelated_support_large_donor_rank
#print axioms sparse_funded_baseline_sublist
#print axioms ae_named_baseline_short_relations
#print axioms NamedBaselineShortRelations.sparse_of_atom_witness

end CriticalEmbedding.Endpoint
