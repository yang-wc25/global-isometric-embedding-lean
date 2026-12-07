import CriticalEmbedding.Coefficients.SymmetricStressCharts
import CriticalEmbedding.Coefficients.SequentialPencilStalls
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.Basic

/-!
# Complex stress witnesses in actual real parameter space

A complex symmetric rank witness is normalized at one nonzero pivot
entry. Its graph chart is polynomial; real and imaginary coordinates
both contribute to the real marking dimension. A unit pivot entry
distinguishes real witnesses from genuinely two-dimensional real
pencils. The latter can be tested on the actual real ordinary firsts
by the regular and radical pencil equations.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients

open Matrix Set Module Continuation
open scoped BigOperators ContDiff Classical

abbrev ComplexRectBlock (a b : ℕ) := Fin a → Fin b → ℂ

abbrev ComplexSymmetricCoordinates (r : ℕ) := Sym2 (Fin r) → ℂ

/-- Expand symmetric coordinates in their original ordered matrix. -/
def complexSymPivot {r : ℕ} (v : ComplexSymmetricCoordinates r) : Matrix (Fin r) (Fin r) ℂ :=
  fun i j => v (Sym2.mk i j)

theorem complexSymPivot_symm {r : ℕ} (v : ComplexSymmetricCoordinates r) :
    (complexSymPivot v).IsSymm := by
  ext i j
  change v (Sym2.mk j i) = v (Sym2.mk i j)
  rw [Sym2.eq_swap (a := j) (b := i)]

/-- Read a symmetric matrix in its independent unordered coordinate slots. -/
def complexSymmetricEntries {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) (hA : A.IsSymm) :
    ComplexSymmetricCoordinates r :=
  Sym2.lift ⟨fun i j => A i j, fun i j => hA.apply j i⟩

@[simp] theorem complexSymPivot_complexSymmetricEntries {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ)
    (hA : A.IsSymm) : complexSymPivot (complexSymmetricEntries A hA) = A := rfl

@[simp] theorem complexSymmetricEntries_complexSymPivot {r : ℕ} (v : ComplexSymmetricCoordinates r) :
    complexSymmetricEntries (complexSymPivot v) (complexSymPivot_symm v) = v := by
  funext j
  exact Sym2.ind (fun _ _ => rfl) j

theorem complexSymmetricCoordinates_finrank (r : ℕ) :
    Module.finrank ℂ (ComplexSymmetricCoordinates r) = (r+1).choose 2 := by
  simp only [ComplexSymmetricCoordinates, Module.finrank_pi, Sym2.card, Fintype.card_fin]

private def complexStressGraphRows {r k : ℕ} (X : ComplexRectBlock r k) :
    Matrix (Fin r) (Fin r ⊕ Fin k) ℂ :=
  Matrix.fromCols 1 (Matrix.of X)

private def complexStressGraph {r k : ℕ} (v : ComplexSymmetricCoordinates r) (X : ComplexRectBlock r k) :
    Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ :=
  (complexStressGraphRows X).transpose * complexSymPivot v * complexStressGraphRows X

private theorem complexStressGraph_symm {r k : ℕ} (v : ComplexSymmetricCoordinates r) (X : ComplexRectBlock r k) :
    (complexStressGraph v X).IsSymm := by
  have hs := complexSymPivot_symm v
  change (complexSymPivot v).transpose = complexSymPivot v at hs
  change ((complexStressGraphRows X).transpose * complexSymPivot v * complexStressGraphRows X).transpose = _
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hs, complexStressGraph, Matrix.mul_assoc]

private theorem complexStressGraph_smul {r k : ℕ} (s : ℂ) (v : ComplexSymmetricCoordinates r)
    (X : ComplexRectBlock r k) : complexStressGraph (s • v) X = s • complexStressGraph v X := by
  have hp : complexSymPivot (s • v) = s • complexSymPivot v := rfl
  simp only [complexStressGraph, hp, Matrix.mul_smul, Matrix.smul_mul]

/-- Normalizing one symmetric pivot coefficient to one charges one fewer
coordinate than the affine symmetric rank stratum. -/
abbrev ComplexStressRankParameters {r : ℕ} (j : Sym2 (Fin r)) (k : ℕ) :=
  ({i : Sym2 (Fin r) // i ≠ j} → ℂ) × ComplexRectBlock r k

private def complexNormalizedPivot {r : ℕ} (j : Sym2 (Fin r)) (v : {i // i ≠ j} → ℂ) :
    ComplexSymmetricCoordinates r :=
  fun i => if h : i = j then 1 else v ⟨i, h⟩

/-- Coordinates of the normalized witness in the original material frame. -/
def complexStressRankChart {r n : ℕ} (e : (Fin r ⊕ Fin (n-r)) ≃ Fin n)
    (j : Sym2 (Fin r)) (w : ComplexStressRankParameters j (n-r)) : Matrix (Fin n) (Fin n) ℂ :=
  (complexStressGraph (complexNormalizedPivot j w.1) w.2).submatrix e.symm e.symm

theorem complexStressRankParameters_finrank {r k : ℕ} (j : Sym2 (Fin r)) :
    Module.finrank ℂ (ComplexStressRankParameters j k) = (r+1).choose 2 - 1 + r*k := by
  classical
  have hcard : Fintype.card {i : Sym2 (Fin r) // i ≠ j} =
      (r+1).choose 2 - 1 := by
    rw [Fintype.card_subtype_compl (fun i : Sym2 (Fin r) => i = j), Sym2.card,
      Fintype.card_fin]
    simp
  change Module.finrank ℂ (({i : Sym2 (Fin r) // i ≠ j} → ℂ) × (Fin r → Fin k → ℂ)) = _
  rw [Module.finrank_prod, Module.finrank_pi_fintype (R := ℂ) (M := fun _ : Fin r => Fin k → ℂ)]
  simp [Module.finrank_pi, hcard]

/-- Chart coverage uses the actual maximum principal minor and recovers all
entries of the given symmetric matrix up to one nonzero complex scale. -/
theorem exists_complexStressRankChart {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ)
    (hs : P.IsSymm) (hnz : P ≠ 0) :
    ∃ (e : (Fin P.rank ⊕ Fin (n-P.rank)) ≃ Fin n)
      (j : Sym2 (Fin P.rank)) (w : ComplexStressRankParameters j (n-P.rank))
      (s : ℂ), s ≠ 0 ∧ complexStressRankChart e j w = s • P := by
  classical
  obtain ⟨i, hi⟩ := Phase1Check.existsPrincipalPivot P hs
  obtain ⟨e, he⟩ := completeFirstPivot i
  let B := P.submatrix e e
  let A : Matrix (Fin P.rank) (Fin P.rank) ℂ := B.submatrix Sum.inl Sum.inl
  let U := B.submatrix id Sum.inl
  let R := B.submatrix Sum.inl id
  let Z := B.submatrix Sum.inl Sum.inr
  have hA : A = P.submatrix i i := by
    ext a b
    change P (e (Sum.inl a)) (e (Sum.inl b)) = P (i a) (i b)
    rw [he, he]
  have hp : A.det ≠ 0 := by rw [hA]; exact hi
  have hAs : A.IsSymm := by
    ext a b
    exact hs.apply _ _
  let v := complexSymmetricEntries A hAs
  have hv : complexSymPivot v = A := complexSymPivot_complexSymmetricEntries A hAs
  let X := A⁻¹ * Z
  let XP : ComplexRectBlock P.rank (n-P.rank) := fun a b => X a b
  let C := complexStressGraphRows XP
  have hAC : A * C = R := by
    change A * Matrix.fromCols 1 X = R
    rw [Matrix.mul_fromCols, Matrix.mul_one, show A * X = Z from
      Matrix.mul_nonsing_inv_cancel_left A Z (isUnit_iff_ne_zero.mpr hp)]
    ext a b
    cases b <;> rfl
  have hU : U = R.transpose := by
    ext a b
    exact hs.apply _ _
  have hAinv : A⁻¹ * R = C := by
    rw [← hAC, Matrix.nonsing_inv_mul_cancel_left A C (isUnit_iff_ne_zero.mpr hp)]
  have hB : B = complexStressGraph v XP := by
    have h := reconstructRectangularAtPivot B Function.Embedding.inl Function.Embedding.inl
      hp (P.rank_submatrix_le e e)
    change B = U * (A⁻¹ * R) at h
    rw [hAinv, hU, ← hAC, Matrix.transpose_mul] at h
    change A.transpose = A at hAs
    simpa only [complexStressGraph, hv, hAs, C] using h
  have hvne : ∃ j, v j ≠ 0 := by
    by_contra! hzero
    have hv0 : complexSymPivot v = 0 := by ext a b; exact hzero _
    have hB0 : B = 0 := by rw [hB]; simp [complexStressGraph, hv0]
    apply hnz
    ext a b
    have hab := congrFun (congrFun hB0 (e.symm a)) (e.symm b)
    simpa [B] using hab
  obtain ⟨j, hj⟩ := hvne
  let s := (v j)⁻¹
  let c : {i // i ≠ j} → ℂ := fun i => s * v i.val
  have hc : complexNormalizedPivot j c = s • v := by
    funext a
    by_cases ha : a = j
    · subst a
      simp [complexNormalizedPivot, s, hj]
    · simp [complexNormalizedPivot, c, ha, Pi.smul_apply, smul_eq_mul]
  refine ⟨e, j, (c,XP), s, inv_ne_zero hj, ?_⟩
  change (complexStressGraph (complexNormalizedPivot j c) XP).submatrix e.symm e.symm = s • P
  rw [hc, complexStressGraph_smul, ← hB]
  ext a b
  change s * P (e (e.symm a)) (e (e.symm b)) = s * P a b
  rw [e.apply_symm_apply, e.apply_symm_apply]

theorem complexStressRankChart_symm {n r : ℕ} (e : (Fin r ⊕ Fin (n-r)) ≃ Fin n)
    (j : Sym2 (Fin r)) (w : ComplexStressRankParameters j (n-r)) : (complexStressRankChart e j w).IsSymm := by
  ext a b
  exact (complexStressGraph_symm (complexNormalizedPivot j w.1) w.2).apply _ _

/-- The graph parameters are polynomial on the entire real Euclidean chart,
without choosing a fixed positive lower bound on the material pivot. -/
theorem contDiff_complexStressRankChart {n r : ℕ} (e : (Fin r ⊕ Fin (n-r)) ≃ Fin n)
    (j : Sym2 (Fin r)) : ContDiff ℝ ∞ (fun w : ComplexStressRankParameters j (n-r) =>
      (fun a b => complexStressRankChart e j w a b : ComplexRectBlock n n)) := by
  let W := ComplexStressRankParameters j (n-r)
  have hA (a b : Fin r) :
      ContDiff ℝ ∞ (fun w : W => complexSymPivot (complexNormalizedPivot j w.1) a b) := by
    by_cases h : Sym2.mk a b = j
    · simpa only [complexSymPivot, complexNormalizedPivot, dif_pos h] using
        (contDiff_const : ContDiff ℝ ∞ (fun _ : W => (1 : ℂ)))
    · simpa only [complexSymPivot, complexNormalizedPivot, dif_neg h,Function.comp_def] using!
        (contDiff_apply ℝ (fun _ : {i : Sym2 (Fin r) // i ≠ j} => ℂ)
          ⟨Sym2.mk a b,h⟩).comp (contDiff_fst : ContDiff ℝ ∞ (fun w : W => w.1))
  have hC (a : Fin r) (d : Fin r ⊕ Fin (n-r)) :
      ContDiff ℝ ∞ (fun w : W => complexStressGraphRows w.2 a d) := by
    cases d with
    | inl b => exact contDiff_const
    | inr b =>
      exact (contDiff_apply ℝ (fun _ : Fin (n-r) => ℂ) b).comp
        ((contDiff_apply ℝ (fun _ : Fin r => Fin (n-r) → ℂ) a).comp contDiff_snd)
  apply contDiff_pi.mpr
  intro a
  apply contDiff_pi.mpr
  intro b
  change ContDiff ℝ ∞ (fun w : W => ((complexStressGraphRows w.2).transpose *
    complexSymPivot (complexNormalizedPivot j w.1) * complexStressGraphRows w.2) (e.symm a) (e.symm b))
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  apply ContDiff.sum
  intro t _
  exact (ContDiff.sum fun u _ => (hC u (e.symm a)).mul (hA u t)).mul (hC t (e.symm b))


theorem complexStressRankParameters_realDimension {r k : ℕ} (j : Sym2 (Fin r)) :
    Module.finrank ℝ (ComplexStressRankParameters j k) =
      2*((r+1).choose 2 - 1 + r*k) := by
  rw [finrank_real_of_complex, complexStressRankParameters_finrank]

private theorem complexStressGraph_pivot {r k : ℕ}
    (v : ComplexSymmetricCoordinates r) (X : ComplexRectBlock r k) (a b : Fin r) :
    complexStressGraph v X (.inl a) (.inl b) = complexSymPivot v a b := by
  simp [complexStressGraph,complexStressGraphRows,Matrix.mul_apply,Matrix.transpose_apply,
    Matrix.one_apply,ite_mul,mul_ite]

/-- The chosen projective chart has a genuine unit matrix entry. This
will distinguish a real witness from a two-dimensional real pencil. -/
theorem complexStressRankChart_unit_entry {r n : ℕ}
    (e : (Fin r ⊕ Fin (n-r)) ≃ Fin n) (j : Sym2 (Fin r)) :
    ∀ w : ComplexStressRankParameters j (n-r),
      ∃ a b, complexStressRankChart e j w a b = 1 := by
  refine Sym2.ind ?_ j
  intro a b w
  refine ⟨e (.inl a),e (.inl b),?_⟩
  change complexStressGraph (complexNormalizedPivot (Sym2.mk a b) w.1) w.2
    (e.symm (e (.inl a))) (e.symm (e (.inl b))) = 1
  rw [e.symm_apply_apply,e.symm_apply_apply,complexStressGraph_pivot]
  simp [complexSymPivot,complexNormalizedPivot]

private def complexEntryPart (n : ℕ) (part : ℂ →L[ℝ] ℝ) :
    ComplexRectBlock n n →L[ℝ] RectBlock n n :=
  finiteCoordinateLinearMap (K := ℝ) (D := ComplexRectBlock n n) (C := RectBlock n n)
    (fun D i j => part (D i j))
    (by intro A B; funext i j; exact part.map_add _ _)
    (by intro t A; funext i j; exact part.map_smul t _)

def complexRealPartMap (n : ℕ) : ComplexRectBlock n n →L[ℝ] RectBlock n n :=
  complexEntryPart n Complex.reCLM

def complexImagPartMap (n : ℕ) : ComplexRectBlock n n →L[ℝ] RectBlock n n :=
  complexEntryPart n Complex.imCLM

@[simp] theorem complexRealPartMap_apply {n : ℕ} (D : ComplexRectBlock n n) (i j : Fin n) :
    complexRealPartMap n D i j = (D i j).re := rfl

@[simp] theorem complexImagPartMap_apply {n : ℕ} (D : ComplexRectBlock n n) (i j : Fin n) :
    complexImagPartMap n D i j = (D i j).im := rfl

theorem complexRealPart_symm {n : ℕ} (D : ComplexRectBlock n n) (hs : (Matrix.of D).IsSymm) :
    (Matrix.of (complexRealPartMap n D)).IsSymm := by
  ext i j
  exact congrArg Complex.re (hs.apply i j)

theorem complexImagPart_symm {n : ℕ} (D : ComplexRectBlock n n) (hs : (Matrix.of D).IsSymm) :
    (Matrix.of (complexImagPartMap n D)).IsSymm := by
  ext i j
  exact congrArg Complex.im (hs.apply i j)

/-- The two real forms use the real and imaginary parts of the same
normalized complex matrix. -/
def complexRealPencil {n : ℕ} (D : ComplexRectBlock n n) :
    (Fin 2 → ℝ) →L[ℝ] RectBlock n n :=
  (ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ).smulRight (complexRealPartMap n D) +
    (ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ).smulRight (complexImagPartMap n D)

theorem complexRealPencil_symm {n : ℕ} (D : ComplexRectBlock n n) (hs : (Matrix.of D).IsSymm)
    (t : Fin 2 → ℝ) : (Matrix.of (complexRealPencil D t)).IsSymm := by
  ext i j
  change t 0 * (D j i).re + t 1 * (D j i).im = t 0 * (D i j).re + t 1 * (D i j).im
  have hh : D j i = D i j := hs.apply i j
  rw [hh]

/-- At a unit entry, any dependence first kills the real coefficient.
Consequently the real pencil is injective unless the whole witness is
already real. No complex phase choice is made after examining a first. -/
theorem complexRealPencil_injective {n : ℕ} (D : ComplexRectBlock n n)
    (a b : Fin n) (hunit : D a b = 1) (him : complexImagPartMap n D ≠ 0) :
    Function.Injective (complexRealPencil D) := by
  change Function.Injective (complexRealPencil D).toLinearMap
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro t ht
  have hzero : t 0 = 0 := by
    have hh := congrFun (congrFun ht a) b
    change t 0 * (D a b).re + t 1 * (D a b).im = 0 at hh
    rw [hunit] at hh
    simpa using hh
  have hi : t 1 • complexImagPartMap n D = 0 := by
    change t 0 • complexRealPartMap n D + t 1 • complexImagPartMap n D = 0 at ht
    simpa only [hzero,zero_smul,zero_add] using ht
  have hone : t 1 = 0 := (smul_eq_zero.mp hi).resolve_right him
  funext i
  fin_cases i <;> assumption

def complexCoordinateSquare {n : ℕ} (D : ComplexRectBlock n n) (x : Fin n → ℝ) : ℂ :=
  ∑ i, ∑ j, D i j * (x i : ℂ) * (x j : ℂ)

theorem complexCoordinateSquare_smul {n : ℕ} (s : ℂ) (D : ComplexRectBlock n n)
    (x : Fin n → ℝ) : complexCoordinateSquare (s • D) x = s * complexCoordinateSquare D x := by
  simp only [complexCoordinateSquare,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem complexCoordinateSquare_real {n : ℕ} (D : ComplexRectBlock n n) (x : Fin n → ℝ) :
    (complexCoordinateSquare D x).re = coordinateStress n (complexRealPartMap n D) x x := by
  change Complex.reCLM (∑ i, ∑ j, D i j * (x i : ℂ) * (x j : ℂ)) =
    ∑ i, ∑ j, (D i j).re * (x i * x j)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (D i j * (x i : ℂ) * (x j : ℂ)).re = (D i j).re * (x i * x j)
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,add_zero]
  ring

theorem complexCoordinateSquare_imag {n : ℕ} (D : ComplexRectBlock n n) (x : Fin n → ℝ) :
    (complexCoordinateSquare D x).im = coordinateStress n (complexImagPartMap n D) x x := by
  change Complex.imCLM (∑ i, ∑ j, D i j * (x i : ℂ) * (x j : ℂ)) =
    ∑ i, ∑ j, (D i j).im * (x i * x j)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (D i j * (x i : ℂ) * (x j : ℂ)).im = (D i j).im * (x i * x j)
  simp only [Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,zero_add,add_zero,sub_zero]
  ring

theorem complexCoordinateSquare_zero_parts {n : ℕ} (D : ComplexRectBlock n n) (x : Fin n → ℝ) :
    complexCoordinateSquare D x = 0 ↔
      coordinateStress n (complexRealPartMap n D) x x = 0 ∧
      coordinateStress n (complexImagPartMap n D) x x = 0 := by
  rw [← complexCoordinateSquare_real,← complexCoordinateSquare_imag]
  exact Complex.ext_iff

theorem complexRealPencil_zero_of_square {n : ℕ} (D : ComplexRectBlock n n)
    (x : Fin n → ℝ) (hz : complexCoordinateSquare D x = 0) (t : Fin 2 → ℝ) :
    coordinateStress n (complexRealPencil D t) x x = 0 := by
  obtain ⟨hr,hi⟩ := (complexCoordinateSquare_zero_parts D x).mp hz
  change coordinateStress n (t 0 • complexRealPartMap n D + t 1 • complexImagPartMap n D) x x = 0
  rw [map_add,map_smul,map_smul]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,hr,hi,smul_zero,add_zero]

/-- A real rank election on the same actual ordinary list controls every
nonzero member of the two-real-form pencil of a complex zero witness.
This is the rank reserve used on its singular ordinary-square branches. -/
theorem complexWitness_realPencil_reserve {n R : ℕ} {J : Type*}
    (D : ComplexRectBlock n n) (hs : (Matrix.of D).IsSymm) (a b : Fin n) (hu : D a b = 1)
    (him : complexImagPartMap n D ≠ 0) (first : J → Fin n → ℝ)
    (hzero : ∀ j, complexCoordinateSquare D (first j) = 0)
    (hreal : ∀ P : RectBlock n n, (Matrix.of P).IsSymm → P ≠ 0 →
      (∀ j, coordinateStress n P (first j) (first j) = 0) → R ≤ (Matrix.of P).rank) :
    ∀ t : Fin 2 → ℝ, t ≠ 0 → R ≤ (Matrix.of (complexRealPencil D t)).rank := by
  intro t ht
  apply hreal (complexRealPencil D t) (complexRealPencil_symm D hs t)
  · intro hz
    apply ht
    exact (complexRealPencil_injective D a b hu him) (hz.trans (map_zero _).symm)
  · exact fun j => complexRealPencil_zero_of_square D (first j) (hzero j) t

end CriticalEmbedding.Coefficients

