import CriticalEmbedding.Coefficients.ComplexPrefixFrame
import CriticalEmbedding.Coefficients.CommonMaterialProjection
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Actual complex normal charts for a stalled prefix pencil

The regular branch uses the genuine k complex quadratic equations. A
singular branch normalizes one pencil coefficient and uses an actual
reserved R-by-R minor of that same pencil member. The normalization
costs 2(k-1) real coordinates. These polynomial equations are evaluated
on the original complexified real firsts; no complex raw perturbation
is elected by this construction.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.ComplexStall

open Set MeasureTheory Module Matrix Continuation
open scoped BigOperators ContDiff Classical

abbrev BilinearForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :=
  E →L[ℂ] E →L[ℂ] ℂ

private noncomputable def stressLastSlot (n : ℕ) (D : ComplexRectBlock n n) (u : Fin n → ℂ) :
    (Fin n → ℂ) →L[ℂ] ℂ :=
  finiteCoordinateLinearMap (K := ℂ) (fun v => ∑ i, ∑ j, D i j * (u i * v j))
    (by intro v w; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (by
      intro c v
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring)

private noncomputable def stressBothSlots (n : ℕ) (D : ComplexRectBlock n n) :
    BilinearForm (Fin n → ℂ) :=
  finiteCoordinateLinearMap (K := ℂ) (stressLastSlot n D)
    (by
      intro u v
      ext w
      change (∑ i, ∑ j, D i j * ((u i+v i)*w j)) =
        (∑ i, ∑ j, D i j*(u i*w j)) + ∑ i, ∑ j, D i j*(v i*w j)
      simp only [add_mul, mul_add, Finset.sum_add_distrib])
    (by
      intro c u
      ext v
      change (∑ i, ∑ j, D i j*((c*u i)*v j)) = c * ∑ i, ∑ j, D i j*(u i*v j)
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring)

/-- The genuine coordinate stress, linear in the matrix and both firsts. -/
noncomputable def coordinateStress (n : ℕ) : ComplexRectBlock n n →L[ℂ] BilinearForm (Fin n → ℂ) :=
  finiteCoordinateLinearMap (K := ℂ)
    (C := (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) →L[ℂ] ℂ) (stressBothSlots n)
    (by
      intro D C
      ext u v
      change (∑ i, ∑ j, (D i j+C i j)*(u i*v j)) =
        (∑ i, ∑ j, D i j*(u i*v j)) + ∑ i, ∑ j, C i j*(u i*v j)
      simp only [add_mul, Finset.sum_add_distrib])
    (by
      intro c D
      ext u v
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
      change (∑ i, ∑ j, (c*D i j)*(u i*v j)) = c * ∑ i, ∑ j, D i j*(u i*v j)
      simp only [Finset.mul_sum, mul_assoc])

theorem coordinateStress_apply {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) (u v : Fin n → ℂ) :
    coordinateStress n P u v = ∑ i, ∑ j, P i j * (u i * v j) := rfl

theorem contDiff_coordinateStress (n : ℕ) : ContDiff ℂ ∞ (fun D : ComplexRectBlock n n => coordinateStress n D) :=
  (finiteCoordinateLinearMap (K := ℂ) (fun D : ComplexRectBlock n n => coordinateStress n D)
    (coordinateStress n).map_add (fun c D => (coordinateStress n).map_smul c D)).contDiff

theorem coordinateStress_injective (n : ℕ) : Function.Injective (coordinateStress n) := by
  intro A B h
  funext i j
  have heq := congrArg (fun Q : BilinearForm (Fin n → ℂ) =>
    Q (Pi.single i 1) (Pi.single j 1)) h
  simpa [coordinateStress_apply, Pi.single_apply] using heq

theorem coordinateStress_symm {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) (hs : P.IsSymm)
    (u v : Fin n → ℂ) : coordinateStress n P u v = coordinateStress n P v u := by
  rw [coordinateStress_apply, coordinateStress_apply, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [hs.apply i j]
  ring

section Pencil

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {k : ℕ}

def pencilForm (Q : Fin k → BilinearForm E) (t : Fin k → ℂ) :
    BilinearForm E := ∑ i, t i • Q i

theorem pencilForm_apply (Q : Fin k → BilinearForm E)
    (t : Fin k → ℂ) (x y : E) : pencilForm Q t x y = ∑ i, t i * Q i x y := by
  simp [pencilForm, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]

theorem pencilForm_smul (Q : Fin k → BilinearForm E)
    (s : ℂ) (t : Fin k → ℂ) : pencilForm Q (s • t) = s • pencilForm Q t := by
  simp [pencilForm, Finset.smul_sum, smul_smul]

def pencilSquares (Q : Fin k → BilinearForm E) (x : E) : Fin k → ℂ :=
  fun i => Q i x x

def pencilSquareDerivative (Q : Fin k → BilinearForm E) (x : E) :
    E →L[ℂ] (Fin k → ℂ) := ContinuousLinearMap.pi fun i => Q i x + (Q i).flip x

set_option backward.isDefEq.respectTransparency false in
theorem hasFDerivAt_pencilSquares (Q : Fin k → BilinearForm E) (x : E) :
    HasFDerivAt (pencilSquares Q) (pencilSquareDerivative Q x) x := by
  apply hasFDerivAt_pi.mpr
  intro i
  have hQ : HasFDerivAt (fun y : E => Q i y) (Q i) x := (Q i).hasFDerivAt
  have hid : HasFDerivAt (id : E → E) (ContinuousLinearMap.id ℂ E) x := hasFDerivAt_id x
  simpa only [ContinuousLinearMap.comp_id, id_eq] using! hQ.clm_apply hid

/-- A failure of the true gradient map produces a nonzero coefficient
vector in the pencil whose form annihilates the new first. -/
theorem singular_pencil_has_radical (Q : Fin k → BilinearForm E)
    (hs : ∀ i x y, Q i x y = Q i y x) (x : E)
    (hnot : ¬ Function.Surjective (pencilSquareDerivative Q x)) :
    ∃ t : Fin k → ℂ, t ≠ 0 ∧ pencilForm Q t x = 0 := by
  let L := pencilSquareDerivative Q x
  have hr : LinearMap.range L.toLinearMap < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro h
    exact hnot (LinearMap.range_eq_top.mp h)
  obtain ⟨f, hf, hkill⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hr inferInstance
  let t : Fin k → ℂ := fun i => f (Pi.single i 1)
  have ht : t ≠ 0 := by
    intro h
    apply hf
    apply (Pi.basisFun ℂ (Fin k)).ext
    intro i
    simpa only [Pi.basisFun_apply, LinearMap.zero_apply, t, Pi.zero_apply] using! congrFun h i
  have hsum (y : Fin k → ℂ) : f y = ∑ i, y i * t i := by
    have hy : (∑ i, y i • Pi.single i (1 : ℂ)) = y := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    calc
      f y = f (∑ i, y i • Pi.single i (1 : ℂ)) := congrArg f hy.symm
      _ = ∑ i, y i * t i := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp only [map_smul, smul_eq_mul]
        rfl
  have hzero (v : E) : f (L v) = 0 := by
    have hm : f (L v) ∈ (LinearMap.range L.toLinearMap).map f :=
      Submodule.mem_map.mpr ⟨L v, ⟨v, rfl⟩, rfl⟩
    rw [hkill, Submodule.mem_bot] at hm
    exact hm
  refine ⟨t, ht, ?_⟩
  ext v
  have htwice : f (L v) = 2 * pencilForm Q t x v := by
    rw [hsum, pencilForm_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (Q i x v + Q i v x) * t i = 2 * (t i * Q i x v)
    rw [hs i v x]
    ring
  have hz := hzero v
  change pencilForm Q t x v = 0
  exact (mul_eq_zero.mp (htwice.symm.trans hz)).resolve_left (by norm_num)

/-- The singular branch admits a finite projective menu. The normalizing
coordinate is selected in the coefficient vector, not in the new first. -/
theorem pencil_regular_or_normalized_radical (Q : Fin k → BilinearForm E)
    (hs : ∀ i x y, Q i x y = Q i y x) (x : E) :
    Function.Surjective (pencilSquareDerivative Q x) ∨
      ∃ (j : Fin k) (t : Fin k → ℂ), t j = 1 ∧ pencilForm Q t x = 0 := by
  by_cases h : Function.Surjective (pencilSquareDerivative Q x)
  · exact Or.inl h
  · right
    obtain ⟨t, ht, hrad⟩ := singular_pencil_has_radical Q hs x h
    obtain ⟨j, hj⟩ : ∃ j, t j ≠ 0 := by
      by_contra hh
      push_neg at hh
      exact ht (funext hh)
    refine ⟨j, (t j)⁻¹ • t, ?_, ?_⟩
    · simp [Pi.smul_apply, smul_eq_mul, hj]
    · rw [pencilForm_smul]
      ext y
      change (t j)⁻¹ * pencilForm Q t x y = 0
      have hz : pencilForm Q t x y = 0 := DFunLike.congr_fun hrad y
      rw [hz, mul_zero]

abbrev PencilWitnessCoordinates (j : Fin k) := {i : Fin k // i ≠ j} → ℂ

def normalizedPencilCoefficients (j : Fin k) (u : PencilWitnessCoordinates j) : Fin k → ℂ :=
  fun i => if h : i = j then 1 else u ⟨i,h⟩

theorem pencilWitnessCoordinates_finrank (j : Fin k) :
    Module.finrank ℂ (PencilWitnessCoordinates j) = k-1 := by
  have hc : Fintype.card {i : Fin k // i ≠ j} = k - 1 := by
    rw [Fintype.card_subtype_compl (fun i : Fin k => i = j), Fintype.card_fin]
    simp
  simpa only [PencilWitnessCoordinates, Module.finrank_pi, hc]

theorem normalizedPencilCoefficients_represents (j : Fin k) (t : Fin k → ℂ) (ht : t j = 1) :
    normalizedPencilCoefficients j (fun i => t i) = t := by
  funext i
  by_cases h : i = j
  · subst i
    simp [normalizedPencilCoefficients, ht]
  · simp [normalizedPencilCoefficients, h]

theorem contDiff_normalizedPencilCoefficients (j : Fin k) :
    ContDiff ℂ ∞ (normalizedPencilCoefficients j) := by
  apply contDiff_pi.mpr
  intro i
  by_cases h : i = j
  · simp only [normalizedPencilCoefficients, dif_pos h]
    exact contDiff_const
  · simp only [normalizedPencilCoefficients, dif_neg h]
    exact contDiff_apply ℂ (fun _ : {i : Fin k // i ≠ j} => ℂ) ⟨i,h⟩

end Pencil

section RadicalRows

variable {n r : ℕ}

/-- Actual selected rows of the radical equation D x = 0. -/
def selectedRadicalRows (i : Fin r ↪ Fin n) (D : ComplexRectBlock n n) :
    (Fin n → ℂ) →L[ℂ] (Fin r → ℂ) :=
  ContinuousLinearMap.pi fun a => ∑ b, D (i a) b • ContinuousLinearMap.proj b

theorem selectedRadicalRows_apply (i : Fin r ↪ Fin n) (D : ComplexRectBlock n n)
    (x : Fin n → ℂ) (a : Fin r) : selectedRadicalRows i D x a = ∑ b, D (i a) b * x b := by
  simp [selectedRadicalRows, ContinuousLinearMap.sum_apply, smul_eq_mul]

/-- An actual nonzero minor supplies the independent radical equations. -/
theorem selectedRadicalRows_surjective (i j : Fin r ↪ Fin n) (D : ComplexRectBlock n n)
    (hp : ((Matrix.of D).submatrix i j).det ≠ 0) :
    Function.Surjective (selectedRadicalRows i D) := by
  let A := (Matrix.of D).submatrix i id
  have hpRank : ((Matrix.of D).submatrix i j).rank = r := by
    simpa only [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hp
  have hA : A.rank = r := by
    apply le_antisymm
    · simpa only [Fintype.card_fin] using A.rank_le_card_height
    · exact hpRank.symm.le.trans (A.rank_submatrix_le id j)
  have hs : Function.Surjective A.mulVec :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa only [Fintype.card_fin] using hA)
  intro y
  obtain ⟨x, hx⟩ := hs y
  refine ⟨x, ?_⟩
  funext a
  simpa only [selectedRadicalRows_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
    Matrix.of_apply, id_eq, A] using congrFun hx a

def jointSelectedRadicalRows (i : Fin r ↪ Fin n)
    (z : ComplexRectBlock n n × (Fin n → ℂ)) : Fin r → ℂ := selectedRadicalRows i z.1 z.2

theorem contDiff_jointSelectedRadicalRows (i : Fin r ↪ Fin n) :
    ContDiff ℂ ∞ (jointSelectedRadicalRows i) := by
  apply contDiff_pi.mpr
  intro a
  simp only [jointSelectedRadicalRows, selectedRadicalRows_apply]
  apply ContDiff.sum
  intro b _
  fun_prop

theorem jointSelectedRadicalRows_vertical (i : Fin r ↪ Fin n) (D : ComplexRectBlock n n)
    (x v : Fin n → ℂ) :
    fderiv ℂ (jointSelectedRadicalRows i) (D,x) (0,v) = selectedRadicalRows i D v := by
  have h := (contDiff_jointSelectedRadicalRows i).differentiable (by simp)
  have hc := ((h (D,x)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right (𝕜 := ℂ) D x)).fderiv
  change fderiv ℂ (selectedRadicalRows i D) x =
    (fderiv ℂ (jointSelectedRadicalRows i) (D,x)).comp
      (ContinuousLinearMap.inr ℂ (ComplexRectBlock n n) (Fin n → ℂ)) at hc
  rw [(selectedRadicalRows i D).hasFDerivAt.fderiv] at hc
  exact (DFunLike.congr_fun hc v).symm

end RadicalRows

section MatrixPencilCover

variable {k n R : ℕ}

theorem coordinateStress_radical_iff (D : ComplexRectBlock n n) (hs : (Matrix.of D).IsSymm)
    (x : Fin n → ℂ) : coordinateStress n D x = 0 ↔ (Matrix.of D).mulVec x = 0 := by
  have hrow (i : Fin n) : coordinateStress n D x (Pi.single i 1) =
      (Matrix.of D).mulVec x i := by
    rw [coordinateStress_apply]
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Matrix.mulVec, dotProduct, Matrix.of_apply]
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun a : ℂ => a * x j) (show D j i = D i j from hs.apply i j)
  constructor
  · intro hz
    ext i
    have hh := DFunLike.congr_fun hz (Pi.single i 1)
    simpa only [hrow, ContinuousLinearMap.zero_apply, Pi.zero_apply] using! hh
  · intro hz
    apply ContinuousLinearMap.coe_injective
    have hl : (coordinateStress n D x).toLinearMap = 0 := by
      apply (Pi.basisFun ℂ (Fin n)).ext
      intro i
      simp only [Pi.basisFun_apply, LinearMap.zero_apply]
      exact (hrow i).trans (congrFun hz i)
    exact hl

/-- A failed gradient test for a matrix pencil is covered by a genuine
normalized coefficient chart and an actual nonzero matrix minor. Thus
the lower bound on the pencil rank is attached to the same witness
whose radical contains the new first. -/
theorem matrixPencil_regular_or_radical_chart (Q : Fin k → ComplexRectBlock n n)
    (hs : ∀ i, (Matrix.of (Q i)).IsSymm)
    (hmin : ∀ t : Fin k → ℂ, t ≠ 0 → R ≤ (∑ i, t i • Matrix.of (Q i)).rank)
    (x : Fin n → ℂ) :
    Function.Surjective (pencilSquareDerivative (fun i => coordinateStress n (Q i)) x) ∨
      ∃ (j : Fin k) (u : PencilWitnessCoordinates j) (a b : Fin R ↪ Fin n),
        let t := normalizedPencilCoefficients j u
        let D : ComplexRectBlock n n := ∑ i, t i • Q i
        ((Matrix.of D).submatrix a b).det ≠ 0 ∧ selectedRadicalRows a D x = 0 := by
  obtain hreg | ⟨j,t,ht,hrad⟩ := pencil_regular_or_normalized_radical
    (fun i => coordinateStress n (Q i)) (fun i => coordinateStress_symm (Q i) (hs i)) x
  · exact Or.inl hreg
  · right
    let u : PencilWitnessCoordinates j := fun i => t i
    have hu : normalizedPencilCoefficients j u = t := normalizedPencilCoefficients_represents j t ht
    let D : ComplexRectBlock n n := ∑ i, t i • Q i
    have hD : (Matrix.of D).IsSymm := by
      change (∑ i, t i • Matrix.of (Q i)).IsSymm
      change (∑ i, t i • Matrix.of (Q i)).transpose = ∑ i, t i • Matrix.of (Q i)
      simp only [Matrix.transpose_sum, Matrix.transpose_smul, fun i => (hs i).eq]
    have ht0 : t ≠ 0 := by
      intro h
      have hh := congrFun h j
      rw [ht] at hh
      exact one_ne_zero hh
    have hcoordinate : coordinateStress n D = pencilForm (fun i => coordinateStress n (Q i)) t := by
      simp only [D, pencilForm, map_sum, map_smul]
    have hzero : (Matrix.of D).mulVec x = 0 :=
      (coordinateStress_radical_iff D hD x).mp (hcoordinate.symm ▸ hrad)
    obtain ⟨a,b,hp⟩ := existsRectangularMinorOfLE (Matrix.of D) (hmin t ht0)
    refine ⟨j,u,a,b,?_⟩
    rw [hu]
    refine ⟨hp,?_⟩
    funext l
    change selectedRadicalRows a D x l = (0 : ℂ)
    rw [selectedRadicalRows_apply]
    exact congrFun hzero (a l)

end MatrixPencilCover


/-- The same actual square used in the complex prefix kernel frame. -/
theorem coordinateStress_square {n : ℕ} (D : ComplexRectBlock n n) (x : Fin n → ℂ) :
    coordinateStress n D x x = ComplexPrefix.value D x := by
  rw [coordinateStress_apply]
  simp only [ComplexPrefix.value, mul_assoc]

/-- Complex projective coordinates are charged at their full real dimension. -/
theorem pencilWitnessCoordinates_real_finrank {k : ℕ} (j : Fin k) :
    Module.finrank ℝ (PencilWitnessCoordinates j) = 2 * (k-1) := by
  rw [finrank_real_of_complex, pencilWitnessCoordinates_finrank]

section JointSquares

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {k : ℕ}

local instance : Module ℂ ((Fin k → BilinearForm E) × E) :=
  (inferInstance : NormedSpace ℂ ((Fin k → BilinearForm E) × E)).toModule

def jointPencilSquares (z : (Fin k → BilinearForm E) × E) : Fin k → ℂ :=
  pencilSquares z.1 z.2

theorem contDiff_jointPencilSquares : ContDiff ℂ ∞ (jointPencilSquares (k := k) (E := E)) := by
  apply contDiff_pi.mpr
  intro i
  change ContDiff ℂ ∞ (fun z : (Fin k → BilinearForm E) × E => z.1 i z.2 z.2)
  exact (((contDiff_apply ℂ (fun _ : Fin k => BilinearForm E) i).comp
    contDiff_fst).clm_apply contDiff_snd).clm_apply contDiff_snd

theorem jointPencilSquares_vertical (Q : Fin k → BilinearForm E) (x v : E) :
    fderiv ℂ jointPencilSquares (Q,x) (0,v) = pencilSquareDerivative Q x v := by
  have h := contDiff_jointPencilSquares (k := k) (E := E)
  have hc := ((h.differentiable (by simp) (Q,x)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right (𝕜 := ℂ) Q x)).fderiv
  have heq : fderiv ℂ (pencilSquares Q) x =
      (fderiv ℂ jointPencilSquares (Q,x)).comp
        (ContinuousLinearMap.inr ℂ (Fin k → BilinearForm E) E) := hc
  rw [(hasFDerivAt_pencilSquares Q x).fderiv] at heq
  exact (DFunLike.congr_fun heq v).symm

end JointSquares

/-- Finite choices of the regular branch or the normalized radical chart. -/
abbrev Branch (k n R : ℕ) := Option (Fin k × (Fin R ↪ Fin n) × (Fin R ↪ Fin n))

namespace Branch

variable {k n R : ℕ}

def rows : Branch k n R → ℕ
  | none => k
  | some _ => R

def Witness : Branch k n R → Type
  | none => Fin 0 → ℂ
  | some c => PencilWitnessCoordinates c.1

instance (b : Branch k n R) : NormedAddCommGroup b.Witness := by cases b <;> dsimp [Witness] <;> infer_instance
instance (b : Branch k n R) : NormedSpace ℂ b.Witness := by cases b <;> dsimp [Witness] <;> infer_instance
instance (b : Branch k n R) : NormedSpace ℝ b.Witness := by cases b <;> dsimp [Witness] <;> infer_instance
instance (b : Branch k n R) : IsScalarTower ℝ ℂ b.Witness := by cases b <;> dsimp [Witness] <;> infer_instance
instance (b : Branch k n R) : FiniteDimensional ℝ b.Witness := by cases b <;> dsimp [Witness] <;> infer_instance

def equation (b : Branch k n R) (Q : Fin k → ComplexRectBlock n n)
    (u : b.Witness) (x : Fin n → ℂ) : Fin b.rows → ℂ :=
  match b with
  | none => pencilSquares (fun i => coordinateStress n (Q i)) x
  | some c => selectedRadicalRows c.2.1 (∑ i, normalizedPencilCoefficients c.1 u i • Q i) x

def RegularAt (b : Branch k n R) (Q : Fin k → ComplexRectBlock n n)
    (u : b.Witness) (x : Fin n → ℂ) : Prop :=
  match b with
  | none => Function.Surjective (pencilSquareDerivative (fun i => coordinateStress n (Q i)) x)
  | some c => ((Matrix.of (∑ i, normalizedPencilCoefficients c.1 u i • Q i)).submatrix c.2.1 c.2.2).det ≠ 0

theorem witness_real_dimension (b : Branch k n R) :
    Module.finrank ℝ b.Witness = if b = none then 0 else 2*(k-1) := by
  cases b with
  | none =>
      simp [Witness, finrank_real_of_complex (Fin 0 → ℂ), Module.finrank_pi]
  | some c => simpa only [Witness, Option.some_ne_none, if_false] using
      pencilWitnessCoordinates_real_finrank c.1

theorem row_budget (b : Branch k n R) (hR : k+2*(k-1) ≤ R) :
    k + Module.finrank ℝ b.Witness ≤ b.rows := by
  rw [witness_real_dimension]
  cases b with
  | none => simpa [rows]
  | some c => simpa [rows] using hR

private theorem smooth_selected_coordinate_rows {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (a : Fin R ↪ Fin n) (D : X → ComplexRectBlock n n) (x : X → Fin n → ℂ)
    (hd : ContDiff ℂ ∞ D) (hx : ContDiff ℂ ∞ x) :
    ContDiff ℂ ∞ (fun p => selectedRadicalRows a (D p) (x p)) := by
  apply contDiff_pi.mpr
  intro l
  simp only [selectedRadicalRows_apply]
  exact ContDiff.sum fun i _ => (contDiff_pi.mp (contDiff_pi.mp hd (a l)) i).mul (contDiff_pi.mp hx i)

private theorem smooth_normalized_rows (j : Fin k) (a : Fin R ↪ Fin n) :
    ContDiff ℂ ∞ (fun z : (Fin k → ComplexRectBlock n n) × (PencilWitnessCoordinates j × (Fin n → ℂ)) =>
      selectedRadicalRows a (∑ i, normalizedPencilCoefficients j z.2.1 i • z.1 i) z.2.2) := by
  have hu : ContDiff ℂ ∞ (fun z : (Fin k → ComplexRectBlock n n) ×
      (PencilWitnessCoordinates j × (Fin n → ℂ)) => normalizedPencilCoefficients j z.2.1) :=
    (contDiff_normalizedPencilCoefficients j).comp (contDiff_fst.comp contDiff_snd)
  have hD : ContDiff ℂ ∞ (fun z : (Fin k → ComplexRectBlock n n) ×
      (PencilWitnessCoordinates j × (Fin n → ℂ)) =>
      ∑ i, normalizedPencilCoefficients j z.2.1 i • z.1 i) := by
    apply ContDiff.sum
    intro i _
    exact (contDiff_pi.mp hu i).smul
      ((contDiff_apply ℂ (fun _ : Fin k => ComplexRectBlock n n) i).comp contDiff_fst)
  exact smooth_selected_coordinate_rows a
    (fun z : (Fin k → ComplexRectBlock n n) × (PencilWitnessCoordinates j × (Fin n → ℂ)) =>
      ∑ i, normalizedPencilCoefficients j z.2.1 i • z.1 i) (fun z => z.2.2) hD
    (contDiff_snd.comp contDiff_snd)

/-- Both alternatives are actual polynomial equations in the same pencil,
its normalization coordinates and the newly appended first. -/
theorem contDiff_equation (b : Branch k n R) :
    ContDiff ℂ ∞ (fun z : (Fin k → ComplexRectBlock n n) × (b.Witness × (Fin n → ℂ)) =>
      b.equation z.1 z.2.1 z.2.2) := by
  cases b with
  | none =>
      have hf : ContDiff ℂ ∞ (fun z : (Fin k → ComplexRectBlock n n) × ((Fin 0 → ℂ) × (Fin n → ℂ)) =>
          fun i => coordinateStress n (z.1 i)) := by
        apply contDiff_pi.mpr
        intro i
        exact (contDiff_coordinateStress n).comp
          ((contDiff_apply ℂ (fun _ : Fin k => ComplexRectBlock n n) i).comp contDiff_fst)
      exact contDiff_jointPencilSquares.comp (hf.prodMk (contDiff_snd.comp contDiff_snd))
  | some c =>
      exact smooth_normalized_rows c.1 c.2.1

theorem ownFirst_surjective (b : Branch k n R) (Q : Fin k → ComplexRectBlock n n)
    (u : b.Witness) (x : Fin n → ℂ) (hreg : b.RegularAt Q u x) :
    Function.Surjective (fderiv ℂ (b.equation Q u) x) := by
  cases b with
  | none =>
      change Function.Surjective (fderiv ℂ (pencilSquares (fun i => coordinateStress n (Q i))) x)
      rw [(hasFDerivAt_pencilSquares _ _).fderiv]
      exact hreg
  | some c =>
      change Function.Surjective (fderiv ℂ (selectedRadicalRows c.2.1
        (∑ i, normalizedPencilCoefficients c.1 u i • Q i)) x)
      rw [(selectedRadicalRows c.2.1
        (∑ i, normalizedPencilCoefficients c.1 u i • Q i)).hasFDerivAt.fderiv]
      exact selectedRadicalRows_surjective c.2.1 c.2.2 _ hreg

end Branch

/-- Every actual stalled square tuple belongs to one of the finite
normal charts; the actual pencil rank reserve supplies its minor. -/
theorem zero_has_branch {k n R : ℕ} (Q : Fin k → ComplexRectBlock n n)
    (hs : ∀ i, (Matrix.of (Q i)).IsSymm)
    (hmin : ∀ t : Fin k → ℂ, t ≠ 0 → R ≤ (∑ i, t i • Matrix.of (Q i)).rank)
    (x : Fin n → ℂ) (hz : ∀ i, ComplexPrefix.value (Q i) x = 0) :
    ∃ (b : Branch k n R) (u : b.Witness), b.equation Q u x = 0 ∧ b.RegularAt Q u x := by
  rcases matrixPencil_regular_or_radical_chart Q hs hmin x with h | ⟨j,u,a,c,hp,hzero⟩
  · refine ⟨none,0,?_,h⟩
    funext i
    exact (coordinateStress_square (Q i) x).trans (hz i)
  · exact ⟨some (j,a,c),u,hzero,hp⟩

/-- The revised quarter-root pencil leaves enough room for the full
real projective witness coordinates in the singular branch. -/
theorem quarterRoot_radical_budget (S : ℕ) : S/4 + 2*(S/4-1) ≤ S+3 := by omega

#print axioms zero_has_branch
#print axioms Branch.ownFirst_surjective
#print axioms Branch.row_budget

end CriticalEmbedding.Coefficients.ComplexStall
