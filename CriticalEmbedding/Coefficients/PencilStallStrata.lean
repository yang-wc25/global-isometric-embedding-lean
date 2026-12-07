import CriticalEmbedding.Coefficients.SparseGramIncidence
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.StdBasis

/-!
# The two actual strata of a pencil stall

For a new first x and a pencil Q₁,...,Qₖ, a stall imposes all k
quadrics Qᵢ(x,x)=0. At a regular zero these equations themselves give
k independent normal directions. At every other zero a nonzero
projective pencil member annihilates x as a vector. Its actual invertible
minor gives independent linear radical equations. Normalizing one pencil
coefficient spends exactly k-1 witness coordinates.

The projection lemmas below keep the existing prefix fixed along the
new-first variations. They do not select a pencil using the new first,
or assert the still separate simultaneous-prefix/complex-real-locus
dimension theorem.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients

open Set MeasureTheory Module Matrix Continuation
open scoped BigOperators ContDiff Classical

section Pencil

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

def pencilForm (Q : Fin k → OrdinaryBilinearForm E) (t : Fin k → ℝ) :
    OrdinaryBilinearForm E := ∑ i, t i • Q i

theorem pencilForm_apply (Q : Fin k → OrdinaryBilinearForm E)
    (t : Fin k → ℝ) (x y : E) : pencilForm Q t x y = ∑ i, t i * Q i x y := by
  simp [pencilForm, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]

theorem pencilForm_smul (Q : Fin k → OrdinaryBilinearForm E)
    (s : ℝ) (t : Fin k → ℝ) : pencilForm Q (s • t) = s • pencilForm Q t := by
  simp [pencilForm, Finset.smul_sum, smul_smul]

def pencilSquares (Q : Fin k → OrdinaryBilinearForm E) (x : E) : Fin k → ℝ :=
  fun i => Q i x x

def pencilSquareDerivative (Q : Fin k → OrdinaryBilinearForm E) (x : E) :
    E →L[ℝ] (Fin k → ℝ) := ContinuousLinearMap.pi fun i => Q i x + (Q i).flip x

set_option backward.isDefEq.respectTransparency false in
theorem hasFDerivAt_pencilSquares (Q : Fin k → OrdinaryBilinearForm E) (x : E) :
    HasFDerivAt (pencilSquares Q) (pencilSquareDerivative Q x) x := by
  apply hasFDerivAt_pi.mpr
  intro i
  have hQ : HasFDerivAt (fun y : E => Q i y) (Q i) x := (Q i).hasFDerivAt
  have hid : HasFDerivAt (id : E → E) (ContinuousLinearMap.id ℝ E) x := hasFDerivAt_id x
  simpa only [ContinuousLinearMap.comp_id, id_eq] using! hQ.clm_apply hid

/-- A failure of the true gradient map produces a nonzero coefficient
vector in the pencil whose form annihilates the new first. -/
theorem singular_pencil_has_radical (Q : Fin k → OrdinaryBilinearForm E)
    (hs : ∀ i x y, Q i x y = Q i y x) (x : E)
    (hnot : ¬ Function.Surjective (pencilSquareDerivative Q x)) :
    ∃ t : Fin k → ℝ, t ≠ 0 ∧ pencilForm Q t x = 0 := by
  let L := pencilSquareDerivative Q x
  have hr : LinearMap.range L.toLinearMap < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro h
    exact hnot (LinearMap.range_eq_top.mp h)
  obtain ⟨f, hf, hkill⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hr inferInstance
  let t : Fin k → ℝ := fun i => f (Pi.single i 1)
  have ht : t ≠ 0 := by
    intro h
    apply hf
    apply (Pi.basisFun ℝ (Fin k)).ext
    intro i
    simpa only [t, Pi.basisFun_apply, LinearMap.zero_apply, Pi.zero_apply] using! congrFun h i
  have hsum (y : Fin k → ℝ) : f y = ∑ i, y i * t i := by
    have hy : (∑ i, y i • Pi.single i (1 : ℝ)) = y := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    calc
      f y = f (∑ i, y i • Pi.single i (1 : ℝ)) := congrArg f hy.symm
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
  linarith

/-- The singular branch admits a finite projective menu. The normalizing
coordinate is selected in the coefficient vector, not in the new first. -/
theorem pencil_regular_or_normalized_radical (Q : Fin k → OrdinaryBilinearForm E)
    (hs : ∀ i x y, Q i x y = Q i y x) (x : E) :
    Function.Surjective (pencilSquareDerivative Q x) ∨
      ∃ (j : Fin k) (t : Fin k → ℝ), t j = 1 ∧ pencilForm Q t x = 0 := by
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
      change (t j)⁻¹ • pencilForm Q t x = 0
      rw [hrad, smul_zero]

abbrev PencilWitnessCoordinates (j : Fin k) := {i : Fin k // i ≠ j} → ℝ

def normalizedPencilCoefficients (j : Fin k) (u : PencilWitnessCoordinates j) : Fin k → ℝ :=
  fun i => if h : i = j then 1 else u ⟨i,h⟩

theorem pencilWitnessCoordinates_finrank (j : Fin k) :
    Module.finrank ℝ (PencilWitnessCoordinates j) = k-1 := by
  have hc : Fintype.card {i : Fin k // i ≠ j} = k-1 := by
    rw [Fintype.card_subtype_compl (fun i : Fin k => i = j), Fintype.card_fin]
    simp
  simpa only [PencilWitnessCoordinates, Module.finrank_pi, hc]

theorem normalizedPencilCoefficients_represents (j : Fin k) (t : Fin k → ℝ) (ht : t j = 1) :
    normalizedPencilCoefficients j (fun i => t i) = t := by
  funext i
  by_cases h : i = j
  · subst i
    simp [normalizedPencilCoefficients, ht]
  · simp [normalizedPencilCoefficients, h]

theorem contDiff_normalizedPencilCoefficients (j : Fin k) :
    ContDiff ℝ ∞ (normalizedPencilCoefficients j) := by
  apply contDiff_pi.mpr
  intro i
  by_cases h : i = j
  · simp only [normalizedPencilCoefficients, dif_pos h]
    exact contDiff_const
  · simp only [normalizedPencilCoefficients, dif_neg h]
    exact contDiff_apply ℝ (fun _ : {i : Fin k // i ≠ j} => ℝ) ⟨i,h⟩

end Pencil

section RadicalRows

variable {n r : ℕ}

/-- Actual selected rows of the radical equation D x = 0. -/
def selectedRadicalRows (i : Fin r ↪ Fin n) (D : RectBlock n n) :
    (Fin n → ℝ) →L[ℝ] (Fin r → ℝ) :=
  ContinuousLinearMap.pi fun a => ∑ b, D (i a) b • ContinuousLinearMap.proj b

theorem selectedRadicalRows_apply (i : Fin r ↪ Fin n) (D : RectBlock n n)
    (x : Fin n → ℝ) (a : Fin r) : selectedRadicalRows i D x a = ∑ b, D (i a) b * x b := by
  simp [selectedRadicalRows, ContinuousLinearMap.sum_apply, smul_eq_mul]

/-- An actual nonzero minor supplies the independent radical equations. -/
theorem selectedRadicalRows_surjective (i j : Fin r ↪ Fin n) (D : RectBlock n n)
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
    (z : RectBlock n n × (Fin n → ℝ)) : Fin r → ℝ := selectedRadicalRows i z.1 z.2

theorem contDiff_jointSelectedRadicalRows (i : Fin r ↪ Fin n) :
    ContDiff ℝ ∞ (jointSelectedRadicalRows i) := by
  apply contDiff_pi.mpr
  intro a
  simp only [jointSelectedRadicalRows, selectedRadicalRows_apply]
  apply ContDiff.sum
  intro b _
  fun_prop

theorem jointSelectedRadicalRows_vertical (i : Fin r ↪ Fin n) (D : RectBlock n n)
    (x v : Fin n → ℝ) :
    fderiv ℝ (jointSelectedRadicalRows i) (D,x) (0,v) = selectedRadicalRows i D v := by
  have h := (contDiff_jointSelectedRadicalRows i).differentiable (by simp)
  have hc := ((h (D,x)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) D x)).fderiv
  change fderiv ℝ (selectedRadicalRows i D) x =
    (fderiv ℝ (jointSelectedRadicalRows i) (D,x)).comp
      (ContinuousLinearMap.inr ℝ (RectBlock n n) (Fin n → ℝ)) at hc
  rw [(selectedRadicalRows i D).hasFDerivAt.fderiv] at hc
  exact (DFunLike.congr_fun hc v).symm

end RadicalRows

section MatrixPencilCover

variable {k n R : ℕ}

theorem coordinateStress_radical_iff (D : RectBlock n n) (hs : (Matrix.of D).IsSymm)
    (x : Fin n → ℝ) : coordinateStress n D x = 0 ↔ (Matrix.of D).mulVec x = 0 := by
  have hrow (i : Fin n) : coordinateStress n D x (Pi.single i 1) =
      (Matrix.of D).mulVec x i := by
    change (∑ j, ∑ l, D j l * (x j * (Pi.single i (1 : ℝ) : Fin n → ℝ) l)) = _
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Matrix.mulVec, dotProduct, Matrix.of_apply]
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun a : ℝ => a*x j) (show D j i = D i j from hs.apply i j)
  constructor
  · intro hz
    ext i
    have hh := DFunLike.congr_fun hz (Pi.single i 1)
    simpa only [hrow, ContinuousLinearMap.zero_apply, Pi.zero_apply] using! hh
  · intro hz
    apply ContinuousLinearMap.coe_injective
    have hl : (coordinateStress n D x).toLinearMap = 0 := by
      apply (Pi.basisFun ℝ (Fin n)).ext
      intro i
      simp only [Pi.basisFun_apply, LinearMap.zero_apply]
      exact (hrow i).trans (congrFun hz i)
    exact hl

/-- A failed gradient test for a matrix pencil is covered by a genuine
normalized coefficient chart and an actual nonzero matrix minor. Thus
the lower bound on the pencil rank is attached to the same witness
whose radical contains the new first. -/
theorem matrixPencil_regular_or_radical_chart (Q : Fin k → RectBlock n n)
    (hs : ∀ i, (Matrix.of (Q i)).IsSymm)
    (hmin : ∀ t : Fin k → ℝ, t ≠ 0 → R ≤ (∑ i, t i • Matrix.of (Q i)).rank)
    (x : Fin n → ℝ) :
    Function.Surjective (pencilSquareDerivative (fun i => coordinateStress n (Q i)) x) ∨
      ∃ (j : Fin k) (u : PencilWitnessCoordinates j) (r : ℕ)
        (a b : Fin r ↪ Fin n),
        let t := normalizedPencilCoefficients j u
        let D : RectBlock n n := ∑ i, t i • Q i
        R ≤ r ∧ r ≤ n ∧ (Matrix.of D).rank = r ∧
          ((Matrix.of D).submatrix a b).det ≠ 0 ∧ selectedRadicalRows a D x = 0 := by
  obtain hreg | ⟨j,t,ht,hrad⟩ := pencil_regular_or_normalized_radical
    (fun i => coordinateStress n (Q i)) (fun i => coordinateStress_symm (Q i) (hs i)) x
  · exact Or.inl hreg
  · right
    let u : PencilWitnessCoordinates j := fun i => t i
    have hu : normalizedPencilCoefficients j u = t := normalizedPencilCoefficients_represents j t ht
    let D : RectBlock n n := ∑ i, t i • Q i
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
    obtain ⟨a,b,hp⟩ := existsInvertibleRectangularPivot (Matrix.of D)
    refine ⟨j,u,(Matrix.of D).rank,a,b,?_⟩
    rw [hu]
    refine ⟨hmin t ht0, ?_, rfl, hp, ?_⟩
    · simpa only [Fintype.card_fin] using (Matrix.of D).rank_le_card_height
    · funext l
      have hh := congrFun hzero (a l)
      simpa only [selectedRadicalRows_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
        D, Pi.zero_apply] using! hh

end MatrixPencilCover

section ActualProjection

variable {p n r k : ℕ} {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- The radical branch remains a genuine normal system when the prefix
matrix and new first depend on the same raw parameters. Only the stated
new-first lifts are used; the prefix is fixed in their derivative. -/
theorem pencilRadical_projection_null (i j : Fin r ↪ Fin n)
    (D : (Fin p → ℝ) × X → RectBlock n n) (first : (Fin p → ℝ) × X → Fin n → ℝ)
    (U : Set ((Fin p → ℝ) × X)) (hU : IsOpen U)
    (hD : ContDiffOn ℝ ∞ D U) (hfirst : ContDiffOn ℝ ∞ first U)
    (R : Set ((Fin p → ℝ) × X))
    (hrelevant : ∀ z ∈ R, z ∈ U ∧ ((Matrix.of (D z)).submatrix i j).det ≠ 0 ∧
      selectedRadicalRows i (D z) (first z) = 0)
    (hlift : ∀ z ∈ R, ∀ v : Fin n → ℝ, ∃ t : Fin p → ℝ,
      fderiv ℝ D z (t,0) = 0 ∧ fderiv ℝ first z (t,0) = v)
    (hdim : Module.finrank ℝ X < r) : volume (Prod.fst '' R) = 0 := by
  let F := fun z : (Fin p → ℝ) × X => selectedRadicalRows i (D z) (first z)
  have hF : ContDiffOn ℝ ∞ F U :=
    (contDiff_jointSelectedRadicalRows i).comp_contDiffOn (hD.prodMk hfirst)
  apply GlobalEmbedding.Paper.avoidance_image_null_of_locally_null volume R Prod.fst
  intro z hz
  obtain ⟨hzU, hp, hz0⟩ := hrelevant z hz
  have hd := (hD.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)
  have ha := (hfirst.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)
  have hc := (((contDiff_jointSelectedRadicalRows i).differentiable (by simp)
    (D z, first z)).hasFDerivAt.comp z (hd.hasFDerivAt.prodMk ha.hasFDerivAt)).fderiv
  change fderiv ℝ F z = (fderiv ℝ (jointSelectedRadicalRows i) (D z, first z)).comp
    ((fderiv ℝ D z).prod (fderiv ℝ first z)) at hc
  have hsur : Function.Surjective (fderiv ℝ F z) := by
    intro y
    obtain ⟨v, hv⟩ := selectedRadicalRows_surjective i j (D z) hp y
    obtain ⟨t, htd, hta⟩ := hlift z hz v
    refine ⟨(t,0), ?_⟩
    rw [hc]
    change fderiv ℝ (jointSelectedRadicalRows i) (D z,first z)
      (fderiv ℝ D z (t,0), fderiv ℝ first z (t,0)) = y
    rw [htd, hta, jointSelectedRadicalRows_vertical]
    exact hv
  have hrank : Module.finrank ℝ (LinearMap.range (fderiv ℝ F z).toLinearMap) = r := by
    rw [LinearMap.range_eq_top.mpr hsur, finrank_top, Module.finrank_fin_fun]
  have hbudget : Module.finrank ℝ ((Fin p → ℝ) × X) <
      p + Module.finrank ℝ (LinearMap.range (fderiv ℝ F z).toLinearMap) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, hrank]
    exact Nat.add_lt_add_left hdim p
  obtain ⟨V, hV, hzV, _, hnull⟩ :=
    GlobalEmbedding.Paper.avoidance_euclidean_local_projection_null
      hU hF contDiff_fst.contDiffOn hzU hz0 hbudget
  refine ⟨V, hV, hzV, measure_mono_null ?_ hnull⟩
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨w, ⟨hw.2, (hrelevant w hw.1).2.2⟩, rfl⟩

local instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Module ℝ (Fin k → OrdinaryBilinearForm E) :=
  (inferInstance : NormedSpace ℝ (Fin k → OrdinaryBilinearForm E)).toModule

local instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Module ℝ ((Fin k → OrdinaryBilinearForm E) × E) :=
  (inferInstance : NormedSpace ℝ ((Fin k → OrdinaryBilinearForm E) × E)).toModule

def jointPencilSquares {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : (Fin k → OrdinaryBilinearForm E) × E) : Fin k → ℝ := pencilSquares z.1 z.2

theorem contDiff_jointPencilSquares {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ContDiff ℝ ∞ (jointPencilSquares (k := k) (E := E)) := by
  apply contDiff_pi.mpr
  intro i
  change ContDiff ℝ ∞ (fun z : (Fin k → OrdinaryBilinearForm E) × E => z.1 i z.2 z.2)
  exact (((contDiff_apply ℝ (fun _ : Fin k => OrdinaryBilinearForm E) i).comp
    contDiff_fst).clm_apply contDiff_snd).clm_apply contDiff_snd

theorem jointPencilSquares_vertical {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : Fin k → OrdinaryBilinearForm E) (x v : E) :
    fderiv ℝ (jointPencilSquares (k := k) (E := E)) (Q,x) (0,v) =
      pencilSquareDerivative Q x v := by
  have h := contDiff_jointPencilSquares (k := k) (E := E)
  have hc := ((h.differentiable (by simp) (Q,x)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) Q x)).fderiv
  change fderiv ℝ (pencilSquares Q) x =
    (fderiv ℝ (jointPencilSquares (k := k) (E := E)) (Q,x)).comp
      (ContinuousLinearMap.inr ℝ (Fin k → OrdinaryBilinearForm E) E) at hc
  rw [(hasFDerivAt_pencilSquares Q x).fderiv] at hc
  exact (DFunLike.congr_fun hc v).symm

/-- On the independent-gradient branch the k actual quadrics provide the
normal directions, while all prefix forms are held fixed by the raw lift. -/
theorem pencilRegular_projection_null {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : (Fin p → ℝ) × X → Fin k → OrdinaryBilinearForm E)
    (first : (Fin p → ℝ) × X → E) (U : Set ((Fin p → ℝ) × X)) (hU : IsOpen U)
    (hQ : ContDiffOn ℝ ∞ Q U) (hfirst : ContDiffOn ℝ ∞ first U)
    (R : Set ((Fin p → ℝ) × X))
    (hrelevant : ∀ z ∈ R, z ∈ U ∧ pencilSquares (Q z) (first z) = 0 ∧
      Function.Surjective (pencilSquareDerivative (Q z) (first z)))
    (hlift : ∀ z ∈ R, ∀ v : E, ∃ t : Fin p → ℝ,
      fderiv ℝ Q z (t,0) = 0 ∧ fderiv ℝ first z (t,0) = v)
    (hdim : Module.finrank ℝ X < k) : volume (Prod.fst '' R) = 0 := by
  let F := fun z : (Fin p → ℝ) × X => pencilSquares (Q z) (first z)
  have hF : ContDiffOn ℝ ∞ F U :=
    (contDiff_jointPencilSquares (k := k) (E := E)).comp_contDiffOn (hQ.prodMk hfirst)
  apply GlobalEmbedding.Paper.avoidance_image_null_of_locally_null volume R Prod.fst
  intro z hz
  obtain ⟨hzU, hz0, hreg⟩ := hrelevant z hz
  have hq := (hQ.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)
  have ha := (hfirst.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)
  have hc := (((contDiff_jointPencilSquares (k := k) (E := E)).differentiable (by simp)
    (Q z,first z)).hasFDerivAt.comp (g := jointPencilSquares (k := k) (E := E))
      (f := fun w : (Fin p → ℝ) × X => (Q w,first w)) z
      (hq.hasFDerivAt.prodMk ha.hasFDerivAt)).fderiv
  change fderiv ℝ F z = (fderiv ℝ (jointPencilSquares (k := k) (E := E))
    (Q z, first z)).comp ((fderiv ℝ Q z).prod (fderiv ℝ first z)) at hc
  have hsur : Function.Surjective (fderiv ℝ F z) := by
    intro y
    obtain ⟨v, hv⟩ := hreg y
    obtain ⟨t, htq, hta⟩ := hlift z hz v
    refine ⟨(t,0), ?_⟩
    rw [hc]
    change fderiv ℝ (jointPencilSquares (k := k) (E := E)) (Q z,first z)
      (fderiv ℝ Q z (t,0), fderiv ℝ first z (t,0)) = y
    rw [htq, hta, jointPencilSquares_vertical]
    exact hv
  have hrank : Module.finrank ℝ (LinearMap.range (fderiv ℝ F z).toLinearMap) = k := by
    rw [LinearMap.range_eq_top.mpr hsur, finrank_top, Module.finrank_fin_fun]
  have hbudget : Module.finrank ℝ ((Fin p → ℝ) × X) <
      p + Module.finrank ℝ (LinearMap.range (fderiv ℝ F z).toLinearMap) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, hrank]
    exact Nat.add_lt_add_left hdim p
  obtain ⟨V, hV, hzV, _, hnull⟩ :=
    GlobalEmbedding.Paper.avoidance_euclidean_local_projection_null
      hU hF contDiff_fst.contDiffOn hzU hz0 hbudget
  refine ⟨V, hV, hzV, measure_mono_null ?_ hnull⟩
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨w, ⟨hw.2, (hrelevant w hw.1).2.1⟩, rfl⟩

end ActualProjection

/-- The singular radical loses only the projective pencil coordinates.
This is the exact net fee used before combining successive stalls. -/
theorem singularStall_netFee {S r : ℕ} (hr : S+3 ≤ r) :
    S/2 < r - (S/2-1) := by omega

end CriticalEmbedding.Coefficients
