import CriticalEmbedding.Coefficients.JointFirstRank
import CriticalEmbedding.Coefficients.QuadraticIncidence
import CriticalEmbedding.Coefficients.Checks.PrincipalPivot
import Mathlib.Data.Sym.Card
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Projectivized symmetric rank witnesses for ordinary squares

A nonzero real symmetric matrix of rank `r` has a principal pivot. In
that ordering its matrix is `[I X]ᵀ A [I X]`, with `A` symmetric and
invertible. Dividing by one nonzero coefficient of `A` removes the
projective scale. The parametrization is polynomial in the remaining
symmetric pivot entries and the `r(n-r)` entries of `X`. The inverse of
the pivot occurs only when finding chart coordinates for a given witness.

The real quadric incidence uses one independent real scalar input per
ordinary slot and charges the complete finite-dimensional witness chart.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients

open Matrix Set MeasureTheory Continuation
open scoped BigOperators ContDiff Classical

abbrev SymmetricPivotCoordinates (r : ℕ) := Sym2 (Fin r) → ℝ

/-- Expand symmetric coordinates in their original ordered matrix. -/
def symPivot {r : ℕ} (v : SymmetricPivotCoordinates r) : Matrix (Fin r) (Fin r) ℝ :=
  fun i j => v (Sym2.mk i j)

theorem symPivot_symm {r : ℕ} (v : SymmetricPivotCoordinates r) :
    (symPivot v).IsSymm := by
  ext i j
  change v (Sym2.mk j i) = v (Sym2.mk i j)
  rw [Sym2.eq_swap (a := j) (b := i)]

/-- Read a symmetric matrix in its independent unordered coordinate slots. -/
def symmetricEntries {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) (hA : A.IsSymm) :
    SymmetricPivotCoordinates r :=
  Sym2.lift ⟨fun i j => A i j, fun i j => hA.apply j i⟩

@[simp] theorem symPivot_symmetricEntries {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ)
    (hA : A.IsSymm) : symPivot (symmetricEntries A hA) = A := rfl

@[simp] theorem symmetricEntries_symPivot {r : ℕ} (v : SymmetricPivotCoordinates r) :
    symmetricEntries (symPivot v) (symPivot_symm v) = v := by
  funext j
  exact Sym2.ind (fun _ _ => rfl) j

theorem symmetricPivotCoordinates_finrank (r : ℕ) :
    Module.finrank ℝ (SymmetricPivotCoordinates r) = (r+1).choose 2 := by
  simp only [SymmetricPivotCoordinates, Module.finrank_pi, Sym2.card, Fintype.card_fin]

private def stressGraphRows {r k : ℕ} (X : RectBlock r k) :
    Matrix (Fin r) (Fin r ⊕ Fin k) ℝ :=
  Matrix.fromCols 1 (Matrix.of X)

private def stressGraph {r k : ℕ} (v : SymmetricPivotCoordinates r) (X : RectBlock r k) :
    Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℝ :=
  (stressGraphRows X).transpose * symPivot v * stressGraphRows X

private theorem stressGraph_symm {r k : ℕ} (v : SymmetricPivotCoordinates r) (X : RectBlock r k) :
    (stressGraph v X).IsSymm := by
  have hs := symPivot_symm v
  change (symPivot v).transpose = symPivot v at hs
  change ((stressGraphRows X).transpose * symPivot v * stressGraphRows X).transpose = _
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hs, stressGraph, Matrix.mul_assoc]

private theorem stressGraph_smul {r k : ℕ} (s : ℝ) (v : SymmetricPivotCoordinates r)
    (X : RectBlock r k) : stressGraph (s • v) X = s • stressGraph v X := by
  have hp : symPivot (s • v) = s • symPivot v := rfl
  simp only [stressGraph, hp, Matrix.mul_smul, Matrix.smul_mul]

/-- Normalizing one symmetric pivot coefficient to one charges one fewer
coordinate than the affine symmetric rank stratum. -/
abbrev StressRankParameters {r : ℕ} (j : Sym2 (Fin r)) (k : ℕ) :=
  ({i : Sym2 (Fin r) // i ≠ j} → ℝ) × RectBlock r k

private def normalizedPivot {r : ℕ} (j : Sym2 (Fin r)) (v : {i // i ≠ j} → ℝ) :
    SymmetricPivotCoordinates r :=
  fun i => if h : i = j then 1 else v ⟨i, h⟩

/-- Coordinates of the normalized witness in the original material frame. -/
def stressRankChart {r n : ℕ} (e : (Fin r ⊕ Fin (n-r)) ≃ Fin n)
    (j : Sym2 (Fin r)) (w : StressRankParameters j (n-r)) : Matrix (Fin n) (Fin n) ℝ :=
  (stressGraph (normalizedPivot j w.1) w.2).submatrix e.symm e.symm

theorem stressRankParameters_finrank {r k : ℕ} (j : Sym2 (Fin r)) :
    Module.finrank ℝ (StressRankParameters j k) = (r+1).choose 2 - 1 + r*k := by
  classical
  have hcard : Fintype.card {i : Sym2 (Fin r) // i ≠ j} =
      (r+1).choose 2 - 1 := by
    rw [Fintype.card_subtype_compl (fun i : Sym2 (Fin r) => i = j), Sym2.card,
      Fintype.card_fin]
    simp
  change Module.finrank ℝ (({i : Sym2 (Fin r) // i ≠ j} → ℝ) × (Fin r → Fin k → ℝ)) = _
  rw [Module.finrank_prod, Module.finrank_pi_fintype (R := ℝ) (M := fun _ : Fin r => Fin k → ℝ)]
  simp [Module.finrank_pi, hcard]

/-- Chart coverage uses the actual maximum principal minor and recovers all
entries of the given symmetric matrix up to one nonzero real scale. -/
theorem exists_stressRankChart {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (hs : P.IsSymm) (hnz : P ≠ 0) :
    ∃ (e : (Fin P.rank ⊕ Fin (n-P.rank)) ≃ Fin n)
      (j : Sym2 (Fin P.rank)) (w : StressRankParameters j (n-P.rank))
      (s : ℝ), s ≠ 0 ∧ stressRankChart e j w = s • P := by
  classical
  obtain ⟨i, hi⟩ := Phase1Check.existsPrincipalPivot P hs
  obtain ⟨e, he⟩ := completeFirstPivot i
  let B := P.submatrix e e
  let A : Matrix (Fin P.rank) (Fin P.rank) ℝ := B.submatrix Sum.inl Sum.inl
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
  let v := symmetricEntries A hAs
  have hv : symPivot v = A := symPivot_symmetricEntries A hAs
  let X := A⁻¹ * Z
  let C := stressGraphRows X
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
  have hB : B = stressGraph v X := by
    have h := reconstructRectangularAtPivot B Function.Embedding.inl Function.Embedding.inl
      hp (P.rank_submatrix_le e e)
    change B = U * (A⁻¹ * R) at h
    rw [hAinv, hU, ← hAC, Matrix.transpose_mul] at h
    change A.transpose = A at hAs
    simpa only [stressGraph, hv, hAs, C] using h
  have hvne : ∃ j, v j ≠ 0 := by
    by_contra! hzero
    have hv0 : symPivot v = 0 := by ext a b; exact hzero _
    have hB0 : B = 0 := by rw [hB]; simp [stressGraph, hv0]
    apply hnz
    ext a b
    have hab := congrFun (congrFun hB0 (e.symm a)) (e.symm b)
    simpa [B] using hab
  obtain ⟨j, hj⟩ := hvne
  let s := (v j)⁻¹
  let c : {i // i ≠ j} → ℝ := fun i => s * v i.val
  have hc : normalizedPivot j c = s • v := by
    funext a
    by_cases ha : a = j
    · subst a
      simp [normalizedPivot, s, hj]
    · simp [normalizedPivot, c, ha, Pi.smul_apply, smul_eq_mul]
  refine ⟨e, j, (c,X), s, inv_ne_zero hj, ?_⟩
  change (stressGraph (normalizedPivot j c) X).submatrix e.symm e.symm = s • P
  rw [hc, stressGraph_smul, ← hB]
  ext a b
  change s * P (e (e.symm a)) (e (e.symm b)) = s * P a b
  rw [e.apply_symm_apply, e.apply_symm_apply]

theorem stressRankChart_symm {n r : ℕ} (e : (Fin r ⊕ Fin (n-r)) ≃ Fin n)
    (j : Sym2 (Fin r)) (w : StressRankParameters j (n-r)) : (stressRankChart e j w).IsSymm := by
  ext a b
  exact (stressGraph_symm (normalizedPivot j w.1) w.2).apply _ _

/-- The graph parameters are polynomial on the entire Euclidean chart,
without choosing a fixed positive lower bound on the material pivot. -/
theorem contDiff_stressRankChart {n r : ℕ} (e : (Fin r ⊕ Fin (n-r)) ≃ Fin n)
    (j : Sym2 (Fin r)) : ContDiff ℝ ∞ (fun w : StressRankParameters j (n-r) =>
      (fun a b => stressRankChart e j w a b : RectBlock n n)) := by
  let W := StressRankParameters j (n-r)
  have hA (a b : Fin r) :
      ContDiff ℝ ∞ (fun w : W => symPivot (normalizedPivot j w.1) a b) := by
    by_cases h : Sym2.mk a b = j
    · simpa only [symPivot, normalizedPivot, dif_pos h] using
        (contDiff_const : ContDiff ℝ ∞ (fun _ : W => (1 : ℝ)))
    · simpa only [symPivot, normalizedPivot, dif_neg h, Function.comp_def] using!
        (contDiff_apply ℝ (fun _ : {i : Sym2 (Fin r) // i ≠ j} => ℝ)
          ⟨Sym2.mk a b,h⟩).comp (contDiff_fst : ContDiff ℝ ∞ (fun w : W => w.1))
  have hC (a : Fin r) (d : Fin r ⊕ Fin (n-r)) :
      ContDiff ℝ ∞ (fun w : W => stressGraphRows w.2 a d) := by
    cases d with
    | inl b => exact contDiff_const
    | inr b =>
      exact (contDiff_apply ℝ (fun _ : Fin (n-r) => ℝ) b).comp
        ((contDiff_apply ℝ (fun _ : Fin r => Fin (n-r) → ℝ) a).comp contDiff_snd)
  apply contDiff_pi.mpr
  intro a
  apply contDiff_pi.mpr
  intro b
  change ContDiff ℝ ∞ (fun w : W => ((stressGraphRows w.2).transpose *
    symPivot (normalizedPivot j w.1) * stressGraphRows w.2) (e.symm a) (e.symm b))
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  apply ContDiff.sum
  intro t _
  exact (ContDiff.sum fun u _ => (hC u (e.symm a)).mul (hA u t)).mul (hC t (e.symm b))

/-- Rebuild a finite-dimensional linear reader from its actual values.
This fixes the normed-space structures before specializing the coordinates. -/
noncomputable def finiteCoordinateLinearMap {K D C : Type*} [NontriviallyNormedField K]
    [CompleteSpace K]
    [NormedAddCommGroup D] [NormedSpace K D] [FiniteDimensional K D]
    [NormedAddCommGroup C] [NormedSpace K C]
    (f : D → C) (ha : ∀ u v, f (u+v) = f u + f v)
    (hs : ∀ (c : K) u, f (c • u) = c • f u) : D →L[K] C :=
  ({toFun := f, map_add' := ha, map_smul' := hs} : D →ₗ[K] C).toContinuousLinearMap

private noncomputable def stressLastSlot (n : ℕ) (D : RectBlock n n) (u : Fin n → ℝ) :
    (Fin n → ℝ) →L[ℝ] ℝ :=
  finiteCoordinateLinearMap (K := ℝ) (fun v => ∑ i, ∑ j, D i j * (u i * v j))
    (by intro v w; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (by
      intro c v
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring)

private noncomputable def stressBothSlots (n : ℕ) (D : RectBlock n n) :
    OrdinaryBilinearForm (Fin n → ℝ) :=
  finiteCoordinateLinearMap (K := ℝ) (stressLastSlot n D)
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
noncomputable def coordinateStress (n : ℕ) : RectBlock n n →L[ℝ] OrdinaryBilinearForm (Fin n → ℝ) :=
  finiteCoordinateLinearMap (K := ℝ)
    (C := (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) (stressBothSlots n)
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

theorem coordinateStress_apply {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    coordinateStress n P u v = ∑ i, ∑ j, P i j * (u i * v j) := rfl

theorem contDiff_coordinateStress (n : ℕ) : ContDiff ℝ ∞ (fun D : RectBlock n n => coordinateStress n D) :=
  (finiteCoordinateLinearMap (K := ℝ) (fun D : RectBlock n n => coordinateStress n D)
    (coordinateStress n).map_add (fun c D => (coordinateStress n).map_smul c D)).contDiff

theorem coordinateStress_injective (n : ℕ) : Function.Injective (coordinateStress n) := by
  intro A B h
  funext i j
  have heq := congrArg (fun Q : OrdinaryBilinearForm (Fin n → ℝ) =>
    Q (Pi.single i 1) (Pi.single j 1)) h
  simpa [coordinateStress_apply, Pi.single_apply] using heq

theorem coordinateStress_symm {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (hs : P.IsSymm)
    (u v : Fin n → ℝ) : coordinateStress n P u v = coordinateStress n P v u := by
  rw [coordinateStress_apply, coordinateStress_apply, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [hs.apply i j]
  ring

section Elimination

variable {p n : ℕ} {X J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [Fintype J]

private theorem chartOrdinaryRankLossNull {r : ℕ}
    (e : (Fin r ⊕ Fin (n-r)) ≃ Fin n) (j : Sym2 (Fin r))
    (O : Set X) (hO : IsOpen O) (jet : (Fin p → ℝ) × X → J → Fin n → ℝ)
    (hjet : ContDiffOn ℝ ∞ jet (univ ×ˢ O))
    (hsub : ∀ t x, x ∈ O → Function.Surjective (fderiv ℝ (fun a => jet (a,x)) t))
    (hdim : Module.finrank ℝ X + ((r+1).choose 2 - 1 + r*(n-r)) < Fintype.card J) :
    volume {t : Fin p → ℝ | ∃ x ∈ O, ∃ w : StressRankParameters j (n-r),
      stressRankChart e j w ≠ 0 ∧
      ∀ i, coordinateStress n (stressRankChart e j w) (jet (t,x) i) (jet (t,x) i) = 0} = 0 := by
  let W := StressRankParameters j (n-r)
  let T := O ×ˢ (univ : Set W)
  let Q (y : X × W) := coordinateStress n (stressRankChart e j y.2)
  let f (z : (Fin p → ℝ) × (X × W)) := jet (z.1,z.2.1)
  let B : Set ((Fin p → ℝ) × (X × W)) :=
    {z | z.2.1 ∈ O ∧ stressRankChart e j z.2.2 ≠ 0 ∧
      ∀ i, Q z.2 (f z i) (f z i) = 0}
  have hQ : ContDiffOn ℝ ∞ Q T :=
    ((contDiff_coordinateStress n).comp
      ((contDiff_stressRankChart e j).comp contDiff_snd)).contDiffOn
  have hread : ContDiffOn ℝ ∞ f (univ ×ˢ T) := by
    apply hjet.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
    exact fun z hz => ⟨mem_univ _, hz.2.1⟩
  have hfee : Module.finrank ℝ (X × W) < Fintype.card J := by
    rwa [Module.finrank_prod, stressRankParameters_finrank]
  have hbad : volume (Prod.fst '' B) = 0 := by
    apply independentOrdinaryQuadrics_projection_null (Pi.basisFun ℝ (Fin n)) Q f T
      (hO.prod isOpen_univ) hQ hread B _ _ hfee
    · intro z hz
      refine ⟨⟨hz.1, mem_univ _⟩, ?_, coordinateStress_symm _ (stressRankChart_symm _ _ _), hz.2.2⟩
      intro hzero
      exact hz.2.1 (coordinateStress_injective n (hzero.trans (map_zero _).symm))
    · intro z hz
      exact hsub z.1 z.2.1 hz.1
  apply measure_mono_null _ hbad
  rintro t ⟨x, hx, w, hw, hall⟩
  exact ⟨(t, x, w), ⟨hx, hw, hall⟩, rfl⟩

/-- The source dimension includes the material host and the exact symmetric
projective rank locus. All ranks up to the cutoff, all principal pivots and
all normalizing entries have been eliminated. The output tests the original
nonzero symmetric matrix, without a witness-space hypothesis. -/
theorem lowRealSymmetricRank_projection_null (R : ℕ)
    (O : Set X) (hO : IsOpen O) (jet : (Fin p → ℝ) × X → J → Fin n → ℝ)
    (hjet : ContDiffOn ℝ ∞ jet (univ ×ˢ O))
    (hsub : ∀ t x, x ∈ O → Function.Surjective (fderiv ℝ (fun a => jet (a,x)) t))
    (hfee : ∀ r ≤ R, Module.finrank ℝ X + ((r+1).choose 2 - 1 + r*(n-r)) < Fintype.card J) :
    volume {t : Fin p → ℝ | ∃ x ∈ O, ∃ P : Matrix (Fin n) (Fin n) ℝ,
      P ≠ 0 ∧ P.IsSymm ∧ P.rank ≤ R ∧
      ∀ i, coordinateStress n P (jet (t,x) i) (jet (t,x) i) = 0} = 0 := by
  let B (r : Fin (R+1)) (e : (Fin r.val ⊕ Fin (n-r.val)) ≃ Fin n)
      (j : Sym2 (Fin r.val)) := {t : Fin p → ℝ | ∃ x ∈ O,
        ∃ w : StressRankParameters j (n-r.val), stressRankChart e j w ≠ 0 ∧
          ∀ i, coordinateStress n (stressRankChart e j w) (jet (t,x) i) (jet (t,x) i) = 0}
  have hbad (r : Fin (R+1)) (e : (Fin r.val ⊕ Fin (n-r.val)) ≃ Fin n) (j : Sym2 (Fin r.val)) :
      volume (B r e j) = 0 := chartOrdinaryRankLossNull e j O hO jet hjet hsub (hfee r (by omega))
  have hunion := measure_iUnion_null fun r => measure_iUnion_null fun e => measure_iUnion_null (hbad r e)
  apply measure_mono_null _ hunion
  rintro t ⟨x,hx,P,hnz,hs,hr,hzero⟩
  obtain ⟨e,j,w,s,hse,hw⟩ := exists_stressRankChart P hs hnz
  let r : Fin (R+1) := ⟨P.rank, by omega⟩
  refine mem_iUnion.mpr ⟨r, mem_iUnion.mpr ⟨e, mem_iUnion.mpr ⟨j, x, hx, w, ?_, ?_⟩⟩⟩
  · rw [hw]
    exact smul_ne_zero hse hnz
  · intro i
    rw [hw]
    simpa only [coordinateStress_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum, mul_assoc, mul_zero] using congrArg (fun q : ℝ => s*q) (hzero i)

/-- The explicit quadratic reserve for a cutoff of twenty-eight percent,
including a full `n`-dimensional material host. -/
theorem realInertiaRankChartBudget {n r q : ℕ} (hn : 1000 ≤ n) (hr : r ≤ 7*n/25)
    (hq : 49*n^2 ≤ 200*q) : n + ((r+1).choose 2 - 1 + r*(n-r)) < q := by
  have hrn : r ≤ n := by omega
  have hr' : 25*r ≤ 7*n := by omega
  have htri : 2*((r+1).choose 2 - 1) ≤ (r+1)*r := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    omega
  have hrect : r*(n-r) + r*r = r*n := by rw [← Nat.mul_add, Nat.sub_add_cancel hrn]
  zify at hn hr' hq htri hrect ⊢
  have hprod := mul_nonneg (show (0 : ℤ) ≤ 7*(n:ℤ) - 25*(r:ℤ) by omega)
    (show (0 : ℤ) ≤ 43*(n:ℤ) - 25*(r:ℤ) by omega)
  have hlarge := mul_nonneg (show (0 : ℤ) ≤ (n:ℤ)-1000 by omega) (Int.natCast_nonneg n)
  nlinarith

/-- The raw real small-rank exclusion at manuscript lines 1261–1273.
Both singular and regular configurations of the ordinary covectors are
covered. The inventory is tested on the actual surviving names. -/
theorem realInertiaOrdinaryRank_projection_null
    (hn : 1000 ≤ n) (hdim : Module.finrank ℝ X = n) (hinv : 49*n^2 ≤ 200*Fintype.card J)
    (O : Set X) (hO : IsOpen O) (jet : (Fin p → ℝ) × X → J → Fin n → ℝ)
    (hjet : ContDiffOn ℝ ∞ jet (univ ×ˢ O))
    (hsub : ∀ t x, x ∈ O → Function.Surjective (fderiv ℝ (fun a => jet (a,x)) t)) :
    volume {t : Fin p → ℝ | ∃ x ∈ O, ∃ P : Matrix (Fin n) (Fin n) ℝ,
      P ≠ 0 ∧ P.IsSymm ∧ P.rank ≤ 7*n/25 ∧
      ∀ i, coordinateStress n P (jet (t,x) i) (jet (t,x) i) = 0} = 0 := by
  apply lowRealSymmetricRank_projection_null _ O hO jet hjet hsub
  intro r hr
  rw [hdim]
  exact realInertiaRankChartBudget hn hr hinv

end Elimination

section ActualFirsts

open Manifold CriticalEmbedding.Incidence
open scoped AtlasParameterInstances

variable {N E H M : Type*} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

private noncomputable def ordinaryColumnsMap (n m : ℕ) :
    RectBlock n m →L[ℝ] (Fin m → Fin n → ℝ) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.pi fun i =>
    (ContinuousLinearMap.proj j : (Fin m → ℝ) →L[ℝ] ℝ).comp (ContinuousLinearMap.proj i)

/-- No input surjectivity premise on this affine material test. The actual
ordinary sublist is read from the original smooth family in a material
chart; the joint parameter supplies each entry independently. -/
theorem affineOrdinaryInertia_projection_null {p n m : ℕ}
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin n) ℝ E) (names : Fin m ↪ N) (c : M)
    (hn : 1000 ≤ n) (hdim : Module.finrank ℝ E = n) (hinv : 49*n^2 ≤ 200*m) :
    volume {t : Fin p → ℝ | ∃ x ∈ (extChartAt I c).target,
      ∃ P : Matrix (Fin n) (Fin n) ℝ, P ≠ 0 ∧ P.IsSymm ∧ P.rank ≤ 7*n/25 ∧
        ∀ i, let α := fun a => affineIndependentFirstMatrix A coords f₀ b names c (t,x) a i
             coordinateStress n P α α = 0} = 0 := by
  let e := extChartAt I c
  let G := affineGlobalChartJets A f₀ e.symm
  let C := ordinaryColumnsMap n m
  let L := independentFirstReadout b names
  let read (z : (Fin p → ℝ) × E) := C (L (G (coords z.1, z.2)))
  have he := isOpen_extChartAt_target (I := I) c
  have hG := contDiffOn_affineGlobalChartJets A f₀ hf e.symm e.target he (contMDiffOn_extChartAt_symm c)
  have hren : ContDiff ℝ ∞ (fun z : (Fin p → ℝ) × E => (coords z.1,z.2)) :=
    (coords.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have hsmooth : ContDiffOn ℝ ∞ read (univ ×ˢ e.target) :=
    C.contDiff.comp_contDiffOn (L.contDiff.comp_contDiffOn
      (hG.comp hren.contDiffOn (fun _ hz => ⟨mem_univ _, hz.2⟩)))
  apply realInertiaOrdinaryRank_projection_null hn hdim (by simpa using hinv) e.target he read hsmooth
  intro t x hx
  have hd : DifferentiableAt ℝ G (coords t,x) := (hG.contDiffAt
    ((isOpen_univ.prod he).mem_nhds (show (coords t,x) ∈ univ ×ˢ e.target from
      ⟨mem_univ _, hx⟩))).differentiableAt (by simp)
  have hfixed : DifferentiableAt ℝ (fun q : FiniteJetParameters A N => (q,x)) (coords t) :=
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) (coords t) x).differentiableAt
  have hs : DifferentiableAt ℝ (fun q : FiniteJetParameters A N => G (q,x)) (coords t) :=
    by
      have hc := hd.hasFDerivAt.comp (coords t)
        (show HasFDerivAt (fun q : FiniteJetParameters A N => (q,x))
          (ContinuousLinearMap.inl ℝ (FiniteJetParameters A N) E) (coords t) from
          hasFDerivAt_prodMk_left (𝕜 := ℝ) (coords t) x)
      simpa only [Function.comp_def] using! hc.differentiableAt
  have hls : DifferentiableAt ℝ (fun q : FiniteJetParameters A N => L (G (q,x))) (coords t) :=
    L.differentiableAt.comp (coords t) hs
  let slice := fun q : FiniteJetParameters A N => L (G (q,x))
  have honto := surjective_fderiv_independentAffineFirsts A f₀ hf b names c (e.symm x)
    (e.map_target hx) (coords t)
  change Function.Surjective (fderiv ℝ (fun q => L (G (q, e (e.symm x)))) (coords t)) at honto
  rw [e.right_inv hx] at honto
  have hchain := (C.hasFDerivAt.comp t
    (hls.hasFDerivAt.comp t coords.toContinuousLinearMap.hasFDerivAt)).fderiv
  change Function.Surjective (fderiv ℝ ((fun a => C a) ∘ (slice ∘ fun q => coords q)) t)
  rw [hchain]
  have hC : Function.Surjective C := fun y => ⟨fun i j => y j i, rfl⟩
  exact hC.comp (honto.comp coords.surjective)

/-- All named deletions of the independent ordinary reserve and the joint
two-batch rank hold simultaneously, in every nonempty open parameter
window. The same material field supplies every retained first; neither
the number of material charts nor that of deletion lists enters the
dimension threshold. -/
theorem electRealInertiaReserve {n : ℕ} {D : Type*} [Countable D]
    (A : FiniteJetAtlas I M) (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin n) ℝ E) (hdim : Module.finrank ℝ E = n)
    (joint : Fin (2*(n/2)) ↪ N) (count : D → ℕ) (live : ∀ d, Fin (count d) ↪ N)
    (hn : 1000 ≤ n) (hinv : ∀ d, 49*n^2 ≤ 200 * count d)
    (U : Set (FiniteJetParameters A N)) (hU : IsOpen U) (hne : U.Nonempty) :
    let coords := globalAtlasCoordinates (N := N) A
    ∃ t, coords t ∈ U ∧
      (∀ x : M, 2*(n/2) ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range fun i =>
        mvfderiv I (affineGlobalField A f₀ (coords t) (joint i)) x)) + Nat.sqrt n) ∧
      ∀ (c : A.centers) (x : E), x ∈ (extChartAt I (c : M)).target →
        ∀ d, ∀ P : Matrix (Fin n) (Fin n) ℝ, P ≠ 0 → P.IsSymm →
          (∀ i, let α := fun a => affineIndependentFirstMatrix A coords f₀ b (live d) c (t,x) a i
                coordinateStress n P α α = 0) → 7*n/25 < P.rank := by
  let coords := globalAtlasCoordinates (N := N) A
  let Bad (c : A.centers) (d : D) := {t | ∃ x ∈ (extChartAt I (c : M)).target,
    ∃ P : Matrix (Fin n) (Fin n) ℝ, P ≠ 0 ∧ P.IsSymm ∧ P.rank ≤ 7*n/25 ∧
      ∀ i, let α := fun a => affineIndependentFirstMatrix A coords f₀ b (live d) c (t,x) a i
           coordinateStress n P α α = 0}
  have hnull (c : A.centers) (d : D) : volume (Bad c d) = 0 :=
    affineOrdinaryInertia_projection_null A coords f₀ hf b (live d) c hn hdim (hinv d)
  have havoid := measure_eq_zero_iff_ae_notMem.mp
    (measure_iUnion_null fun c => measure_iUnion_null (hnull c))
  have hspan := ae_jointInertiaFirstSpan A coords f₀ hf b hdim joint
  have hopen : IsOpen (coords ⁻¹' U) := hU.preimage coords.continuous
  obtain ⟨u, hu⟩ := hne
  have hmem : (coords ⁻¹' U).Nonempty := ⟨coords.symm u, by simpa using hu⟩
  obtain ⟨t, ht, hs, ha⟩ := ((frequently_ae_mem_iff.mpr (hopen.measure_pos volume hmem).ne').and_eventually
    (hspan.and havoid)).exists
  refine ⟨t, ht, hs, ?_⟩
  intro c x hx d P hP hsym hzero
  apply lt_of_not_ge
  intro hr
  exact ha (mem_iUnion.mpr ⟨c, mem_iUnion.mpr ⟨d, x, hx, P, hP, hsym, hr, hzero⟩⟩)

end ActualFirsts

end CriticalEmbedding.Coefficients
