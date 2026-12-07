import CriticalEmbedding.Coefficients.SymmetricStressCharts
import CriticalEmbedding.Coefficients.Continuation.RectangularRankIncidence
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Actual normal equations for a sparse isotropic frame

After the sparse witness is restricted to its nondegenerate central block,
the sample is a rectangular matrix. On a rank-c pivot chart the Schur
residual contributes (a-c)(r-c) equations. The Gram matrix of the first c
rows contributes c(c+1)/2 further equations. Their joint differential is
surjective: first change the independent rows using an explicit bilinear
dual frame, then correct the complementary Schur block without changing
those rows. Thus the two costs are paid by one actual normal map.

The final projection theorem permits the central form to vary with the
witness and the material mark. It uses the genuine derivative of the
sample in the raw parameters. All spaces, including a rank-zero pivot,
may be zero dimensional.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients

open Matrix Set MeasureTheory Module Continuation
open scoped BigOperators ContDiff Classical

section BilinearFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℕ}

/-- The independent symmetric coordinates of the actual Gram matrix. -/
def frameGram (Q : OrdinaryBilinearForm E) (hs : ∀ u v, Q u v = Q v u)
    (P : Fin c → E) : SymmetricPivotCoordinates c :=
  Sym2.lift ⟨fun i j => Q (P i) (P j), fun i j => hs _ _⟩

@[simp] theorem frameGram_mk (Q : OrdinaryBilinearForm E)
    (hs : ∀ u v, Q u v = Q v u) (P : Fin c → E) (i j : Fin c) :
    frameGram Q hs P (Sym2.mk i j) = Q (P i) (P j) := rfl

/-- Both entries of the frame vary in the Gram differential. -/
def frameGramDerivative (Q : OrdinaryBilinearForm E) (hs : ∀ u v, Q u v = Q v u)
    (P : Fin c → E) : (Fin c → E) →L[ℝ] SymmetricPivotCoordinates c :=
  ContinuousLinearMap.pi (Sym2.lift ⟨fun i j =>
    (Q (P i)).comp (ContinuousLinearMap.proj j) +
      (Q.flip (P j)).comp (ContinuousLinearMap.proj i), by
        intro i j
        ext H
        change Q (P i) (H j) + Q (H i) (P j) = Q (P j) (H i) + Q (H j) (P i)
        rw [hs (P i) (H j), hs (H i) (P j)]
        exact add_comm _ _⟩)

@[simp] theorem frameGramDerivative_mk (Q : OrdinaryBilinearForm E)
    (hs : ∀ u v, Q u v = Q v u) (P H : Fin c → E) (i j : Fin c) :
    frameGramDerivative Q hs P H (Sym2.mk i j) =
      Q (P i) (H j) + Q (H i) (P j) := rfl

theorem hasFDerivAt_frameGram (Q : OrdinaryBilinearForm E)
    (hs : ∀ u v, Q u v = Q v u) (P : Fin c → E) :
    HasFDerivAt (frameGram Q hs) (frameGramDerivative Q hs P) P := by
  apply hasFDerivAt_pi.mpr
  intro q
  refine Sym2.ind ?_ q
  intro i j
  convert Q.hasFDerivAt_of_bilinear
    (hasFDerivAt_apply i P) (hasFDerivAt_apply j P) using 1 <;> ext H <;> rfl

theorem contDiff_frameGram (Q : OrdinaryBilinearForm E)
    (hs : ∀ u v, Q u v = Q v u) : ContDiff ℝ ∞ (frameGram Q hs (c := c)) := by
  apply contDiff_pi.mpr
  intro q
  refine Sym2.ind ?_ q
  intro i j
  exact (contDiff_const.clm_apply (contDiff_apply ℝ (fun _ : Fin c => E) i)).clm_apply
    (contDiff_apply ℝ (fun _ : Fin c => E) j)

/-- An explicit dual frame supplies every symmetric Gram variation.
No positivity or isotropy is required for this differential calculation. -/
theorem frameGramDerivative_surjective_of_dual (Q : OrdinaryBilinearForm E)
    (hs : ∀ u v, Q u v = Q v u) (P dual : Fin c → E)
    (hdual : ∀ i j, Q (dual i) (P j) = if i = j then 1 else 0) :
    Function.Surjective (frameGramDerivative Q hs P) := by
  intro S
  let H : Fin c → E := fun i => (2 : ℝ)⁻¹ • ∑ j, S (Sym2.mk i j) • dual j
  have hpair (i j : Fin c) : Q (H i) (P j) = (2 : ℝ)⁻¹ * S (Sym2.mk i j) := by
    simp [H, map_sum, map_smul, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, hdual, smul_eq_mul]
  refine ⟨H, funext ?_⟩
  intro q
  refine Sym2.ind ?_ q
  intro i j
  rw [frameGramDerivative_mk, hs (P i) (H j), hpair, hpair,
    Sym2.eq_swap (a := j) (b := i)]
  ring

end BilinearFrame

section FiniteMatrix

variable {I : Type*} [Fintype I] [DecidableEq I] {c : ℕ}

/-- The same coordinate bilinear stress on an arbitrary finite index set,
in particular on the sum of the pivot and complementary column names. -/
def finiteCoordinateStress (D : Matrix I I ℝ) : OrdinaryBilinearForm (I → ℝ) :=
  ∑ i, ∑ j, D i j •
    ((ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ).smulRight
      (ContinuousLinearMap.proj j : (I → ℝ) →L[ℝ] ℝ))

theorem finiteCoordinateStress_apply (D : Matrix I I ℝ) (u v : I → ℝ) :
    finiteCoordinateStress D u v = ∑ i, ∑ j, D i j * (u i * v j) := by
  simp [finiteCoordinateStress, ContinuousLinearMap.sum_apply, Finset.sum_apply,
    smul_eq_mul, mul_assoc]

theorem finiteCoordinateStress_symm (D : Matrix I I ℝ) (hs : D.IsSymm)
    (u v : I → ℝ) : finiteCoordinateStress D u v = finiteCoordinateStress D v u := by
  rw [finiteCoordinateStress_apply, finiteCoordinateStress_apply, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [hs.apply i j]
  ring

theorem finiteCoordinateStress_pairing (D : Matrix I I ℝ)
    (P : Matrix (Fin c) I ℝ) (R : Matrix I (Fin c) ℝ) (i j : Fin c) :
    finiteCoordinateStress D (P i) (fun k => R k j) = (P * D * R) i j := by
  simp only [finiteCoordinateStress_apply, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- The bilinear dual vectors are the columns of a genuine right inverse
of P D. This creates the dual rather than requesting a normal submersion. -/
theorem frameGram_surjective_of_matrix_inverse (D : Matrix I I ℝ) (hs : D.IsSymm)
    (P : Matrix (Fin c) I ℝ) (R : Matrix I (Fin c) ℝ) (hR : P * D * R = 1) :
    Function.Surjective (fderiv ℝ
      (frameGram (finiteCoordinateStress D) (finiteCoordinateStress_symm D hs)) P) := by
  rw [(hasFDerivAt_frameGram _ _ P).fderiv]
  apply frameGramDerivative_surjective_of_dual _ _ P (fun i j => R j i)
  intro i j
  rw [finiteCoordinateStress_symm D hs,
    finiteCoordinateStress_pairing D P R j i, hR, Matrix.one_apply]
  simp only [eq_comm]

end FiniteMatrix

section RankGramNormal

variable {c m k : ℕ}

/-- The independent rows of the rectangular sample, with their actual
pivot and complementary entries. -/
def pivotFrame (z : RectangularData c m k) : Fin c → (Fin c ⊕ Fin k) → ℝ :=
  Matrix.fromCols (Matrix.of z.1.1) (Matrix.of z.1.2.1)

def pivotFrameMap (c m k : ℕ) :
    RectangularData c m k →L[ℝ] (Fin c → (Fin c ⊕ Fin k) → ℝ) :=
  (show RectangularData c m k →ₗ[ℝ] (Fin c → (Fin c ⊕ Fin k) → ℝ) from
    { toFun := pivotFrame
      map_add' := by intros; ext i j; cases j <;> rfl
      map_smul' := by intros; ext i j; cases j <;> rfl }).toContinuousLinearMap

@[simp] theorem pivotFrameMap_apply (z : RectangularData c m k) :
    pivotFrameMap c m k z = pivotFrame z := rfl

def liftPivotFrame (H : Fin c → (Fin c ⊕ Fin k) → ℝ) : RectangularData c m k :=
  ((fun i j => H i (.inl j), fun i j => H i (.inr j), 0), 0)

@[simp] theorem pivotFrameMap_lift (H : Fin c → (Fin c ⊕ Fin k) → ℝ) :
    pivotFrameMap c m k (liftPivotFrame H) = H := by
  ext i j
  cases j <;> rfl

@[simp] theorem pivotFrameMap_vertical (V : RectBlock m k) :
    pivotFrameMap c m k (0, V) = 0 := by
  ext i j
  cases j <;> rfl

/-- The actual pivot inverse, extended by zero, is a right inverse of
the independent rows. It is valid also for a zero-size pivot. -/
theorem pivotFrame_rightInverse (z : RectangularData c m k)
    (hz : z ∈ rectangularPivotOpen c m k) :
    Matrix.of (pivotFrame z) * Matrix.fromRows (Matrix.of z.1.1)⁻¹
      (0 : Matrix (Fin k) (Fin c) ℝ) = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  change (∑ t : Fin c, z.1.1 i t * (Matrix.of z.1.1)⁻¹ t j) +
    (∑ t : Fin k, z.1.2.1 i t * 0) = (1 : Matrix (Fin c) (Fin c) ℝ) i j
  simp only [mul_zero, Finset.sum_const_zero, add_zero]
  exact congrFun (congrFun (Matrix.mul_nonsing_inv (Matrix.of z.1.1)
    (isUnit_iff_ne_zero.mpr hz)) i) j

theorem pivotFrame_stressRightInverse (z : RectangularData c m k)
    (hz : z ∈ rectangularPivotOpen c m k)
    (D : Matrix (Fin c ⊕ Fin k) (Fin c ⊕ Fin k) ℝ) (hD : D.det ≠ 0) :
    ∃ R : Matrix (Fin c ⊕ Fin k) (Fin c) ℝ, Matrix.of (pivotFrame z) * D * R = 1 := by
  refine ⟨D⁻¹ * Matrix.fromRows (Matrix.of z.1.1)⁻¹
    (0 : Matrix (Fin k) (Fin c) ℝ), ?_⟩
  rw [Matrix.mul_assoc,
    Matrix.mul_nonsing_inv_cancel_left D _ (isUnit_iff_ne_zero.mpr hD)]
  exact pivotFrame_rightInverse z hz

/-- One joint normal map for rank loss and isotropy. -/
def rankGramNormal (D : Matrix (Fin c ⊕ Fin k) (Fin c ⊕ Fin k) ℝ) (hs : D.IsSymm)
    (z : RectangularData c m k) : RectBlock m k × SymmetricPivotCoordinates c :=
  (rectangularNormal z,
    frameGram (finiteCoordinateStress D) (finiteCoordinateStress_symm D hs) (pivotFrame z))

theorem contDiffOn_rankGramNormal
    (D : Matrix (Fin c ⊕ Fin k) (Fin c ⊕ Fin k) ℝ) (hs : D.IsSymm) :
    ContDiffOn ℝ ∞ (rankGramNormal (m := m) D hs) (rectangularPivotOpen c m k) :=
  (contDiffOn_rectangularNormal c m k).prodMk
    (((contDiff_frameGram _ _).comp (pivotFrameMap c m k).contDiff).contDiffOn)

/-- The complementary block corrects the Schur variation after the top
rows have supplied the prescribed symmetric Gram variation. Neither
component is assumed surjective in the input. -/
theorem rankGramNormal_surjective_fderiv
    (D : Matrix (Fin c ⊕ Fin k) (Fin c ⊕ Fin k) ℝ) (hs : D.IsSymm) (hD : D.det ≠ 0)
    (z : RectangularData c m k) (hz : z ∈ rectangularPivotOpen c m k) :
    Function.Surjective (fderiv ℝ (rankGramNormal (m := m) D hs) z) := by
  let Q := finiteCoordinateStress D
  let hQ := finiteCoordinateStress_symm D hs
  let G := frameGramDerivative Q hQ (pivotFrame z)
  let L := fderiv ℝ (rectangularNormal (r := c) (m := m) (n := k)) z
  have hN := ((contDiffOn_rectangularNormal c m k).contDiffAt
    ((isOpen_rectangularPivot c m k).mem_nhds hz)).differentiableAt (by simp)
  have hder : HasFDerivAt (rankGramNormal (m := m) D hs)
      (L.prod (G.comp (pivotFrameMap c m k))) z :=
    hN.hasFDerivAt.prodMk ((hasFDerivAt_frameGram Q hQ (pivotFrame z)).comp z
      (pivotFrameMap c m k).hasFDerivAt)
  obtain ⟨R, hR⟩ := pivotFrame_stressRightInverse z hz D hD
  have hG : Function.Surjective G := by
    apply frameGramDerivative_surjective_of_dual Q hQ (pivotFrame z) (fun i j => R j i)
    intro i j
    change finiteCoordinateStress D (fun k => R k i) (pivotFrame z j) = _
    calc
      _ = finiteCoordinateStress D (pivotFrame z j) (fun k => R k i) := finiteCoordinateStress_symm D hs _ _
      _ = (Matrix.of (pivotFrame z) * D * R) j i := finiteCoordinateStress_pairing D _ R j i
      _ = (1 : Matrix (Fin c) (Fin c) ℝ) j i := congrFun (congrFun hR j) i
      _ = _ := by simp only [Matrix.one_apply,eq_comm]
  rintro ⟨W, S⟩
  obtain ⟨H, hH⟩ := hG S
  let u : RectangularData c m k := liftPivotFrame H
  refine ⟨u + (0, W - L u), ?_⟩
  rw [hder.fderiv]
  apply Prod.ext
  · change L (u + (0, W - L u)) = W
    rw [map_add]
    change L u + fderiv ℝ rectangularNormal z (0, W - L u) = W
    rw [fderiv_rectangularNormal_vertical z hz]
    abel
  · change G (pivotFrameMap c m k (u + (0, W - L u))) = S
    rw [map_add, pivotFrameMap_vertical, add_zero]
    exact (congrArg G (pivotFrameMap_lift H)).trans hH

/-- The derivative rank is the sum of the two manuscript costs. -/
theorem rankGramNormal_finrank
    (D : Matrix (Fin c ⊕ Fin k) (Fin c ⊕ Fin k) ℝ) (hs : D.IsSymm) (hD : D.det ≠ 0)
    (z : RectangularData c m k) (hz : z ∈ rectangularPivotOpen c m k) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ (rankGramNormal (m := m) D hs) z).toLinearMap) =
      m*k + (c+1).choose 2 := by
  rw [LinearMap.range_eq_top.mpr (rankGramNormal_surjective_fderiv D hs hD z hz),
    finrank_top, Module.finrank_prod, symmetricPivotCoordinates_finrank]
  congr 1
  simp [RectBlock, Module.finrank_pi_fintype, Module.finrank_pi]

/-- Every genuine rank-c isotropic sample is in this zero set. The lemma
only uses the top-left entries of its Gram matrix, so it does not request
a coordinate representation of the dependent rows. -/
theorem rankGramNormal_zero_of_isotropic
    (D : Matrix (Fin c ⊕ Fin k) (Fin c ⊕ Fin k) ℝ) (hs : D.IsSymm)
    (z : RectangularData c m k) (hz : z ∈ rectangularPivotOpen c m k)
    (hr : (Matrix.fromBlocks (Matrix.of z.1.1) (Matrix.of z.1.2.1)
      (Matrix.of z.1.2.2) (Matrix.of z.2)).rank ≤ c)
    (hzero : let P : Matrix (Fin c ⊕ Fin m) (Fin c ⊕ Fin k) ℝ :=
        Matrix.fromBlocks (Matrix.of z.1.1) (Matrix.of z.1.2.1) (Matrix.of z.1.2.2) (Matrix.of z.2)
      P * D * P.transpose = 0) : rankGramNormal (m := m) D hs z = 0 := by
  apply Prod.ext
  · exact ((rectangularNormalChartSpec z hz).1).mp hr
  · funext q
    refine Sym2.ind ?_ q
    intro i j
    change finiteCoordinateStress D (pivotFrame z i) (pivotFrame z j) = 0
    let P : Matrix (Fin c ⊕ Fin m) (Fin c ⊕ Fin k) ℝ := Matrix.fromBlocks (Matrix.of z.1.1) (Matrix.of z.1.2.1)
      (Matrix.of z.1.2.2) (Matrix.of z.2)
    have hp := congrFun (congrFun hzero (Sum.inl i)) (Sum.inl j)
    have heq : finiteCoordinateStress D (pivotFrame z i) (pivotFrame z j) =
        (P * D * P.transpose) (.inl i) (.inl j) := by
      simp only [finiteCoordinateStress_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro a _
      change D a b * (P (.inl i) a * P (.inl j) b) =
        (P (.inl i) a * D a b) * P (.inl j) b
      ring
    exact heq.trans hp

end RankGramNormal

section MarkedProjection

variable {p c m k : ℕ} {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- Smoothness of the actual joint normal map with a moving symmetric
central form. The symmetry proofs disappear on each unordered entry. -/
theorem contDiffOn_markedRankGramNormal
    (D : X → Matrix (Fin c ⊕ Fin k) (Fin c ⊕ Fin k) ℝ) (hs : ∀ x, (D x).IsSymm)
    (read : (Fin p → ℝ) × X → RectangularData c m k)
    (U : Set ((Fin p → ℝ) × X))
    (hD : ContDiffOn ℝ ∞ (fun z : (Fin p → ℝ) × X => fun i j => D z.2 i j) U)
    (hread : ContDiffOn ℝ ∞ read U)
    (hpiv : ∀ z ∈ U, read z ∈ rectangularPivotOpen c m k) :
    ContDiffOn ℝ ∞ (fun z => rankGramNormal (m := m) (D z.2) (hs z.2) (read z)) U := by
  apply ContDiffOn.prodMk ((contDiffOn_rectangularNormal c m k).comp hread hpiv)
  have htop := (pivotFrameMap c m k).contDiff.comp_contDiffOn hread
  apply contDiffOn_pi.mpr
  intro q
  refine Sym2.ind ?_ q
  intro i j
  change ContDiffOn ℝ ∞ (fun z =>
    finiteCoordinateStress (D z.2) (pivotFrame (read z) i) (pivotFrame (read z) j)) U
  simp only [finiteCoordinateStress_apply]
  apply ContDiffOn.sum
  intro a _
  apply ContDiffOn.sum
  intro b _
  exact (contDiffOn_pi.mp (contDiffOn_pi.mp hD a) b).mul
    ((contDiffOn_pi.mp (contDiffOn_pi.mp htop i) a).mul
      (contDiffOn_pi.mp (contDiffOn_pi.mp htop j) b))

/-- Sparse Gram incidence on a real rank pivot chart has the full
(a-c)(r-c)+c(c+1)/2 cost in parameter elimination. The central form is
the same form at every raw variation; it may vary freely with the marked
witness. There is no dimension premise for a fabricated normal map. -/
theorem sparseGramPivot_projection_null
    (D : X → Matrix (Fin c ⊕ Fin k) (Fin c ⊕ Fin k) ℝ) (hs : ∀ x, (D x).IsSymm)
    (read : (Fin p → ℝ) × X → RectangularData c m k)
    (U : Set ((Fin p → ℝ) × X)) (hU : IsOpen U)
    (hD : ContDiffOn ℝ ∞ (fun z : (Fin p → ℝ) × X => fun i j => D z.2 i j) U)
    (hread : ContDiffOn ℝ ∞ read U)
    (hpiv : ∀ z ∈ U, read z ∈ rectangularPivotOpen c m k)
    (R : Set ((Fin p → ℝ) × X))
    (hrelevant : ∀ z ∈ R, z ∈ U ∧ (D z.2).det ≠ 0 ∧
      rankGramNormal (m := m) (D z.2) (hs z.2) (read z) = 0)
    (hsub : ∀ z ∈ R, Function.Surjective (fderiv ℝ (fun t => read (t,z.2)) z.1))
    (hdim : Module.finrank ℝ X < m*k + (c+1).choose 2) :
    volume (Prod.fst '' R) = 0 := by
  let F := fun z : (Fin p → ℝ) × X => rankGramNormal (m := m) (D z.2) (hs z.2) (read z)
  have hF : ContDiffOn ℝ ∞ F U := contDiffOn_markedRankGramNormal D hs read U hD hread hpiv
  apply GlobalEmbedding.Paper.avoidance_image_null_of_locally_null volume R Prod.fst
  intro z hz
  obtain ⟨hzU, hzD, hz0⟩ := hrelevant z hz
  have hf := (hF.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)
  have hr := (hread.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)
  have ht : HasFDerivAt (fun t : Fin p → ℝ => (t,z.2))
      (ContinuousLinearMap.inl ℝ (Fin p → ℝ) X) z.1 :=
    hasFDerivAt_prodMk_left z.1 z.2
  let N := rankGramNormal (m := m) (D z.2) (hs z.2)
  have hn := ((contDiffOn_rankGramNormal (D z.2) (hs z.2)).contDiffAt
    ((isOpen_rectangularPivot c m k).mem_nhds (hpiv z hzU))).differentiableAt (by simp)
  have hrSlice : DifferentiableAt ℝ (fun t : Fin p → ℝ => read (t,z.2)) z.1 :=
    hr.comp z.1 ht.differentiableAt
  have hslice : fderiv ℝ (fun t => F (t,z.2)) z.1 =
      (fderiv ℝ N (read z)).comp (fderiv ℝ (fun t => read (t,z.2)) z.1) := by
    simpa only [F,N,Function.comp_def] using (hn.hasFDerivAt.comp z.1 hrSlice.hasFDerivAt).fderiv
  have hsliceonto : Function.Surjective (fderiv ℝ (fun t => F (t,z.2)) z.1) := by
    rw [hslice]
    exact (rankGramNormal_surjective_fderiv (D z.2) (hs z.2) hzD (read z)
      (hpiv z hzU)).comp (hsub z hz)
  have hfull : Function.Surjective (fderiv ℝ F z) := by
    intro y
    obtain ⟨v, hv⟩ := hsliceonto y
    refine ⟨(v,0), ?_⟩
    have hh := (hf.hasFDerivAt.comp z.1 ht).fderiv
    exact (DFunLike.congr_fun hh v).symm.trans hv
  have hrank : Module.finrank ℝ (LinearMap.range (fderiv ℝ F z).toLinearMap) =
      m*k + (c+1).choose 2 := by
    rw [LinearMap.range_eq_top.mpr hfull, finrank_top, Module.finrank_prod,
      symmetricPivotCoordinates_finrank]
    congr 1
    simp [RectBlock, Module.finrank_pi_fintype, Module.finrank_pi]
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

end MarkedProjection

end CriticalEmbedding.Coefficients
