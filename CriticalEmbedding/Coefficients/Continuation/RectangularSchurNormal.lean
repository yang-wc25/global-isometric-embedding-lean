module

public import CriticalEmbedding.Coefficients.Continuation.RectangularPivot
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The actual normal differential on a rectangular pivot chart. The pivot
and the two off-diagonal blocks may vary. The complementary block alone
supplies every normal variation while the other three blocks stay fixed. -/

@[expose] public section

namespace CriticalEmbedding.Coefficients.Continuation

open Matrix Set
open scoped ContDiff

abbrev RectBlock (a b : ℕ) := Fin a → Fin b → ℝ
abbrev RectPivotData (r m n : ℕ) := RectBlock r r × RectBlock r n × RectBlock m r

noncomputable def rectangularCorrection {r m n : ℕ} (a : RectPivotData r m n) : RectBlock m n :=
  (Matrix.of a.2.2) * ((Matrix.of a.1)⁻¹ * Matrix.of a.2.1)

noncomputable def rectangularNormal {r m n : ℕ} (z : RectPivotData r m n × RectBlock m n) :
    RectBlock m n := z.2 - rectangularCorrection z.1

def rectangularPivotOpen (r m n : ℕ) : Set (RectPivotData r m n × RectBlock m n) :=
  {z | (Matrix.of z.1.1).det ≠ 0}

private theorem smoothProduct {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (s : Finset ι) (f : ι → X → ℝ) (U : Set X) (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U) :
    ContDiffOn ℝ ∞ (fun x => ∏ i ∈ s, f i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiffOn_const (c := (1 : ℝ)) : ContDiffOn ℝ ∞ _ U)
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i).mul ih

private theorem smoothPivotDet {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {r : ℕ} (A : X → Matrix (Fin r) (Fin r) ℝ) (U : Set X)
    (h : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) U) :
    ContDiffOn ℝ ∞ (fun x => (A x).det) U := by
  simp_rw [Matrix.det_apply']
  apply ContDiffOn.sum
  intro σ _
  exact contDiffOn_const.mul (smoothProduct Finset.univ (fun i x => A x (σ i) i) U (fun i => h _ _))

theorem isOpen_rectangularPivot (r m n : ℕ) : IsOpen (rectangularPivotOpen r m n) := by
  let f (z : RectPivotData r m n × RectBlock m n) := Matrix.of z.1.1
  have h : ContDiffOn ℝ ∞ (fun z => (f z).det) univ :=
    smoothPivotDet f univ (fun i j => by dsimp [f]; fun_prop)
  exact isOpen_ne_fun (contDiffOn_univ.mp h).continuous continuous_const

set_option backward.isDefEq.respectTransparency false in
theorem contDiffOn_rectangularNormal (r m n : ℕ) :
    ContDiffOn ℝ ∞ (rectangularNormal (r := r) (m := m) (n := n)) (rectangularPivotOpen r m n) := by
  let U := rectangularPivotOpen r m n
  let A (z : RectPivotData r m n × RectBlock m n) := Matrix.of z.1.1
  have ha (i j : Fin r) : ContDiffOn ℝ ∞ (fun z => A z i j) U := by dsimp [A]; fun_prop
  have hd := smoothPivotDet A U ha
  have hi (i j : Fin r) : ContDiffOn ℝ ∞ (fun z => (A z)⁻¹ i j) U := by
    have hadj : ContDiffOn ℝ ∞ (fun z => (A z).adjugate i j) U := by
      simp_rw [Matrix.adjugate_apply]
      apply smoothPivotDet
      intro a b
      by_cases h : a = j
      · subst a
        simpa only [Matrix.updateRow_self] using
          (contDiffOn_const (c := (Pi.single i (1 : ℝ) : Fin r → ℝ) b) : ContDiffOn ℝ ∞ _ U)
      · simpa only [Matrix.updateRow_ne h] using ha a b
    have hinv : ContDiffOn ℝ ∞ (fun z => (A z).det⁻¹) U := by
      simpa only using! ContDiffOn.fun_inv hd (fun z hz => (show (A z).det ≠ 0 from hz))
    apply (hinv.mul hadj).congr
    intro z _
    simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  change ContDiffOn ℝ ∞ (fun z => z.2 i j - ∑ k, z.1.2.2 i k *
    (∑ l, ((A z)⁻¹ k l) * z.1.2.1 l j)) U
  apply ContDiffOn.sub (by fun_prop)
  apply ContDiffOn.sum
  intro k _
  apply ContDiffOn.mul (by fun_prop)
  apply ContDiffOn.sum
  intro l _
  exact (hi k l).mul (by fun_prop)

/-- On the actual open pivot chart the whole normal map is differentiable.
Its action on a direction that fixes the other blocks is exactly the free
block, at every mark, whether or not the normal already vanishes. -/
theorem fderiv_rectangularNormal_vertical {r m n : ℕ} (z : RectPivotData r m n × RectBlock m n)
    (hz : z ∈ rectangularPivotOpen r m n) (v : RectBlock m n) :
    fderiv ℝ rectangularNormal z (0, v) = v := by
  have hj := ((contDiffOn_rectangularNormal r m n).contDiffAt
    ((isOpen_rectangularPivot r m n).mem_nhds hz)).differentiableAt (by simp)
  have ht : HasFDerivAt (fun d : RectBlock m n => d - rectangularCorrection z.1)
      (ContinuousLinearMap.id ℝ (RectBlock m n)) z.2 :=
    (hasFDerivAt_id z.2).sub_const _
  have hc := (hj.hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)).fderiv
  have hf : fderiv ℝ (fun d : RectBlock m n => d - rectangularCorrection z.1) z.2 =
      (fderiv ℝ rectangularNormal z).comp (ContinuousLinearMap.inr ℝ (RectPivotData r m n) (RectBlock m n)) := hc
  rw [ht.fderiv] at hf
  exact (DFunLike.congr_fun hf v).symm

/-- The defining normal equation has exactly m*n independent differentials
on the allowed vertical block and cuts out rank at most the pivot size. -/
theorem rectangularNormalChartSpec {r m n : ℕ} (z : RectPivotData r m n × RectBlock m n)
    (hz : z ∈ rectangularPivotOpen r m n) :
    ((Matrix.fromBlocks (Matrix.of z.1.1) (Matrix.of z.1.2.1) (Matrix.of z.1.2.2) (Matrix.of z.2)).rank ≤ r
      ↔ rectangularNormal z = 0) ∧ Function.Surjective (fderiv ℝ rectangularNormal z) ∧
      Module.finrank ℝ (LinearMap.range (fderiv ℝ rectangularNormal z).toLinearMap) = m*n := by
  have hs : Function.Surjective (fderiv ℝ rectangularNormal z) :=
    fun v => ⟨(0,v), fderiv_rectangularNormal_vertical z hz v⟩
  refine ⟨rectangularRankIffSchurZero _ _ _ _ hz, hs, ?_⟩
  rw [LinearMap.range_eq_top.mpr hs, finrank_top]
  change Module.finrank ℝ (Fin m → Fin n → ℝ) = m * n
  rw [Module.finrank_pi_fintype (R := ℝ) (M := fun _ : Fin m => Fin n → ℝ)]
  simp [Module.finrank_pi]

#print axioms isOpen_rectangularPivot
#print axioms contDiffOn_rectangularNormal
#print axioms fderiv_rectangularNormal_vertical
#print axioms rectangularNormalChartSpec

end CriticalEmbedding.Coefficients.Continuation
