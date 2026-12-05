import CriticalEmbedding.SignedPencils.P04.SymmetricInterpolation
import CriticalEmbedding.SignedPencils.P04.PositiveGraphNeighborhood
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Matrix.Normed

/-! Smooth Gaussian interpolation on one full-rank right-frame pivot. -/

namespace CriticalEmbedding.SignedPencils.P04

open Matrix Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise

variable {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [Fintype κ] [DecidableEq κ]

private theorem smooth_entry {j k : Type*} [Fintype j] [Fintype k]
    {A : E → Matrix j k ℂ} {x : E} (h : ContDiffAt ℝ ∞ A x) (r : j) (s : k) :
    ContDiffAt ℝ ∞ (fun t => A t r s) x :=
  contDiffAt_pi.mp (contDiffAt_pi.mp h r) s

private theorem smooth_matrix_product {i j k : Type*} [Fintype i] [Fintype j] [Fintype k]
    {A : E → Matrix i j ℂ} {B : E → Matrix j k ℂ} {x : E}
    (hA : ContDiffAt ℝ ∞ A x) (hB : ContDiffAt ℝ ∞ B x) :
    ContDiffAt ℝ ∞ (fun t => A t * B t) x := by
  apply contDiffAt_pi.mpr
  intro r
  apply contDiffAt_pi.mpr
  intro s
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun u _ => (smooth_entry hA r u).mul (smooth_entry hB u s)

private theorem smooth_matrix_transpose {i j : Type*} [Fintype i] [Fintype j]
    {A : E → Matrix i j ℂ} {x : E} (hA : ContDiffAt ℝ ∞ A x) :
    ContDiffAt ℝ ∞ (fun t => (A t).transpose) x :=
  contDiffAt_pi.mpr fun r => contDiffAt_pi.mpr fun s => smooth_entry hA s r

private theorem smooth_determinant {A : E → Matrix κ κ ℂ} {x : E}
    (h : ∀ i j, ContDiffAt ℝ ∞ (fun t => A t i j) x) :
    ContDiffAt ℝ ∞ (fun t => (A t).det) x := by
  simp only [Matrix.det_apply']
  fun_prop

private theorem smooth_inverse_entry {A : E → Matrix κ κ ℂ} {x : E}
    (h : ∀ i j, ContDiffAt ℝ ∞ (fun t => A t i j) x) (hn : (A x).det ≠ 0) (i j : κ) :
    ContDiffAt ℝ ∞ (fun t => (A t)⁻¹ i j) x := by
  have hdet := smooth_determinant h
  have hadj : ContDiffAt ℝ ∞ (fun t => (A t).adjugate i j) x := by
    simp only [Matrix.adjugate_apply]
    apply smooth_determinant
    intro r s
    by_cases he : r = j
    · subst r
      simp only [Matrix.updateRow_self]
      fun_prop
    · simp only [Matrix.updateRow_ne he]
      exact h r s
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact (hdet.inv hn).mul hadj

/-- The position and covector tables vary smoothly near the mark. One fixed
left inverse at the mark gives a smooth family of symmetric, positive
interpolating graphs on a common neighborhood. -/
theorem exists_smooth_positive_graph_on_pivot
    (X F : E → Matrix ι κ ℂ) (x₀ : E) (V₀ : Matrix κ ι ℂ) (H₀ : Matrix ι ι ℂ)
    (hX : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ X x) (hF : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ F x)
    (hiso : ∀ᶠ x in 𝓝 x₀, (F x).transpose * X x = (X x).transpose * F x)
    (hV : V₀ * X x₀ = 1) (hH : H₀.transpose = H₀) (hroot : H₀ * X x₀ = F x₀)
    (hpos : ∀ v : ι → ℝ, v ≠ 0 → 0 < imagGraphValue H₀ v) :
    ∃ G : E → Matrix ι ι ℂ, G x₀ = H₀ ∧
      ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ G x ∧ (G x).transpose = G x ∧ G x * X x = F x ∧
        ∀ v : ι → ℝ, v ≠ 0 → 0 < imagGraphValue (G x) v := by
  let M (x : E) := V₀ * X x
  let V (x : E) := (M x)⁻¹ * V₀
  let D (x : E) := F x - H₀ * X x
  let G (x : E) := H₀ + symmetricCorrection (X x) (D x) (V x)
  have hbase : G x₀ = H₀ := by simp [G,D,hroot]
  have hm {x : E} (hs : ContDiffAt ℝ ∞ X x) (r s : κ) :
      ContDiffAt ℝ ∞ (fun t => M t r s) x := by
    have hE := smooth_entry hs
    simp only [M, Matrix.mul_apply]
    fun_prop
  have hand : (M x₀).det ≠ 0 := by simp [M,hV]
  have hnon : ∀ᶠ t in 𝓝 x₀, (M t).det ≠ 0 :=
    (smooth_determinant (hm hX.self_of_nhds)).continuousAt.eventually_ne hand
  have hG : ∀ᶠ t in 𝓝 x₀, ContDiffAt ℝ ∞ G t := by
    filter_upwards [hX, hF, hnon] with t htx htf htn
    have hinv : ContDiffAt ℝ ∞ (fun y => (M y)⁻¹) t :=
      contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => smooth_inverse_entry (hm htx) htn i j
    have hv : ContDiffAt ℝ ∞ V t := smooth_matrix_product hinv contDiffAt_const
    have hd : ContDiffAt ℝ ∞ D t := htf.sub (smooth_matrix_product contDiffAt_const htx)
    have hdv := smooth_matrix_product hd hv
    have hxD := smooth_matrix_product (smooth_matrix_transpose htx) hd
    have hvXD := smooth_matrix_product (smooth_matrix_transpose hv) hxD
    exact contDiffAt_const.add ((hdv.add (smooth_matrix_transpose hdv)).sub
      (smooth_matrix_product hvXD hv))
  have hpos' : ∀ᶠ x in 𝓝 x₀, ∀ v : ι → ℝ, v ≠ 0 → 0 < imagGraphValue (G x) v := by
    have hb : G x₀ ∈ {H : Matrix ι ι ℂ | ∀ v : ι → ℝ, v ≠ 0 → 0 < imagGraphValue H v} := by
      simpa only [hbase, Set.mem_setOf_eq] using hpos
    exact hG.self_of_nhds.continuousAt.tendsto.eventually (isOpen_positive_imaginary_graph.mem_nhds hb)
  refine ⟨G,hbase,?_⟩
  filter_upwards [hG, hpos', hiso, hnon] with x hcx hpx hix hnx
  have hg := corrected_graph_interpolates H₀ (X x) (F x) (V x) hH hix
    (leftInverse_on_pivot (X x) V₀ (isUnit_iff_ne_zero.mpr hnx))
  exact ⟨hcx,hg.1,hg.2.1,hpx⟩

#print axioms exists_smooth_positive_graph_on_pivot

end CriticalEmbedding.SignedPencils.P04
