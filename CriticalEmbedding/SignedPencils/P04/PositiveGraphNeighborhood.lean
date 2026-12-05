import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Instances.Matrix

/-! Openness of the strict imaginary-part condition for finite-dimensional
Gaussian graphs. The quantified real vectors have no preferred basis norm. -/

namespace CriticalEmbedding.SignedPencils.P04

open Matrix Set

variable {ι : Type*} [Fintype ι]

def imagGraphValue (H : Matrix ι ι ℂ) (x : ι → ℝ) : ℝ :=
  x ⬝ᵥ ((fun i j => (H i j).im : Matrix ι ι ℝ) *ᵥ x)

theorem imagGraphValue_smul (H : Matrix ι ι ℂ) (c : ℝ) (x : ι → ℝ) :
    imagGraphValue H (c • x) = c^2 * imagGraphValue H x := by
  let A : Matrix ι ι ℝ := fun i j => (H i j).im
  change (c • x) ⬝ᵥ (A *ᵥ (c • x)) = c^2 * (x ⬝ᵥ (A *ᵥ x))
  rw [Matrix.mulVec_smul A c x, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul, pow_two, mul_assoc]

private theorem continuous_imagGraphValue :
    Continuous (fun p : Matrix ι ι ℂ × (ι → ℝ) => imagGraphValue p.1 p.2) := by
  unfold imagGraphValue Matrix.mulVec dotProduct
  fun_prop

theorem isOpen_positive_imaginary_graph :
    IsOpen {H : Matrix ι ι ℂ | ∀ x : ι → ℝ, x ≠ 0 → 0 < imagGraphValue H x} := by
  let U := Metric.sphere (0 : ι → ℝ) 1
  have : CompactSpace U := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : ι → ℝ) 1)
  let C : Set (Matrix ι ι ℂ × U) := {p | imagGraphValue p.1 p.2.val ≤ 0}
  have hfun : Continuous (fun p : Matrix ι ι ℂ × U => imagGraphValue p.1 p.2.val) :=
    continuous_imagGraphValue.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hC : IsClosed C := isClosed_le hfun continuous_const
  have hclosed := isClosedMap_fst_of_compactSpace C hC
  convert hclosed.isOpen_compl using 1
  ext H
  change (∀ x : ι → ℝ, x ≠ 0 → 0 < imagGraphValue H x) ↔ H ∉ Prod.fst '' C
  constructor
  · intro hp he
    obtain ⟨⟨_, x⟩, hx, rfl⟩ := he
    have hunit : ‖x.val‖ = 1 := by simpa only [U, Metric.mem_sphere, dist_zero_right] using x.property
    have hx0 : x.val ≠ 0 := fun hz => by simp [hz] at hunit
    exact (hp _ hx0).not_ge hx
  · intro hn x hx
    let u : ι → ℝ := ‖x‖⁻¹ • x
    have hnorm := norm_pos_iff.mpr hx
    have hu : u ∈ U := by
      simp [U, u, norm_smul, hnorm.ne']
    have hp : 0 < imagGraphValue H u := by
      by_contra! hle
      exact hn ⟨(H, ⟨u, hu⟩), hle, rfl⟩
    rw [show u = ‖x‖⁻¹ • x from rfl, imagGraphValue_smul] at hp
    exact pos_of_mul_pos_right hp (sq_nonneg _)

#print axioms isOpen_positive_imaginary_graph

end CriticalEmbedding.SignedPencils.P04
