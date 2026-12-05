import CriticalEmbedding.SignedPencils.P04.MarkedPhasePivots
import CriticalEmbedding.SignedPencils.P04.SmoothPhaseGraph

/-! Local Gaussian completion for a family of actual marked phase vectors. -/

namespace CriticalEmbedding.SignedPencils.P04

open Matrix Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise ComplexOrder

variable {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
local notation "V" => ((ι → ℂ) × (ι → ℂ))

theorem marked_transpose_compatible (Z : κ → V)
    (h : ∀ i j, phaseSymplectic (Z i) (Z j) = 0) :
    (markedCovector Z).transpose * markedPosition Z =
      (markedPosition Z).transpose * markedCovector Z := by
  ext i j
  exact (sub_eq_zero.mp (h i j)).symm

/-- Smooth actual marks, vanishing pairwise compatibility near the centre,
and strict positivity of their Hermitian matrix at the centre yield a
single local smooth symmetric graph interpolating every marked column. -/
theorem exists_smooth_marked_phase_hessian (Z : E → κ → V) (x₀ : E)
    (hX : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ (fun t => markedPosition (Z t)) x)
    (hF : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ (fun t => markedCovector (Z t)) x)
    (hi : ∀ᶠ x in 𝓝 x₀, ∀ i j, phaseSymplectic (Z x i) (Z x j) = 0)
    (hp : (markedPhaseGram (Z x₀)).PosDef) :
    ∃ G : E → Matrix ι ι ℂ, ∀ᶠ x in 𝓝 x₀,
      ContDiffAt ℝ ∞ G x ∧ (G x).transpose = G x ∧
      (∀ j, G x *ᵥ (Z x j).1 = (Z x j).2) ∧
      ∀ v : ι → ℝ, v ≠ 0 → 0 < imagGraphValue (G x) v := by
  obtain ⟨V₀,hV⟩ := exists_marked_position_pivot (Z x₀) hp
  obtain ⟨H₀,hH,hr,hp'⟩ := exists_marked_phase_hessian (Z x₀) hp hi.self_of_nhds
  obtain ⟨G,_,hG⟩ := exists_smooth_positive_graph_on_pivot _ _ x₀ V₀ H₀
    hX hF (hi.mono fun x hx => marked_transpose_compatible (Z x) hx) hV hH hr hp'
  refine ⟨G,?_⟩
  filter_upwards [hG] with x hx
  refine ⟨hx.1,hx.2.1,?_,hx.2.2.2⟩
  intro j
  ext i
  exact congrFun (congrFun hx.2.2.1 i) j

#print axioms exists_smooth_marked_phase_hessian

end CriticalEmbedding.SignedPencils.P04
