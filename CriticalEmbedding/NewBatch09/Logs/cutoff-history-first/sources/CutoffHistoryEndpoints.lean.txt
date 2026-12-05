import CriticalEmbedding.Convergence.Smoothing.ChartSmoothing
import CriticalEmbedding.Correction.Phase1.PhysicalDefectBounds
import CriticalEmbedding.Installation.Bridges

/-! One observing cutoff extends the current position, its comparison and
their history displacement to smooth functions on the material domain. -/

noncomputable section
open Set Filter Manifold
open CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Correction.Phase1
open scoped ContDiff Topology

namespace CriticalEmbedding.NewBatch09
set_option autoImplicit false

variable {n p : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
local notation "D" => E n
local notation "V" => E p
local notation "IM" => 𝓘(ℝ, D)

/-- The common cutoff preserves the physical difference everywhere. On
its open plateau both endpoints represent their original chart germs. -/
theorem cutoffCoordinateInput_history_endpoints
    (a : OpenPartialHomeomorph M D) (ha : a ∈ IsManifold.maximalAtlas IM ∞ M)
    (ψ : D → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hsψ : tsupport ψ ⊆ a.target)
    {G : Set D} (hG : IsOpen G) (hone : EqOn ψ (fun _ => 1) G)
    (Fstar Wold SW : M → V)
    (hFstar : ContMDiff IM 𝓘(ℝ,V) ∞ Fstar)
    (hWold : ContMDiff IM 𝓘(ℝ,V) ∞ Wold) (hSW : ContMDiff IM 𝓘(ℝ,V) ∞ SW)
    (μ : ℝ) :
    let F := cutoffCoordinateInput a ψ (Fstar + μ • Wold)
    let Fbar := cutoffCoordinateInput a ψ (Fstar + μ • SW)
    let Werr := cutoffCoordinateInput a ψ (Wold - SW)
    ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ Fbar ∧ ContDiff ℝ ∞ Werr ∧
      F - Fbar = μ • Werr ∧
      (∀ x ∈ G, F =ᶠ[𝓝 x] (Fstar + μ • Wold) ∘ (a.symm : D → M)) ∧
      (∀ x ∈ G, Fbar =ᶠ[𝓝 x] (Fstar + μ • SW) ∘ (a.symm : D → M)) := by
  have hgerm (L : M → V) (x : D) (hx : x ∈ G) :
      cutoffCoordinateInput a ψ L =ᶠ[𝓝 x] L ∘ (a.symm : D → M) := by
    filter_upwards [hG.mem_nhds hx] with y hy
    simp only [cutoffCoordinateInput, hone hy, one_smul, Function.comp_apply]
  refine ⟨cutoffCoordinateInput_contDiff ha hψ hsψ
      (hFstar.add (GlobalEmbedding.Offline.contMDiff_const_rescale Wold hWold μ)),
    cutoffCoordinateInput_contDiff ha hψ hsψ
      (hFstar.add (GlobalEmbedding.Offline.contMDiff_const_rescale SW hSW μ)),
    cutoffCoordinateInput_contDiff ha hψ hsψ (hWold.sub hSW), ?_, hgerm _, hgerm _⟩
  funext y
  have hdiff := congrFun (smoothed_iterate_displacement_difference Fstar Wold SW μ) (a.symm y)
  change (Fstar + μ • Wold) (a.symm y) - (Fstar + μ • SW) (a.symm y) =
    μ • (Wold - SW) (a.symm y) at hdiff
  change ψ y • (Fstar + μ • Wold) (a.symm y) - ψ y • (Fstar + μ • SW) (a.symm y) =
    μ • (ψ y • (Wold - SW) (a.symm y))
  rw [← smul_sub, hdiff]
  exact smul_comm (ψ y) μ _

end CriticalEmbedding.NewBatch09
