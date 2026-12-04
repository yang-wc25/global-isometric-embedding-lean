import CriticalEmbedding.Endpoint.PhysicalScaling
import GlobalEmbedding.Offline.BufferedSmoothingJets
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt

/-!
# Physical increments on a preferred chart buffer

In TeX 3664–3669 each derivative order has one fixed chart comparison cost.
Here the transition from the preferred chart to the material chart is the
composition of those actual charts. The cost of every native jet in an
operation is measured against that operation's same `t j`.
-/

open Set Manifold GlobalEmbedding.Offline
open scoped ContDiff Topology

namespace CriticalEmbedding.Endpoint

variable {X V M : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace M] [ChartedSpace X M]

local notation "IM" => 𝓘(ℝ, X)

/-- A buffered material representation of the global increments supplies both
chart hypotheses at one preferred chart. The three windows are the receiving
window `W`, the physical material window `P`, and the native window `O`. -/
theorem chartJets_of_nativeIncrements (x : M) (material : OpenPartialHomeomorph M X)
    (U : ℕ → M → V) (native : ℕ → X → V) (s : {r : ℝ // 0 < r}) (μ : ℝ) (hμ : 0 ≤ μ)
    (c : X) (W P O : Set X) (hW : IsOpen W) (hcenter : extChartAt IM x x ∈ W)
    (hP : IsOpen P) (hO : IsOpen O)
    (hback : MapsTo (extChartAt IM x).symm W material.source)
    (hmap : MapsTo (material ∘ (extChartAt IM x).symm) W P)
    (hscale : MapsTo (fun z ↦ (s : ℝ)⁻¹ • (z - c)) P O)
    (htransition : ContDiffOn ℝ ∞ (material ∘ (extChartAt IM x).symm) W)
    (T : ℕ → ℝ) (hT : ∀ i, 0 ≤ T i)
    (hinner : ∀ i, 1 ≤ i → ∀ y ∈ W, ‖iteratedFDeriv ℝ i (material ∘ (extChartAt IM x).symm) y‖ ≤ T i)
    (hnative : ∀ j, ContDiffOn ℝ ∞ (native j) O)
    (hid : ∀ j, EqOn (U j ∘ material.symm)
      (fun z ↦ ((s : ℝ) * μ) • native j ((s : ℝ)⁻¹ • (z - c))) P)
    (t : ℕ → ℝ) (ht : ∀ j, 0 ≤ t j) (B : ℕ → Finset ℕ) (grade : ℕ → ℕ)
    (hbound : ∀ i : ℕ, ∃ C : ℝ, ∀ r, i ≤ grade r → ∀ j ∈ B r, ∀ z ∈ O,
      ‖iteratedFDeriv ℝ i (native j) z‖ ≤ C * t j) :
    IsOpen W ∧ extChartAt IM x x ∈ W ∧
    (∀ j, ContDiffOn ℝ ∞ (U j ∘ (extChartAt IM x).symm) W) ∧
    (∀ k : ℕ, ∃ C : ℝ, ∀ r, k ≤ grade r → ∀ j ∈ B r, ∀ y ∈ W,
      ‖iteratedFDerivWithin ℝ k (U j ∘ (extChartAt IM x).symm) W y‖ ≤ C * t j) := by
  classical
  let transition := material ∘ (extChartAt IM x).symm
  let physical := fun j (z : X) ↦ ((s : ℝ) * μ) • native j ((s : ℝ)⁻¹ • (z - c))
  have hrep (j : ℕ) : EqOn (U j ∘ (extChartAt IM x).symm) (physical j ∘ transition) W := by
    intro y hy
    exact (congrArg (U j) (material.left_inv (hback hy)).symm).trans (hid j (hmap hy))
  have hscaled : ContDiff ℝ ∞ (fun z : X ↦ (s : ℝ)⁻¹ • (z - c)) :=
    contDiff_const.smul (contDiff_id.sub contDiff_const)
  have hphysical (j : ℕ) : ContDiffOn ℝ ∞ (physical j) P :=
    ((hnative j).comp hscaled.contDiffOn hscale).const_smul ((s : ℝ) * μ)
  refine ⟨hW, hcenter, fun j ↦ ((hphysical j).comp htransition hmap).congr (fun y hy ↦ hrep j hy), ?_⟩
  choose C hC using hbound
  let cost := fun i : ℕ ↦ (((s : ℝ) * μ) * ((s : ℝ)⁻¹)^i) * C i
  intro k
  let largest := (Finset.range (k + 1)).sup' ⟨0, Finset.mem_range_succ_iff.mpr (Nat.zero_le k)⟩ cost
  refine ⟨((k.factorial : ℝ) * largest) * bufferedTransitionPrefix T k ^ k, ?_⟩
  intro r hkr j hj y hy
  have houter (i : ℕ) (hi : i ≤ k) : ‖iteratedFDeriv ℝ i (physical j) (transition y)‖ ≤ largest * t j := by
    have h := physicalIncrement_norm_le s μ hμ c (native j) (physical j) i hO hP
      ((hnative j).of_le (by simp)) hscale (fun _ _ ↦ rfl) (hC i r (hi.trans hkr) j hj) (hmap hy)
    rw [iteratedFDerivWithin_of_isOpen i hP (hmap hy)] at h
    have hle : cost i ≤ largest := Finset.le_sup' cost (Finset.mem_range_succ_iff.mpr hi)
    exact h.trans (by simpa only [cost, mul_assoc] using mul_le_mul_of_nonneg_right hle (ht j))
  rw [iteratedFDerivWithin_congr (hrep j) hy k, iteratedFDerivWithin_of_isOpen k hW hy]
  calc
    _ ≤ (k.factorial : ℝ) * (largest * t j) * bufferedTransitionPrefix T k ^ k :=
      buffered_composition_jet_le T hT hW hP htransition (hphysical j) hmap hy k (largest * t j)
        houter (fun i hi _ ↦ hinner i hi y hy)
    _ = _ := by ac_rfl

end CriticalEmbedding.Endpoint
