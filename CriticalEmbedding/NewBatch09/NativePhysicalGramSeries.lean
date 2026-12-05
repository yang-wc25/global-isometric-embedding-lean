import CriticalEmbedding.NewBatch09.FullPhysicalGramSeries
import CriticalEmbedding.Endpoint.ChartBuffer

/-! Actual native corrections produce the full physical Gram-series estimates. -/

noncomputable section
open Filter Set Manifold
open scoped ContDiff Topology

namespace CriticalEmbedding.NewBatch09

variable {n N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "IM" => 𝓘(ℝ, E n)
local notation "IV" => 𝓘(ℝ, E N)

/-- Every native family represents the given global `U` at the same scales
`s, μ`. The material-atlas theorem chooses the receiving chart buffer and
bounds its transition once. Its order `k` estimate uses `(s * μ) * (s⁻¹)^k`.
The output identifies all tensor limits with that one physical sequence. -/
theorem nativeFiniteBlocks_tensorGramSeries (F : M → E N) (hF : ContMDiff IM IV ∞ F)
    (U : ℕ → M → E N) (s : {r : ℝ // 0 < r}) (μ : ℝ) (hμ : 0 ≤ μ)
    (t quota : ℕ → ℝ) (B : ℕ → Finset ℕ) (grade : ℕ → ℕ)
    (hgrade : Tendsto grade atTop atTop) (ht : 0 ≤ t) (hq : Summable quota)
    (hcover : ∀ j, ∃! r, j ∈ B r) (hblock : ∀ r, ∑ j ∈ B r, t j ≤ quota r)
    (hmaterial : ∀ x : M, ∃ material : OpenPartialHomeomorph M (E n),
      material ∈ IsManifold.maximalAtlas IM ∞ M ∧ x ∈ material.source ∧
      ∃ (c : E n) (P O : Set (E n)) (native : ℕ → E n → E N),
        IsOpen P ∧ material x ∈ P ∧ IsOpen O ∧
        MapsTo (fun z => (s : ℝ)⁻¹ • (z-c)) P O ∧
        (∀ j, ContDiffOn ℝ ∞ (native j) O) ∧
        (∀ j, EqOn (U j ∘ material.symm)
          (fun z => ((s : ℝ)*μ) • native j ((s : ℝ)⁻¹ • (z-c))) P) ∧
        (∀ i : ℕ, ∃ C : ℝ, ∀ r, i ≤ grade r → ∀ j ∈ B r, ∀ z ∈ O,
          ‖iteratedFDeriv ℝ i (native j) z‖ ≤ C * t j)) (x : M) :
    ∃ V : Set (E n), IsOpen V ∧ extChartAt IM x x ∈ V ∧ PhysicalGramBuffer F U x V := by
  apply finiteBlocks_tensorGramSeries F hF U t quota B grade hgrade ht hq hcover hblock _ x
  intro y
  obtain ⟨mat, hmat, hy, c, P, O, native, hP, hPy, hO, hscale, hreg, hid, hbound⟩ := hmaterial y
  exact Endpoint.chartJets_of_material_atlas y mat hmat hy U native s μ hμ c hP hPy hO
    hscale hreg hid t ht B grade hbound

end CriticalEmbedding.NewBatch09
