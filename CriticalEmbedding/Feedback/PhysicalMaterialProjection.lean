import CriticalEmbedding.Coefficients.NativeMaterialHaarJointPrice
import CriticalEmbedding.Feedback.PhysicalFrozenAngularJets
import CriticalEmbedding.Feedback.PhysicalMaterialDepth

/-! Use the original high-order angular and joint receipts. Select the
spatial test set before instantiating the germ implication. Only then
decrease the order and jet width, keeping every coefficient exactly as
specified by the original borrower. -/
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096

noncomputable section

open Set Metric Filter Function MeasureTheory Module Manifold GlobalEmbedding.Paper
open scoped Classical ContDiff Topology NNReal ENNReal Matrix.Norms.Elementwise

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open CriticalEmbedding.Phase1 SignedPencils.P04 Installation Convergence
open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.GaussianPrimary _root_.CriticalEmbedding.Endpoint.SpatialGaussianFamily

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
open _root_.CriticalEmbedding.Endpoint.PhysicalAngles

variable {n : ℕ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M] [CompactSpace M]
  {qFrame : ℕ}
  {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg]
  [FiniteDimensional ℝ Vg]
  {Fₙ : M → CriticalEmbedding.E (criticalDim n)}
  {eₙ : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {scaleₙ : ℝ}



local notation "Model" => CriticalEmbedding.E n
variable {H : Type*} {μ : H → ∀ k, Measure (NativeMarkSource 96 k)}
  {body : H → ∀ k, Set (NativeMarkSource 96 k)} {y : CriticalEmbedding.E n}
  {N : NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ}
  (P : MaterialHaarRoom μ body N y)


namespace MaterialHaarRoom
local notation "Pos" => {s : ℝ // 0 < s}

theorem physical_material_depth {levels : ℕ}
    (q N₀ material degrees : ℕ) (grade degree : Fin levels → ℕ)
    (fit : historyMaterialDepth n q N₀ grade degree ≤ material)
    (w : Pos) (angular spatial : ℝ)
    (frozen : ∀ l ≤ material, P.FrozenAngularJets (degrees+1+l) angular)
    (joint : ∀ Z ⊆ P.window, P.JointCoefficientPrice material w Z spatial)
    (t : Fin levels) (v : Pos) (short : (v:ℝ) ≤ w)
    (Z : Set Model) (sub : Z ⊆ P.window) :
    let sampling := grade t+q+n+1
    let m := max sampling (N₀+3)
    P.FrozenAngularJets sampling angular ∧
    P.JointCoefficientPrice (m+degree t) v Z spatial := by
  intro sampling m
  have rank : m+degree t ≤ material :=
    ((history_material_depth q N₀ material grade degree).mp fit t).1
  have samples : sampling ≤ material := by unfold m at rank; omega
  constructor
  · intro j c hc
    obtain ⟨U,opened,smooth,price⟩ := frozen sampling samples j c hc
    refine ⟨U,opened,smooth,?_⟩
    intro θ a ha
    have read := price θ a ha
    exact ⟨read.1,fun k hk => read.2 k (by omega)⟩
  · dsimp only [JointCoefficientPrice]
    intro j count coefficient same l
    have paid := joint Z sub j count coefficient same l
    refine ⟨paid.1,?_⟩
    intro k hk x hx
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ v.property.le short k) (norm_nonneg _)).trans
      (paid.2 k (hk.trans rank) x hx)

#print axioms physical_material_depth
end MaterialHaarRoom
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
