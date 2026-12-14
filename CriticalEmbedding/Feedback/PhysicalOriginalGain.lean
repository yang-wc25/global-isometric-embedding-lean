import CriticalEmbedding.Endpoint.NativeSelectedMeanCoefficients
import CriticalEmbedding.Feedback.PhysicalBroadMark

/-! The sign of the actual Jacobian and mark is read from the unit
coefficient table. No selected intensity, history bound or sample is
used to establish it. -/

noncomputable section
open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical NNReal
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation GaussianPrimary
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace SpatialGaussianFamily
variable {n k : ℕ} {«ι» M I P : Type*} {S : Type} [Fintype «ι»] [Fintype I]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
  {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
  {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}
  {G : SpatialGaussianFamily A I}
local notation "Pos" => {s : ℝ // 0 < s}
local notation "X" => CriticalEmbedding.E n

/-- The two source weights are read at width zero in the originally
chosen unit table. Neither the angular law nor the density is changed. -/
theorem unit_table_mass {a : I} (unit : G.Coefficients a unitIntensity)
    (mass : ℝ) (same : unit.density = fun _ => mass) :
    ∀ x ∈ «D».domain, ∀ θ : Kθ, G.jacobian a x * (G.weights a x θ : ℝ) = mass := by
  intro x hx θ
  simpa only [same,unitIntensity,one_mul] using
    (unit.certified ((0:ℝ),x) (unit.centers x hx) θ).symm

#print axioms unit_table_mass

theorem unit_table_gain {a : I} (unit : G.Coefficients a unitIntensity) (d : Pos)
    (mass : ℝ) (positive : 0 < mass) (constant : unit.density = fun _ => mass)
    (cylinder : unit.buffer = (Prod.snd : ℝ × X → X) ⁻¹' «D».domain)
    (shape : X → Kθ → BroadShape n)
    (original : ∀ x ∈ unit.compactCenters, ∀ θ : Kθ, unit.raw (θ.val,((d:ℝ),x)) =
      broadMark (G.menu a).size d (shape x θ)) :
    ∀ x ∈ «D».domain, ∀ θ : Kθ,
      0 ≤ G.jacobian a x * ((G.menu a).mark θ ((d:ℝ),x)).weight := by
  intro x hx θ
  have live : ((d:ℝ),x) ∈ unit.buffer := by
    rw [cylinder]
    exact hx
  have weight : ((G.menu a).mark θ ((d:ℝ),x)).weight = 1 := by
    rw [← unit.marks _ live θ,original x (unit.contains hx) θ] <;> rfl
  rw [weight,mul_one]
  have massPos : 0 < G.jacobian a x * (G.weights a x θ : ℝ) := by
    rw [unit_table_mass unit mass constant x hx θ]
    exact positive
  exact (pos_of_mul_pos_left massPos (G.weights a x θ).property).le

#print axioms unit_table_gain
end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
