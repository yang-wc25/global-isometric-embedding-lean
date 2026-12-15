import CriticalEmbedding.Convergence.PhysicalPrimaryReweight
import CriticalEmbedding.Feedback.FreshRadialPhysical

/-! Joint gain of the material mean and the full doubled source.
All quantities are evaluated on the same selected occurrence. -/

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped Classical ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Endpoint Installation Correction.Phase1 Correction.IntegerCarriers
open Convergence Convergence.Smoothing Convergence.FreshRegister

variable {n : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M] {Θ J : Type*}
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Site" => MixedPhysicalSite Key L n M
local notation "Weight" => MixedPhysicalWeight Key n M

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 180000

/-- Keep the original chart carrier even if its physical aperture was
deleted.  At α=0 the same two equalities hold by zero mass, not by
identifying a nonempty support with the empty one. -/
theorem selected_primary_positions {base : Site} (Z : Θ → FixedGaussianMaterial base)
    (jac α : ℝ) (intensity : Θ → ℝ) (pick : J → Θ) (weight : J → ℝ) (i : J) :
    let A := Z (pick i)
    let ρ := Real.sqrt (weight i)*Real.sqrt (jac*(α^2*intensity (pick i)))
    let V := freshRadialSelected (freshRadialPhysical Z α) jac α intensity pick weight
    V.realPosition i = ρ • A.onManifold A.nativeReal ∧
      V.imagPosition i = ρ • A.onManifold A.nativeImag := by
  intro A ρ V
  let B := freshRadialPhysical Z α (pick i)
  have live : ρ = 0 ∨ B = A := by
    by_cases hz : α = 0
    · exact Or.inl (by simp [ρ,hz])
    · exact Or.inr (if_neg hz)
  let g := Real.sqrt (weight i)
  let h := Real.sqrt (jac*(α^2*intensity (pick i)))
  change g • (h • B.onManifold B.nativeReal) = ρ • A.onManifold A.nativeReal ∧
    g • (h • B.onManifold B.nativeImag) = ρ • A.onManifold A.nativeImag
  rw [smul_smul,smul_smul,show g*h = ρ by rfl]
  rcases live with hz|same
  · rw [hz]; simp
  · rw [same] <;> exact ⟨rfl,rfl⟩

/-- A genuine physical pair, powered by one intensity for each
angular mark.  No small-mass lower bound and no independent secondary
weight enter the moving-kernel source. -/
theorem selected_primary_joint {base : Site} (Z : Θ → FixedGaussianMaterial base)
    (jac α : ℝ) (intensity : Θ → ℝ) (pick : J → Θ) (weight : J → ℝ) (i : J)
    (hj : 0 ≤ jac) (hi : ∀ θ, 0 ≤ intensity θ) (hw : ∀ l, 0 ≤ weight l)
    {S F : Type*} {q : ℕ} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (site : Site) (U : Weight) (named : ∀ l, U.label l = Finsupp.single (.inl l.val) 1)
    (slot : Fin U.weight.count) («D» : MixedIntegerWord Key L S F n q)
    (dbl : «D».label = Finsupp.single (.inl slot.val) 2)
    (mask : X → ℝ) (inside : tsupport mask ⊆ (site.chart «D».source).target)
    (z : X) (s : S) :
    let θ := pick i
    let B := Z θ
    let V := freshRadialSelected (freshRadialPhysical Z α) jac α intensity pick weight
    let mass := weight i*(jac*(α^2*intensity θ))
    let e := site.chart «D».source
    let W := «D».withFoldedSource j site U U U 0 mask
    let phase := materialIntegerPhase (Finsupp.single (.inl slot.val : Key) 1)
      (site.phase «D».source) (site.wavelength «D».source)
    let symbol := recoveredPair (phase z) (fderiv ℝ B.nativeReal z) (fderiv ℝ B.nativeImag z)
    U.weight.realField slot = V.realPosition i → U.weight.imagField slot = V.imagPosition i →
    e = B.chart →
    V.chartMean e i z = mass • (FixedGaussianMaterial.family Z).chartMean e θ z ∧
      ((W.forcing.1 z s:ℂ)+Complex.I*(W.forcing.2 z s:ℂ))/2 =
      (mass:ℂ)*((mask z:ℂ)*squareStress j symbol s/2) := by
  intro θ B V mass e W phase symbol re im observed
  refine ⟨freshRadialPhysical_chart Z α intensity pick weight hj hi hw e i z,?_⟩
  by_cases dead : mask z = 0
  · simp [W,MixedIntegerWord.withFoldedSource,quarticFoldedSourceRows,dead]
  have target : z ∈ e.target := inside (subset_tsupport mask dead)
  have hz : z ∈ B.chart.target := observed ▸ target
  have smooth : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ (U.weight.imagField slot) := by
    rw [im]; exact V.imagSmooth i
  have atlas : e ∈ maximalAtlas 𝓘(ℝ,X) ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart «D».source) (site.center _) site.scale
  have positions := selected_primary_positions Z jac α intensity pick weight i
  let ρ := Real.sqrt (weight i)*Real.sqrt (jac*(α^2*intensity θ))
  have left : U.weight.realField slot = ρ • B.onManifold B.nativeReal := re.trans positions.1
  have right : U.weight.imagField slot = ρ • B.onManifold B.nativeImag := im.trans positions.2
  refine primary_half_reweight j site U named slot «D» dbl mask inside z s B.nativeReal B.nativeImag
    (B.native_regular.1.differentiable (by simp) z)
    (B.native_regular.2.differentiable (by simp) z)
    smooth (weight i) jac α (intensity θ) (hw i) hj (hi θ) atlas target ?_ ?_
  · filter_upwards [B.real_spec.2.2 z hz] with x hx
    change U.weight.realField slot (e.symm x) = ρ • B.nativeReal x
    rw [left,observed,Pi.smul_apply]
    exact congrArg (fun y : Y ↦ ρ • y) hx
  · filter_upwards [B.imag_spec.2.2 z hz] with x hx
    change U.weight.imagField slot (e.symm x) = ρ • B.nativeImag x
    rw [right,observed,Pi.smul_apply]
    exact congrArg (fun y : Y ↦ ρ • y) hx

#print axioms selected_primary_positions
#print axioms selected_primary_joint
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
