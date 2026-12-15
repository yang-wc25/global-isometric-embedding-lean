import CriticalEmbedding.Coefficients.NativeRegisteredAffineSlopes

/-!
# Offset prices in the original physical chart

The slope price may grow with the finite order. Choose the ratio
of the two widths after buying this price, before the installation.
A positive derivative pays once from this ratio. The zeroth derivative
is read directly from the correction source on the same physical map.
-/

noncomputable section

open Set Function Filter Bundle Manifold IsManifold
open GlobalEmbedding.Paper CriticalEmbedding.Phase1
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Endpoint CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Installation
open Installation.NativeAccelerationJets Installation.TerminalMetricBudget Installation.FirstJetClass

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private theorem offset_positive_order {b w P X : ℝ}
    (bw : 0 < b) (ww : 0 < w) (one : 1 ≤ P)
    (hb : b ≤ (1/P)*w) {k : ℕ} (pos : 0 < k) (paid : w^k*X ≤ P) :
    b^k*X ≤ 1 := by
  have hp : 0 < P := zero_lt_one.trans_le one
  have rate : b/w ≤ 1/P := (div_le_iff₀ ww).mpr hb
  have unit : b/w ≤ 1 := rate.trans ((div_le_one hp).mpr one)
  have gain : (b/w)^k ≤ 1/P :=
    (pow_le_pow_of_le_one (div_nonneg bw.le ww.le) unit (show 1 ≤ k from pos)).trans
      ((pow_one _).le.trans rate)
  calc
    b^k*X = (b/w)^k*(w^k*X) := by
      rw [←mul_assoc,div_pow,div_mul_cancel₀ _ (pow_pos ww k).ne']
    _ ≤ (b/w)^k*P :=
      mul_le_mul_of_nonneg_left paid (pow_nonneg (div_nonneg bw.le ww.le) _)
    _ ≤ 1 := (le_div_iff₀ hp).mp gain

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  {idx : Type*} [Fintype idx]
  (atlas : BufferedScalarAtlas idx n M)

local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,Model)
local notation "State" => PhysicalIterationState (n:=n) (M:=M)

/-- A single positive ratio works for the announced finite order, the
same original graph and all offsets in the physical observation set.
The correction source can be at a lower order. Only the stated rows
of the original map are used for the additional derivatives. -/
theorem registered_offset_jet_ratio (m J : ℕ) (L bill guard : ℝ) :
    ∃ ρ > (0:ℝ), ρ ≤ 1 ∧
    ∀ (c : idx → Model) (s : Scale) (hs : (s:ℝ) ≤ 1) (block : ℕ → TransferBlock)
      (g : Reference.Draft.Metric n M) (F : M → Target) (μ a : ℝ),
      ContMDiff IM 𝓘(ℝ,Target) ∞ F → 0 < μ → μ ≤ 1 → 0 < a →
    ∀ (r order : ℕ) (state : State),
      (block r).grade = m → ‖state.low atlas c s‖ ≤ guard →
      PhysicalCorrectionOrderAt atlas c s block g F μ L a guard r order state →
      let w := state.width*state.amplitude^(block r).ε
      0 < w → w ≤ 1 → 2*w ≤ atlas.radius →
      let native := TransferAtlas.ofBufferedScalarAtlas atlas c s hs
      let σ := (s:ℝ)*μ
      let demand := originalTransferDemand g (installedPosition F state.position σ) σ state.amplitude
      let pair := smoothedCorrectionPair (block r).grade w native.part native.chart native.cutoff
        state.position demand
      let Fbar := installedPosition F pair.1 σ
      ∀ i, let K := atlas.observationSet c s i
        let prior := nativePosition (F ∘ ((atlas.chart i).symm : Model → M)) (c i) s
        (∀ l, 0 < l → l ≤ J → ∀ z ∈ K,
          w^l * ‖μ⁻¹ • iteratedFDeriv ℝ (l+2) prior z‖ ≤ bill+2) →
        let e := native.chart i
        let G := ((s:ℝ)⁻¹ • Fbar) ∘ (e.symm : Model → M)
        ∀ O ⊆ K ∩ e.target, ∀ b : Scale, (b:ℝ) ≤ ρ*w →
          ContDiffOn ℝ ∞ G O ∧ (∀ z ∈ O, Injective (fderiv ℝ G z)) ∧
          (∀ z ∈ O, ∀ v : Model, a^2*‖v‖^2 ≤ ‖fderiv ℝ G z v‖^2) ∧
          ∀ l ≤ J, ∀ z ∈ O, (b:ℝ)^l*‖iteratedFDeriv ℝ (l+1) G z‖ ≤ max L 1 := by
  obtain ⟨P,hP,paid,buy⟩ := registered_native_slope_price atlas m J L bill guard
  have one : 1 ≤ P := (le_max_right L 1).trans paid
  refine ⟨1/P,div_pos zero_lt_one hP,(div_le_one hP).mpr one,?_⟩
  intro c s hs block g F μ a smooth hp unit ha r order state grade low source
    w wp wu radius native σ demand pair Fbar i K prior base e G O inside b width
  let fn := nativePosition (Fbar ∘ ((atlas.chart i).symm : Model → M)) (c i) s
  have high : WeightedJetBound J ⟨w,wp⟩ K (fderiv ℝ fn) P :=
    (buy c s hs block g F μ a smooth hp unit r order state grade low source wp wu radius i base).2
  have actual := source.native_source hs
  have lower (z : Model) (hz : z ∈ K) (v : Model) : a*‖v‖ ≤ ‖fderiv ℝ fn z v‖ :=
    (actual.2.2 i z hz).1.2 v
  have scaled : WeightedJetBound J b K (fderiv ℝ fn) (max L 1) := by
    refine ⟨zero_le_one.trans (le_max_right _ _),?_⟩
    intro l hl z hz
    by_cases hzero : l = 0
    · subst l
      rw [pow_zero,one_mul]
      exact ((actual.2.2 i z hz).2.1 0 (Nat.zero_le _)).trans (le_max_left _ _)
    exact (offset_positive_order b.property wp one width (Nat.pos_of_ne_zero hzero)
      (high.2 l hl z hz)).trans
      (le_max_right _ _)
  exact registered_offset_jets atlas c s hs Fbar i a (max L 1) J b actual.1 actual.2.1 ha
    lower scaled O inside b le_rfl

#print axioms registered_offset_jet_ratio

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
