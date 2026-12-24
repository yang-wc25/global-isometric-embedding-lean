import CriticalEmbedding.Feedback.Neon2TwoPartitionCarrierRates
import CriticalEmbedding.Feedback.Neon2TwoPartitionVisibility

/-!
# Zero-Blocker Four-Stage Carrier Dispatch, Palette Transfer & Enlarged Support Membership (`Neon2TwoPartitionSupportMembership`)

Cleanly factored zero-blocker module depending ONLY on verified `Neon2TwoPartitionCarrierRates` and
`Neon2TwoPartitionVisibility`:
1. `Neon2TwoPartitionCarrierIntegration.{twoPartition_all_four_stages_carrier_sources,
   twoPartition_four_stage_driven_oracles}`
2. `Neon2TwoPartitionSubBallBridge.{fourierCellPrimaryPalette_subset_of_body_subset,
   fourierCellPrimaryPalette_subset_of_same_count_body_subset,
   twoPartition_carrier_transfer_to_subpalettes,
   twoPartition_enlarged_support_membership,
   twoPartition_enlarged_support_membership_of_span_entry}`
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096

open Set Function Filter Manifold Bundle Topology MeasureTheory Metric Matrix Module
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2TwoPartitionCarrierIntegration

open CriticalEmbedding.Phase1
open CriticalEmbedding.Reference
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch09
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.Stress CriticalEmbedding.Coefficients.NativeStress
open CriticalEmbedding.Coefficients.FlagStarRows CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SprayComparison
open CriticalEmbedding.Coefficients.FlagStarRows.SmallEndpoint
open CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
open CriticalEmbedding.Coefficients.FlagStarRows.GlobalPolynomialEndpoint
open CriticalEmbedding.Coefficients.FlagStarRows.GlobalPolynomialEndpoint.UniformEndpoint
open CriticalEmbedding.Coefficients.AngularPolynomial
open CriticalEmbedding.Coefficients.FlagStarRows.HeldHomotopy
open CriticalEmbedding.Coefficients.FlagStarRows.KernelTransport
open CriticalEmbedding.Coefficients.FlagStarRows.FrozenNormal
open CriticalEmbedding.Coefficients.FlagStarRows.ProbeRetraction
open CriticalEmbedding.Coefficients.FlagStarRows.EnlargedEndpoint
open CriticalEmbedding.Coefficients.FlagStarRows.PolynomialEndpoint
open CriticalEmbedding.Incidence CriticalEmbedding.Incidence.OldRows CriticalEmbedding.Incidence.OldClassification
open CriticalEmbedding.Incidence.MasterGroup CriticalEmbedding.Incidence.PhysicalRegister
open CriticalEmbedding.Incidence.FundedInventory CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.Incidence.FundedBaseline CriticalEmbedding.Incidence.BaselineBlocks
open CriticalEmbedding.Incidence.SharpBaseline CriticalEmbedding.Incidence.DetectorElection
open CriticalEmbedding.Incidence.ActualCopies
open CriticalEmbedding.Coefficients.DenseFundedCharacters CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.Coefficients.FundedInertia CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Installation CriticalEmbedding.Installation.ElectedHarmonics
open CriticalEmbedding.Installation.MasterSeparationWindow
open CriticalEmbedding.Installation.TerminalMetricBudget CriticalEmbedding.Installation.FiniteInstallationFamily
open CriticalEmbedding.Installation.PulseStageMetricBudget CriticalEmbedding.Installation.TerminalShapeBudget
open scoped AtlasParameterInstances

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

section FourStageCarrierDispatch

/-- **Simultaneous Four-Stage Carrier Corollary**:
Given a coarse Band-0 carrier oracle (`exp₀` at arbitrary high order `J₀`, e.g. `max order_t (J₂ + 3 + depth)`)
and a uniform fine carrier oracle (`exp₀ + 2 * β` at order `J₁`, covering ALL words in `pal₀ ∪ pal₁`
including pure-left words in Stage 2!), simultaneously supplies `MaterialGridCarrierSource` for ALL FOUR
two-scale quartic stages:
- Stage `0` (`selectedReturnWordSet pal₀ 2 mask f₀`) at **`exp₀`**,
- Stage `1` (`selectedReturnWordSet pal₀ 3 mask f₁`) at **`exp₀`**,
- Cross-stage `R` (`selectedReturnWordSet (pal₀ ∪ pal₁) 3 mask fR`) at **`exp₀ + 2 * β`**,
- Stage `2` `U_4` (`selectedReturnWordSet (pal₀ ∪ pal₁) 4 mask f₂`) at **`exp₀ + 2 * β`**!
Polymorphic in `pal₀, pal₁` so it supports both standard `nativeGridPaletteWindow` and enlarged 1-hop / 2-hop palettes. -/
theorem twoPartition_all_four_stages_carrier_sources
    {n q : ℕ} {L M : Type*} {S : Type} {BIdx F₁ : Type*}
    [Fintype L] [DecidableEq L] [Fintype BIdx] [DecidableEq BIdx]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    (installed : MixedPhysicalSite (ℕ ⊕ ℕ) L n M)
    (j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (dual : Basis BIdx ℝ (StrongDual ℝ (E n))) (basis : Basis BIdx ℝ F₁)
    (rates₀ rates₁ : MixedInverseRates) (budget₀ budget₁ : MaterialGridKernelCosts) (J₀ J₁ : ℕ)
    (o : L) (center : E n) (rad exp₀ β Δ₀ Δ₁ : ℝ)
    (pal₀ pal₁ : Finset (ℕ ⊕ ℕ)) (mask : Set (E n))
    (oracleCoarse : ∀ (m : (ℕ ⊕ ℕ) →₀ ℤ), m.support ⊆ pal₀ →
      (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) installed j₀ dual basis rates₀ budget₀ J₀ o m center rad exp₀ Δ₀))
    (oracleFine : ∀ (m : (ℕ ⊕ ℕ) →₀ ℤ), m.support ⊆ pal₀ ∪ pal₁ →
      (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) installed j₀ dual basis rates₁ budget₁ J₁ o m center rad (exp₀ + 2 * β) Δ₁))
    (f₀ f₁ fR f₂ : E n → E n → E n → ((ℕ ⊕ ℕ) →₀ ℤ) →₀ ℂ) :
    let asParts := fun (f : E n → E n → E n → ((ℕ ⊕ ℕ) →₀ ℤ) →₀ ℂ) (x y z : E n) =>
      ((f x y z).mapRange Complex.re (by simp), (f x y z).mapRange Complex.im (by simp))
    (∀ m ∈ selectedReturnWordSet pal₀ 2 mask (asParts f₀), 2 ≤ m.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) installed j₀ dual basis rates₀ budget₀ J₀ o m center rad exp₀ Δ₀)) ∧
    (∀ m ∈ selectedReturnWordSet pal₀ 3 mask (asParts f₁), 2 ≤ m.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) installed j₀ dual basis rates₀ budget₀ J₀ o m center rad exp₀ Δ₀)) ∧
    (∀ m ∈ selectedReturnWordSet (pal₀ ∪ pal₁) 3 mask (asParts fR), 2 ≤ m.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) installed j₀ dual basis rates₁ budget₁ J₁ o m center rad (exp₀ + 2 * β) Δ₁)) ∧
    (∀ m ∈ selectedReturnWordSet (pal₀ ∪ pal₁) 4 mask (asParts f₂), 2 ≤ m.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) installed j₀ dual basis rates₁ budget₁ J₁ o m center rad (exp₀ + 2 * β) Δ₁)) := by
  intro asParts
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m hm h2
    obtain ⟨_, hS, hM, _⟩ := selectedReturnWordSet_spec hm
    exact oracleCoarse m hS (hM.trans (by norm_num)) h2
  · intro m hm h2
    obtain ⟨_, hS, hM, _⟩ := selectedReturnWordSet_spec hm
    exact oracleCoarse m hS (hM.trans (by norm_num)) h2
  · intro m hm h2
    obtain ⟨_, hS, hM, _⟩ := selectedReturnWordSet_spec hm
    exact oracleFine m hS (hM.trans (by norm_num)) h2
  · intro m hm h2
    obtain ⟨_, hS, hM, _⟩ := selectedReturnWordSet_spec hm
    exact oracleFine m hS (hM.trans (by norm_num)) h2

/-- **Driven-Closure Four-Stage Carrier Dispatcher (`live_L` + `live_both`, Order Ladder `J₀/J₁/J_R/J₂ ≤ J_max`,
Kernel-Stabilized `rawRates`)**:
Turns ONE `(oracleCoarse, oracleFine)` pair at `(rates, budget, J_max)` directly into the exact four
stage-specific carrier oracles consumed by `Neon2TwoBandDrivenClosure.physicalQuarticPacketSolve_of_twoBand_enlarged_driven`:
- `hstable`: `MaterialGridKernelCosts.rates basis rawRates = rawRates`,
- Stage `0` (`G₀`): `live_L`, `rawRates`, `budget`, order `J₀`, exponent `exp₀`, degree `2`,
- Stage `1` (`G₁`): `live_L`, `rawRates`, `budget`, order `J₁`, exponent `exp₀`, degree `3`,
- Cross-Stage (`A_R`): `live_both`, `rawRates`, `budget`, order `J_R`, exponent `exp₀ + 2 * β`, degree `3`,
- Stage `2` (`G₂`): `live_both`, `rawRates`, `budget`, order `J₂`, exponent `exp₀ + 2 * β`, degree `4`! -/
theorem twoPartition_four_stage_driven_oracles
    {n q : ℕ} {L M : Type*} {S : Type} {BIdx F₁ : Type*}
    [Fintype L] [DecidableEq L] [Fintype BIdx] [DecidableEq BIdx]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M)
    (φ_L φ_both : (ℕ ⊕ ℕ) → M → ℝ) (w_L w_both : (ℕ ⊕ ℕ) → ℝ)
    (j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (dual : Basis BIdx ℝ (StrongDual ℝ (E n))) (basis : Basis BIdx ℝ F₁)
    (rates : MixedInverseRates) (budget : MaterialGridKernelCosts)
    (J_max J₀ J₁ J_R J₂ : ℕ) (hJ₀ : J₀ ≤ J_max) (hJ₁ : J₁ ≤ J_max) (hJ_R : J_R ≤ J_max) (hJ₂ : J₂ ≤ J_max)
    (o : L) (center : E n) (rad exp₀ β Δ : ℝ)
    (pal₀ pal₁ : Finset (ℕ ⊕ ℕ))
    (hLeftAgree : ∀ l ∈ pal₀, φ_both l = φ_L l ∧ w_both l = w_L l)
    (oracleCoarse : ∀ (m : (ℕ ⊕ ℕ) →₀ ℤ), m.support ⊆ pal₀ →
      (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) (site.withMaterialPhases φ_both w_both)
        j₀ dual basis rates budget J_max o m center rad exp₀ Δ))
    (oracleFine : ∀ (m : (ℕ ⊕ ℕ) →₀ ℤ), m.support ⊆ pal₀ ∪ pal₁ →
      (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) (site.withMaterialPhases φ_both w_both)
        j₀ dual basis rates budget J_max o m center rad (exp₀ + 2 * β) Δ)) :
    let rawRates := MaterialGridKernelCosts.rates basis rates
    let live_L := site.withMaterialPhases φ_L w_L
    let live_both := site.withMaterialPhases φ_both w_both
    MaterialGridKernelCosts.rates basis rawRates = rawRates ∧
    (∀ m : (ℕ ⊕ ℕ) →₀ ℤ, m.support ⊆ pal₀ → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 2 → 2 ≤ m.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) live_L j₀ dual basis rawRates budget J₀ o m center rad exp₀ Δ)) ∧
    (∀ m : (ℕ ⊕ ℕ) →₀ ℤ, m.support ⊆ pal₀ → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 3 → 2 ≤ m.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) live_L j₀ dual basis rawRates budget J₁ o m center rad exp₀ Δ)) ∧
    (∀ m : (ℕ ⊕ ℕ) →₀ ℤ, m.support ⊆ pal₀ ∪ pal₁ → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 3 → 2 ≤ m.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) live_both j₀ dual basis rawRates budget J_R o m center rad (exp₀ + 2 * β) Δ)) ∧
    (∀ m : (ℕ ⊕ ℕ) →₀ ℤ, m.support ⊆ pal₀ ∪ pal₁ → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) live_both j₀ dual basis rawRates budget J₂ o m center rad (exp₀ + 2 * β) Δ)) := by
  refine ⟨materialGridKernelCosts_rates_idempotent basis rates, ?_, ?_, ?_, ?_⟩
  · intro m hS hM h2
    obtain ⟨src⟩ := oracleCoarse m hS (hM.trans (by norm_num)) h2
    exact ⟨materialGridCarrierSource_congr_support (fun l hl => hLeftAgree l (hS hl))
      (materialGridCarrierSource_lower_order hJ₀ (materialGridCarrierSource_kernelRates src))⟩
  · intro m hS hM h2
    obtain ⟨src⟩ := oracleCoarse m hS (hM.trans (by norm_num)) h2
    exact ⟨materialGridCarrierSource_congr_support (fun l hl => hLeftAgree l (hS hl))
      (materialGridCarrierSource_lower_order hJ₁ (materialGridCarrierSource_kernelRates src))⟩
  · intro m hS hM h2
    obtain ⟨src⟩ := oracleFine m hS (hM.trans (by norm_num)) h2
    exact ⟨materialGridCarrierSource_lower_order hJ_R (materialGridCarrierSource_kernelRates src)⟩
  · intro m hS hM h2
    obtain ⟨src⟩ := oracleFine m hS hM h2
    exact ⟨materialGridCarrierSource_lower_order hJ₂ (materialGridCarrierSource_kernelRates src)⟩

end FourStageCarrierDispatch

end CriticalEmbedding.Feedback.Neon2TwoPartitionCarrierIntegration

namespace CriticalEmbedding.Feedback.Neon2TwoPartitionSubBallBridge

open CriticalEmbedding.Phase1
open CriticalEmbedding.Reference
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch09
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.Stress CriticalEmbedding.Coefficients.NativeStress
open CriticalEmbedding.Coefficients.FlagStarRows CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SprayComparison
open CriticalEmbedding.Coefficients.FlagStarRows.SmallEndpoint
open CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
open CriticalEmbedding.Coefficients.FlagStarRows.GlobalPolynomialEndpoint
open CriticalEmbedding.Coefficients.FlagStarRows.GlobalPolynomialEndpoint.UniformEndpoint
open CriticalEmbedding.Coefficients.AngularPolynomial
open CriticalEmbedding.Coefficients.FlagStarRows.HeldHomotopy
open CriticalEmbedding.Coefficients.FlagStarRows.KernelTransport
open CriticalEmbedding.Coefficients.FlagStarRows.FrozenNormal
open CriticalEmbedding.Coefficients.FlagStarRows.ProbeRetraction
open CriticalEmbedding.Coefficients.FlagStarRows.EnlargedEndpoint
open CriticalEmbedding.Coefficients.FlagStarRows.PolynomialEndpoint
open CriticalEmbedding.Incidence CriticalEmbedding.Incidence.OldRows CriticalEmbedding.Incidence.OldClassification
open CriticalEmbedding.Incidence.MasterGroup CriticalEmbedding.Incidence.PhysicalRegister
open CriticalEmbedding.Incidence.FundedInventory CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.Incidence.FundedBaseline CriticalEmbedding.Incidence.BaselineBlocks
open CriticalEmbedding.Incidence.SharpBaseline CriticalEmbedding.Incidence.DetectorElection
open CriticalEmbedding.Incidence.ActualCopies
open CriticalEmbedding.Coefficients.DenseFundedCharacters CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.Coefficients.FundedInertia CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Installation CriticalEmbedding.Installation.ElectedHarmonics
open CriticalEmbedding.Installation.MasterSeparationWindow
open CriticalEmbedding.Installation.TerminalMetricBudget CriticalEmbedding.Installation.FiniteInstallationFamily
open CriticalEmbedding.Installation.PulseStageMetricBudget CriticalEmbedding.Installation.TerminalShapeBudget
open CriticalEmbedding.Feedback.Neon2TwoPartitionCarrierIntegration
open scoped AtlasParameterInstances

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

/-! ## Section 4: Transport-Primary Palette Inclusion & Carrier Transfer -/

section TransportPaletteTransfer

/-- General palette inclusion under primary-preserving body inclusion: transfers carrier oracles
directly to transport-upgraded primaries `(U_tr, P_tr)` sharing the same installed site! -/
theorem fourierCellPrimaryPalette_subset_of_body_subset
    {n : ℕ} {L M κ : Type*} [Fintype L] [DecidableEq L] [DecidableEq κ]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (installed : MixedPhysicalSite κ L n M)
    {U_tr U₀ : MixedPhysicalWeight κ n M}
    (cover_tr : MixedPrimaryCover installed U_tr)
    (cover₀ : MixedPrimaryCover installed U₀)
    (φ : Fin U_tr.weight.count → Fin U₀.weight.count)
    (hPrim : ∀ a, cover_tr.primary a = cover₀.primary (φ a))
    (hBody : ∀ a, (installed.chart (cover_tr.source a)).symm '' cover_tr.body a ⊆
      (installed.chart (cover₀.source (φ a))).symm '' cover₀.body (φ a))
    (o : L) (O : Set (E n)) :
    fourierCellPrimaryPalette installed U_tr cover_tr o O ⊆
      fourierCellPrimaryPalette installed U₀ cover₀ o O := by
  classical
  intro l hl
  unfold fourierCellPrimaryPalette at hl ⊢
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hl
  obtain ⟨_, z, hz, hHit⟩ := Finset.mem_filter.mp ha
  rw [hPrim a]
  exact Finset.mem_image.mpr ⟨φ a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hz, hBody a hHit⟩, rfl⟩

/-- Same-count special case of `fourierCellPrimaryPalette_subset_of_body_subset` when transport
upgrading preserves every letter's `(source, primary)` and shrinks/keeps `body`. -/
theorem fourierCellPrimaryPalette_subset_of_same_count_body_subset
    {n : ℕ} {L M κ : Type*} [Fintype L] [DecidableEq L] [DecidableEq κ]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (installed : MixedPhysicalSite κ L n M)
    {U_tr U₀ : MixedPhysicalWeight κ n M}
    (cover_tr : MixedPrimaryCover installed U_tr)
    (cover₀ : MixedPrimaryCover installed U₀)
    (hCount : U_tr.weight.count = U₀.weight.count)
    (hSource : ∀ a, cover_tr.source a = cover₀.source (Fin.cast hCount a))
    (hPrim : ∀ a, cover_tr.primary a = cover₀.primary (Fin.cast hCount a))
    (hBody : ∀ a, cover_tr.body a ⊆ cover₀.body (Fin.cast hCount a))
    (o : L) (O : Set (E n)) :
    fourierCellPrimaryPalette installed U_tr cover_tr o O ⊆
      fourierCellPrimaryPalette installed U₀ cover₀ o O := by
  refine fourierCellPrimaryPalette_subset_of_body_subset installed cover_tr cover₀ (Fin.cast hCount) hPrim ?_ o O
  intro a
  rw [hSource a]
  exact Set.image_mono (hBody a)

/-- Zero-cost transfer of a two-partition `(oracleFine, oracleCoarse)` pair to any sub-palettes
`(pal₀' ⊆ pal₀, pal₁' ⊆ pal₁)`, ready to feed into `twoPartition_four_stage_driven_oracles`. -/
theorem twoPartition_carrier_transfer_to_subpalettes
    {n q : ℕ} {L M : Type*} {S : Type} {BIdx F₁ : Type*}
    [Fintype L] [DecidableEq L] [Fintype BIdx] [DecidableEq BIdx]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    (installed : MixedPhysicalSite (ℕ ⊕ ℕ) L n M)
    (j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (dual : Basis BIdx ℝ (StrongDual ℝ (E n))) (basis : Basis BIdx ℝ F₁)
    (rates : MixedInverseRates) (budget : MaterialGridKernelCosts) (J : ℕ)
    (o : L) (center : E n) (rad exp₀ β Δ : ℝ)
    (pal₀ pal₁ pal₀' pal₁' : Finset (ℕ ⊕ ℕ))
    (hSub₀ : pal₀' ⊆ pal₀) (hSub₁ : pal₁' ⊆ pal₁)
    (hOracle : ∀ (m : (ℕ ⊕ ℕ) →₀ ℤ), m.support ⊆ pal₀ ∪ pal₁ →
      (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) installed j₀ dual basis rates budget J o m center rad (exp₀ + 2 * β) Δ) ∧
      (m.support ⊆ pal₀ →
        Nonempty (MaterialGridCarrierSource (q := q) installed j₀ dual basis rates budget J o m center rad exp₀ Δ))) :
    (∀ (m : (ℕ ⊕ ℕ) →₀ ℤ), m.support ⊆ pal₀' → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) installed j₀ dual basis rates budget J o m center rad exp₀ Δ)) ∧
    (∀ (m : (ℕ ⊕ ℕ) →₀ ℤ), m.support ⊆ pal₀' ∪ pal₁' → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) installed j₀ dual basis rates budget J o m center rad (exp₀ + 2 * β) Δ)) := by
  refine ⟨?_, ?_⟩
  · intro m hS hM h2
    have hL : m.support ⊆ pal₀ := hS.trans hSub₀
    exact (hOracle m (hL.trans Finset.subset_union_left) hM h2).2 hL
  · intro m hS hM h2
    exact (hOracle m (hS.trans (Finset.union_subset_union hSub₀ hSub₁)) hM h2).1

end TransportPaletteTransfer

/-! ## Section 5: Enlarged-Window Solving-Ball Membership & Affine Phase Germ Companion -/

section SolvingBallMembership

private theorem subBall_cover_primary_eq_inl {n : ℕ} {L M : Type*} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {U : MixedPhysicalWeight (ℕ ⊕ ℕ) n M}
    (cover : MixedPrimaryCover site U)
    (named : ∀ a, U.label a = Finsupp.single (Sum.inl a.val) 1) (a : Fin U.weight.count) :
    cover.primary a = Sum.inl a.val := by
  rcases cover.label a with hpos | hneg
  · have h1 := congrArg (fun f : (ℕ ⊕ ℕ) →₀ ℤ => f (cover.primary a)) (hpos.symm.trans (named a))
    simp only [Finsupp.single_eq_same, Finsupp.single_apply] at h1
    by_contra hne
    simp [Ne.symm hne] at h1
  · have h1 := congrArg (fun f : (ℕ ⊕ ℕ) →₀ ℤ => f (cover.primary a)) (hneg.symm.trans (named a))
    simp only [Finsupp.single_eq_same, Finsupp.single_apply] at h1
    by_cases heq : Sum.inl a.val = cover.primary a
    · simp [heq] at h1
    · simp [heq] at h1

private theorem subBall_cover_primary_eq_inr {n : ℕ} {L M : Type*} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {P : MixedPhysicalWeight (ℕ ⊕ ℕ) n M}
    (cover : MixedPrimaryCover site P)
    (named : ∀ k, P.label k = Finsupp.single (Sum.inr k.val) 1) (k : Fin P.weight.count) :
    cover.primary k = Sum.inr k.val := by
  rcases cover.label k with hpos | hneg
  · have h1 := congrArg (fun f : (ℕ ⊕ ℕ) →₀ ℤ => f (cover.primary k)) (hpos.symm.trans (named k))
    simp only [Finsupp.single_eq_same, Finsupp.single_apply] at h1
    by_contra hne
    simp [Ne.symm hne] at h1
  · have h1 := congrArg (fun f : (ℕ ⊕ ℕ) →₀ ℤ => f (cover.primary k)) (hneg.symm.trans (named k))
    simp only [Finsupp.single_eq_same, Finsupp.single_apply] at h1
    by_cases heq : Sum.inr k.val = cover.primary k
    · simp [heq] at h1
    · simp [heq] at h1

/-- **Enlarged-Window Solving-Ball Membership & Affine Phase Germ Companion**:
For every active letter `l ∈ m.support` (`m.support ⊆ pal₀ ∪ pal₁` on `twoPartitionEnlargedWindow`)
and every point `z ∈ Metric.closedBall (nativeGridCenter (origins o) b idx) (materialGridRadius n b)`,
exposes:
- `z ∈ (site.chart o).target`,
- for Band-0 (`l = .inl u`): `(site.chart o).symm z ∈ (src₀ u).chart.source`,
  `(site.chart o).symm z ∈ site.window (src₀ u).source`,
  `(src₀ u).chart ((site.chart o).symm z) ∈ (src₀ u).body`,
  `(src₀ u).chart ((site.chart o).symm z) ∈ Metric.closedBall (R₀ (room₀ u).val).center (8 * (w₀ : ℝ))`,
  and exact affine phase germ `installed.phase o l =ᶠ[𝓝 z] fun y => (src₀ u).frequency ((src₀ u).chart ((site.chart o).symm y) - (src₀ u).center)`;
- for Band-1 (`l = .inr k`): `(site.chart o).symm z ∈ (src₁ k).chart.source`,
  `(site.chart o).symm z ∈ site.window (src₁ k).source`,
  `(src₁ k).chart ((site.chart o).symm z) ∈ Metric.closedBall (R₁ (room₁ k).val).center (8 * (w₀ : ℝ))`,
  and exact affine phase germ `installed.phase o l =ᶠ[𝓝 z] fun y => (src₁ k).frequency ((src₁ k).chart ((site.chart o).symm y) - (src₁ k).center)`.

Directly discharges the germ-agreement premise of `materialGridCarrierSource_congr_germ` when
transporting carriers onto a shared global `rim.affine` phase register! -/
theorem twoPartition_enlarged_support_membership
    {n h₀ h₁ : ℕ} {L M : Type*} {H₀ H₁ : L → Type*} {S : Type}
    [Fintype L] [DecidableEq L]
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner₀ owner₁ : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {laws₀ : ∀ i, H₀ i → ∀ k, Measure (NativeMarkSource 96 k)}
    {bodies₀ : ∀ i, H₀ i → ∀ k, Set (NativeMarkSource 96 k)} {r₀ : ℝ}
    {laws₁ : ∀ i, H₁ i → ∀ k, Measure (NativeMarkSource 96 k)}
    {bodies₁ : ∀ i, H₁ i → ∀ k, Set (NativeMarkSource 96 k)} {r₁ : ℝ}
    (R₀ : ∀ xm : M, OriginalSpatialSiteRoom (h := h₀) site (owner₀ xm) tensor metric
      (laws₀ (owner₀ xm)) (bodies₀ (owner₀ xm)) r₀ xm)
    (E₀ : ReachedGaussianPartition R₀)
    (R₁ : ∀ xm : M, OriginalSpatialSiteRoom (h := h₁) site (owner₁ xm) tensor metric
      (laws₁ (owner₁ xm)) (bodies₁ (owner₁ xm)) r₁ xm)
    (E₁ : ReachedGaussianPartition R₁)
    {U₀ P₀ : MixedPhysicalWeight (ℕ ⊕ ℕ) n M}
    (src₀ : Fin U₀.weight.count → FixedGaussianMaterial site)
    (geom₀ : Fin U₀.weight.count → L × E n × StrongDual ℝ (E n))
    (room₀ : Fin U₀.weight.count → ↥E₀.labels)
    (src₁ : Fin P₀.weight.count → FixedGaussianMaterial site)
    (geom₁ : Fin P₀.weight.count → L × E n × StrongDual ℝ (E n))
    (room₁ : Fin P₀.weight.count → ↥E₁.labels)
    (w₀ w₁ : {t : ℝ // 0 < t}) (hwLe : (w₁ : ℝ) ≤ (w₀ : ℝ))
    (bumps₀ : E₀.PhysicalBumps R₀ w₀) (wide₀ : ∀ i : ↥E₀.labels, 8 * (w₀ : ℝ) ≤ E₀.width i.val)
    (bumps₁ : E₁.PhysicalBumps R₁ w₁)
    (coarseWin₁ : ∀ j : ↥E₁.labels,
      Metric.closedBall (R₁ j.val).center (8 * (w₀ : ℝ)) ⊆ (R₁ j.val).packet.window ∧
      (site.chart (owner₁ j.val)).symm '' Metric.closedBall (R₁ j.val).center (8 * (w₀ : ℝ)) ⊆
        site.window (owner₁ j.val))
    (hSrc₁ : ∀ k, (src₁ k).source = owner₁ (room₁ k).val)
    (other : (ℕ ⊕ ℕ) → M → ℝ) (waves : (ℕ ⊕ ℕ) → ℝ) :
    let phase₁ := twoPartitionWideBand1Phase R₁ E₁ src₁ room₁ w₀ coarseWin₁ hSrc₁
    let installed := site.withMaterialPhases (twoPartitionPhaseRegister src₀ phase₁ other) waves
    ∀ (cover₀ : MixedPrimaryCover installed U₀)
      (layout₀ : E₀.ChargedBufferedLayout R₀ cover₀ src₀ geom₀ room₀)
      (named₀ : ∀ a, U₀.label a = Finsupp.single (Sum.inl a.val) 1)
      (cover₁ : MixedPrimaryCover installed P₀)
      (layout₁ : E₁.ChargedBufferedLayout R₁ cover₁ src₁ geom₁ room₁)
      (named₁ : ∀ k, P₀.label k = Finsupp.single (Sum.inr k.val) 1)
      (δ A : ℝ), 1 ≤ A →
      ChargedAtlasComparisonNear site.atlas ⟨site.window, site.closed, site.inside⟩ δ A →
      (∀ o : L, tsupport (site.atlas.part o) ⊆ site.window o) →
      ∀ (origins : L → E n) (b : {t : ℝ // 0 < t}) (o : L) (idx : Fin n → ℤ) (R_hit : ℝ),
        (site.scale : ℝ) * (((n : ℝ) + 1) * (b : ℝ) + R_hit) ≤ δ →
        A * (((n : ℝ) + 1) * (b : ℝ) + R_hit) ≤ 4 * (w₀ : ℝ) →
        (physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty →
        2 * materialGridRadius n b ≤ site.atlas.radius →
      let obs := site.chart o
      let O := twoPartitionEnlargedWindow site origins b o idx R_hit
      let pal₀ := fourierCellPrimaryPalette installed U₀ cover₀ o O
      let pal₁ := fourierCellPrimaryPalette installed P₀ cover₁ o O
      let c := nativeGridCenter (origins o) b idx
      ∀ (m : (ℕ ⊕ ℕ) →₀ ℤ), m.support ⊆ pal₀ ∪ pal₁ → ∀ l ∈ m.support,
        ∀ z ∈ Metric.closedBall c (materialGridRadius n b),
          z ∈ obs.target ∧
          ((∃ u : Fin U₀.weight.count, l = .inl u.val ∧
              obs.symm z ∈ (src₀ u).chart.source ∧
              obs.symm z ∈ site.window (src₀ u).source ∧
              (src₀ u).chart (obs.symm z) ∈ (src₀ u).body ∧
              (src₀ u).chart (obs.symm z) ∈ Metric.closedBall (R₀ (room₀ u).val).center (8 * (w₀ : ℝ)) ∧
              (installed.phase o l =ᶠ[𝓝 z]
                fun y => (src₀ u).frequency ((src₀ u).chart (obs.symm y) - (src₀ u).center))) ∨
            (∃ k : Fin P₀.weight.count, l = .inr k.val ∧
              obs.symm z ∈ (src₁ k).chart.source ∧
              obs.symm z ∈ site.window (src₁ k).source ∧
              (src₁ k).chart (obs.symm z) ∈ Metric.closedBall (R₁ (room₁ k).val).center (8 * (w₀ : ℝ)) ∧
              (installed.phase o l =ᶠ[𝓝 z]
                fun y => (src₁ k).frequency ((src₁ k).chart (obs.symm y) - (src₁ k).center)))) := by
  classical
  intro phase₁ installed cover₀ layout₀ named₀ cover₁ layout₁ named₁ δ A hA compare carried
    origins b o idx R_hit collar mesh liveCell observation obs O pal₀ pal₁ c m hSupp l hl z hz
  have seen : z ∈ site.obs o := physicalGrid_closedBall_observed site origins b o idx liveCell observation hz
  have visible : z ∈ obs.target := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ seen
  refine ⟨visible, ?_⟩
  rcases Finset.mem_union.mp (hSupp hl) with hl₀ | hl₁
  · left
    change l ∈ ((Finset.univ : Finset (Fin U₀.weight.count)).filter (fun u =>
      ∃ y ∈ O, obs.symm y ∈ (installed.chart (cover₀.source u)).symm '' cover₀.body u)).image cover₀.primary at hl₀
    obtain ⟨u, hu, eqn⟩ := Finset.mem_image.mp hl₀
    rw [subBall_cover_primary_eq_inl cover₀ named₀ u] at eqn
    subst l
    obtain ⟨inSource, inBody, inWinOwner, germ, v, hv, nearV⟩ := twoPartition_left_enlarged_support_anchor R₀ E₀
      (twoPartitionPhaseRegister src₀ phase₁ other) waves cover₀ src₀ geom₀ room₀ layout₀
      w₀ bumps₀ wide₀ δ A hA compare carried origins b o idx R_hit collar mesh u (Finset.mem_filter.mp hu).2
      liveCell observation z hz
    obtain ⟨srcEq, _, supported⟩ := layout₀.2 u
    obtain ⟨ge, matched, cov, frequency, inMat⟩ := layout₀.1 u
    have inWinSrc : obs.symm z ∈ site.window (src₀ u).source := by
      rw [srcEq]; exact inWinOwner
    let i := room₀ u
    let own := site.chart (owner₀ i.val)
    have vTarget : v ∈ own.target := by
      have access := (src₀ u).target (inMat hv)
      simpa only [own, i, FixedGaussianMaterial.chart, srcEq] using access
    have support : own.symm v ∈ tsupport (E₀.amplitude R₀ i) :=
      supported ⟨v, hv, by simp only [own, i, FixedGaussianMaterial.chart, srcEq]⟩
    obtain ⟨_, _, inner, _, _, supports, _⟩ := bumps₀
    have used : own.symm v ∈ tsupport (materialPhysicalBump own (R₀ i.val).center w₀) := by
      rw [← supports i, ← materialSquareAmplitude_tsupport E₀.amplitudeBase i]
      exact support
    have four : dist v (R₀ i.val).center ≤ 4 * (w₀ : ℝ) := by
      have h4 := (materialPhysicalBump_support_read own (R₀ i.val).center w₀
        ((inner i).trans inter_subset_right) used).2
      rwa [own.right_inv vTarget] at h4
    have inEight : (src₀ u).chart (obs.symm z) ∈ Metric.closedBall (R₀ i.val).center (8 * (w₀ : ℝ)) := by
      apply Metric.mem_closedBall.mpr
      have tri := dist_triangle ((src₀ u).chart (obs.symm z)) v (R₀ i.val).center
      linarith only [tri, nearV, four, mesh]
    have hEqPhase : installed.phase o (.inl u.val) = (src₀ u).extension.phase ∘ (obs.symm : E n → M) := by
      change twoPartitionPhaseRegister src₀ phase₁ other (.inl u.val) ∘ (obs.symm : E n → M) = _
      simp only [twoPartitionPhaseRegister, dif_pos u.isLt]
    have hGerm : installed.phase o (.inl u.val) =ᶠ[𝓝 z]
        fun y => (src₀ u).frequency ((src₀ u).chart (obs.symm y) - (src₀ u).center) := by
      rw [hEqPhase]
      simpa only [FixedGaussianMaterial.chart, matched, ge, cov, frequency] using germ
    exact ⟨u, rfl, inSource, inWinSrc, inBody, inEight, hGerm⟩
  · right
    change l ∈ ((Finset.univ : Finset (Fin P₀.weight.count)).filter (fun k =>
      ∃ y ∈ O, obs.symm y ∈ (installed.chart (cover₁.source k)).symm '' cover₁.body k)).image cover₁.primary at hl₁
    obtain ⟨k, hk, eqn⟩ := Finset.mem_image.mp hl₁
    rw [subBall_cover_primary_eq_inr cover₁ named₁ k] at eqn
    subst l
    obtain ⟨inSource, inWide, inWinOwner, germ, _⟩ := twoPartition_right_letter_support_anchor R₁ E₁
      (twoPartitionPhaseRegister src₀ phase₁ other) waves cover₁ src₁ geom₁ room₁ layout₁
      w₀ w₁ hwLe bumps₁ coarseWin₁ δ A hA compare carried origins b o idx R_hit collar mesh k
      (Finset.mem_filter.mp hk).2 liveCell observation z hz
    obtain ⟨ge, matched, cov, frequency, _⟩ := layout₁.1 k
    have inWinSrc : obs.symm z ∈ site.window (src₁ k).source := by
      rw [hSrc₁ k]; exact inWinOwner
    let j := room₁ k
    let wideBody := Metric.closedBall (R₁ j.val).center (8 * (w₀ : ℝ))
    have wideTarget : wideBody ⊆ (src₁ k).chart.target := by
      have hsub := ((coarseWin₁ j).1.trans (R₁ j.val).packet.inDomain).trans (R₁ j.val).normal.inside
      simpa only [FixedGaussianMaterial.chart, hSrc₁ k] using hsub
    let ext := extendMaterialPhase (wideGaussianLocalPhase (src₁ k) wideBody (isCompact_closedBall _ _) wideTarget)
    have hEqPhase : installed.phase o (.inr k.val) = ext.phase ∘ (obs.symm : E n → M) := by
      change twoPartitionPhaseRegister src₀ phase₁ other (.inr k.val) ∘ (obs.symm : E n → M) = _
      simp only [twoPartitionPhaseRegister, dif_pos k.isLt, phase₁, twoPartitionWideBand1Phase, ext, wideBody, j]
    have hGerm : installed.phase o (.inr k.val) =ᶠ[𝓝 z]
        fun y => (src₁ k).frequency ((src₁ k).chart (obs.symm y) - (src₁ k).center) := by
      rw [hEqPhase]
      simpa only [ext, wideBody, j, FixedGaussianMaterial.chart, matched, ge, cov, frequency] using germ
    exact ⟨k, rfl, inSource, inWinSrc, inWide, hGerm⟩

/-- Pre-state threshold wrapper for `twoPartition_enlarged_support_membership`: discharges `collar`
and `mesh` automatically from a single pre-state amplitude cap `entry > 0` depending only on
`(atlas, windows, par, C_cell_0, C_cell_1)`! -/
theorem twoPartition_enlarged_support_membership_of_span_entry
    {n stage : ℕ} {L M : Type*} [Fintype L] [DecidableEq L]
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    (atlas : BufferedScalarAtlas L n M) (windows : MixedPriceGeometry atlas)
    (par : PhysicalFeedbackParameters n stage)
    (C_cell_0 C_cell_1 : ℝ) (hC0 : 0 ≤ C_cell_0) (hC1 : 0 ≤ C_cell_1) :
    let C_hit : ℝ := max ((n : ℝ) + 1) (max C_cell_0 C_cell_1)
    ∃ entry > 0, entry ≤ 1 ∧
      ∀ {h₀ h₁ : ℕ} {H₀ H₁ : L → Type*} {S : Type}
        [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
        {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}
        (hCmpSite : ChargedAtlasComparisonNear site.atlas ⟨site.window, site.closed, site.inside⟩
          (original_charged_chart_displacement_near atlas windows).choose
          (original_charged_chart_displacement_near atlas windows).choose_spec.2.choose)
        (siteSmall : (site.scale : ℝ) ≤ 1)
        (hAmp : site.amplitude ≤ entry)
        {owner₀ owner₁ : M → L}
        {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {metric : S ≃L[ℝ] StrongDual ℝ S}
        {laws₀ : ∀ i, H₀ i → ∀ k, Measure (NativeMarkSource 96 k)}
        {bodies₀ : ∀ i, H₀ i → ∀ k, Set (NativeMarkSource 96 k)} {r₀ : ℝ}
        {laws₁ : ∀ i, H₁ i → ∀ k, Measure (NativeMarkSource 96 k)}
        {bodies₁ : ∀ i, H₁ i → ∀ k, Set (NativeMarkSource 96 k)} {r₁ : ℝ}
        (R₀ : ∀ xm : M, OriginalSpatialSiteRoom (h := h₀) site (owner₀ xm) tensor metric
          (laws₀ (owner₀ xm)) (bodies₀ (owner₀ xm)) r₀ xm)
        (E₀ : ReachedGaussianPartition R₀)
        (R₁ : ∀ xm : M, OriginalSpatialSiteRoom (h := h₁) site (owner₁ xm) tensor metric
          (laws₁ (owner₁ xm)) (bodies₁ (owner₁ xm)) r₁ xm)
        (E₁ : ReachedGaussianPartition R₁)
        {U₀ P₀ : MixedPhysicalWeight (ℕ ⊕ ℕ) n M}
        (src₀ : Fin U₀.weight.count → FixedGaussianMaterial site)
        (geom₀ : Fin U₀.weight.count → L × E n × StrongDual ℝ (E n))
        (room₀ : Fin U₀.weight.count → ↥E₀.labels)
        (src₁ : Fin P₀.weight.count → FixedGaussianMaterial site)
        (geom₁ : Fin P₀.weight.count → L × E n × StrongDual ℝ (E n))
        (room₁ : Fin P₀.weight.count → ↥E₁.labels)
        (w₀ w₁ : {t : ℝ // 0 < t})
        (width₀ : (w₀ : ℝ) = 33 * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128)
        (hwLe : (w₁ : ℝ) ≤ (w₀ : ℝ))
        (bumps₀ : E₀.PhysicalBumps R₀ w₀) (wide₀ : ∀ i : ↥E₀.labels, 8 * (w₀ : ℝ) ≤ E₀.width i.val)
        (bumps₁ : E₁.PhysicalBumps R₁ w₁)
        (coarseWin₁ : ∀ j : ↥E₁.labels,
          Metric.closedBall (R₁ j.val).center (8 * (w₀ : ℝ)) ⊆ (R₁ j.val).packet.window ∧
          (site.chart (owner₁ j.val)).symm '' Metric.closedBall (R₁ j.val).center (8 * (w₀ : ℝ)) ⊆
            site.window (owner₁ j.val))
        (hSrc₁ : ∀ k, (src₁ k).source = owner₁ (room₁ k).val)
        (other : (ℕ ⊕ ℕ) → M → ℝ) (waves : (ℕ ⊕ ℕ) → ℝ),
        let phase₁ := twoPartitionWideBand1Phase R₁ E₁ src₁ room₁ w₀ coarseWin₁ hSrc₁
        let installed := site.withMaterialPhases (twoPartitionPhaseRegister src₀ phase₁ other) waves
        ∀ (cover₀ : MixedPrimaryCover installed U₀)
          (layout₀ : E₀.ChargedBufferedLayout R₀ cover₀ src₀ geom₀ room₀)
          (named₀ : ∀ a, U₀.label a = Finsupp.single (Sum.inl a.val) 1)
          (cover₁ : MixedPrimaryCover installed P₀)
          (layout₁ : E₁.ChargedBufferedLayout R₁ cover₁ src₁ geom₁ room₁)
          (named₁ : ∀ k, P₀.label k = Finsupp.single (Sum.inr k.val) 1)
          (carried : ∀ o : L, tsupport (site.atlas.part o) ⊆ site.window o)
          (origins : L → E n) (o : L) (idx : Fin n → ℤ),
          let d₀ : {u : ℝ // 0 < u} := ⟨Real.sqrt (site.amplitude ^ blockExponent stage),
            Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
          let R_hit := C_hit * site.amplitude ^ (blockExponent stage / 2 - par.β)
          (physicalGridSourceBody site.atlas site.center site.scale origins d₀ o idx).Nonempty →
          2 * materialGridRadius n d₀ ≤ site.atlas.radius →
          let obs := site.chart o
          let O := twoPartitionEnlargedWindow site origins d₀ o idx R_hit
          let pal₀ := fourierCellPrimaryPalette installed U₀ cover₀ o O
          let pal₁ := fourierCellPrimaryPalette installed P₀ cover₁ o O
          let c := nativeGridCenter (origins o) d₀ idx
          ∀ (m : (ℕ ⊕ ℕ) →₀ ℤ), m.support ⊆ pal₀ ∪ pal₁ → ∀ l ∈ m.support,
            ∀ z ∈ Metric.closedBall c (materialGridRadius n d₀),
              z ∈ obs.target ∧
              ((∃ u : Fin U₀.weight.count, l = .inl u.val ∧
                  obs.symm z ∈ (src₀ u).chart.source ∧
                  obs.symm z ∈ site.window (src₀ u).source ∧
                  (src₀ u).chart (obs.symm z) ∈ (src₀ u).body ∧
                  (src₀ u).chart (obs.symm z) ∈ Metric.closedBall (R₀ (room₀ u).val).center (8 * (w₀ : ℝ)) ∧
                  (installed.phase o l =ᶠ[𝓝 z]
                    fun y => (src₀ u).frequency ((src₀ u).chart (obs.symm y) - (src₀ u).center))) ∨
                (∃ k : Fin P₀.weight.count, l = .inr k.val ∧
                  obs.symm z ∈ (src₁ k).chart.source ∧
                  obs.symm z ∈ site.window (src₁ k).source ∧
                  (src₁ k).chart (obs.symm z) ∈ Metric.closedBall (R₁ (room₁ k).val).center (8 * (w₀ : ℝ)) ∧
                  (installed.phase o l =ᶠ[𝓝 z]
                    fun y => (src₁ k).frequency ((src₁ k).chart (obs.symm y) - (src₁ k).center)))) := by
  classical
  intro C_hit
  have hC_hit : 0 ≤ C_hit := le_trans (by positivity) (le_max_left _ _)
  let cmp := original_charged_chart_displacement_near atlas windows
  let δc := cmp.choose
  have hδc : 0 < δc := cmp.choose_spec.1
  let Ac := cmp.choose_spec.2.choose
  have hAc : 1 ≤ Ac := cmp.choose_spec.2.choose_spec.1
  obtain ⟨entry, hPos, hOne, hPaid⟩ := exists_enlarged_lattice_reference_entry_with_span par Ac δc 0 1 C_hit
    hAc hδc le_rfl one_pos hC_hit
  refine ⟨entry, hPos, hOne, ?_⟩
  intro h₀ h₁ H₀ H₁ S _ _ _ site hCmpSite siteSmall hAmp owner₀ owner₁ tensor metric
    laws₀ bodies₀ r₀ laws₁ bodies₁ r₁ R₀ E₀ R₁ E₁ U₀ P₀ src₀ geom₀ room₀ src₁ geom₁ room₁
    w₀ w₁ width₀ hwLe bumps₀ wide₀ bumps₁ coarseWin₁ hSrc₁ other waves phase₁ installed
    cover₀ layout₀ named₀ cover₁ layout₁ named₁ carried origins o idx d₀ R_hit liveCell observation
  have hBase := hPaid site.amplitude site.positive hAmp (site.scale : ℝ) site.scale.property.le siteSmall
    (blockExponent stage) (blockExponent stage) (Or.inl rfl) (Or.inl rfl)
  exact twoPartition_enlarged_support_membership R₀ E₀ R₁ E₁ src₀ geom₀ room₀ src₁ geom₁ room₁
    w₀ w₁ hwLe bumps₀ wide₀ bumps₁ coarseWin₁ hSrc₁ other waves cover₀ layout₀ named₀
    cover₁ layout₁ named₁ δc Ac hAc hCmpSite carried origins d₀ o idx R_hit
    hBase.2.2.1 (by rw [width₀]; exact hBase.2.2.2.1) liveCell observation

end SolvingBallMembership


end CriticalEmbedding.Feedback.Neon2TwoPartitionSubBallBridge
