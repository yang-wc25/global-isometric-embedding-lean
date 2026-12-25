import CriticalEmbedding.Feedback.Neon2Band1RoomClosureCore

/-!
# Two-Band Stage-2 Band-1 Primary & Mean Closure (`Neon2TwoBandRoomGeometry`)

Thin wrapper instantiating `stage2_band1_primary_and_mean_on_room` (from
`Neon2Band1RoomClosureCore`) on `(R₂, E₀₂)` obtained via `originalSpatialSiteRoom_withDemand`
and `reachedGaussianPartition_withDemand`:
- `stage2_band1_primary_and_mean_of_radial_rooms`
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096

open Set Function Filter Manifold Bundle Topology MeasureTheory Metric
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2TwoBandStage2Bridge

open CriticalEmbedding.Reference
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Coefficients.FlagStarRows
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback.Neon2Stage0GaussianBridge
open CriticalEmbedding.Feedback.Neon2Band0Stage0Closure

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev geomDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2300] geomDualSeminorm

private abbrev geomFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev geomFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2300] geomFormNorm geomFormSeminorm

private abbrev geomFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2300] geomFormSpace

private abbrev geomReaderNorm (V S : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] : Norm (ChartForm V →L[ℝ] StrongDual ℝ S) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := ChartForm V) (F := StrongDual ℝ S)

attribute [local instance 2300] geomReaderNorm

universe u v

section Stage2Band1

/-! ### Isolated Transport Helpers across `originalSpatialSiteRoom_withDemand`

Keeping each transport lemma in its own tiny declaration avoids unfolding
`NormalMeanChart.forcingPlateau` inside the kernel check of the main theorem. -/

private theorem chargedGridCard_withDemand_eq {n : ℕ} {L M : Type*} {H : L → Type*} {S : Type} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, E n) M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {own : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {laws : ∀ i, H i → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : ∀ i, H i → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {a : ℝ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site (own xm) tensor met
      (laws (own xm)) (bodies (own xm)) a xm)
    (T_unit : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M))
    (hTsmooth : ∀ o : L, ContDiffOn ℝ ∞ (chartTensorField (site.chart o) T_unit.val) (site.chart o).target)
    (d₀ : {t : ℝ // 0 < t}) (hwide : ∀ xm : M, 256 * (d₀ : ℝ) < (R xm).radius)
    (E₀c : ReachedGaussianPartition (fun xm =>
      originalSpatialSiteRoom_shrinkRadius (R xm) (32 * (d₀ : ℝ)) (mul_pos (by norm_num) d₀.property)
        (by linarith only [hwide xm, d₀.property])))
    (i : ↥E₀c.labels) (step₁ : {t : ℝ // 0 < t}) :
    Fintype.card ((reachedGaussianPartition_withDemand R T_unit hTsmooth d₀ hwide E₀c).chargedGridIndex
      (fun xm => originalSpatialSiteRoom_withDemand (R xm) T_unit (hTsmooth (own xm)) d₀ (hwide xm)) i step₁) =
    Fintype.card (E₀c.chargedGridIndex
      (fun xm => originalSpatialSiteRoom_shrinkRadius (R xm) (32 * (d₀ : ℝ)) (mul_pos (by norm_num) d₀.property)
        (by linarith only [hwide xm, d₀.property])) i step₁) := by
  dsimp only [ReachedGaussianPartition.chargedGridIndex]
  rfl

private theorem equation_domain_eq {n : ℕ} {L M : Type*} {H : L → Type*} {S : Type} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, E n) M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {own : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {laws : ∀ i, H i → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : ∀ i, H i → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {a : ℝ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site (own xm) tensor met
      (laws (own xm)) (bodies (own xm)) a xm)
    (E₀ : ReachedGaussianPartition R) (i : ↥E₀.labels) :
    (E₀.equation R i).domain = Metric.ball (R i.val).center (R i.val).radius :=
  rfl

private theorem withDemand_equation_domain_subset {n : ℕ} {L M : Type*} {H : L → Type*} {S : Type} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, E n) M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {own : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {laws : ∀ i, H i → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : ∀ i, H i → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {a : ℝ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site (own xm) tensor met
      (laws (own xm)) (bodies (own xm)) a xm)
    (T_unit : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M))
    (hTsmooth : ∀ o : L, ContDiffOn ℝ ∞ (chartTensorField (site.chart o) T_unit.val) (site.chart o).target)
    (d₀ : {t : ℝ // 0 < t}) (hwide : ∀ xm : M, 256 * (d₀ : ℝ) < (R xm).radius)
    (E₀c : ReachedGaussianPartition (fun xm =>
      originalSpatialSiteRoom_shrinkRadius (R xm) (32 * (d₀ : ℝ)) (mul_pos (by norm_num) d₀.property)
        (by linarith only [hwide xm, d₀.property])))
    (i : ↥E₀c.labels) (U : Set (E n))
    (hObs : (E₀c.equation (fun xm => originalSpatialSiteRoom_shrinkRadius (R xm) (32 * (d₀ : ℝ))
      (mul_pos (by norm_num) d₀.property) (by linarith only [hwide xm, d₀.property])) i).domain ⊆ U) :
    ((reachedGaussianPartition_withDemand R T_unit hTsmooth d₀ hwide E₀c).equation
      (fun xm => originalSpatialSiteRoom_withDemand (R xm) T_unit (hTsmooth (own xm)) d₀ (hwide xm)) i).domain ⊆ U := by
  rw [equation_domain_eq]
  rw [equation_domain_eq] at hObs
  rw [originalSpatialSiteRoom_withDemand_radius (R i.val) T_unit (hTsmooth (own i.val)) d₀ (hwide i.val)]
  exact hObs

private theorem withDemand_polynomialGaussianBounds {n : ℕ} {L Hh M : Type*} {S : Type} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, E n) M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {i : L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {laws : Hh → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : Hh → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {a : ℝ} {xm : M}
    (R : OriginalSpatialSiteRoom (h := criticalDim n - n) site i tensor met laws bodies a xm)
    (T_unit : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M))
    (hTsmooth : ContDiffOn ℝ ∞ (chartTensorField (site.chart i) T_unit.val) (site.chart i).target)
    (d₀ : {t : ℝ // 0 < t}) (hwide : 256 * (d₀ : ℝ) < R.radius)
    {rad rate value : ℝ}
    (hD : R.packet.PolynomialGaussianBounds rad rate value) :
    (originalSpatialSiteRoom_withDemand R T_unit hTsmooth d₀ hwide).packet.PolynomialGaussianBounds rad rate value :=
  fun z hz => hD z (originalSpatialSiteRoom_withDemand_window_subset R T_unit hTsmooth d₀ hwide hz)

private theorem withDemand_commonHaar_mass {n : ℕ} {L Hh M : Type*} {S : Type} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, E n) M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {i : L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {laws : Hh → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : Hh → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {a : ℝ} {xm : M}
    (R : OriginalSpatialSiteRoom (h := criticalDim n - n) site i tensor met laws bodies a xm)
    (T_unit : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M))
    (hTsmooth : ContDiffOn ℝ ∞ (chartTensorField (site.chart i) T_unit.val) (site.chart i).target)
    (d₀ : {t : ℝ // 0 < t}) (hwide : 256 * (d₀ : ℝ) < R.radius)
    {mass : ℝ}
    (hM : (compactMaterialHaar R.packet.commonBody R.packet.commonHaar).real Set.univ ≤ mass) :
    (compactMaterialHaar
      (originalSpatialSiteRoom_withDemand R T_unit hTsmooth d₀ hwide).packet.commonBody
      (originalSpatialSiteRoom_withDemand R T_unit hTsmooth d₀ hwide).packet.commonHaar).real Set.univ ≤ mass :=
  hM

private theorem withDemand_sheet_density {n : ℕ} {L Hh M : Type*} {S : Type} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, E n) M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {i : L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {laws : Hh → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : Hh → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {a : ℝ} {xm : M}
    (R : OriginalSpatialSiteRoom (h := criticalDim n - n) site i tensor met laws bodies a xm)
    (T_unit : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M))
    (hTsmooth : ContDiffOn ℝ ∞ (chartTensorField (site.chart i) T_unit.val) (site.chart i).target)
    (d₀ : {t : ℝ // 0 < t}) (hwide : 256 * (d₀ : ℝ) < R.radius)
    {mass : ℝ}
    (hS : ∀ c, (R.packet.density c : ℝ) ≤ mass)
    (c : Fin (originalSpatialSiteRoom_withDemand R T_unit hTsmooth d₀ hwide).packet.count) :
    ((originalSpatialSiteRoom_withDemand R T_unit hTsmooth d₀ hwide).packet.density c : ℝ) ≤ mass :=
  hS c

private theorem withDemand_templateRaw_eq {n : ℕ} {L Hh M : Type*} {S : Type} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, E n) M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {i : L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {laws : Hh → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : Hh → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {a : ℝ} {xm : M}
    (R : OriginalSpatialSiteRoom (h := criticalDim n - n) site i tensor met laws bodies a xm)
    (T_unit : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M))
    (hTsmooth : ContDiffOn ℝ ∞ (chartTensorField (site.chart i) T_unit.val) (site.chart i).target)
    (d₀ : {t : ℝ // 0 < t}) (hwide : 256 * (d₀ : ℝ) < R.radius)
    {m₀ : ℕ} (slotsEq : Fin m₀ ≃ Fin R.packet.count) :
    (originalSpatialSiteRoom_withDemand R T_unit hTsmooth d₀ hwide).packet.templateRaw slotsEq =
      R.packet.templateRaw slotsEq :=
  rfl

private theorem withDemand_jointCoefficientPrice {n : ℕ} {L Hh M : Type*} {S : Type} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, E n) M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {i : L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {laws : Hh → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : Hh → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {a : ℝ} {xm : M}
    (R : OriginalSpatialSiteRoom (h := criticalDim n - n) site i tensor met laws bodies a xm)
    (T_unit : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M))
    (hTsmooth : ContDiffOn ℝ ∞ (chartTensorField (site.chart i) T_unit.val) (site.chart i).target)
    (d₀ : {t : ℝ // 0 < t}) (hwide : 256 * (d₀ : ℝ) < R.radius)
    {J₂ : ℕ} {joint : ℝ} {K : Set (E n)}
    (hK : K ⊆ (originalSpatialSiteRoom_withDemand R T_unit hTsmooth d₀ hwide).packet.window)
    (hG : ∀ K', K' ⊆ R.packet.window → R.packet.JointCoefficientPrice J₂ d₀ K' joint) :
    (originalSpatialSiteRoom_withDemand R T_unit hTsmooth d₀ hwide).packet.JointCoefficientPrice J₂ d₀ K joint :=
  hG K (hK.trans (originalSpatialSiteRoom_withDemand_window_subset R T_unit hTsmooth d₀ hwide))

private theorem withDemand_rowJets {n : ℕ} {L Hh M : Type*} {S : Type} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, E n) M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {i : L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {laws : Hh → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : Hh → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {a : ℝ} {xm : M}
    (R : OriginalSpatialSiteRoom (h := criticalDim n - n) site i tensor met laws bodies a xm)
    (T_unit : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M))
    (hTsmooth : ContDiffOn ℝ ∞ (chartTensorField (site.chart i) T_unit.val) (site.chart i).target)
    (d₀ : {t : ℝ // 0 < t}) (hwide : 256 * (d₀ : ℝ) < R.radius)
    {Jₘ ν : ℕ} {rowCost inverseCost : ℝ}
    (hR : WeightedJetBound (Jₘ + 1) d₀ R.packet.window R.normal.row rowCost ∧
      WeightedJetBound (Jₘ + 1) d₀ R.packet.window R.normal.frame 2 ∧
      ∀ z ∈ R.packet.window, FullMetricRowJetPrice met ν inverseCost (R.normal.row z)) :
    let R₂ := originalSpatialSiteRoom_withDemand R T_unit hTsmooth d₀ hwide
    WeightedJetBound (Jₘ + 1) d₀ R₂.packet.window R₂.normal.row rowCost ∧
    WeightedJetBound (Jₘ + 1) d₀ R₂.packet.window R₂.normal.frame 2 ∧
    ∀ z ∈ R₂.packet.window, FullMetricRowJetPrice met ν inverseCost (R₂.normal.row z) := by
  have hSub := originalSpatialSiteRoom_withDemand_window_subset R T_unit hTsmooth d₀ hwide
  exact ⟨⟨hR.1.1, fun k hk z hz => hR.1.2 k hk z (hSub hz)⟩,
    ⟨hR.2.1.1, fun k hk z hz => hR.2.1.2 k hk z (hSub hz)⟩,
    fun z hz => hR.2.2 z (hSub hz)⟩

private theorem withDemand_frozenAngularJets {n : ℕ} {L Hh M : Type*} {S : Type} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, E n) M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {i : L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {laws : Hh → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : Hh → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {a : ℝ} {xm : M}
    (R : OriginalSpatialSiteRoom (h := criticalDim n - n) site i tensor met laws bodies a xm)
    (T_unit : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M))
    (hTsmooth : ContDiffOn ℝ ∞ (chartTensorField (site.chart i) T_unit.val) (site.chart i).target)
    (d₀ : {t : ℝ // 0 < t}) (hwide : 256 * (d₀ : ℝ) < R.radius)
    {deg : ℕ} {angleCost : ℝ}
    (hF : R.packet.FrozenAngularJets deg angleCost) :
    (originalSpatialSiteRoom_withDemand R T_unit hTsmooth d₀ hwide).packet.FrozenAngularJets deg angleCost :=
  fun j c hc => hF j c (originalSpatialSiteRoom_withDemand_window_subset R T_unit hTsmooth d₀ hwide hc)

/-- **Single-Step Band-1 Stage-2 Closure (`stage2_band1_primary_and_mean_of_radial_rooms`)**:
Given ANY smooth unit-normalized fourth-order tensor `T_unit` satisfying `ForcingJet J₂ d₀ ... 1`
together with the **already-selected Band-1 Joint-LLL packets `packets₁`** on `E₀_coarse`
(built BEFORE `T_unit`), unconditionally delivers `raw₂`, `P₀` (strictly `Sum.inr`), `src₂`,
`cover₂`, concrete `mean₀_R`, and `observedVelocityWindow P₀` on both bands. -/
theorem stage2_band1_primary_and_mean_of_radial_rooms {n : ℕ} {M : Type u}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, E n) M]
    {«ι» : Type v} [Fintype «ι»] [DecidableEq «ι»]
    {Test : Type*} [Fintype Test]
    {codim₁ : ℕ} {BIdx F₁ : Type*} [Fintype BIdx] [DecidableEq BIdx]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    (dual : Module.Basis BIdx ℝ (StrongDual ℝ (E n))) (normal : Module.Basis BIdx ℝ F₁)
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M}
    {H₀ : «ι» → Type*}
    {own : M → «ι»} {chart : «ι» → M}
    (stage m order p₂ J₂ degree slots sheets ν : ℕ)
    (rates : Fin 3 → MixedInverseRates) (costs : NativeGridSeedCosts)
    (dimension : Test → ℕ) (exponent : Test → {s : ℝ // 0 < s})
    (meanPosition meanVelocity : ℝ≥0)
    (radius rate value mass joint M₀ γ slow rowCost inverseCost angleCost coord epsAt : ℝ)
    (hradiusNN : 0 ≤ radius) (hratePos : 0 < rate) (hMassOne : 1 ≤ mass)
    (hM₀ : 0 ≤ M₀) (hγ : 0 < γ) (hOneSlow : 1 ≤ slow) (hOneCoord : 1 ≤ coord)
    (hmean0Loss : (costs.mean 0).loss = 0) (hmeanErr : 3 * epsAt ≤ (costs.meanError 0 : ℝ))
    (hcharts : ∀ i, (site.atlas.chart i).toPartialEquiv = extChartAt 𝓘(ℝ, E n) (chart i))
    (hcover : ∀ i, originalCutoffBody site.atlas chart i ⊆ interior (site.window i))
    (par : PhysicalFeedbackParameters n stage)
    (hparEq : par = pricedGridParameters (κ := ℕ ⊕ ℕ) (q := codim₁) j₀ dual normal site.atlas
      ⟨site.window, site.closed, site.inside⟩ stage m rates
      (calibratedSpatialMomentGaussianSeedCosts costs site.atlas
        ⟨site.window, site.closed, site.inside⟩ stage m 1 1 dimension exponent 1 1 1 1))
    (hsiteExp : site.exponent = blockExponent stage + 2 * par.β)
    (hShape : quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc + p₂ + 5 ≤ J₂)
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) (Hh := H₀ (own xm)) site (own xm) j₀ met
      (constRadialLaw H₀ (own xm)) (constRadialBody H₀ (own xm)) (radius * site.amplitude ^ par.β) xm)
    (T_unit : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M))
    (d₀ : {t : ℝ // 0 < t}) (hd₀Eq : (d₀ : ℝ) = Real.sqrt (site.amplitude ^ blockExponent stage))
    (hd₀One : (d₀ : ℝ) ≤ 1)
    (hwide : ∀ xm : M, 256 * (d₀ : ℝ) < (R xm).radius)
    (E₀c : ReachedGaussianPartition
      (H := H₀) (law := constRadialLaw H₀) (body := constRadialBody H₀)
      (fun xm => originalSpatialSiteRoom_shrinkRadius (R xm) (32 * (d₀ : ℝ)) (mul_pos (by norm_num) d₀.property)
        (by linarith only [hwide xm, d₀.property])))
    (hBumpsC : E₀c.PhysicalBumps _ d₀)
    (hDemandJet : ∀ o : «ι», ForcingJet J₂ d₀ (site.chart o).target (site.obs o)
      (chartTensorField (site.chart o) T_unit.val) 1)
    (m₀ : ↥E₀c.labels → ℕ) (slotsEq : ∀ i, Fin (m₀ i) ≃ Fin (R i.val).packet.count)
    (hSize : ∀ i, m₀ i ≤ sheets)
    (hCount : ∀ i : ↥E₀c.labels, (R i.val).packet.count ≤ sheets)
    (hObsDom : ∀ i : ↥E₀c.labels,
      (E₀c.equation (fun xm => originalSpatialSiteRoom_shrinkRadius (R xm) (32 * (d₀ : ℝ))
        (mul_pos (by norm_num) d₀.property) (by linarith only [hwide xm, d₀.property])) i).domain ⊆ site.obs (own i.val))
    (hDamping : ∀ i : ↥E₀c.labels,
      (R i.val).packet.PolynomialGaussianBounds (radius * site.amplitude ^ par.β) rate value)
    (hLawMass : ∀ i : ↥E₀c.labels,
      (compactMaterialHaar (R i.val).packet.commonBody (R i.val).packet.commonHaar).real Set.univ ≤ mass)
    (hSheetMass : ∀ (i : ↥E₀c.labels) a, ((R i.val).packet.density a : ℝ) ≤ mass)
    (hRawNorm : ∀ i : ↥E₀c.labels, ∀ z ∈ (R i.val).packet.window,
      ‖(R i.val).packet.templateRaw (slotsEq i) z‖ ≤ M₀)
    (hRawMargin : ∀ i : ↥E₀c.labels, ∀ z ∈ (R i.val).packet.window, ∀ a : Fin (m₀ i),
      ∀ u : E n, ‖u‖ = 1 →
        let p := (R i.val).packet.templateRaw (slotsEq i) z a
        ∃ q, γ ≤ inner ℝ (p.2.1 (p.1 q)) u)
    (hRawJet : ∀ i : ↥E₀c.labels,
      WeightedJetBound J₂ d₀ (R i.val).packet.window ((R i.val).packet.templateRaw (slotsEq i)) slow)
    (hGaussJet : ∀ (i : ↥E₀c.labels) K, K ⊆ (R i.val).packet.window →
      (R i.val).packet.JointCoefficientPrice J₂ d₀ K joint)
    (hRowJets : ∀ i : ↥E₀c.labels,
      let Jₘ := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc + 2
      WeightedJetBound (Jₘ + 1) d₀ (R i.val).packet.window (R i.val).normal.row rowCost ∧
      WeightedJetBound (Jₘ + 1) d₀ (R i.val).packet.window (R i.val).normal.frame 2 ∧
      ∀ z ∈ (R i.val).packet.window, FullMetricRowJetPrice met ν inverseCost ((R i.val).normal.row z))
    (hFrozen : ∀ i : ↥E₀c.labels, ∀ k ≤ quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc,
      (R i.val).packet.FrozenAngularJets (degree + 1 + k) angleCost)
    (arity : ∀ i : ↥E₀c.labels, Fin (R i.val).packet.count → ℕ)
    (layout : ∀ i, (R i.val).packet.arity = fun j => arity i j + 1)
    (hForward : ∀ i, ‖(nativeMomentEuclidean (fun j => arity i j + 1)).toContinuousLinearMap‖ ≤ coord)
    (hBackward : ∀ i, ‖(nativeMomentEuclidean (fun j => arity i j + 1)).symm.toContinuousLinearMap‖ ≤ coord)
    (hAdmits₂ : ∀ i a,
      (reachedGaussianPartition_withDemand
        (H := H₀) (laws := constRadialLaw H₀) (bodies := constRadialBody H₀)
        R T_unit (fun o => (hDemandJet o).1) d₀ hwide E₀c).admitsBand
        _ order par site.exponent site.amplitude i a)
    (step₁ : {t : ℝ // 0 < t}) (hstep₁ : (step₁ : ℝ) = Real.sqrt site.δ * site.amplitude ^ par.β)
    (packets₁ : ∀ i : ↥E₀c.labels, Fin (Fintype.card (E₀c.chargedGridIndex _ i step₁)) →
      RadialFixedMomentPacket (arity i) degree slots)
    (hBudget₂ :
      let depth := nativeGridFeedbackDepth n stage
      let grade := quarticFeedbackBase m depth (0 : Fin 2).castSucc
      let geometry : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
      let scalar₂ := stage2UniformReserve n sheets M₀ γ hM₀ hγ *
        (1 + ‖integerFeedbackStressRead j₀‖)
      let fees₂ := physicalSolvedSourcePrices site.atlas geometry j₀ J₂ sheets
        (‖integerFeedbackStressRead j₀‖ * 1) mass joint rate value M₀ γ slow scalar₂ hratePos hγ
      let tail₂ : ℝ := 1 + ∑ s : Fin p₂, |(fees₂ (s.val + 1)).2|
      let Ngrid := fixedPrimaryMeshOrder par p₂
      let gridFee := physicalFrozenGridPairFee site.atlas geometry p₂ grade Ngrid sheets par mass
        joint rate value hratePos (fun j => (fees₂ j).2)
      let contFee := physicalPositivePrimaryPairFee site.atlas geometry p₂ grade sheets par mass
        joint rate value hratePos (fun j => (fees₂ j).2)
      let angFee := physicalMomentPairFee site.atlas geometry p₂ grade degree sheets par rate value
        mass angleCost coord hratePos fees₂
      site.amplitude ^ par.β * tail₂ ≤ 1 / 2 ∧
      (radius * site.amplitude ^ par.β) ^ (degree + 1) * angFee ≤ epsAt * site.amplitude ^ (9 / 8 : ℝ) ∧
      ((site.amplitude ^ par.β) ^ (p₂ + 1) + (site.amplitude ^ par.β) ^ Ngrid) * gridFee +
        epsAt * site.amplitude ^ (9 / 8 : ℝ) ≤ 2 * epsAt * site.amplitude ^ (9 / 8 : ℝ) ∧
      contFee * (site.amplitude ^ par.β) ^ (p₂ + 1) ≤ epsAt * site.amplitude ^ (9 / 8 : ℝ))
    (phaseL : (ℕ ⊕ ℕ) → M → ℝ) (waveL : (ℕ ⊕ ℕ) → ℝ) :
    let depth := nativeGridFeedbackDepth n stage
    let grade := quarticFeedbackBase m depth (0 : Fin 2).castSucc
    let geometry : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let site₂ : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M := { site with demand := T_unit }
    let R₂ := fun xm => originalSpatialSiteRoom_withDemand (R xm) T_unit (hDemandJet (own xm)).1 d₀ (hwide xm)
    let E₀₂ := reachedGaussianPartition_withDemand
      (H := H₀) (laws := constRadialLaw H₀) (bodies := constRadialBody H₀)
      R T_unit (fun o => (hDemandJet o).1) d₀ hwide E₀c
    let scalar₂ := stage2UniformReserve n sheets M₀ γ hM₀ hγ *
      (1 + ‖integerFeedbackStressRead j₀‖)
    let d₁ : {t : ℝ // 0 < t} := ⟨Real.sqrt site.δ, Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let band₁ : site.exponent = blockExponent stage ∨ site.exponent = blockExponent stage + 2 * par.β :=
      Or.inr hsiteExp
    let packets₂ : ∀ i : ↥E₀₂.labels, Fin (Fintype.card (E₀₂.chargedGridIndex R₂ i step₁)) →
      RadialFixedMomentPacket (arity i) degree slots := fun i l =>
        packets₁ i (l.cast (chargedGridCard_withDemand_eq
          (H := H₀) (laws := constRadialLaw H₀) (bodies := constRadialBody H₀)
          R T_unit (fun o => (hDemandJet o).1) d₀ hwide E₀c i step₁))
    let atoms₂ := fun i l => ReachedGaussianPartition.radialSiteMomentAtoms (H := H₀) (owner := own)
      R₂ E₀₂ order i (arity i) (layout i) (packets₂ i l)
    let prim₂ := fun i => ReachedGaussianPartition.chargedGridPrimary (H := H₀) (owner := own)
      (law := constRadialLaw H₀) (body := constRadialBody H₀)
      R₂ E₀₂ order p₂ scalar₂ par band₁ i d₁ step₁
    let P₀_left : MixedPhysicalWeight (ℕ ⊕ ℕ) n M :=
      ⟨originalSiteLatticeWeight atoms₂ prim₂ (fun _ => (d₁ : ℝ) ^ 2), sampledPrimaryLabel⟩
    let P₀ : MixedPhysicalWeight (ℕ ⊕ ℕ) n M := relabelPrimaryToRight P₀_left
    ∃ (raw₂ : NativeGridSeedCosts),
      pricedGridParameters (κ := ℕ ⊕ ℕ) (q := codim₁) j₀ dual normal site.atlas geometry stage m rates raw₂ = par ∧
      raw₂.primaryCount.loss = (n : ℝ≥0) * 2 + finiteSpectralCalibration n dimension exponent ∧
      raw₂.primary.loss = ((n : ℝ≥0) * 2 + finiteSpectralCalibration n dimension exponent) +
        quarticFeedbackOrder m depth ∧
      (∀ i, (raw₂.mean i).loss = (costs.mean i).loss) ∧
      raw₂.meanError = costs.meanError ∧
      (raw₂.mean 0).coefficient = max (costs.mean 0).coefficient
        (max (stage2MeanSourceCoeff j₀ site stage m p₂ J₂ sheets rate value mass joint M₀ γ slow
          rowCost inverseCost hratePos hM₀ hγ) (max meanPosition meanVelocity)) ∧
      let bookOut₂ := prepaidGridBook (κ := ℕ ⊕ ℕ) («ι» := «ι») (q := codim₁) (M := M) j₀ dual normal m depth
        (fun j => (rates j).buffered) (raw₂.physicalAtlasPrices site.atlas site.window site.closed site.inside stage m)
        (nativeGridCountRate «ι» n)
      ∃ (src₂ : Fin P₀.weight.count → FixedGaussianMaterial site),
        let phase : (ℕ ⊕ ℕ) → M → ℝ := fun k => match k with
          | Sum.inl a => phaseL (Sum.inl a)
          | Sum.inr b => if hb : b < P₀.weight.count then (src₂ ⟨b, hb⟩).extension.phase else phaseL (Sum.inr b)
        let wave : (ℕ ⊕ ℕ) → ℝ := fun k => match k with
          | Sum.inl a => waveL (Sum.inl a)
          | Sum.inr b => if b < P₀.weight.count then (d₁ : ℝ) ^ 2 else waveL (Sum.inr b)
        let installed := site.withMaterialPhases phase wave
        ∃ (cover₂ : MixedPrimaryCover installed P₀),
          cover₂.countRate = raw₂.primaryCount.coefficient ∧
          cover₂.loss = ((n : ℝ≥0) * 2) * ⟨par.β, par.beta_pos.le⟩ ∧
          (cover₂.loss : ℝ) ≤ (raw₂.primaryCount.loss : ℝ) * (par.β + par.η) ∧
          P₀.weight.mean = 0 ∧
          (∀ a : Fin P₀.weight.count, P₀.label a = Finsupp.single (.inr a.val) 1) ∧
          (∀ l : Fin P₀.weight.count, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ (P₀.weight.imagField l)) ∧
          (∃ mean₀_R : MaterialGridMeanData (q := codim₁) j₀ dual normal site₂ phase wave
              stage m rates raw₂ P₀ P₀ P₀ (0 : Fin 2).castSucc,
            ∀ a z, mean₀_R.value a z =
              ((((grade + 3 : ℕ) : ℝ≥0) * (raw₂.mean 0).coefficient : ℝ≥0) : ℝ) *
                site.δ ^ (-3 / 2 : ℝ)) ∧
          (∀ j : Fin 3, ∀ y : ℝ, (y = blockExponent stage ∨ y = blockExponent stage + 2 * par.β) →
            ∀ o : «ι», ∀ z ∈ site.obs o,
              let v : {t : ℝ // 0 < t} :=
                ⟨Real.sqrt (site.amplitude ^ y), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
              installed.observedVelocityWindow P₀ o (quarticFeedbackSourceOrder m depth j) v
                (bookOut₂.2 0) (par.β + par.η) 0 z) ∧
          (∀ a, cover₂.primary a = .inr a.val) ∧
          ChargedPhaseLayout cover₂ src₂ (E₀₂.chargedGridPhaseData R₂ order step₁ (d₁ : ℝ) atoms₂) ∧
          (∀ a, (src₂ a).source = own (E₀₂.chargedGridRoom R₂ order step₁ atoms₂ a).val ∧
            (src₂ a).body = Metric.closedBall (R₂ (E₀₂.chargedGridRoom R₂ order step₁ atoms₂ a).val).center
              (E₀₂.width (E₀₂.chargedGridRoom R₂ order step₁ atoms₂ a).val) ∧
            (src₂ a).chart.symm '' cover₂.body a ⊆
              tsupport (E₀₂.amplitude R₂ (E₀₂.chargedGridRoom R₂ order step₁ atoms₂ a))) := by
  intro depth grade geometry site₂ R₂ E₀₂ scalar₂ d₁ band₁ packets₂ atoms₂ prim₂ P₀_left P₀
  have hBumps₂ : E₀₂.PhysicalBumps R₂ d₀ :=
    reachedGaussianPartition_withDemand_bumps
      (H := H₀) (laws := constRadialLaw H₀) (bodies := constRadialBody H₀)
      R T_unit (fun o => (hDemandJet o).1) d₀ hwide E₀c d₀ hBumpsC
  have hWinSub (i : ↥E₀₂.labels) : (R₂ i.val).packet.window ⊆ (R i.val).packet.window :=
    originalSpatialSiteRoom_withDemand_window_subset (R i.val) T_unit (hDemandJet (own i.val)).1 d₀ (hwide i.val)
  have hDomSub (i : ↥E₀₂.labels) : (E₀₂.equation R₂ i).domain ⊆ (R₂ i.val).packet.window := (R₂ i.val).subset
  have hCut₂ (i : ↥E₀₂.labels) : (R₂ i.val).ground.cut = physicalGroundCutoff n :=
    originalSpatialSiteRoom_withDemand_cut (R i.val) T_unit (hDemandJet (own i.val)).1 d₀ (hwide i.val)
  have hObsDom₂ (i : ↥E₀₂.labels) : (E₀₂.equation R₂ i).domain ⊆ site.obs (own i.val) :=
    withDemand_equation_domain_subset (H := H₀) (laws := constRadialLaw H₀) (bodies := constRadialBody H₀)
      R T_unit (fun o => (hDemandJet o).1) d₀ hwide E₀c i (site.obs (own i.val)) (hObsDom i)
  have hDamp₂ (i : ↥E₀₂.labels) :
      (R₂ i.val).packet.PolynomialGaussianBounds (radius * site.amplitude ^ par.β) rate value :=
    withDemand_polynomialGaussianBounds (R i.val) T_unit (hDemandJet (own i.val)).1 d₀ (hwide i.val) (hDamping i)
  have hLawMass₂ (i : ↥E₀₂.labels) :
      (compactMaterialHaar (R₂ i.val).packet.commonBody (R₂ i.val).packet.commonHaar).real Set.univ ≤ mass :=
    withDemand_commonHaar_mass (R i.val) T_unit (hDemandJet (own i.val)).1 d₀ (hwide i.val) (hLawMass i)
  have hSheetMass₂ (i : ↥E₀₂.labels) (a : Fin (R₂ i.val).packet.count) :
      ((R₂ i.val).packet.density a : ℝ) ≤ mass :=
    withDemand_sheet_density (R i.val) T_unit (hDemandJet (own i.val)).1 d₀ (hwide i.val) (hSheetMass i) a
  have hRawEq (i : ↥E₀₂.labels) :
      (R₂ i.val).packet.templateRaw (slotsEq i) = (R i.val).packet.templateRaw (slotsEq i) :=
    withDemand_templateRaw_eq (R i.val) T_unit (hDemandJet (own i.val)).1 d₀ (hwide i.val) (slotsEq i)
  have hNorm₂ (i : ↥E₀₂.labels) : ∀ z ∈ (E₀₂.equation R₂ i).domain,
      ‖(R₂ i.val).packet.templateRaw (slotsEq i) z‖ ≤ M₀ := fun z hz => by
    rw [hRawEq i]
    exact hRawNorm i z (hWinSub i (hDomSub i hz))
  have hMargin₂ (i : ↥E₀₂.labels) : ∀ z ∈ (E₀₂.equation R₂ i).domain, ∀ a : Fin (m₀ i),
      ∀ u : E n, ‖u‖ = 1 →
        let p := (R₂ i.val).packet.templateRaw (slotsEq i) z a
        ∃ q, γ ≤ inner ℝ (p.2.1 (p.1 q)) u := fun z hz a u hu => by
    rw [hRawEq i]
    exact hRawMargin i z (hWinSub i (hDomSub i hz)) a u hu
  have hRawJet₂ (i : ↥E₀₂.labels) :
      WeightedJetBound J₂ d₀ (E₀₂.equation R₂ i).domain ((R₂ i.val).packet.templateRaw (slotsEq i)) slow := by
    rw [hRawEq i]
    exact ⟨(hRawJet i).1, fun k hk z hz => (hRawJet i).2 k hk z (hWinSub i (hDomSub i hz))⟩
  have hGaussJet₂ (i : ↥E₀₂.labels) (K : Set (E n)) (hK : K ⊆ (R₂ i.val).packet.window) :
      (R₂ i.val).packet.JointCoefficientPrice J₂ d₀ K joint :=
    withDemand_jointCoefficientPrice (R i.val) T_unit (hDemandJet (own i.val)).1 d₀ (hwide i.val) hK (hGaussJet i)
  have hRowJets₂ (i : ↥E₀₂.labels) :
      let Jₘ := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc + 2
      WeightedJetBound (Jₘ + 1) d₀ (R₂ i.val).packet.window (R₂ i.val).normal.row rowCost ∧
      WeightedJetBound (Jₘ + 1) d₀ (R₂ i.val).packet.window (R₂ i.val).normal.frame 2 ∧
      ∀ z ∈ (R₂ i.val).packet.window, FullMetricRowJetPrice met ν inverseCost ((R₂ i.val).normal.row z) :=
    withDemand_rowJets (R i.val) T_unit (hDemandJet (own i.val)).1 d₀ (hwide i.val) (hRowJets i)
  have hFrozen₂ (i : ↥E₀₂.labels) (k : ℕ) (hk : k ≤ grade) :
      (R₂ i.val).packet.FrozenAngularJets (degree + 1 + k) angleCost :=
    withDemand_frozenAngularJets (R i.val) T_unit (hDemandJet (own i.val)).1 d₀ (hwide i.val) (hFrozen i k hk)
  exact stage2_band1_primary_and_mean_on_room (codim₁ := codim₁) dual normal T_unit
    stage m order p₂ J₂ degree slots sheets ν rates costs dimension exponent
    meanPosition meanVelocity radius rate value mass joint M₀ γ slow rowCost inverseCost
    angleCost coord epsAt hradiusNN hratePos hMassOne hM₀ hγ hOneSlow hOneCoord
    hmean0Loss hmeanErr hcharts hcover par hparEq hsiteExp hShape R₂ E₀₂ d₀ hd₀Eq hd₀One
    hBumps₂ hDemandJet m₀ slotsEq hSize hCount hCut₂ hObsDom₂ hDamp₂ hLawMass₂ hSheetMass₂
    hNorm₂ hMargin₂ hRawJet₂ hGaussJet₂ hRowJets₂ hFrozen₂ arity layout hForward hBackward
    hAdmits₂ step₁ hstep₁ packets₂ hBudget₂ phaseL waveL

end Stage2Band1

end CriticalEmbedding.Feedback.Neon2TwoBandStage2Bridge
