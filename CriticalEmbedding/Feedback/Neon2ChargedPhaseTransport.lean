import CriticalEmbedding.Feedback.Neon2TwoBandRoomTransport
import CriticalEmbedding.Feedback.Neon2Stage2MarkFrequency
import CriticalEmbedding.Coefficients.NativeRadialMomentSlotGrids

/-!
# Charged Phase Transport across Zero-Cost Demand Replacement (`Neon2ChargedPhaseTransport`)

Modular zero-blocker lemma extracted from `Neon2TwoBandStage2Bridge.lean`, proving exact
`chargedGridPhaseData` agreement between `E₀_coarse` (used in Joint LLL before `T_unit`)
and `E₀₂ := reachedGaussianPartition_withDemand ... E₀c` (used in Stage 2) on the exact
same Band-1 packets `packets₁`:
- `chargedGridCard_withDemand_eq`
- `chargedGridPhaseData_withDemand_eq`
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

section ChargedPhaseTransport

/-- Exact cardinality invariance of `chargedGridIndex` under `withDemand`. -/
theorem chargedGridCard_withDemand_eq {n : ℕ} {L M : Type*} {H : L → Type*} {S : Type} [Fintype L]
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

private theorem withDemand_original_frequency_eq {n : ℕ} {L Hh M : Type*} {S : Type} [Fintype L]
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
    (j : Fin R.packet.count) (θ : R.packet.commonBody) (z : E n) :
    let R₂ := originalSpatialSiteRoom_withDemand R T_unit hTsmooth d₀ hwide
    (R₂.packet.original j).frequency
      (z, (R₂.packet.original j).offset z + R₂.packet.samplingRadius • (R₂.packet.key j θ).val) =
    (R.packet.original j).frequency
      (z, (R.packet.original j).offset z + R.packet.samplingRadius • (R.packet.key j θ).val) :=
  rfl

private theorem equivFin_symm_eq_of_val {α : Type*} (i₁ i₂ : Fintype α)
    (ℓ₁ : Fin (@Fintype.card α i₁)) (ℓ₂ : Fin (@Fintype.card α i₂))
    (hVal : ℓ₁.val = ℓ₂.val) :
    (@Fintype.equivFin α i₁).symm ℓ₁ = (@Fintype.equivFin α i₂).symm ℓ₂ := by
  have hI : i₁ = i₂ := Subsingleton.elim i₁ i₂
  subst hI
  exact congrArg (@Fintype.equivFin α i₁).symm (Fin.ext hVal)

private theorem equivFin_symm_eq_of_type_eq {α β : Type _} [iα : Fintype α] [iβ : Fintype β]
    (h : α = β) (a : Fin (@Fintype.card α iα)) (b : Fin (@Fintype.card β iβ))
    (hab : a.val = b.val) :
    h ▸ (@Fintype.equivFin α iα).symm a = (@Fintype.equivFin β iβ).symm b := by
  subst h
  exact equivFin_symm_eq_of_val iα iβ a b hab

private theorem sigmaFin_equivFin_symm_eq {I₁ I₂ : Type _} [i₁ : Fintype I₁] [i₂ : Fintype I₂]
    (hI : I₁ = I₂)
    {n₁ : I₁ → ℕ} {n₂ : I₂ → ℕ}
    (h : ∀ i : I₁, n₁ i = n₂ (hI ▸ i))
    {c₁ : (Σ i : I₁, Fin (n₁ i)) → ℕ} {c₂ : (Σ i : I₂, Fin (n₂ i)) → ℕ}
    (hc : ∀ q : (Σ i : I₁, Fin (n₁ i)), c₁ q = c₂ ⟨hI ▸ q.1, q.2.cast (h q.1)⟩)
    (k₁ : Fin (Fintype.card (Σ q : (Σ i : I₁, Fin (n₁ i)), Fin 1 × Fin (c₁ q))))
    (k₂ : Fin (Fintype.card (Σ q : (Σ i : I₂, Fin (n₂ i)), Fin 1 × Fin (c₂ q))))
    (hVal : k₁.val = k₂.val) :
    let e₁ := (Fintype.equivFin (Σ q : (Σ i : I₁, Fin (n₁ i)), Fin 1 × Fin (c₁ q))).symm k₁
    let e₂ := (Fintype.equivFin (Σ q : (Σ i : I₂, Fin (n₂ i)), Fin 1 × Fin (c₂ q))).symm k₂
    (⟨⟨hI ▸ e₁.1.1, e₁.1.2.cast (h e₁.1.1)⟩, e₁.2.1, e₁.2.2.cast (hc e₁.1)⟩ :
      Σ q : (Σ i : I₂, Fin (n₂ i)), Fin 1 × Fin (c₂ q)) = e₂ := by
  subst hI
  have hInst : i₁ = i₂ := Subsingleton.elim i₁ i₂
  subst hInst
  have hn : n₁ = n₂ := funext h
  subst hn
  have hc' : c₁ = c₂ := funext fun ⟨i, l⟩ => by
    have hq := hc ⟨i, l⟩
    simpa using hq
  subst hc'
  have hEq : (Fintype.equivFin _).symm k₁ = (Fintype.equivFin _).symm k₂ :=
    equivFin_symm_eq_of_val _ _ k₁ k₂ hVal
  have hCast : ∀ (e : Σ q : (Σ i : I₁, Fin (n₁ i)), Fin 1 × Fin (c₁ q)),
      (⟨⟨e.1.1, e.1.2.cast (h e.1.1)⟩, e.2.1, e.2.2.cast (hc e.1)⟩ :
        Σ q : (Σ i : I₁, Fin (n₁ i)), Fin 1 × Fin (c₁ q)) = e :=
    fun ⟨⟨_, _⟩, _, _⟩ => rfl
  exact (hCast _).trans hEq

private theorem chargedGridPhaseAt_eq {n : ℕ} {L M : Type*} {H : L → Type*} {S : Type} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, E n) M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {own : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {laws : ∀ i, H i → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : ∀ i, H i → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {a : ℝ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site (own xm) tensor met
      (laws (own xm)) (bodies (own xm)) a xm)
    (E₀ : ReachedGaussianPartition R)
    (order : ℕ) (step : {t : ℝ // 0 < t}) (d : ℝ)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (i : ↥E₀.labels) (l : Fin (Fintype.card (E₀.chargedGridIndex R i step)))
    (z₀ : Fin 1) (s : Fin (atoms i l).count) :
    E₀.chargedGridPhaseAt R order step d atoms ⟨⟨i, l⟩, z₀, s⟩ =
      let pick := (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l
      let c := physicalLatticeSite (step : ℝ) pick.2.val
      (own i.val, c, (((E₀.gaussian R order i).menu pick.1).mark ((atoms i l).point s) (d, c)).frequency) :=
  rfl

private theorem chargedGridPhaseData_eq_at {n : ℕ} {L M : Type*} {H : L → Type*} {S : Type} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, E n) M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {own : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {laws : ∀ i, H i → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : ∀ i, H i → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {a : ℝ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site (own xm) tensor met
      (laws (own xm)) (bodies (own xm)) a xm)
    (E₀ : ReachedGaussianPartition R)
    (order : ℕ) (step : {t : ℝ // 0 < t}) (d : ℝ)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (k : Fin (Fintype.card (Σ q : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))),
      Fin 1 × Fin (atoms q.1 q.2).count))) :
    E₀.chargedGridPhaseData R order step d atoms k =
      E₀.chargedGridPhaseAt R order step d atoms ((Fintype.equivFin _).symm k) := by
  unfold ReachedGaussianPartition.chargedGridPhaseData
  exact congrArg (E₀.chargedGridPhaseAt R order step d atoms)
    (equivFin_symm_eq_of_val _ _ k k rfl)

private theorem radialSiteMomentAtoms_point_eq {n : ℕ} {L M : Type*} {H : L → Type*} {S : Type} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, E n) M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {own : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S} {a : ℝ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) (Hh := H (own xm)) site (own xm) tensor met
      (constRadialLaw H (own xm)) (constRadialBody H (own xm)) a xm)
    (E₀ : ReachedGaussianPartition (H := H) (law := constRadialLaw H) (body := constRadialBody H) R)
    (order degree slots : ℕ) (i : ↥E₀.labels)
    (arity : Fin (R i.val).packet.count → ℕ)
    (layout : (R i.val).packet.arity = fun j => arity j + 1)
    (packet : RadialFixedMomentPacket arity degree slots) (s : Fin slots) :
    (ReachedGaussianPartition.radialSiteMomentAtoms (H := H) (owner := own)
      R E₀ order i arity layout packet).point s =
    radialMomentCommonRead (R i.val).packet.sheet (R i.val).packet.arity arity layout (packet.rule.node s) :=
  rfl

private theorem chargedGridIndex_withDemand_eq {n : ℕ} {L M : Type*} {H : L → Type*} {S : Type} [Fintype L]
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
    (reachedGaussianPartition_withDemand R T_unit hTsmooth d₀ hwide E₀c).chargedGridIndex
      (fun xm => originalSpatialSiteRoom_withDemand (R xm) T_unit (hTsmooth (own xm)) d₀ (hwide xm)) i step₁ =
    E₀c.chargedGridIndex
      (fun xm => originalSpatialSiteRoom_shrinkRadius (R xm) (32 * (d₀ : ℝ)) (mul_pos (by norm_num) d₀.property)
        (by linarith only [hwide xm, d₀.property])) i step₁ := by
  dsimp only [ReachedGaussianPartition.chargedGridIndex]
  rfl

private theorem chargedGridPhaseAt_withDemand_eq {n : ℕ} {L M : Type*} {H : L → Type*} {S : Type} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, E n) M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {own : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S} {a : ℝ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) (Hh := H (own xm)) site (own xm) tensor met
      (constRadialLaw H (own xm)) (constRadialBody H (own xm)) a xm)
    (T_unit : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M))
    (hTsmooth : ∀ o : L, ContDiffOn ℝ ∞ (chartTensorField (site.chart o) T_unit.val) (site.chart o).target)
    (d₀ : {t : ℝ // 0 < t}) (hwide : ∀ xm : M, 256 * (d₀ : ℝ) < (R xm).radius)
    (E₀c : ReachedGaussianPartition (H := H) (law := constRadialLaw H) (body := constRadialBody H)
      (fun xm => originalSpatialSiteRoom_shrinkRadius (R xm) (32 * (d₀ : ℝ))
        (mul_pos (by norm_num) d₀.property) (by linarith only [hwide xm, d₀.property])))
    (order degree slots : ℕ) (step₁ : {t : ℝ // 0 < t}) (d₁ : ℝ)
    (arity : ∀ i : ↥E₀c.labels, Fin (R i.val).packet.count → ℕ)
    (layout : ∀ i, (R i.val).packet.arity = fun j => arity i j + 1)
    (packets₁ : ∀ i : ↥E₀c.labels, Fin (Fintype.card (E₀c.chargedGridIndex _ i step₁)) →
      RadialFixedMomentPacket (arity i) degree slots)
    (i : ↥E₀c.labels)
    (l₂ : Fin (Fintype.card ((reachedGaussianPartition_withDemand (H := H)
      (laws := constRadialLaw H) (bodies := constRadialBody H)
      R T_unit hTsmooth d₀ hwide E₀c).chargedGridIndex
      (fun xm => originalSpatialSiteRoom_withDemand (R xm) T_unit (hTsmooth (own xm)) d₀ (hwide xm)) i step₁)))
    (z₀ : Fin 1) (s : Fin slots) :
    let R_c := fun xm => originalSpatialSiteRoom_shrinkRadius (R xm) (32 * (d₀ : ℝ))
      (mul_pos (by norm_num) d₀.property) (by linarith only [hwide xm, d₀.property])
    let R₂ := fun xm => originalSpatialSiteRoom_withDemand (R xm) T_unit (hTsmooth (own xm)) d₀ (hwide xm)
    let E₀₂ := reachedGaussianPartition_withDemand (H := H) (laws := constRadialLaw H) (bodies := constRadialBody H)
      R T_unit hTsmooth d₀ hwide E₀c
    let l₁ : Fin (Fintype.card (E₀c.chargedGridIndex R_c i step₁)) :=
      l₂.cast (chargedGridCard_withDemand_eq (H := H) (laws := constRadialLaw H) (bodies := constRadialBody H)
        R T_unit hTsmooth d₀ hwide E₀c i step₁)
    let packets₂ : ∀ j : ↥E₀₂.labels, Fin (Fintype.card (E₀₂.chargedGridIndex R₂ j step₁)) →
      RadialFixedMomentPacket (arity j) degree slots := fun j l =>
        packets₁ j (l.cast (chargedGridCard_withDemand_eq (H := H) (laws := constRadialLaw H) (bodies := constRadialBody H)
          R T_unit hTsmooth d₀ hwide E₀c j step₁))
    let atoms₁ := fun j l => ReachedGaussianPartition.radialSiteMomentAtoms (H := H) (owner := own)
      R_c E₀c order j (arity j) (layout j) (packets₁ j l)
    let atoms₂ := fun j l => ReachedGaussianPartition.radialSiteMomentAtoms (H := H) (owner := own)
      R₂ E₀₂ order j (arity j) (layout j) (packets₂ j l)
    E₀₂.chargedGridPhaseAt R₂ order step₁ d₁ atoms₂ ⟨⟨i, l₂⟩, z₀, s⟩ =
      E₀c.chargedGridPhaseAt R_c order step₁ d₁ atoms₁ ⟨⟨i, l₁⟩, z₀, s⟩ := by
  intro R_c R₂ E₀₂ l₁ packets₂ atoms₁ atoms₂
  let pick₂ := (Fintype.equivFin (E₀₂.chargedGridIndex R₂ i step₁)).symm l₂
  let pick₁ := (Fintype.equivFin (E₀c.chargedGridIndex R_c i step₁)).symm l₁
  have hIdxEq := chargedGridIndex_withDemand_eq (H := H) (laws := constRadialLaw H) (bodies := constRadialBody H)
    R T_unit hTsmooth d₀ hwide E₀c i step₁
  have hPick : pick₂ = pick₁ := by
    have hE := equivFin_symm_eq_of_type_eq hIdxEq l₂ l₁ rfl
    have hCast : ∀ {α β : Type _} (h : α = β) (x : α) (y : β), h ▸ x = y → HEq x y := by
      rintro α _ rfl x y hxy
      exact heq_of_eq hxy
    exact eq_of_heq (hCast hIdxEq pick₂ pick₁ hE)
  let center := physicalLatticeSite (step₁ : ℝ) pick₁.2.val
  have hInBall : center ∈ Metric.closedBall (R_c i.val).center (E₀c.width i.val) :=
    (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step₁ _).mp pick₁.2.property
  have hInActiveC : center ∈ (R_c i.val).active := ((E₀c.buffer i.val).2 hInBall).1
  have hInActive2 : center ∈ (R₂ i.val).active := by
    change center ∈ Metric.ball (R₂ i.val).center (R₂ i.val).radius
    rw [originalSpatialSiteRoom_withDemand_radius (R i.val) T_unit (hTsmooth (own i.val)) d₀ (hwide i.val)]
    exact hInActiveC
  rw [chargedGridPhaseAt_eq (H := H) (own := own) R₂ E₀₂ order step₁ d₁ atoms₂ i l₂ z₀ s,
      chargedGridPhaseAt_eq (H := H) (own := own) R_c E₀c order step₁ d₁ atoms₁ i l₁ z₀ s]
  dsimp only []
  have hCenterEq : physicalLatticeSite (step₁ : ℝ) pick₂.2.val = center :=
    congrArg (fun p => physicalLatticeSite (step₁ : ℝ) p.2.val) hPick
  have hFreq2 :
      (((E₀₂.gaussian R₂ order i).menu pick₂.1).mark ((atoms₂ i l₂).point s)
        (d₁, physicalLatticeSite (step₁ : ℝ) pick₂.2.val)).frequency =
      (((E₀₂.gaussian R₂ order i).menu pick₁.1).mark ((atoms₂ i l₂).point s) (d₁, center)).frequency :=
    congrArg
      (fun p : E₀c.chargedGridIndex R_c i step₁ =>
        (((E₀₂.gaussian R₂ order i).menu p.1).mark ((atoms₂ i l₂).point s)
          (d₁, physicalLatticeSite (step₁ : ℝ) p.2.val)).frequency)
      hPick
  have hPt2 := radialSiteMomentAtoms_point_eq (H := H) (own := own) R₂ E₀₂ order degree slots i
    (arity i) (layout i) (packets₂ i l₂) s
  have hPt1 := radialSiteMomentAtoms_point_eq (H := H) (own := own) R_c E₀c order degree slots i
    (arity i) (layout i) (packets₁ i l₁) s
  have hAtPt : (atoms₂ i l₂).point s = (atoms₁ i l₁).point s :=
    hPt2.trans hPt1.symm
  have hMark2 := gaussian_mark_frequency_eq (R₂ i.val)
    (materialChartPart (site.chart (own i.val)) (E₀₂.part i))
    (E₀₂.charts i).1 (E₀₂.charts i).2.1 (E₀₂.charts i).2.2.1 order
    pick₁.1 ((atoms₂ i l₂).point s) center hInActive2 d₁
  have hMark1 := gaussian_mark_frequency_eq (R_c i.val)
    (materialChartPart (site.chart (own i.val)) (E₀c.part i))
    (E₀c.charts i).1 (E₀c.charts i).2.1 (E₀c.charts i).2.2.1 order
    pick₁.1 ((atoms₁ i l₁).point s) center hInActiveC d₁
  have hOrig2 := withDemand_original_frequency_eq (R i.val) T_unit (hTsmooth (own i.val)) d₀ (hwide i.val)
    pick₁.1 ((atoms₁ i l₁).point s) center
  have hRewrite :
      ((R₂ i.val).packet.original pick₁.1).frequency
        (center, ((R₂ i.val).packet.original pick₁.1).offset center +
          (R₂ i.val).packet.samplingRadius • ((R₂ i.val).packet.key pick₁.1 ((atoms₂ i l₂).point s)).val) =
      ((R₂ i.val).packet.original pick₁.1).frequency
        (center, ((R₂ i.val).packet.original pick₁.1).offset center +
          (R₂ i.val).packet.samplingRadius • ((R₂ i.val).packet.key pick₁.1 ((atoms₁ i l₁).point s)).val) :=
    congrArg
      (fun θ : (R₂ i.val).packet.commonBody =>
        ((R₂ i.val).packet.original pick₁.1).frequency
          (center, ((R₂ i.val).packet.original pick₁.1).offset center +
            (R₂ i.val).packet.samplingRadius • ((R₂ i.val).packet.key pick₁.1 θ).val))
      hAtPt
  refine Prod.ext rfl (Prod.ext hCenterEq ?_)
  exact hFreq2.trans (hMark2.trans (hRewrite.trans (hOrig2.trans hMark1.symm)))

set_option backward.isDefEq.respectTransparency true in
/-- Exact `chargedGridPhaseData` agreement between `E₀_coarse` (used in Joint LLL before `T_unit`)
and `E₀₂ := reachedGaussianPartition_withDemand ... E₀c` (used in Stage 2) on the exact same
Band-1 packets `packets₁`! -/
theorem chargedGridPhaseData_withDemand_eq {n : ℕ} {L M : Type*} {H : L → Type*} {S : Type} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, E n) M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {own : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S} {a : ℝ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) (Hh := H (own xm)) site (own xm) tensor met
      (constRadialLaw H (own xm)) (constRadialBody H (own xm)) a xm)
    (T_unit : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M))
    (hTsmooth : ∀ o : L, ContDiffOn ℝ ∞ (chartTensorField (site.chart o) T_unit.val) (site.chart o).target)
    (d₀ : {t : ℝ // 0 < t}) (hwide : ∀ xm : M, 256 * (d₀ : ℝ) < (R xm).radius)
    (E₀c : ReachedGaussianPartition (H := H) (law := constRadialLaw H) (body := constRadialBody H)
      (fun xm => originalSpatialSiteRoom_shrinkRadius (R xm) (32 * (d₀ : ℝ))
        (mul_pos (by norm_num) d₀.property) (by linarith only [hwide xm, d₀.property])))
    (order degree slots : ℕ) (step₁ : {t : ℝ // 0 < t}) (d₁ : ℝ)
    (arity : ∀ i : ↥E₀c.labels, Fin (R i.val).packet.count → ℕ)
    (layout : ∀ i, (R i.val).packet.arity = fun j => arity i j + 1)
    (packets₁ : ∀ i : ↥E₀c.labels, Fin (Fintype.card (E₀c.chargedGridIndex _ i step₁)) →
      RadialFixedMomentPacket (arity i) degree slots) :
    let R_c := fun xm => originalSpatialSiteRoom_shrinkRadius (R xm) (32 * (d₀ : ℝ))
      (mul_pos (by norm_num) d₀.property) (by linarith only [hwide xm, d₀.property])
    let R₂ := fun xm => originalSpatialSiteRoom_withDemand (R xm) T_unit (hTsmooth (own xm)) d₀ (hwide xm)
    let E₀₂ := reachedGaussianPartition_withDemand (H := H) (laws := constRadialLaw H) (bodies := constRadialBody H)
      R T_unit hTsmooth d₀ hwide E₀c
    let packets₂ : ∀ i : ↥E₀₂.labels, Fin (Fintype.card (E₀₂.chargedGridIndex R₂ i step₁)) →
      RadialFixedMomentPacket (arity i) degree slots := fun i l =>
        packets₁ i (l.cast (chargedGridCard_withDemand_eq (H := H) (laws := constRadialLaw H) (bodies := constRadialBody H)
          R T_unit hTsmooth d₀ hwide E₀c i step₁))
    let atoms₁ := fun i l => ReachedGaussianPartition.radialSiteMomentAtoms (H := H) (owner := own)
      R_c E₀c order i (arity i) (layout i) (packets₁ i l)
    let atoms₂ := fun i l => ReachedGaussianPartition.radialSiteMomentAtoms (H := H) (owner := own)
      R₂ E₀₂ order i (arity i) (layout i) (packets₂ i l)
    ∀ (k₂ : Fin (Fintype.card (Σ q : (Σ i : ↥E₀₂.labels, Fin (Fintype.card (E₀₂.chargedGridIndex R₂ i step₁))),
        Fin 1 × Fin (atoms₂ q.1 q.2).count)))
      (k₁ : Fin (Fintype.card (Σ q : (Σ i : ↥E₀c.labels, Fin (Fintype.card (E₀c.chargedGridIndex R_c i step₁))),
        Fin 1 × Fin (atoms₁ q.1 q.2).count))),
      k₂.val = k₁.val →
      E₀₂.chargedGridPhaseData R₂ order step₁ d₁ atoms₂ k₂ =
        E₀c.chargedGridPhaseData R_c order step₁ d₁ atoms₁ k₁ := by
  intro R_c R₂ E₀₂ packets₂ atoms₁ atoms₂ k₂ k₁ hVal
  let layout₂ := Σ q : (Σ i : ↥E₀₂.labels, Fin (Fintype.card (E₀₂.chargedGridIndex R₂ i step₁))),
    Fin 1 × Fin (atoms₂ q.1 q.2).count
  let layout₁ := Σ q : (Σ i : ↥E₀c.labels, Fin (Fintype.card (E₀c.chargedGridIndex R_c i step₁))),
    Fin 1 × Fin (atoms₁ q.1 q.2).count
  let e₂ : layout₂ := (Fintype.equivFin layout₂).symm k₂
  let e₁ : layout₁ := (Fintype.equivFin layout₁).symm k₁
  have hNode :
      (⟨⟨e₂.1.1, e₂.1.2.cast (chargedGridCard_withDemand_eq (H := H)
        (laws := constRadialLaw H) (bodies := constRadialBody H)
        R T_unit hTsmooth d₀ hwide E₀c e₂.1.1 step₁)⟩, e₂.2.1, e₂.2.2⟩ : layout₁) = e₁ :=
    sigmaFin_equivFin_symm_eq (I₁ := ↥E₀₂.labels) (I₂ := ↥E₀c.labels) rfl
      (n₁ := fun i => Fintype.card (E₀₂.chargedGridIndex R₂ i step₁))
      (n₂ := fun i => Fintype.card (E₀c.chargedGridIndex R_c i step₁))
      (fun i => chargedGridCard_withDemand_eq (H := H) (laws := constRadialLaw H) (bodies := constRadialBody H)
        R T_unit hTsmooth d₀ hwide E₀c i step₁)
      (c₁ := fun q => (atoms₂ q.1 q.2).count)
      (c₂ := fun q => (atoms₁ q.1 q.2).count)
      (fun _ => rfl)
      k₂ k₁ hVal
  have hL : E₀₂.chargedGridPhaseData R₂ order step₁ d₁ atoms₂ k₂ =
      E₀₂.chargedGridPhaseAt R₂ order step₁ d₁ atoms₂ e₂ :=
    chargedGridPhaseData_eq_at (H := H) (own := own) R₂ E₀₂ order step₁ d₁ atoms₂ k₂
  have hR : E₀c.chargedGridPhaseData R_c order step₁ d₁ atoms₁ k₁ =
      E₀c.chargedGridPhaseAt R_c order step₁ d₁ atoms₁ e₁ :=
    chargedGridPhaseData_eq_at (H := H) (own := own) R_c E₀c order step₁ d₁ atoms₁ k₁
  have hStep : E₀₂.chargedGridPhaseAt R₂ order step₁ d₁ atoms₂ e₂ =
      E₀c.chargedGridPhaseAt R_c order step₁ d₁ atoms₁
        ⟨⟨e₂.1.1, e₂.1.2.cast (chargedGridCard_withDemand_eq (H := H)
          (laws := constRadialLaw H) (bodies := constRadialBody H)
          R T_unit hTsmooth d₀ hwide E₀c e₂.1.1 step₁)⟩, e₂.2.1, e₂.2.2⟩ :=
    chargedGridPhaseAt_withDemand_eq (H := H) (own := own)
      R T_unit hTsmooth d₀ hwide E₀c order degree slots step₁ d₁ arity layout packets₁
      e₂.1.1 e₂.1.2 e₂.2.1 e₂.2.2
  exact hL.trans (hStep.trans ((congrArg (E₀c.chargedGridPhaseAt R_c order step₁ d₁ atoms₁) hNode).trans hR.symm))

end ChargedPhaseTransport

end CriticalEmbedding.Feedback.Neon2TwoBandStage2Bridge
