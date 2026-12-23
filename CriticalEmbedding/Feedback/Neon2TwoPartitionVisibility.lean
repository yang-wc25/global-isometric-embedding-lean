import CriticalEmbedding.Feedback.Neon2TwoPartitionVisibilityCore

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option profiler true
set_option profiler.threshold 500
set_option maxHeartbeats 800000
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

attribute [local irreducible] twoPartitionEnlargedSpan twoPartitionEnlargedWindow
  chargedVisibleClusterZone twoPartitionWideBand1Phase twoPartitionWaveRegister
  twoPartitionPhaseRegister fourierCellPrimaryPalette registeredClusterTests
  quarticOccurrenceWord physicalGridSourceBody materialGridRadius physicalLatticeSite
  ReachedGaussianPartition.chargedGridPhaseData ReachedGaussianPartition.chargedGridPrimary

universe u v

/-! ## Section 3b: Existential Wrapper for Two-Partition Visible Radial Cell Words -/

section TwoPartitionVisibilityAndDet

private lemma equivFin_symm_eq_of_val {α : Type*} (i₁ i₂ : Fintype α)
    (x : Fin (@Fintype.card α i₁)) (y : Fin (@Fintype.card α i₂)) (h : x.val = y.val) :
    (@Fintype.equivFin α i₁).symm x = (@Fintype.equivFin α i₂).symm y := by
  cases Subsingleton.elim i₁ i₂
  exact congrArg (@Fintype.equivFin α i₁).symm (Fin.ext h)

/-- **Two-Partition Visible Radial Cell Words (Enlarged 1-Hop / 2-Hop Windows)**:
Generalizes `ReachedGaussianPartition.charged_visible_radial_cell_words` to TWO INDEPENDENT PARTITIONS
Band 0 `(R₀, E₀, w₀)` on `Sum.inl` ⊕ Band 1 `(R₁, E₁, w₁)` on `Sum.inr` with arbitrary pre-state
enlarged cell-palette constants `C_cell_0, C_cell_1 ≥ 0`! -/
theorem twoPartition_visible_radial_cell_words
    {n h : ℕ} {L M : Type*} {H₀ H₁ : L → Type*} {S : Type}
    [Fintype L] [DecidableEq L]
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner₀ owner₁ : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {r₀ r₁ : ℝ}
    (R₀ : ∀ xm : M, OriginalSpatialSiteRoom (h := h) (Hh := H₀ (owner₀ xm)) site (owner₀ xm) tensor metric
      (nativeRadialLaws (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k => nativeSamplingUnitBall k)) r₀ xm)
    (E₀ : ReachedGaussianPartition (H := H₀) (owner := owner₀)
      (law := fun i => nativeRadialLaws (fun (_ : H₀ i) k => (volume : Measure (NativeMarkSource 96 k))))
      (body := fun i => nativeRadialBodies (fun (_ : H₀ i) k => nativeSamplingUnitBall k)) R₀)
    (R₁ : ∀ xm : M, OriginalSpatialSiteRoom (h := h) (Hh := H₁ (owner₁ xm)) site (owner₁ xm) tensor metric
      (nativeRadialLaws (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k => nativeSamplingUnitBall k)) r₁ xm)
    (E₁ : ReachedGaussianPartition (H := H₁) (owner := owner₁)
      (law := fun i => nativeRadialLaws (fun (_ : H₁ i) k => (volume : Measure (NativeMarkSource 96 k))))
      (body := fun i => nativeRadialBodies (fun (_ : H₁ i) k => nativeSamplingUnitBall k)) R₁)
    (order₀ p₀ N₀ sheets₀ degree₀ slots₀ : ℕ) (C₀ : ℝ)
    (order₁ p₁ N₁ sheets₁ degree₁ slots₁ : ℕ) (C₁ : ℝ)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (step₀ step₁ : {s : ℝ // 0 < s})
    (spacing₀ : (step₀ : ℝ) = Real.sqrt (site.amplitude ^ blockExponent stage) * site.amplitude ^ par.β)
    (spacing₁ : (step₁ : ℝ) = Real.sqrt (site.amplitude ^ (blockExponent stage + 2 * par.β)) * site.amplitude ^ par.β)
    (w₀ w₁ : {s : ℝ // 0 < s})
    (widthEq₀ : (w₀ : ℝ) = 33 * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128)
    (hwLe : (w₁ : ℝ) ≤ (w₀ : ℝ))
    (within₀ : Real.sqrt (site.amplitude ^ blockExponent stage) ≤ (w₀ : ℝ))
    (within₁ : Real.sqrt (site.amplitude ^ (blockExponent stage + 2 * par.β)) ≤ (w₁ : ℝ))
    (bumps₀ : ReachedGaussianPartition.PhysicalBumps (H := H₀) (owner := owner₀)
      (law := constRadialLaw H₀) (body := constRadialBody H₀) R₀ E₀ (w₀ : ℝ))
    (wide₀ : ∀ i : ↥E₀.labels, 8 * (w₀ : ℝ) ≤ E₀.width i.val)
    (bumps₁ : ReachedGaussianPartition.PhysicalBumps (H := H₁) (owner := owner₁)
      (law := constRadialLaw H₁) (body := constRadialBody H₁) R₁ E₁ (w₁ : ℝ))
    (coarseWin₁ : ∀ j : ↥E₁.labels,
      Metric.closedBall (R₁ j.val).center (8 * (w₀ : ℝ)) ⊆ (R₁ j.val).packet.window ∧
      (site.chart (owner₁ j.val)).symm '' Metric.closedBall (R₁ j.val).center (8 * (w₀ : ℝ)) ⊆
        site.window (owner₁ j.val))
    (siteSmall : (site.scale : ℝ) ≤ 1)
    (sheetBound₀ : ∀ i : ↥E₀.labels, (R₀ i.val).packet.count ≤ sheets₀)
    (sheetBound₁ : ∀ i : ↥E₁.labels, (R₁ i.val).packet.count ≤ sheets₁)
    (cut₀ : ∀ i : ↥E₀.labels, (R₀ i.val).ground.cut = physicalGroundCutoff n)
    (cut₁ : ∀ i : ↥E₁.labels, (R₁ i.val).ground.cut = physicalGroundCutoff n)
    (rate₀ value₀ : ℝ) (pos₀ : 0 < rate₀)
    (early₀ : ∀ i : ↥E₀.labels, (R₀ i.val).packet.PolynomialGaussianBounds r₀ rate₀ value₀)
    (rate₁ value₁ : ℝ) (pos₁ : 0 < rate₁)
    (early₁ : ∀ i : ↥E₁.labels, (R₁ i.val).packet.PolynomialGaussianBounds r₁ rate₁ value₁)
    (admitted₀ : ∀ i a, ReachedGaussianPartition.admitsBand (H := H₀) (owner := owner₀)
      (law := constRadialLaw H₀) (body := constRadialBody H₀) R₀ E₀ order₀ par (blockExponent stage) site.amplitude i a)
    (admitted₁ : ∀ i a, ReachedGaussianPartition.admitsBand (H := H₁) (owner := owner₁)
      (law := constRadialLaw H₁) (body := constRadialBody H₁) R₁ E₁ order₁ par (blockExponent stage + 2 * par.β) site.amplitude i a)
    (arity₀ : ∀ i : ↥E₀.labels, Fin (R₀ i.val).packet.count → ℕ)
    (selected₀ : ∀ i, (R₀ i.val).packet.arity = fun j => arity₀ i j + 1)
    (arity₁ : ∀ i : ↥E₁.labels, Fin (R₁ i.val).packet.count → ℕ)
    (selected₁ : ∀ i, (R₁ i.val).packet.arity = fun j => arity₁ i j + 1)
    (A δ fee tolerance C_cell_0 C_cell_1 : ℝ)
    (hA : 1 ≤ A) (hδ : 0 < δ) (feeNN : 0 ≤ fee) (tol : 0 < tolerance)
    (hC0 : 0 ≤ C_cell_0) (hC1 : 0 ≤ C_cell_1)
    (compare : ChargedAtlasComparisonNear site.atlas ⟨site.window, site.closed, site.inside⟩ δ A)
    (carried : ∀ o : L, tsupport (site.atlas.part o) ⊆ site.window o) :
    let C_hit := max ((n : ℝ) + 1) (max C_cell_0 C_cell_1)
    let entry := (exists_enlarged_lattice_reference_entry_with_span par A δ fee tolerance C_hit
      hA hδ feeNN tol (le_trans (by positivity) (le_max_left _ _))).choose
    let e := blockExponent stage
    let h₀ := site.amplitude
    let span := twoPartitionEnlargedSpan n A C_hit
    let halo := span * h₀ ^ (e / 2 - par.β)
    let R_hit := C_hit * h₀ ^ (e / 2 - par.β)
    let b : {s : ℝ // 0 < s} := ⟨Real.sqrt (h₀ ^ e), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d₀ : {s : ℝ // 0 < s} := ⟨Real.sqrt (h₀ ^ e), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d₁ : {s : ℝ // 0 < s} := ⟨Real.sqrt (h₀ ^ (e + 2 * par.β)), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let grid₀ : ↥E₀.labels → Type := fun i => ReachedGaussianPartition.chargedGridIndex (H := H₀) (owner := owner₀)
      (law := constRadialLaw H₀) (body := constRadialBody H₀) R₀ E₀ i step₀
    let grid₁ : ↥E₁.labels → Type := fun i => ReachedGaussianPartition.chargedGridIndex (H := H₁) (owner := owner₁)
      (law := constRadialLaw H₁) (body := constRadialBody H₁) R₁ E₁ i step₁
    let Sites₀ := Σ i : ↥E₀.labels, grid₀ i
    let Sites₁ := Σ i : ↥E₁.labels, grid₁ i
    let Bank₀ := Σ i : ↥E₀.labels, grid₀ i × Fin slots₀
    let Bank₁ := Σ i : ↥E₁.labels, grid₁ i × Fin slots₁
    let Node := Bank₀ ⊕ Bank₁
    let centers : Node → E n := Sum.elim
      (fun a => physicalLatticeSite (step₀ : ℝ) a.2.1.2.val)
      (fun k => physicalLatticeSite (step₁ : ℝ) k.2.1.2.val)
    let owner : Node → L := Sum.elim (fun a => owner₀ a.1.val) (fun k => owner₁ k.1.val)
    let winOf : Node → Set (E n) := Sum.elim (fun a => (R₀ a.1.val).packet.window) (fun k => (R₁ k.1.val).packet.window)
    let zone := chargedVisibleClusterZone site.chart owner centers winOf halo
    h₀ ≤ entry → 0 ≤ halo ∧ halo ≤ (w₀ : ℝ) ∧
    ∀ (packets₀ : ∀ v : Sites₀, RadialFixedMomentPacket (arity₀ v.1) degree₀ slots₀)
      (packets₁ : ∀ v : Sites₁, RadialFixedMomentPacket (arity₁ v.1) degree₁ slots₁)
      (other : (ℕ ⊕ ℕ) → M → ℝ) (later : (ℕ ⊕ ℕ) → ℝ),
      let index₀ := fun (i : ↥E₀.labels) (l : Fin (Fintype.card (grid₀ i))) =>
        (Fintype.equivFin (grid₀ i)).symm l
      let index₁ := fun (i : ↥E₁.labels) (l : Fin (Fintype.card (grid₁ i))) =>
        (Fintype.equivFin (grid₁ i)).symm l
      let atoms₀ : ∀ i : ↥E₀.labels, Fin (Fintype.card (grid₀ i)) →
          OriginalAngularAtoms (ReachedGaussianPartition.gaussian (H := H₀) (owner := owner₀)
            (law := constRadialLaw H₀) (body := constRadialBody H₀) R₀ E₀ order₀ i).law₀ :=
        fun i l => ReachedGaussianPartition.radialSiteMomentAtoms (H := H₀) (owner := owner₀)
          R₀ E₀ order₀ i (arity₀ i) (selected₀ i) (packets₀ ⟨i, index₀ i l⟩)
      let atoms₁ : ∀ i : ↥E₁.labels, Fin (Fintype.card (grid₁ i)) →
          OriginalAngularAtoms (ReachedGaussianPartition.gaussian (H := H₁) (owner := owner₁)
            (law := constRadialLaw H₁) (body := constRadialBody H₁) R₁ E₁ order₁ i).law₀ :=
        fun i l => ReachedGaussianPartition.radialSiteMomentAtoms (H := H₁) (owner := owner₁)
          R₁ E₁ order₁ i (arity₁ i) (selected₁ i) (packets₁ ⟨i, index₁ i l⟩)
      let prim₀ := fun i => ReachedGaussianPartition.chargedGridPrimary (H := H₀) (owner := owner₀)
        (law := constRadialLaw H₀) (body := constRadialBody H₀) R₀ E₀ order₀ p₀ C₀ par (Or.inl rfl) i d₀ step₀
      let prim₁ := fun i => ReachedGaussianPartition.chargedGridPrimary (H := H₁) (owner := owner₁)
        (law := constRadialLaw H₁) (body := constRadialBody H₁) R₁ E₁ order₁ p₁ C₁ par (Or.inr rfl) i d₁ step₁
      let U₀ : MixedPhysicalWeight (ℕ ⊕ ℕ) n M := ⟨originalSiteLatticeWeight atoms₀ prim₀ (fun _ => (d₀ : ℝ) ^ 2), sampledPrimaryLabel⟩
      let P₀ : MixedPhysicalWeight (ℕ ⊕ ℕ) n M := ⟨originalSiteLatticeWeight atoms₁ prim₁ (fun _ => (d₁ : ℝ) ^ 2),
        fun k => Finsupp.single (.inr k.val) 1⟩
      let lay₀ := Σ q : (Σ i : ↥E₀.labels, Fin (Fintype.card (grid₀ i))), Fin 1 × Fin slots₀
      let lay₁ := Σ q : (Σ i : ↥E₁.labels, Fin (Fintype.card (grid₁ i))), Fin 1 × Fin slots₁
      let room₀ := fun l : Fin U₀.weight.count => ((Fintype.equivFin lay₀).symm l).1.1
      let room₁ := fun l : Fin P₀.weight.count => ((Fintype.equivFin lay₁).symm l).1.1
      let ticket₀ : Bank₀ ≃ Fin U₀.weight.count :=
        { toFun := fun a => Fintype.equivFin lay₀ ⟨⟨a.1, Fintype.equivFin (grid₀ a.1) a.2.1⟩, 0, a.2.2⟩
          invFun := fun l =>
            let q := (Fintype.equivFin lay₀).symm l
            ⟨q.1.1, index₀ q.1.1 q.1.2, q.2.2⟩
          left_inv := fun ⟨i, p, s⟩ => by
            have hq : ∀ q : lay₀, q = ⟨⟨i, Fintype.equivFin (grid₀ i) p⟩, 0, s⟩ →
                (⟨q.1.1, index₀ q.1.1 q.1.2, q.2.2⟩ : Bank₀) = ⟨i, p, s⟩ := by
              rintro _ rfl
              simp only [index₀, Equiv.symm_apply_apply]
            exact hq _ ((Fintype.equivFin lay₀).symm_apply_apply _)
          right_inv := fun l => by
            let q := (Fintype.equivFin lay₀).symm l
            have hq : (⟨⟨q.1.1, Fintype.equivFin (grid₀ q.1.1) (index₀ q.1.1 q.1.2)⟩, 0, q.2.2⟩ : lay₀) = q := by
              rcases q with ⟨⟨i, r⟩, ⟨f, s⟩⟩
              fin_cases f
              simp [index₀]
            exact Fin.ext (congrArg Fin.val ((congrArg (Fintype.equivFin lay₀) hq).trans ((Fintype.equivFin lay₀).apply_symm_apply l))) }
      let ticket₁ : Bank₁ ≃ Fin P₀.weight.count :=
        { toFun := fun a => Fintype.equivFin lay₁ ⟨⟨a.1, Fintype.equivFin (grid₁ a.1) a.2.1⟩, 0, a.2.2⟩
          invFun := fun l =>
            let q := (Fintype.equivFin lay₁).symm l
            ⟨q.1.1, index₁ q.1.1 q.1.2, q.2.2⟩
          left_inv := fun ⟨i, p, s⟩ => by
            have hq : ∀ q : lay₁, q = ⟨⟨i, Fintype.equivFin (grid₁ i) p⟩, 0, s⟩ →
                (⟨q.1.1, index₁ q.1.1 q.1.2, q.2.2⟩ : Bank₁) = ⟨i, p, s⟩ := by
              rintro _ rfl
              simp only [index₁, Equiv.symm_apply_apply]
            exact hq _ ((Fintype.equivFin lay₁).symm_apply_apply _)
          right_inv := fun l => by
            let q := (Fintype.equivFin lay₁).symm l
            have hq : (⟨⟨q.1.1, Fintype.equivFin (grid₁ q.1.1) (index₁ q.1.1 q.1.2)⟩, 0, q.2.2⟩ : lay₁) = q := by
              rcases q with ⟨⟨i, r⟩, ⟨f, s⟩⟩
              fin_cases f
              simp [index₁]
            exact Fin.ext (congrArg Fin.val ((congrArg (Fintype.equivFin lay₁) hq).trans ((Fintype.equivFin lay₁).apply_symm_apply l))) }
      let encode : Node → (ℕ ⊕ ℕ) := Sum.elim (fun a => .inl (ticket₀ a).val) (fun k => .inr (ticket₁ k).val)
      ∃ (src₀ : Fin U₀.weight.count → FixedGaussianMaterial site)
        (src₁ : Fin P₀.weight.count → FixedGaussianMaterial site)
        (hSrc₁ : ∀ k, (src₁ k).source = owner₁ (room₁ k).val),
        let phase₁ := twoPartitionWideBand1Phase (Hh := H₁) (owner₁ := owner₁)
          (laws := constRadialLaw H₁) (bodies := constRadialBody H₁) R₁ E₁ src₁ room₁ w₀ coarseWin₁ hSrc₁
        let waves := twoPartitionWaveRegister U₀.weight.count P₀.weight.count (d₀ : ℝ) (d₁ : ℝ) later
        let installed := site.withMaterialPhases (twoPartitionPhaseRegister src₀ phase₁ other) waves
        ∃ (cover₀ : MixedPrimaryCover installed U₀) (cover₁ : MixedPrimaryCover installed P₀),
          ReachedGaussianPartition.ChargedBufferedLayout (H := H₀) (owner := owner₀)
            (law := constRadialLaw H₀) (body := constRadialBody H₀)
            R₀ E₀ cover₀ src₀
            (ReachedGaussianPartition.chargedGridPhaseData (H := H₀) (owner := owner₀)
              (law := constRadialLaw H₀) (body := constRadialBody H₀)
              R₀ E₀ order₀ step₀ (d₀ : ℝ) atoms₀) room₀ ∧
          ReachedGaussianPartition.ChargedBufferedLayout (H := H₁) (owner := owner₁)
            (law := constRadialLaw H₁) (body := constRadialBody H₁)
            R₁ E₁ cover₁ src₁
            (ReachedGaussianPartition.chargedGridPhaseData (H := H₁) (owner := owner₁)
              (law := constRadialLaw H₁) (body := constRadialBody H₁)
              R₁ E₁ order₁ step₁ (d₁ : ℝ) atoms₁) room₁ ∧
          (∀ a, cover₀.body a ⊆ Metric.closedBall (src₀ a).center (Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / h₀ ^ par.β)))) ∧
          (∀ k, cover₁.body k ⊆ Metric.closedBall (src₁ k).center (Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / h₀ ^ par.β)))) ∧
          (∀ a, (src₀ a).center = centers (.inl (ticket₀.symm a)) ∧ ‖(src₀ a).frequency‖ ≤ value₀) ∧
          (∀ k, (src₁ k).center = centers (.inr (ticket₁.symm k)) ∧ ‖(src₁ k).frequency‖ ≤ value₁) ∧
          ∀ (origins : L → E n) (o : L) (idx : Fin n → ℤ),
            (physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty →
            2 * materialGridRadius n b ≤ site.atlas.radius →
            let pal₀ := fourierCellPrimaryPalette installed U₀ cover₀ o (twoPartitionEnlargedWindow site origins b o idx R_hit)
            let pal₁ := fourierCellPrimaryPalette installed P₀ cover₁ o (twoPartitionEnlargedWindow site origins b o idx R_hit)
            ∀ (m : (ℕ ⊕ ℕ) →₀ ℤ), m.support ⊆ pal₀ ∪ pal₁ → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 →
              ∃ (mNode : Node →₀ ℤ),
                mNode.mapDomain encode = m ∧
                (∀ a ∈ mNode.support, encode a ∈ m.support ∧ mNode a = m (encode a)) ∧
                (∀ a ∈ mNode.support,
                  match a with
                  | .inl a₀ => ∃ y ∈ twoPartitionEnlargedWindow site origins b o idx R_hit,
                      (site.chart o).symm y ∈ (site.chart (cover₀.source (ticket₀ a₀))).symm '' cover₀.body (ticket₀ a₀)
                  | .inr a₁ => ∃ y ∈ twoPartitionEnlargedWindow site origins b o idx R_hit,
                      (site.chart o).symm y ∈ (site.chart (cover₁.source (ticket₁ a₁))).symm '' cover₁.body (ticket₁ a₁)) ∧
                (∀ a ∈ mNode.support, ∀ l ∈ mNode.support, l ∈ zone a) ∧
                (2 ≤ m.support.card → ∃ sign : Fin 4 → Fin 3, ∃ ℓ : Fin 4 → Node,
                  (some sign, ℓ) ∈ registeredClusterTests zone ∧
                  quarticOccurrenceWord sign ℓ = mNode ∧ ∀ j, ℓ j ∈ mNode.support) := by
  intro C_hit entry e h₀ span halo R_hit b d₀ d₁ grid₀ grid₁ Sites₀ Sites₁ Bank₀ Bank₁ Node centers owner winOf zone low
  have hC_hit : 0 ≤ C_hit := le_trans (by positivity) (le_max_left _ _)
  have spec := (exists_enlarged_lattice_reference_entry_with_span par A δ fee tolerance C_hit
    hA hδ feeNN tol hC_hit).choose_spec
  have small := low.trans spec.2.1
  have hCore := twoPartition_visible_radial_cell_words_of_covers (H₀ := H₀) (H₁ := H₁)
    (owner₀ := owner₀) (owner₁ := owner₁) R₀ E₀ R₁ E₁
    order₀ p₀ degree₀ slots₀ C₀ order₁ p₁ degree₁ slots₁ C₁ par step₀ step₁ w₀ w₁ widthEq₀ hwLe
    bumps₀ wide₀ bumps₁ coarseWin₁ siteSmall arity₀ selected₀ arity₁ selected₁
    A δ fee tolerance C_cell_0 C_cell_1 hA hδ feeNN tol hC0 hC1 compare carried low
  refine ⟨hCore.1, hCore.2.1, ?_⟩
  intro packets₀ packets₁ other later index₀ index₁ atoms₀ atoms₁ prim₀ prim₁ U₀ P₀ lay₀ lay₁ room₀ room₁
    ticket₀ ticket₁ encode
  have hvel₀ :=
    ReachedGaussianPartition.charged_sitewise_native_velocities_with_center_radius (H := H₀) (owner := owner₀)
      (law := constRadialLaw H₀) (body := constRadialBody H₀)
      R₀ E₀ order₀ p₀ N₀ sheets₀ slots₀ C₀ par
      (Or.inl rfl) small step₀ spacing₀ w₀ within₀ bumps₀ siteSmall sheetBound₀ cut₀ rate₀ value₀ pos₀
      early₀ admitted₀ atoms₀ (fun _ _ => le_rfl) other later
  apply Exists.elim hvel₀; intro rawCov₀ h0a
  apply Exists.elim h0a.2.2; intro src₀ h0b
  have layoutRaw₀ := h0b.1
  have smallBody₀ := h0b.2.1
  have rows₀ := h0b.2.2
  have hvel₁ :=
    ReachedGaussianPartition.charged_sitewise_native_velocities_with_center_radius (H := H₁) (owner := owner₁)
      (law := constRadialLaw H₁) (body := constRadialBody H₁)
      R₁ E₁ order₁ p₁ N₁ sheets₁ slots₁ C₁ par
      (Or.inr rfl) small step₁ spacing₁ w₁ within₁ bumps₁ siteSmall sheetBound₁ cut₁ rate₁ value₁ pos₁
      early₁ admitted₁ atoms₁ (fun _ _ => le_rfl) other later
  apply Exists.elim hvel₁; intro rawCov₁ h1a
  apply Exists.elim h1a.2.2; intro src₁ h1b
  have layoutRaw₁ := h1b.1
  have smallBody₁ := h1b.2.1
  have rows₁ := h1b.2.2
  have hRoom₀Eq (a : Fin U₀.weight.count) :
      ReachedGaussianPartition.chargedGridRoom (H := H₀) (owner := owner₀)
        (law := constRadialLaw H₀) (body := constRadialBody H₀) R₀ E₀ order₀ step₀ atoms₀ a = room₀ a := by
    unfold ReachedGaussianPartition.chargedGridRoom
    have hR : ∀ (i₁ i₂ : Fintype lay₀) (x : Fin (@Fintype.card lay₀ i₁)) (y : Fin (@Fintype.card lay₀ i₂)),
        x.val = y.val → ((@Fintype.equivFin lay₀ i₁).symm x).1.1 = ((@Fintype.equivFin lay₀ i₂).symm y).1.1 := by
      intro i₁ i₂ x y hxy
      exact congrArg (fun q : lay₀ => q.1.1) (equivFin_symm_eq_of_val i₁ i₂ x y hxy)
    exact hR _ _ a a rfl
  have hRoom₁Eq (k : Fin P₀.weight.count) :
      ReachedGaussianPartition.chargedGridRoom (H := H₁) (owner := owner₁)
        (law := constRadialLaw H₁) (body := constRadialBody H₁) R₁ E₁ order₁ step₁ atoms₁ k = room₁ k := by
    unfold ReachedGaussianPartition.chargedGridRoom
    have hR : ∀ (i₁ i₂ : Fintype lay₁) (x : Fin (@Fintype.card lay₁ i₁)) (y : Fin (@Fintype.card lay₁ i₂)),
        x.val = y.val → ((@Fintype.equivFin lay₁ i₁).symm x).1.1 = ((@Fintype.equivFin lay₁ i₂).symm y).1.1 := by
      intro i₁ i₂ x y hxy
      exact congrArg (fun q : lay₁ => q.1.1) (equivFin_symm_eq_of_val i₁ i₂ x y hxy)
    exact hR _ _ k k rfl
  have hSrc₁ : ∀ k, (src₁ k).source = owner₁ (room₁ k).val := fun k => by
    rw [← hRoom₁Eq k]; exact (layoutRaw₁.2 k).1
  refine ⟨src₀, src₁, hSrc₁, ?_⟩
  intro phase₁ waves installed
  let cover₀ : MixedPrimaryCover installed U₀ :=
    ⟨rawCov₀.source, rawCov₀.body, rawCov₀.primary, rawCov₀.closed, rawCov₀.realBody, rawCov₀.imagBody,
      rawCov₀.label, rawCov₀.countRate, rawCov₀.loss, rawCov₀.count⟩
  let cover₁ : MixedPrimaryCover installed P₀ :=
    ⟨rawCov₁.source, rawCov₁.body, fun k => .inr k.val, rawCov₁.closed, rawCov₁.realBody, rawCov₁.imagBody,
      fun _ => Or.inl rfl, rawCov₁.countRate, rawCov₁.loss, rawCov₁.count⟩
  have layout₀ : ReachedGaussianPartition.ChargedBufferedLayout (H := H₀) (owner := owner₀)
      (law := constRadialLaw H₀) (body := constRadialBody H₀) R₀ E₀ cover₀ src₀
      (ReachedGaussianPartition.chargedGridPhaseData (H := H₀) (owner := owner₀)
        (law := constRadialLaw H₀) (body := constRadialBody H₀) R₀ E₀ order₀ step₀ (d₀ : ℝ) atoms₀) room₀ := by
    refine ⟨fun a => ⟨(layoutRaw₀.1 a).1, (layoutRaw₀.1 a).2.1, (layoutRaw₀.1 a).2.2.1,
      (layoutRaw₀.1 a).2.2.2.1, (layoutRaw₀.1 a).2.2.2.2⟩, fun a => ?_⟩
    rw [← hRoom₀Eq a]
    exact layoutRaw₀.2 a
  have layout₁ : ReachedGaussianPartition.ChargedBufferedLayout (H := H₁) (owner := owner₁)
      (law := constRadialLaw H₁) (body := constRadialBody H₁) R₁ E₁ cover₁ src₁
      (ReachedGaussianPartition.chargedGridPhaseData (H := H₁) (owner := owner₁)
        (law := constRadialLaw H₁) (body := constRadialBody H₁) R₁ E₁ order₁ step₁ (d₁ : ℝ) atoms₁) room₁ := by
    refine ⟨fun k => ⟨(layoutRaw₁.1 k).1, (layoutRaw₁.1 k).2.1, (layoutRaw₁.1 k).2.2.1,
      (layoutRaw₁.1 k).2.2.2.1, (layoutRaw₁.1 k).2.2.2.2⟩, fun k => ?_⟩
    rw [← hRoom₁Eq k]
    exact layoutRaw₁.2 k
  have hCenter₀ (a : Fin U₀.weight.count) : (src₀ a).center = centers (.inl (ticket₀.symm a)) := by
    refine (rows₀ a).2.2.1.trans ?_
    dsimp only [centers, Sum.elim_inl, ticket₀, Equiv.coe_fn_symm_mk, index₀]
    have hStep : ∀ (i₁ i₂ : Fintype lay₀) (x : Fin (@Fintype.card lay₀ i₁)) (y : Fin (@Fintype.card lay₀ i₂)),
        x.val = y.val →
        ∀ (j₁ : Fintype (grid₀ ((@Fintype.equivFin lay₀ i₁).symm x).1.1))
          (j₂ : Fintype (grid₀ ((@Fintype.equivFin lay₀ i₂).symm y).1.1)),
          physicalLatticeSite (step₀ : ℝ) ((@Fintype.equivFin _ j₁).symm ((@Fintype.equivFin lay₀ i₁).symm x).1.2).2.val =
            physicalLatticeSite (step₀ : ℝ) ((@Fintype.equivFin _ j₂).symm ((@Fintype.equivFin lay₀ i₂).symm y).1.2).2.val := by
      intro i₁ i₂ x y hxy
      cases Subsingleton.elim i₁ i₂
      obtain rfl : x = y := Fin.ext hxy
      intro j₁ j₂
      exact congrArg (fun g : grid₀ ((@Fintype.equivFin lay₀ i₁).symm x).1.1 => physicalLatticeSite (step₀ : ℝ) g.2.val)
        (equivFin_symm_eq_of_val j₁ j₂ _ _ rfl)
    exact hStep _ _ a a rfl _ _
  have hCenter₁ (k : Fin P₀.weight.count) : (src₁ k).center = centers (.inr (ticket₁.symm k)) := by
    refine (rows₁ k).2.2.1.trans ?_
    dsimp only [centers, Sum.elim_inr, ticket₁, Equiv.coe_fn_symm_mk, index₁]
    have hStep : ∀ (i₁ i₂ : Fintype lay₁) (x : Fin (@Fintype.card lay₁ i₁)) (y : Fin (@Fintype.card lay₁ i₂)),
        x.val = y.val →
        ∀ (j₁ : Fintype (grid₁ ((@Fintype.equivFin lay₁ i₁).symm x).1.1))
          (j₂ : Fintype (grid₁ ((@Fintype.equivFin lay₁ i₂).symm y).1.1)),
          physicalLatticeSite (step₁ : ℝ) ((@Fintype.equivFin _ j₁).symm ((@Fintype.equivFin lay₁ i₁).symm x).1.2).2.val =
            physicalLatticeSite (step₁ : ℝ) ((@Fintype.equivFin _ j₂).symm ((@Fintype.equivFin lay₁ i₂).symm y).1.2).2.val := by
      intro i₁ i₂ x y hxy
      cases Subsingleton.elim i₁ i₂
      obtain rfl : x = y := Fin.ext hxy
      intro j₁ j₂
      exact congrArg (fun g : grid₁ ((@Fintype.equivFin lay₁ i₁).symm x).1.1 => physicalLatticeSite (step₁ : ℝ) g.2.val)
        (equivFin_symm_eq_of_val j₁ j₂ _ _ rfl)
    exact hStep _ _ k k rfl _ _
  have hSmall₀ (a : Fin U₀.weight.count) :
      cover₀.body a ⊆ Metric.closedBall (src₀ a).center (Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / h₀ ^ par.β))) := by
    rw [(rows₀ a).2.2.1]; exact smallBody₀ a
  have hSmall₁ (k : Fin P₀.weight.count) :
      cover₁.body k ⊆ Metric.closedBall (src₁ k).center (Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / h₀ ^ par.β))) := by
    rw [(rows₁ k).2.2.1]; exact smallBody₁ k
  exact ⟨cover₀, cover₁, layout₀, layout₁, hSmall₀, hSmall₁,
    fun a => ⟨hCenter₀ a, (rows₀ a).2.2.2.2.1⟩,
    fun k => ⟨hCenter₁ k, (rows₁ k).2.2.2.2.1⟩,
    hCore.2.2 packets₀ packets₁ other later src₀ src₁ hSrc₁ cover₀ cover₁
      layout₀ layout₁ hSmall₀ hSmall₁ hCenter₀ hCenter₁⟩

end TwoPartitionVisibilityAndDet

end CriticalEmbedding.Feedback.Neon2TwoPartitionCarrierIntegration
