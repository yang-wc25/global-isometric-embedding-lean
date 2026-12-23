import CriticalEmbedding.Feedback.Neon2TwoPartitionReferenceSpans

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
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

universe u v

/-! ## Section 3a: Explicit-Cover Core of Two-Partition Visible Cell Words -/

section TwoPartitionVisibilityAndDet

/-- **Explicit-Cover Core of Two-Partition Visible Radial Cell Words (Enlarged 1-Hop / 2-Hop Windows)**:
Given explicit covers/sources `(src₀, src₁, cover₀, cover₁, layout₀, layout₁)` for Band 0 `(R₀, E₀, w₀)`
on `Sum.inl` and Band 1 `(R₁, E₁, w₁)` on `Sum.inr`, lifts EVERY multi-letter word `m` supported in
the enlarged union palette `pal₀ ∪ pal₁` (covering `nativeGridPaletteWindow`, Band-0 `C_cell_0 * d₀ * h^(-β)`,
and Band-1 `C_cell_1 * d₀`) with `∑ |m l| ≤ 4` into `registeredClusterTests zone` of
`exists_twoPartition_charged_mixed_grid_packets`! -/
theorem twoPartition_visible_radial_cell_words_of_covers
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
    (order₀ p₀ degree₀ slots₀ : ℕ) (C₀ : ℝ)
    (order₁ p₁ degree₁ slots₁ : ℕ) (C₁ : ℝ)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (step₀ step₁ : {s : ℝ // 0 < s})
    (w₀ w₁ : {s : ℝ // 0 < s})
    (widthEq₀ : (w₀ : ℝ) = 33 * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128)
    (hwLe : (w₁ : ℝ) ≤ (w₀ : ℝ))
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
            simpa only [q] using (congrArg (Fintype.equivFin lay₀) hq).trans ((Fintype.equivFin lay₀).apply_symm_apply l) }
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
            simpa only [q] using (congrArg (Fintype.equivFin lay₁) hq).trans ((Fintype.equivFin lay₁).apply_symm_apply l) }
      let encode : Node → (ℕ ⊕ ℕ) := Sum.elim (fun a => .inl (ticket₀ a).val) (fun k => .inr (ticket₁ k).val)
      ∀ (src₀ : Fin U₀.weight.count → FixedGaussianMaterial site)
        (src₁ : Fin P₀.weight.count → FixedGaussianMaterial site)
        (hSrc₁ : ∀ k, (src₁ k).source = owner₁ (room₁ k).val),
        let phase₁ := twoPartitionWideBand1Phase (Hh := H₁) (owner₁ := owner₁)
          (laws := constRadialLaw H₁) (bodies := constRadialBody H₁) R₁ E₁ src₁ room₁ w₀ coarseWin₁ hSrc₁
        let waves := twoPartitionWaveRegister U₀.weight.count P₀.weight.count (d₀ : ℝ) (d₁ : ℝ) later
        let installed := site.withMaterialPhases (twoPartitionPhaseRegister src₀ phase₁ other) waves
        ∀ (cover₀ : MixedPrimaryCover installed U₀) (cover₁ : MixedPrimaryCover installed P₀),
          ReachedGaussianPartition.ChargedBufferedLayout (H := H₀) (owner := owner₀)
            (law := constRadialLaw H₀) (body := constRadialBody H₀)
            R₀ E₀ cover₀ src₀
            (ReachedGaussianPartition.chargedGridPhaseData (H := H₀) (owner := owner₀)
              (law := constRadialLaw H₀) (body := constRadialBody H₀)
              R₀ E₀ order₀ step₀ (d₀ : ℝ) atoms₀) room₀ →
          ReachedGaussianPartition.ChargedBufferedLayout (H := H₁) (owner := owner₁)
            (law := constRadialLaw H₁) (body := constRadialBody H₁)
            R₁ E₁ cover₁ src₁
            (ReachedGaussianPartition.chargedGridPhaseData (H := H₁) (owner := owner₁)
              (law := constRadialLaw H₁) (body := constRadialBody H₁)
              R₁ E₁ order₁ step₁ (d₁ : ℝ) atoms₁) room₁ →
          (∀ a, cover₀.body a ⊆ Metric.closedBall (src₀ a).center (Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / h₀ ^ par.β)))) →
          (∀ k, cover₁.body k ⊆ Metric.closedBall (src₁ k).center (Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / h₀ ^ par.β)))) →
          (∀ a, (src₀ a).center = centers (.inl (ticket₀.symm a))) →
          (∀ k, (src₁ k).center = centers (.inr (ticket₁.symm k))) →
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
  classical
  intro C_hit entry e h₀ span halo R_hit b d₀ d₁ grid₀ grid₁ Sites₀ Sites₁ Bank₀ Bank₁ Node centers owner winOf zone low
  have hC_hit : 0 ≤ C_hit := le_trans (by positivity) (le_max_left _ _)
  have hANN : 0 ≤ A := zero_le_one.trans hA
  have spec := (exists_enlarged_lattice_reference_entry_with_span par A δ fee tolerance C_hit
    hA hδ feeNN tol hC_hit).choose_spec
  have paid := spec.2.2 h₀ site.positive low (site.scale : ℝ) site.scale.property.le siteSmall
  have base := paid e e (Or.inl rfl) (Or.inl rfl)
  have nonneg : 0 ≤ halo := by
    have hh₀ : 0 ≤ h₀ := site.positive.le
    dsimp only [halo, span, twoPartitionEnlargedSpan]
    positivity
  refine ⟨nonneg, by rw [widthEq₀]; exact base.1, ?_⟩
  intro packets₀ packets₁ other later index₀ index₁ atoms₀ atoms₁ prim₀ prim₁ U₀ P₀ lay₀ lay₁ room₀ room₁
    ticket₀ ticket₁ encode src₀ src₁ hSrc₁ phase₁ waves installed cover₀ cover₁ layout₀ layout₁
    smallBody₀ smallBody₁ hCenter₀ hCenter₁ origins o idx active observation pal₀ pal₁ m hSupp hMass
  have hEncInj : Injective encode := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (ticket₀.injective (Fin.ext (Sum.inl.inj h)))
    · cases h
    · cases h
    · exact congrArg Sum.inr (ticket₁.injective (Fin.ext (Sum.inr.inj h)))
  have hInRange (l : ℕ ⊕ ℕ) (hl : l ∈ m.support) : ∃ a : Node, encode a = l := by
    rcases Finset.mem_union.mp (hSupp hl) with hl₀ | hl₁
    · obtain ⟨a, _, eqn⟩ := Finset.mem_image.mp hl₀
      rw [cover_primary_eq_inl cover₀ (fun _ => rfl) a] at eqn
      exact ⟨.inl (ticket₀.symm a), by simp only [encode, Sum.elim_inl, Equiv.apply_symm_apply, eqn]⟩
    · obtain ⟨k, _, eqn⟩ := Finset.mem_image.mp hl₁
      rw [cover_primary_eq_inr cover₁ (fun _ => rfl) k] at eqn
      exact ⟨.inr (ticket₁.symm k), by simp only [encode, Sum.elim_inr, Equiv.apply_symm_apply, eqn]⟩
  let mNode : Node →₀ ℤ := Finsupp.onFinset Finset.univ (fun a => m (encode a)) (fun _ _ => Finset.mem_univ _)
  have hNodeApply (a : Node) : mNode a = m (encode a) := rfl
  have hNodeSupp (a : Node) : a ∈ mNode.support ↔ encode a ∈ m.support := by
    simp only [Finsupp.mem_support_iff, hNodeApply]
  have hMapEq : mNode.mapDomain encode = m := by
    ext l
    by_cases hl : l ∈ m.support
    · obtain ⟨a, rfl⟩ := hInRange l hl
      rw [Finsupp.mapDomain_apply_of_injective hEncInj, hNodeApply]
    · have hm0 : m l = 0 := Finsupp.notMem_support_iff.mp hl
      rw [hm0]
      by_cases hEx : ∃ a : Node, encode a = l
      · obtain ⟨a, rfl⟩ := hEx
        rw [Finsupp.mapDomain_apply_of_injective hEncInj, hNodeApply, hm0]
      · exact Finsupp.mapDomain_notin_range mNode l hEx
  have hHitNode (a : Node) : a ∈ mNode.support →
      match a with
      | .inl a₀ => ∃ y ∈ twoPartitionEnlargedWindow site origins b o idx R_hit,
          (site.chart o).symm y ∈ (site.chart (cover₀.source (ticket₀ a₀))).symm '' cover₀.body (ticket₀ a₀)
      | .inr a₁ => ∃ y ∈ twoPartitionEnlargedWindow site origins b o idx R_hit,
          (site.chart o).symm y ∈ (site.chart (cover₁.source (ticket₁ a₁))).symm '' cover₁.body (ticket₁ a₁) := by
    intro ha
    have hl : encode a ∈ m.support := (hNodeSupp a).mp ha
    cases a with
    | inl a₀ =>
      rcases Finset.mem_union.mp (hSupp hl) with hl₀ | hl₁
      · obtain ⟨u, hu, eqn⟩ := Finset.mem_image.mp hl₀
        rw [cover_primary_eq_inl cover₀ (fun _ => rfl) u] at eqn
        have huEq : u = ticket₀ a₀ := Fin.ext (Sum.inl.inj eqn)
        subst huEq
        exact (Finset.mem_filter.mp hu).2
      · obtain ⟨k, _, eqn⟩ := Finset.mem_image.mp hl₁
        rw [cover_primary_eq_inr cover₁ (fun _ => rfl) k] at eqn
        cases eqn
    | inr a₁ =>
      rcases Finset.mem_union.mp (hSupp hl) with hl₀ | hl₁
      · obtain ⟨u, _, eqn⟩ := Finset.mem_image.mp hl₀
        rw [cover_primary_eq_inl cover₀ (fun _ => rfl) u] at eqn
        cases eqn
      · obtain ⟨k, hk, eqn⟩ := Finset.mem_image.mp hl₁
        rw [cover_primary_eq_inr cover₁ (fun _ => rfl) k] at eqn
        have hkEq : k = ticket₁ a₁ := Fin.ext (Sum.inr.inj eqn)
        subst hkEq
        exact (Finset.mem_filter.mp hk).2
  let z := nativeGridCenter (origins o) b idx
  let diam := ((n : ℝ) + 1) * (b : ℝ) + R_hit
  let leg := A * diam
  let reach : Node → ℝ := Sum.elim
    (fun _ => Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / h₀ ^ par.β)))
    (fun _ => Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / h₀ ^ par.β)))
  have hMesh : leg ≤ 4 * (w₀ : ℝ) := by rw [widthEq₀]; exact base.2.2.2.1
  let roomCenter : Node → E n := Sum.elim (fun a => (R₀ a.1.val).center) (fun k => (R₁ k.1.val).center)
  have hits (a : Node) (ha : a ∈ mNode.support) :
      ChargedLatticeLetterAt site (owner a) (roomCenter a) (centers a) (w₀ : ℝ) leg (reach a) ((site.chart o).symm z) := by
    cases a with
    | inl a₀ =>
      have hhit := hHitNode (.inl a₀) ha
      have hce : (src₀ (ticket₀ a₀)).center = centers (.inl a₀) := by
        simpa only [Equiv.symm_apply_apply] using hCenter₀ (ticket₀ a₀)
      have hroomEq : room₀ (ticket₀ a₀) = a₀.1 := by
        simp only [room₀, ticket₀, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
      have hLat := twoPartition_left_enlarged_lattice_letter_at (Hh := H₀) (owner₀ := owner₀)
        (laws := constRadialLaw H₀) (bodies := constRadialBody H₀)
        R₀ E₀ (twoPartitionPhaseRegister src₀ phase₁ other) waves
        cover₀ src₀
        (ReachedGaussianPartition.chargedGridPhaseData (H := H₀) (owner := owner₀)
          (law := constRadialLaw H₀) (body := constRadialBody H₀)
          R₀ E₀ order₀ step₀ (d₀ : ℝ) atoms₀) room₀ layout₀
        w₀ bumps₀ wide₀ δ A hA compare carried origins b o idx R_hit base.2.2.1 hMesh
        (ticket₀ a₀) hhit active observation z (Metric.mem_closedBall_self (materialGridRadius_pos n b).le)
        (Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / h₀ ^ par.β)))
        (smallBody₀ (ticket₀ a₀))
        (by
          rw [(layout₀.1 (ticket₀ a₀)).2.2.1]
          exact ReachedGaussianPartition.charged_grid_phase_center_mem (H := H₀) (owner := owner₀)
            (law := constRadialLaw H₀) (body := constRadialBody H₀)
            R₀ E₀ order₀ step₀ (d₀ : ℝ) atoms₀ (ticket₀ a₀))
      rw [hroomEq, hce] at hLat
      exact hLat
    | inr a₁ =>
      have hhit := hHitNode (.inr a₁) ha
      have hce : (src₁ (ticket₁ a₁)).center = centers (.inr a₁) := by
        simpa only [Equiv.symm_apply_apply] using hCenter₁ (ticket₁ a₁)
      have hroomEq : room₁ (ticket₁ a₁) = a₁.1 := by
        simp only [room₁, ticket₁, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
      have hLat := twoPartition_right_lattice_letter_at (Hh := H₁) (owner₁ := owner₁)
        (laws := constRadialLaw H₁) (bodies := constRadialBody H₁)
        R₁ E₁ (twoPartitionPhaseRegister src₀ phase₁ other) waves
        cover₁ src₁
        (ReachedGaussianPartition.chargedGridPhaseData (H := H₁) (owner := owner₁)
          (law := constRadialLaw H₁) (body := constRadialBody H₁)
          R₁ E₁ order₁ step₁ (d₁ : ℝ) atoms₁) room₁ layout₁
        w₀ w₁ hwLe bumps₁ coarseWin₁ δ A hA compare carried origins b o idx R_hit base.2.2.1 hMesh
        (ticket₁ a₁) hhit active observation z (Metric.mem_closedBall_self (materialGridRadius_pos n b).le)
        (Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / h₀ ^ par.β)))
        (smallBody₁ (ticket₁ a₁))
        (by
          rw [(layout₁.1 (ticket₁ a₁)).2.2.1]
          exact ReachedGaussianPartition.charged_grid_phase_center_mem (H := H₁) (owner := owner₁)
            (law := constRadialLaw H₁) (body := constRadialBody H₁)
            R₁ E₁ order₁ step₁ (d₁ : ℝ) atoms₁ (ticket₁ a₁))
      rw [hroomEq, hce] at hLat
      exact hLat
  let bandOf : Node → ℝ := Sum.elim (fun _ => e) (fun _ => e + 2 * par.β)
  have hBandOf (a : Node) : bandOf a = e ∨ bandOf a = e + 2 * par.β := by
    cases a <;> simp only [bandOf, Sum.elim_inl, Sum.elim_inr, true_or, or_true]
  have close (a : Node) (ha : a ∈ mNode.support) (l : Node) (hl : l ∈ mNode.support) : l ∈ zone a := by
    have gates := paid (bandOf a) (bandOf l) (hBandOf a) (hBandOf l)
    have hFit : A * (leg + reach a) + leg ≤ 4 * (w₀ : ℝ) := by
      rw [widthEq₀]; cases a <;> exact gates.2.2.2.2.2.1
    have hCollar : (site.scale : ℝ) * (leg + reach a) ≤ δ := by
      cases a <;> exact gates.2.2.2.2.1
    obtain ⟨visSrc, inEight, _, motion⟩ := (hits a ha).common_reference (hits l hl)
      hANN compare hCollar hFit
    have hInWin : (site.chart (owner l)) ((site.chart (owner a)).symm (centers a)) ∈ winOf l := by
      cases l with
      | inl l₀ =>
        have hK := Metric.closedBall_subset_closedBall (wide₀ l₀.1) inEight
        exact (R₀ l₀.1.val).subset ((E₀.buffer l₀.1.val).2 hK).1
      | inr l₁ => exact (coarseWin₁ l₁.1).1 inEight
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, visSrc, hInWin, ?_⟩
    rw [dist_comm]
    have hBound : A * (leg + reach a) + leg + reach l ≤ halo := by
      cases a <;> cases l <;> exact gates.2.1
    exact motion.trans hBound
  have hMassNode : (∑ a ∈ mNode.support, |(mNode a : ℝ)|) ≤ 4 := by
    have hImg : mNode.support.image encode = m.support := by
      ext l
      simp only [Finset.mem_image, hNodeSupp]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro hl; obtain ⟨a, rfl⟩ := hInRange l hl; exact ⟨a, hl, rfl⟩
    have hSumEq : (∑ a ∈ mNode.support, |(mNode a : ℝ)|) = ∑ l ∈ m.support, |(m l : ℝ)| := by
      rw [← hImg, Finset.sum_image (fun x _ y _ h => hEncInj h)]
      exact Finset.sum_congr rfl fun a _ => by rw [hNodeApply]
    rw [hSumEq]; exact hMass
  have hCardEq : mNode.support.card = m.support.card := by
    have hImg : mNode.support.image encode = m.support := by
      ext l
      simp only [Finset.mem_image, hNodeSupp]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro hl; obtain ⟨a, rfl⟩ := hInRange l hl; exact ⟨a, hl, rfl⟩
    rw [← hImg, Finset.card_image_of_injective _ hEncInj]
  refine ⟨mNode, hMapEq, fun a ha => ⟨(hNodeSupp a).mp ha, hNodeApply a⟩, hHitNode, close, ?_⟩
  intro hTwo
  rw [← hCardEq] at hTwo
  obtain ⟨sign, ℓ, hTest, hWord, hMem⟩ := registeredClusterTests_complete zone mNode hTwo hMassNode close
  exact ⟨sign, ℓ, hTest, hWord, hMem⟩

end TwoPartitionVisibilityAndDet

end CriticalEmbedding.Feedback.Neon2TwoPartitionCarrierIntegration
