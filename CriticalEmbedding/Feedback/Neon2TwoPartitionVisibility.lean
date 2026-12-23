import CriticalEmbedding.Feedback.Neon2TwoPartitionReferenceSpans

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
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

/-! ## Section 1: Wide-Body Phase Extension & Two-Register Maps -/

/-! ## Section 3: Two-Partition Visible Cell Words, Reference Jacobians & Determinant Transfer -/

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
    (bumps₀ : E₀.PhysicalBumps R₀ w₀) (wide₀ : ∀ i : ↥E₀.labels, 8 * (w₀ : ℝ) ≤ E₀.width i.val)
    (bumps₁ : E₁.PhysicalBumps R₁ w₁)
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
    let grid₀ : ↥E₀.labels → Type := fun i => E₀.chargedGridIndex R₀ i step₀
    let grid₁ : ↥E₁.labels → Type := fun i => E₁.chargedGridIndex R₁ i step₁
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
      let atoms₀ := fun i l => E₀.radialSiteMomentAtoms R₀ order₀ i (arity₀ i) (selected₀ i) (packets₀ ⟨i, index₀ i l⟩)
      let atoms₁ := fun i l => E₁.radialSiteMomentAtoms R₁ order₁ i (arity₁ i) (selected₁ i) (packets₁ ⟨i, index₁ i l⟩)
      let prim₀ := fun i => E₀.chargedGridPrimary R₀ order₀ p₀ C₀ par (Or.inl rfl) i d₀ step₀
      let prim₁ := fun i => E₁.chargedGridPrimary R₁ order₁ p₁ C₁ par (Or.inr rfl) i d₁ step₁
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
          left_inv := fun ⟨i, p, s⟩ => by simp [index₀]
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
          left_inv := fun ⟨i, p, s⟩ => by simp [index₁]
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
        let phase₁ := twoPartitionWideBand1Phase R₁ E₁ src₁ room₁ w₀ coarseWin₁ hSrc₁
        let waves := twoPartitionWaveRegister U₀.weight.count P₀.weight.count (d₀ : ℝ) (d₁ : ℝ) later
        let installed := site.withMaterialPhases (twoPartitionPhaseRegister src₀ phase₁ other) waves
        ∀ (cover₀ : MixedPrimaryCover installed U₀) (cover₁ : MixedPrimaryCover installed P₀),
          E₀.ChargedBufferedLayout R₀ cover₀ src₀ (E₀.chargedGridPhaseData R₀ order₀ step₀ (d₀ : ℝ) atoms₀) room₀ →
          E₁.ChargedBufferedLayout R₁ cover₁ src₁ (E₁.chargedGridPhaseData R₁ order₁ step₁ (d₁ : ℝ) atoms₁) room₁ →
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
  have nonneg : 0 ≤ halo := by dsimp only [halo, span, twoPartitionEnlargedSpan]; positivity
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
      rw [Finsupp.mapDomain_apply hEncInj, hNodeApply]
    · have hm0 : m l = 0 := Finsupp.notMem_support_iff.mp hl
      rw [hm0]
      by_cases hEx : ∃ a : Node, encode a = l
      · obtain ⟨a, rfl⟩ := hEx
        rw [Finsupp.mapDomain_apply hEncInj, hNodeApply, hm0]
      · exact Finsupp.mapDomain_notin_range mNode l hEx
  have hHitNode (a : Node) (ha : a ∈ mNode.support) :
      match a with
      | .inl a₀ => ∃ y ∈ twoPartitionEnlargedWindow site origins b o idx R_hit,
          (site.chart o).symm y ∈ (site.chart (cover₀.source (ticket₀ a₀))).symm '' cover₀.body (ticket₀ a₀)
      | .inr a₁ => ∃ y ∈ twoPartitionEnlargedWindow site origins b o idx R_hit,
          (site.chart o).symm y ∈ (site.chart (cover₁.source (ticket₁ a₁))).symm '' cover₁.body (ticket₁ a₁) := by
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
      have hroomEq : room₀ (ticket₀ a₀) = a₀.1 := by simp [room₀, ticket₀, lay₀]
      have hLat := twoPartition_left_enlarged_lattice_letter_at R₀ E₀ (twoPartitionPhaseRegister src₀ phase₁ other) waves
        cover₀ src₀ (E₀.chargedGridPhaseData R₀ order₀ step₀ (d₀ : ℝ) atoms₀) room₀ layout₀
        w₀ bumps₀ wide₀ δ A hA compare carried origins b o idx R_hit base.2.2.1 hMesh
        (ticket₀ a₀) hhit active observation z (Metric.mem_closedBall_self (materialGridRadius_pos n b).le)
        (Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / h₀ ^ par.β)))
        (smallBody₀ (ticket₀ a₀))
        (by rw [(layout₀.1 (ticket₀ a₀)).2.2.1]; exact E₀.charged_grid_phase_center_mem R₀ order₀ step₀ (d₀ : ℝ) atoms₀ (ticket₀ a₀))
      simpa only [hroomEq, hce, owner, roomCenter, reach, Sum.elim_inl, leg, diam] using hLat
    | inr a₁ =>
      have hhit := hHitNode (.inr a₁) ha
      have hce : (src₁ (ticket₁ a₁)).center = centers (.inr a₁) := by
        simpa only [Equiv.symm_apply_apply] using hCenter₁ (ticket₁ a₁)
      have hroomEq : room₁ (ticket₁ a₁) = a₁.1 := by simp [room₁, ticket₁, lay₁]
      have hLat := twoPartition_right_lattice_letter_at R₁ E₁ (twoPartitionPhaseRegister src₀ phase₁ other) waves
        cover₁ src₁ (E₁.chargedGridPhaseData R₁ order₁ step₁ (d₁ : ℝ) atoms₁) room₁ layout₁
        w₀ w₁ hwLe bumps₁ coarseWin₁ δ A hA compare carried origins b o idx R_hit base.2.2.1 hMesh
        (ticket₁ a₁) hhit active observation z (Metric.mem_closedBall_self (materialGridRadius_pos n b).le)
        (Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / h₀ ^ par.β)))
        (smallBody₁ (ticket₁ a₁))
        (by rw [(layout₁.1 (ticket₁ a₁)).2.2.1]; exact E₁.charged_grid_phase_center_mem R₁ order₁ step₁ (d₁ : ℝ) atoms₁ (ticket₁ a₁))
      simpa only [hroomEq, hce, owner, roomCenter, reach, Sum.elim_inr, leg, diam] using hLat
  let bandOf : Node → ℝ := Sum.elim (fun _ => e) (fun _ => e + 2 * par.β)
  have hBandOf (a : Node) : bandOf a = e ∨ bandOf a = e + 2 * par.β := by
    cases a <;> simp [bandOf]
  have close (a : Node) (ha : a ∈ mNode.support) (l : Node) (hl : l ∈ mNode.support) : l ∈ zone a := by
    have gates := paid (bandOf a) (bandOf l) (hBandOf a) (hBandOf l)
    have hFit : A * (leg + reach a) + leg ≤ 4 * (w₀ : ℝ) := by
      cases a <;> simpa [bandOf, reach, d₀, d₁, leg, diam, R_hit, widthEq₀] using gates.2.2.2.2.2.1
    have hCollar : (site.scale : ℝ) * (leg + reach a) ≤ δ := by
      cases a <;> simpa [bandOf, reach, d₀, d₁, leg, diam, R_hit] using gates.2.2.2.2.1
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
      cases a <;> cases l <;> simpa [bandOf, reach, d₀, d₁, leg, diam, R_hit, halo, span] using gates.2.1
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
    (bumps₀ : E₀.PhysicalBumps R₀ w₀) (wide₀ : ∀ i : ↥E₀.labels, 8 * (w₀ : ℝ) ≤ E₀.width i.val)
    (bumps₁ : E₁.PhysicalBumps R₁ w₁)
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
    (admitted₀ : ∀ i a, E₀.admitsBand R₀ order₀ par (blockExponent stage) site.amplitude i a)
    (admitted₁ : ∀ i a, E₁.admitsBand R₁ order₁ par (blockExponent stage + 2 * par.β) site.amplitude i a)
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
    let grid₀ : ↥E₀.labels → Type := fun i => E₀.chargedGridIndex R₀ i step₀
    let grid₁ : ↥E₁.labels → Type := fun i => E₁.chargedGridIndex R₁ i step₁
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
      let atoms₀ := fun i l => E₀.radialSiteMomentAtoms R₀ order₀ i (arity₀ i) (selected₀ i) (packets₀ ⟨i, index₀ i l⟩)
      let atoms₁ := fun i l => E₁.radialSiteMomentAtoms R₁ order₁ i (arity₁ i) (selected₁ i) (packets₁ ⟨i, index₁ i l⟩)
      let prim₀ := fun i => E₀.chargedGridPrimary R₀ order₀ p₀ C₀ par (Or.inl rfl) i d₀ step₀
      let prim₁ := fun i => E₁.chargedGridPrimary R₁ order₁ p₁ C₁ par (Or.inr rfl) i d₁ step₁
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
          left_inv := fun ⟨i, p, s⟩ => by simp [index₀]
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
          left_inv := fun ⟨i, p, s⟩ => by simp [index₁]
          right_inv := fun l => by
            let q := (Fintype.equivFin lay₁).symm l
            have hq : (⟨⟨q.1.1, Fintype.equivFin (grid₁ q.1.1) (index₁ q.1.1 q.1.2)⟩, 0, q.2.2⟩ : lay₁) = q := by
              rcases q with ⟨⟨i, r⟩, ⟨f, s⟩⟩
              fin_cases f
              simp [index₁]
            simpa only [q] using (congrArg (Fintype.equivFin lay₁) hq).trans ((Fintype.equivFin lay₁).apply_symm_apply l) }
      let encode : Node → (ℕ ⊕ ℕ) := Sum.elim (fun a => .inl (ticket₀ a).val) (fun k => .inr (ticket₁ k).val)
      ∃ (src₀ : Fin U₀.weight.count → FixedGaussianMaterial site)
        (src₁ : Fin P₀.weight.count → FixedGaussianMaterial site)
        (hSrc₁ : ∀ k, (src₁ k).source = owner₁ (room₁ k).val),
        let phase₁ := twoPartitionWideBand1Phase R₁ E₁ src₁ room₁ w₀ coarseWin₁ hSrc₁
        let waves := twoPartitionWaveRegister U₀.weight.count P₀.weight.count (d₀ : ℝ) (d₁ : ℝ) later
        let installed := site.withMaterialPhases (twoPartitionPhaseRegister src₀ phase₁ other) waves
        ∃ (cover₀ : MixedPrimaryCover installed U₀) (cover₁ : MixedPrimaryCover installed P₀),
          E₀.ChargedBufferedLayout R₀ cover₀ src₀ (E₀.chargedGridPhaseData R₀ order₀ step₀ (d₀ : ℝ) atoms₀) room₀ ∧
          E₁.ChargedBufferedLayout R₁ cover₁ src₁ (E₁.chargedGridPhaseData R₁ order₁ step₁ (d₁ : ℝ) atoms₁) room₁ ∧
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
  classical
  intro C_hit entry e h₀ span halo R_hit b d₀ d₁ grid₀ grid₁ Sites₀ Sites₁ Bank₀ Bank₁ Node centers owner winOf zone low
  have hC_hit : 0 ≤ C_hit := le_trans (by positivity) (le_max_left _ _)
  have spec := (exists_enlarged_lattice_reference_entry_with_span par A δ fee tolerance C_hit
    hA hδ feeNN tol hC_hit).choose_spec
  have small := low.trans spec.2.1
  have hCore := twoPartition_visible_radial_cell_words_of_covers R₀ E₀ R₁ E₁
    order₀ p₀ degree₀ slots₀ C₀ order₁ p₁ degree₁ slots₁ C₁ par step₀ step₁ w₀ w₁ widthEq₀ hwLe
    bumps₀ wide₀ bumps₁ coarseWin₁ siteSmall arity₀ selected₀ arity₁ selected₁
    A δ fee tolerance C_cell_0 C_cell_1 hA hδ feeNN tol hC0 hC1 compare carried low
  refine ⟨hCore.1, hCore.2.1, ?_⟩
  intro packets₀ packets₁ other later index₀ index₁ atoms₀ atoms₁ prim₀ prim₁ U₀ P₀ lay₀ lay₁ room₀ room₁
    ticket₀ ticket₁ encode
  obtain ⟨rawCov₀, _, _, src₀, layoutRaw₀, smallBody₀, rows₀⟩ :=
    E₀.charged_sitewise_native_velocities_with_center_radius R₀ order₀ p₀ N₀ sheets₀ slots₀ C₀ par
      (Or.inl rfl) small step₀ spacing₀ w₀ within₀ bumps₀ siteSmall sheetBound₀ cut₀ rate₀ value₀ pos₀
      early₀ admitted₀ atoms₀ (fun _ _ => le_rfl) other later
  obtain ⟨rawCov₁, _, _, src₁, layoutRaw₁, smallBody₁, rows₁⟩ :=
    E₁.charged_sitewise_native_velocities_with_center_radius R₁ order₁ p₁ N₁ sheets₁ slots₁ C₁ par
      (Or.inr rfl) small step₁ spacing₁ w₁ within₁ bumps₁ siteSmall sheetBound₁ cut₁ rate₁ value₁ pos₁
      early₁ admitted₁ atoms₁ (fun _ _ => le_rfl) other later
  have hSrc₁ : ∀ k, (src₁ k).source = owner₁ (room₁ k).val := fun k => (layoutRaw₁.2 k).1
  refine ⟨src₀, src₁, hSrc₁, ?_⟩
  intro phase₁ waves installed
  let cover₀ : MixedPrimaryCover installed U₀ :=
    ⟨rawCov₀.source, rawCov₀.body, rawCov₀.primary, rawCov₀.closed, rawCov₀.realBody, rawCov₀.imagBody,
      rawCov₀.label, rawCov₀.countRate, rawCov₀.loss, rawCov₀.count⟩
  let cover₁ : MixedPrimaryCover installed P₀ :=
    ⟨rawCov₁.source, rawCov₁.body, fun k => .inr k.val, rawCov₁.closed, rawCov₁.realBody, rawCov₁.imagBody,
      fun _ => Or.inl rfl, rawCov₁.countRate, rawCov₁.loss, rawCov₁.count⟩
  have hCenter₀ (a : Fin U₀.weight.count) : (src₀ a).center = centers (.inl (ticket₀.symm a)) := (rows₀ a).2.2.1
  have hCenter₁ (k : Fin P₀.weight.count) : (src₁ k).center = centers (.inr (ticket₁.symm k)) := (rows₁ k).2.2.1
  have hSmall₀ (a : Fin U₀.weight.count) :
      cover₀.body a ⊆ Metric.closedBall (src₀ a).center (Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / h₀ ^ par.β))) := by
    rw [hCenter₀ a]; exact smallBody₀ a
  have hSmall₁ (k : Fin P₀.weight.count) :
      cover₁.body k ⊆ Metric.closedBall (src₁ k).center (Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / h₀ ^ par.β))) := by
    rw [hCenter₁ k]; exact smallBody₁ k
  exact ⟨cover₀, cover₁, layoutRaw₀, layoutRaw₁, hSmall₀, hSmall₁,
    fun a => ⟨hCenter₀ a, (rows₀ a).2.2.2.2.1⟩,
    fun k => ⟨hCenter₁ k, (rows₁ k).2.2.2.2.1⟩,
    hCore.2.2 packets₀ packets₁ other later src₀ src₁ hSrc₁ cover₀ cover₁
      layoutRaw₀ layoutRaw₁ hSmall₀ hSmall₁ hCenter₀ hCenter₁⟩

end TwoPartitionVisibilityAndDet


end CriticalEmbedding.Feedback.Neon2TwoPartitionCarrierIntegration
