import CriticalEmbedding.Feedback.GaugeMeanPlacement

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open scoped Classical ContDiff Topology BigOperators NNReal
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n h : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]
open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
local notation "Key" => (ℕ ⊕ ℕ)
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Site" => MixedPhysicalSite Key L n M
local notation "Weight" => MixedPhysicalWeight Key n M
section FailedRadialRoom
open Installation.PolarGap
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
variable [DecidableEq L] {atlas : BufferedScalarAtlas L n M}
    {chosen : PhysicalTransferBlocks atlas} {centers : L → X}
    {e : Pos} {small : (e:ℝ) ≤ 1} {g : Reference.Draft.Metric n M}
    {Fout : M → Y} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
    (failed : RegisteredFailedStage atlas chosen centers e small g Fout
      ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
    (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fout)
    (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (P : PhysicalFeedbackParameters n failed.stage)
    (geometry : MixedPriceGeometry atlas)
    (phase₀ : L → Key → X → ℝ) (wave₀ : L → Key → ℝ)
local notation "roomSite" => physicalMixedSite atlas geometry centers e small (chosen.block failed.stage)
  g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase₀ wave₀
section TransitionPrice
section RegisteredCoreCost
open GlobalEmbedding.Upgrade
variable {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {laws : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h := h) (Hh := H (owner x)) site (owner x) tensor metric
      (laws (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R)
section UniformCore

section GaugeCubatureResolve

/-- One variable multiplies the entire angular rule at a spatial sheet.
Its right hand side is one because the original strengths are already
included in the two positions. -/
theorem registered_slot_feedback {I : Type*} [Fintype I]
    (B : I → ℝ) (floor : ∀ i, 0 < B i) (R₀ : I → I → ℝ)
    {η : ℝ} (small : η < 1/2) (rows : ∀ i, ∑ j, |R₀ i j| ≤ η * B i) :
    let T := fun i j => R₀ i j / B i
    ∃ u : I → ℝ, (∀ i, 0 < u i) ∧ (∀ i, |u i - 1| ≤ η/(1-η)) ∧
      (∀ i, u i * B i = B i - ∑ j, u j * R₀ i j) ∧
      ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (prior measured : I → V),
        (∑ j, u j • measured j) = (∑ j, prior j) +
          ∑ j, u j • (measured j - prior j - ∑ i, T i j • prior i) := by
  intro T
  have paid (i : I) : ∑ j, |T i j| * (1:ℝ) ≤ η * 1 := by
    simp only [T, abs_div, abs_of_pos (floor i), mul_one, ← Finset.sum_div]
    exact (div_le_iff₀ (floor i)).mpr (rows i)
  obtain ⟨u,pos,close,solve,_⟩ := exists_positive_cubature_correction T (fun _ => 1)
    (fun _ => one_pos) small paid
  refine ⟨u,pos,fun i => by simpa only [mul_one] using close i,?_,?_⟩
  · intro i
    have h := congrArg (fun t : ℝ => t * B i) (solve i)
    change (u i + ∑ j, T i j * u j) * B i = 1 * B i at h
    rw [add_mul,Finset.sum_mul,one_mul] at h
    rw [eq_sub_iff_add_eq]
    refine Eq.trans ?_ h
    apply congrArg (u i * B i + ·)
    apply Finset.sum_congr rfl
    intro j _
    change u j * R₀ i j = R₀ i j / B i * u j * B i
    field_simp [(floor i).ne'] <;> ring
  · intro V _ _ prior measured
    simpa only [one_smul] using corrected_cubature_readout T (fun _ => 1) u solve prior measured

theorem OriginalAngularAtoms.registered_gain {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}
    (Q : OriginalAngularAtoms ν) (G : GlobalSamplingPrimary Θ n M) (t : ℝ) (nn : 0 ≤ t)
    (ob : OpenPartialHomeomorph M X) (y : X) :
    Q.diagonal (G.reweight (fun _ => t)) ob y = t • Q.diagonal G ob y := by
  rw [Q.diagonal_eq_read,Q.diagonal_eq_read]
  simp only [G.chartMean_reweight (fun _ => t) (fun _ => nn)]
  exact Q.read_smul t (fun θ => G.chartMean ob θ y)

abbrev ReachedGaussianPartition.registeredSheetIndex (step : Pos) :=
  Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))

/-- The chart read is formed from the same positive angular masses. Both
positions of every angular packet receive the square root of its sheet gain. -/
theorem ReachedGaussianPartition.registered_sheet_read (order : ℕ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (u : E₀.registeredSheetIndex R step → ℝ) (pos : ∀ i, 0 < u i)
    (ob : OpenPartialHomeomorph M X) (y : X) :
    chartTensorField ob (E₀.registeredGridTensor R order step atoms
      (fun i l => (prim i l).reweight (fun _ => u ⟨i,l⟩))).val y =
      ∑ j : E₀.registeredSheetIndex R step,
        u j • (atoms j.1 j.2).diagonal (prim j.1 j.2) ob y := by
  rw [E₀.registered_grid_tensor_chart R order step atoms _ ob, Fintype.sum_sigma]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun l _ =>
    (atoms i l).registered_gain (prim i l) _ (pos ⟨i,l⟩).le ob y))

/-- Absolute row test in terms of the measured chart differences, before
any normal placement. The absolute values are inside the sheet sum. -/
theorem registered_sheet_row {I : Type*} [Fintype I]
    (row : StrongDual ℝ S →L[ℝ] ℝ) (stress : S ≃ₗ[ℝ] SymmetricSquare X)
    (prior measured : I → ChartForm X) :
    (∑ j, |row (integerFeedbackStressRead stress (measured j - prior j))|) ≤
      ‖row‖ * ‖integerFeedbackStressRead stress‖ * ∑ j, ‖measured j - prior j‖ := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← Real.norm_eq_abs, mul_assoc]
  exact (row.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((integerFeedbackStressRead stress).le_opNorm _) (norm_nonneg row))

/-- The original positive masses, with no division by the smallest
angular weight, control each sheet term of the absolute row test. -/
theorem OriginalAngularAtoms.registered_sheet_error {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}
    (Q : OriginalAngularAtoms ν) (F G : GlobalSamplingPrimary Θ n M)
    (ob : OpenPartialHomeomorph M X) (y : X) :
    ‖Q.diagonal G ob y - Q.diagonal F ob y‖ ≤
      ∑ a, Q.weight a * ‖G.chartMean ob (Q.point a) y - F.chartMean ob (Q.point a) y‖ := by
  simp only [OriginalAngularAtoms.diagonal_eq_read, OriginalAngularAtoms.read,
    ← Finset.sum_sub_distrib, ← smul_sub]
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum fun a _ => by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Q.positive a)]

set_option maxHeartbeats 22000000 in
/-- The finite matrix is evaluated at the original spatial centers with
the original signed sheet response. The sign of the tensor given to the
normal placement is opposite to the sign in the feedback matrix. -/
theorem ReachedGaussianPartition.registered_resolve_grid (order : ℕ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (p : ℕ) (C : ℝ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    {x : ℝ} (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    {η : ℝ} (small : η < 1/2) :
    let d := Real.sqrt (site.amplitude^x)
    let frozen := fun i : ↥E₀.labels => E₀.chargedGridPrimary R order p C par band i d step
    let I₀ := E₀.registeredSheetIndex R step
    let loc := fun i : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R i.1 step)).symm i.2
    let c := fun i : I₀ => physicalLatticeSite (step:ℝ) (loc i).2.val
    let e := fun i : I₀ => site.chart (owner i.1.val)
    let B := fun i : I₀ => E₀.actualStrength R order p C i.1 (loc i).1 d (c i)
    let read := fun (i : I₀) (F : ChartForm X) =>
      E₀.actualResponse R order i.1 (loc i).1 (c i)
        (integerFeedbackStressRead (E₀.equation R i.1).stress F)
    let prior := fun (ob : OpenPartialHomeomorph M X) (y : X) (j : I₀) =>
      (atoms j.1 j.2).diagonal (frozen j.1 j.2) ob y
    let measured := fun (ob : OpenPartialHomeomorph M X) (y : X) (j : I₀) =>
      (atoms j.1 j.2).diagonal (prim j.1 j.2) ob y
    let response := fun i j => read i (measured (e i) (c i) j - prior (e i) (c i) j)
    (∀ i a (z : (E₀.equation R i).domain), 0 < E₀.actualStrength R order p C i a d z.val) →
    (∀ i, ∑ j, |response i j| ≤ η * B i) →
    ∃ u : I₀ → ℝ, (∀ i, 0 < u i) ∧ (∀ i, |u i - 1| ≤ η/(1-η)) ∧
      let old := fun i l => (frozen i l).reweight (fun _ => u ⟨i,l⟩)
      let fresh := fun i l => (prim i l).reweight (fun _ => u ⟨i,l⟩)
      let T := registeredGaugeDelta (E₀.registeredGridTensor R order step atoms old)
        (E₀.registeredGridTensor R order step atoms fresh)
      ∃ H₁ : ReachedGaussianTarget R E₀, H₁.tensorField = T ∧
        (∀ i, u i * B i = B i + H₁.densityRead R E₀ order 1 0 i.1 (loc i).1 (c i)) ∧
        ∀ (ob : OpenPartialHomeomorph M X) (y : X),
          chartTensorField ob (E₀.registeredGridTensor R order step atoms fresh).val y =
            chartTensorField ob (E₀.registeredGridTensor R order step atoms frozen).val y +
            ∑ j, u j • (measured ob y j - prior ob y j -
              ∑ i, (response i j / B i) • prior ob y i) := by
  classical
  intro d frozen I₀ loc c e B read prior measured response floor rows
  have hit (i : I₀) : c i ∈ (E₀.equation R i.1).domain :=
    (E₀.buffer i.1.val).2.trans inter_subset_left
      ((mem_physicalLatticeSites (Metric.closedBall (R i.1.val).center (E₀.width i.1.val))
        (isCompact_closedBall _ _) step _).mp (loc i).2.property)
  have bp (i : I₀) : 0 < B i := floor i.1 (loc i).1 ⟨c i,hit i⟩
  obtain ⟨u,pos,close,solve,balance⟩ := registered_slot_feedback B bp response small rows
  refine ⟨u,pos,close,?_⟩
  intro old fresh T
  obtain ⟨H₁,same,_⟩ := E₀.registered_gauge_read_jet R order step atoms old fresh 0 step
  refine ⟨H₁,same,?_,?_⟩
  · intro i
    have delta : chartTensorField (e i) H₁.tensorField.val (c i) =
        -(∑ j, u j • (measured (e i) (c i) j - prior (e i) (c i) j)) := by
      rw [same]
      change chartTensorField (e i) ((E₀.registeredGridTensor R order step atoms old).val -
        (E₀.registeredGridTensor R order step atoms fresh).val) (c i) = _
      rw [chartTensorField_sub, Pi.sub_apply,
        E₀.registered_sheet_read R order step atoms frozen u pos,
        E₀.registered_sheet_read R order step atoms prim u pos]
      simp only [measured, prior, smul_sub, Finset.sum_sub_distrib, neg_sub]
    have actual : H₁.densityRead R E₀ order 1 0 i.1 (loc i).1 (c i) =
        read i (chartTensorField (e i) H₁.tensorField.val (c i)) := by
      have hr := H₁.same i.1 (hit i)
      rw [(E₀.equation R i.1).readGlobalMeanTensor_eq_fixedStressRead] at hr
      simp only [ReachedGaussianTarget.densityRead,
        SpatialGaussianFamily.SelectedLabelGeometry.extendedSelected,
        Nat.one_ne_zero, ite_false, zero_mul, zero_add, hr, read, ReachedGaussianPartition.actualResponse,
        Function.comp_apply, e]
    rw [solve i, actual, delta]
    simp only [response, read, map_neg, map_sum, map_smul, RingHom.id_apply, smul_eq_mul, sub_eq_add_neg]
  · intro ob y
    rw [E₀.registered_sheet_read R order step atoms prim u pos ob y,
      E₀.registered_grid_tensor_chart R order step atoms frozen ob]
    have h := balance (ChartForm X) (prior ob y) (measured ob y)
    have reindex : (∑ i : I₀, prior ob y i) =
        ∑ i : ↥E₀.labels, ∑ l, (atoms i l).diagonal (frozen i l) ob y := by
      rw [Fintype.sum_sigma]
    rw [reindex] at h
    exact h

#print axioms registered_slot_feedback
#print axioms ReachedGaussianPartition.registered_resolve_grid


set_option maxHeartbeats 26000000 in
/-- Combining the finite solve and the original normal placement leaves
only the quadrature error of the signed sheet. The identity is valid on
every observer domain and hence for every within derivative there. -/
theorem ReachedGaussianPartition.registered_resolved_placement (order : ℕ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (p : ℕ) (C : ℝ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    {x : ℝ} (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    {η : ℝ} (small : η < 1/2) :
    let d := Real.sqrt (site.amplitude^x)
    let frozen := fun i : ↥E₀.labels => E₀.chargedGridPrimary R order p C par band i d step
    let I₀ := E₀.registeredSheetIndex R step
    let loc := fun i : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R i.1 step)).symm i.2
    let c := fun i : I₀ => physicalLatticeSite (step:ℝ) (loc i).2.val
    let e := fun i : I₀ => site.chart (owner i.1.val)
    let B := fun i : I₀ => E₀.actualStrength R order p C i.1 (loc i).1 d (c i)
    let read := fun (i : I₀) (F : ChartForm X) =>
      E₀.actualResponse R order i.1 (loc i).1 (c i)
        (integerFeedbackStressRead (E₀.equation R i.1).stress F)
    let prior := fun (ob : OpenPartialHomeomorph M X) (y : X) (j : I₀) =>
      (atoms j.1 j.2).diagonal (frozen j.1 j.2) ob y
    let measured := fun (ob : OpenPartialHomeomorph M X) (y : X) (j : I₀) =>
      (atoms j.1 j.2).diagonal (prim j.1 j.2) ob y
    let response := fun i j => read i (measured (e i) (c i) j - prior (e i) (c i) j)
    (∀ i a (z : (E₀.equation R i).domain), 0 < E₀.actualStrength R order p C i a d z.val) →
    (∀ i, ∑ j, |response i j| ≤ η * B i) →
    ∃ u : I₀ → ℝ, (∀ i, 0 < u i) ∧ (∀ i, |u i - 1| ≤ η/(1-η)) ∧
      let old := fun i l => (frozen i l).reweight (fun _ => u ⟨i,l⟩)
      let fresh := fun i l => (prim i l).reweight (fun _ => u ⟨i,l⟩)
      let T₀ := registeredGaugeDelta (E₀.registeredGridTensor R order step atoms old)
        (E₀.registeredGridTensor R order step atoms fresh)
      ∃ H₁ : ReachedGaussianTarget R E₀, H₁.tensorField = T₀ ∧
        let gain := fun i : I₀ => H₁.densityRead R E₀ order 1 0 i.1 (loc i).1 (c i)
        (∀ i, u i * B i = B i + gain i) ∧
        let N := E₀.equation R
        let A := E₀.cover R
        let table := E₀.table R order
        let selected := fun i:↥E₀.labels => fitMeanField (A i) 1 0
          (fun z:(N i).domain => (N i).readGlobalMeanTensor T₀ z.val)
        let leading := fun (i:↥E₀.labels) (z:X) =>
          if hz:z∈(N i).domain then (table i).operator 0 (selected i) ⟨z,hz⟩ else 0
        ∃ P:↥E₀.labels→QuarticMeanField n M,(∀ i,tsupport (P i).field⊆tsupport (E₀.amplitude R i)) ∧
          E₀.PlacedMaterialGerms R order 1 0 T₀ P ∧
          ∀ (j:S≃ₗ[ℝ] SymmetricSquare X) (obs:OpenPartialHomeomorph M X),
            obs∈IsManifold.maximalAtlas IM ∞ M →
            let back := fun i:↥E₀.labels => (site.chart (owner i.val):M→X) ∘ (obs.symm:X→M)
            let strain := fun y =>
              integerFeedbackStressRead j (chartTensorField obs (linearStrain (I:=IM) site.σ
                site.reference (finiteNormalMean Finset.univ P).field) y)
            let right := fun y => ∑ i,(E₀.amplitude R i (obs.symm y))^2 •
              ((leading i (back i y)).comp (meanObserverStressMap j (N i).stress (fderiv ℝ (back i) y)))
            let signed := fun y => ∑ i : I₀, (gain i / B i) • prior obs y i
            let changed := chartTensorField obs (E₀.registeredGridTensor R order step atoms fresh).val
            let baseline := chartTensorField obs (E₀.registeredGridTensor R order step atoms frozen).val
            let actual := fun y => integerFeedbackStressRead j (changed y - baseline y) + strain y
            let remainder := fun y => integerFeedbackStressRead j (signed y) - right y
            EqOn actual remainder obs.target ∧ ∀ k : ℕ,
              EqOn (iteratedFDerivWithin ℝ k actual obs.target)
                (iteratedFDerivWithin ℝ k remainder obs.target) obs.target := by
  classical
  intro d frozen I₀ loc c e B read prior measured response floor rows
  obtain ⟨u,pos,close,H₁,same,solve,_⟩ :=
    E₀.registered_resolve_grid R order step atoms prim p C par band small floor rows
  refine ⟨u,pos,close,?_⟩
  intro old fresh T₀
  refine ⟨H₁,same,?_⟩
  intro gain
  refine ⟨solve,?_⟩
  intro N A table selected leading
  have reg (i : ↥E₀.labels) : ContDiffOn ℝ ∞ (chartTensorField (site.chart (owner i.val)) T₀.val)
      (N i).domain := by
    let ob := site.chart (owner i.val)
    have maxe : ob ∈ IsManifold.maximalAtlas IM ∞ M :=
      nativeChart_mem_maximalAtlas (site.atlas.smoothChart (owner i.val))
        (site.center (owner i.val)) site.scale
    exact (E₀.registered_gauge_grid_jet R order step atoms old fresh ob maxe 0 step ∅
      isCompact_empty (empty_subset _)).smooth.mono (N i).inside
  obtain ⟨P,support,germs,placed⟩ := E₀.place_common_tensor_with_germs R order 1 0 T₀ reg
  refine ⟨P,support,germs,?_⟩
  intro j obs maximal back strain right signed changed baseline actual remainder
  have ratio (i : I₀) : gain i / B i = u i - 1 := by
    have hit : c i ∈ (E₀.equation R i.1).domain :=
      (E₀.buffer i.1.val).2.trans inter_subset_left
        ((mem_physicalLatticeSites (Metric.closedBall (R i.1.val).center (E₀.width i.1.val))
          (isCompact_closedBall _ _) step _).mp (loc i).2.property)
    have bp : 0 < B i := floor i.1 (loc i).1 ⟨c i,hit⟩
    have eq : u i * B i = B i + gain i := solve i
    rw [div_eq_iff bp.ne', sub_mul, one_mul, eq, add_sub_cancel_left]
  have eq : EqOn actual remainder obs.target := by
    intro y hy
    have base : baseline y = ∑ i : I₀, prior obs y i := by
      dsimp only [baseline]
      rw [E₀.registered_grid_tensor_chart R order step atoms frozen obs, Fintype.sum_sigma]
    have signedEq : signed y =
        chartTensorField obs (E₀.registeredGridTensor R order step atoms old).val y - baseline y := by
      rw [base, E₀.registered_sheet_read R order step atoms frozen u pos obs y]
      simp only [signed, ratio, sub_smul, one_smul, Finset.sum_sub_distrib, prior]
    have split : chartTensorField obs T₀.val y = signed y - (changed y - baseline y) := by
      change chartTensorField obs ((E₀.registeredGridTensor R order step atoms old).val -
        (E₀.registeredGridTensor R order step atoms fresh).val) y = _
      rw [chartTensorField_sub, Pi.sub_apply, signedEq]
      change chartTensorField obs (E₀.registeredGridTensor R order step atoms old).val y -
        changed y = _
      abel
    have place : integerFeedbackStressRead j (chartTensorField obs T₀.val y) - strain y = right y :=
      (placed j obs maximal).1 hy
    rw [split,map_sub] at place
    change integerFeedbackStressRead j (changed y - baseline y) + strain y =
      integerFeedbackStressRead j (signed y) - right y
    rw [← place]
    abel
  exact ⟨eq,fun k _ hy => eq.iteratedFDerivWithin (𝕜:=ℝ) k hy⟩

#print axioms ReachedGaussianPartition.registered_resolved_placement

section GaugeFeedbackRows

open GlobalEmbedding.Paper.SymmetricSquareNorms

/-- A node's angular mass occurs once in the absolute grid estimate. -/
theorem OriginalAngularAtoms.registered_slot_mass {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}
    (Q : OriginalAngularAtoms ν) (F G : GlobalSamplingPrimary Θ n M)
    (a : Fin Q.count) (ob : OpenPartialHomeomorph M X) (y : X) (d : Pos) :
    registeredGaugeSlotLoad (Q.positions F) (Q.positions G) a ob y d =
      Q.weight a * registeredGaugeSlotLoad F G (Q.point a) ob y d := by
  have eq (U : GlobalSamplingPrimary Θ n M) :
      (Q.positions U).chartMean ob a y = Q.weight a • U.chartMean ob (Q.point a) y :=
    (U.select Q.point).chartMean_reweight Q.weight (fun j => (Q.positive j).le) ob a y
  rw [registeredGaugeSlotLoad,registeredGaugeSlotLoad,eq F,eq G,← smul_sub,norm_smul,
    Real.norm_eq_abs,abs_of_pos (Q.positive a),mul_div_assoc]

set_option maxHeartbeats 12000000 in
/-- To take the absolute value inside the sheet sum, reverse the two
materials precisely on negative entries of this row. This test tensor
uses the existing smooth chart extensions. No operator bound on unrelated
stress directions and no minimum cubature mass enter the estimate. -/
theorem ReachedGaussianPartition.registered_feedback_absolute (order : ℕ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (frozen prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) (z : (E₀.equation R i).domain) (d : Pos)
    {m₀ : ℕ} (slots : Fin m₀ ≃ Fin (R i.val).packet.count) (count : ℕ) (hm : m₀ ≤ count)
    (M₀ γ : ℝ) (positive : 0 < γ)
    (value : ∀ y ∈ (E₀.equation R i).domain, ‖(R i.val).packet.templateRaw slots y‖ ≤ M₀)
    (margin : ∀ y ∈ (E₀.equation R i).domain, ∀ l : Fin m₀, ∀ u : X, ‖u‖=1 →
      let q := (R i.val).packet.templateRaw slots y l
      ∃ k, γ ≤ inner ℝ (q.2.1 (q.1 k)) u) :
    let I₀ := E₀.registeredSheetIndex R step
    let N := E₀.equation R i
    let ob := site.chart (owner i.val)
    let read := fun F : ChartForm X => E₀.actualResponse R order i a z.val (integerFeedbackStressRead N.stress F)
    let fee := ∑ j : I₀, ∑ l : Fin (atoms j.1 j.2).count,
      (atoms j.1 j.2).weight l * registeredGaugeSlotLoad (frozen j.1 j.2) (prim j.1 j.2)
        ((atoms j.1 j.2).point l) ob z.val d
    let K := materialSheetPrice (StrongDual ℝ S) n count M₀ γ positive 0
    (∑ j : I₀, |read ((atoms j.1 j.2).diagonal (prim j.1 j.2) ob z.val -
      (atoms j.1 j.2).diagonal (frozen j.1 j.2) ob z.val)|) ≤
      (|K| * ‖integerFeedbackStressRead tensor‖ * fee) * (d:ℝ)^2 := by
  classical
  intro I₀ N ob read fee K
  let row := fun j : I₀ => read ((atoms j.1 j.2).diagonal (prim j.1 j.2) ob z.val -
    (atoms j.1 j.2).diagonal (frozen j.1 j.2) ob z.val)
  let lhs := fun j l => if 0 ≤ row ⟨j,l⟩ then prim j l else frozen j l
  let rhs := fun j l => if 0 ≤ row ⟨j,l⟩ then frozen j l else prim j l
  let T := registeredGaugeDelta (E₀.registeredGridTensor R order step atoms lhs)
    (E₀.registeredGridTensor R order step atoms rhs)
  have each (j : I₀) : read ((atoms j.1 j.2).diagonal (lhs j.1 j.2) ob z.val -
      (atoms j.1 j.2).diagonal (rhs j.1 j.2) ob z.val) = |row j| := by
    rcases j with ⟨j,l⟩
    by_cases h : 0 ≤ row ⟨j,l⟩
    · simp only [lhs,rhs,if_pos h,abs_of_nonneg h] <;> rfl
    · simp only [lhs,rhs,if_neg h,abs_of_neg (lt_of_not_ge h)]
      rw [← neg_sub ((atoms j l).diagonal (prim j l) ob z.val)]
      simp only [row,read,map_neg]
  have eq : read (chartTensorField ob T.val z.val) = ∑ j : I₀, |row j| := by
    change read (chartTensorField ob ((E₀.registeredGridTensor R order step atoms lhs).val -
      (E₀.registeredGridTensor R order step atoms rhs).val) z.val) = _
    rw [chartTensorField_sub,Pi.sub_apply,E₀.registered_grid_tensor_chart R order step atoms lhs ob,
      E₀.registered_grid_tensor_chart R order step atoms rhs ob]
    simp only [← Finset.sum_sub_distrib,read,map_sum]
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => each ⟨j,l⟩
  have price : ‖N.readGlobalMeanTensor T z.val‖ ≤ (‖integerFeedbackStressRead tensor‖*fee)*(d:ℝ)^2 := by
    have same : (∑ j : ↥E₀.labels, ∑ l, ∑ k : Fin (atoms j l).count,
        registeredGaugeSlotLoad ((atoms j l).positions (lhs j l)) ((atoms j l).positions (rhs j l))
          k ob z.val d) = fee := by
      dsimp only [fee,I₀,ReachedGaussianPartition.registeredSheetIndex]
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
        Finset.sum_congr rfl fun k _ => ?_
      rw [OriginalAngularAtoms.registered_slot_mass]
      by_cases h : 0 ≤ row ⟨j,l⟩
      · simp only [lhs,rhs,if_pos h,registeredGaugeSlotLoad]
        rw [norm_sub_rev]
      · simp only [lhs,rhs,if_neg h]
    rw [← same]
    exact E₀.registered_gauge_grid_load R order step atoms lhs rhs i z.val d
  obtain ⟨H₁,same,jet⟩ := E₀.registered_gauge_read_jet R order step atoms lhs rhs 0 step
  have raw : WeightedJetBound 0 step N.domain ((R i.val).packet.templateRaw slots) (max 1 M₀) := by
    refine ⟨zero_le_one.trans (le_max_left _ _),?_⟩
    intro k hk y hy
    simpa only [Nat.eq_zero_of_le_zero hk,pow_zero,one_mul,norm_iteratedFDeriv_zero] using
      (value y hy).trans (le_max_right 1 M₀)
  have paid := ((E₀.registered_signed_sheet R H₁ order 0 i slots count hm M₀ γ positive
    step (max 1 M₀) (le_max_left _ _) value margin raw _ (jet i) a).2 z).2.1
  have selected : H₁.densityRead R E₀ order 1 0 i a z.val = read (chartTensorField ob T.val z.val) := by
    have hr := H₁.same i z.property
    rw [N.readGlobalMeanTensor_eq_fixedStressRead,same] at hr
    simp only [ReachedGaussianTarget.densityRead, SpatialGaussianFamily.SelectedLabelGeometry.extendedSelected,
      Nat.one_ne_zero,ite_false,zero_mul,zero_add,hr,read,ReachedGaussianPartition.actualResponse,
      Function.comp_apply,ob,N,T]
  rw [selected,eq,same] at paid
  change (∑ j : I₀, |row j|) ≤ _
  rw [mul_assoc |K|,mul_assoc |K|]
  exact (le_abs_self _).trans (paid.trans (mul_le_mul (le_abs_self _) price
    (norm_nonneg _) (abs_nonneg _)))

/-- The geometric test uses each band's own lattice spacing and counts a
sheet only once, even when the angular rule on it has many repeated nodes. -/
def ReachedGaussianPartition.registeredFeedbackLive (step d : Pos) (β : ℝ) (point : M)
    (j : E₀.registeredSheetIndex R step) : Prop :=
  let loc := (Fintype.equivFin (E₀.chargedGridIndex R j.1 step)).symm j.2
  let c := physicalLatticeSite (step:ℝ) loc.2.val
  point ∈ tsupport (E₀.amplitude R j.1) ∧
    ∀ k, |(site.chart (owner j.1.val) point-c) k| ≤ (d:ℝ)*(3/site.amplitude^β)

set_option maxHeartbeats 4500000 in
theorem ReachedGaussianPartition.registered_feedback_box
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (sheets : ℕ) (w : Pos) (bumps : E₀.PhysicalBumps R w)
    (sheetCap : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ sheets)
    (step d : Pos) (spacing : (step:ℝ) = (d:ℝ)*site.amplitude^par.β) (point : M) :
    let live := Finset.univ.filter (E₀.registeredFeedbackLive R step d par.β point)
    (live.card:ℝ) ≤ (registeredReturnCount n M L sheets:ℝ) *
      (2*((2:ℝ≥0):ℝ)*site.amplitude^(-(par.β+par.β))+5)^n := by
  classical
  intro live
  let I₀ := E₀.registeredSheetIndex R step
  let room := fun j : I₀ => j.1
  let loc := fun j : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R j.1 step)).symm j.2
  let idx := fun j : I₀ => -(loc j).2.val
  let center := fun j : I₀ => physicalLatticeSite (step:ℝ) (loc j).2.val
  have inj : Injective (fun j : I₀ => (room j,(loc j).1.val,(0:ℕ),idx j)) := by
    rintro ⟨i,l⟩ ⟨i',l'⟩ h
    have eq : i = i' := congrArg Prod.fst h
    subst i'
    let dec := (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm
    have hs : (dec l).1.val = (dec l').1.val := congrArg (fun p => p.2.1) h
    have hp : -(dec l).2.val = -(dec l').2.val := congrArg (fun p => p.2.2.2) h
    have hl : l = l' := dec.injective (Prod.ext (Fin.ext hs) (Subtype.ext (neg_injective hp)))
    subst l'
    rfl
  obtain ⟨hw,_,_,_,overlap,supportEq,_⟩ := bumps
  let patch := fun i : ↥E₀.labels => materialPhysicalBump (site.chart (owner i.val)) (R i.val).center
    (⟨(w:ℝ),hw⟩ : Pos)
  let kept := Finset.univ.filter fun i : ↥E₀.labels => point ∈ tsupport (patch i)
  have keeps (j) (hj : j ∈ live) : room j ∈ kept := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    have agree : tsupport (E₀.amplitude R (room j)) = tsupport (patch (room j)) :=
      (materialSquareAmplitude_tsupport E₀.amplitudeBase _).trans (supportEq _)
    rw [← agree]
    exact (Finset.mem_filter.mp hj).2.1
  let T := site.amplitude^(-(par.β+par.β))
  have tp : 0 ≤ T := Real.rpow_nonneg site.positive.le _
  let coord (i : ↥E₀.labels) : Fin n → ℝ :=
    fun k => ((step:ℝ)⁻¹ • ((site.chart (owner i.val)) point-(0:X))) k
  have close (j) (hj : j ∈ live) : ∀ k, |coord (room j) k-(idx j k:ℝ)| ≤ 3*T := by
    have scaled : (d:ℝ)*(3/site.amplitude^par.β) = (step:ℝ)*(3*T) := by
      rw [spacing]
      dsimp only [T]
      rw [show -(par.β+par.β) = -par.β + -par.β by ring,Real.rpow_add site.positive,Real.rpow_neg site.positive.le]
      field_simp [(Real.rpow_pos_of_pos site.positive par.β).ne'] <;> ring
    refine primaryGrid_coordinate_bound (0:X) (site.chart (owner (room j).val) point) step (idx j) ?_
    intro k
    rw [← show center j = nativeGridCenter (0:X) step (idx j) from physicalLatticeSite_original step _]
    exact ((Finset.mem_filter.mp hj).2.2 k).trans_eq scaled
  have card := registered_site_count live kept room (fun j => (loc j).1.val)
    (fun _ => 0) idx inj (physicalMaterialOverlap (n:=n) M L) sheets 1 (overlap point) keeps
    (fun j _ => (loc j).1.isLt.trans_le (sheetCap _)) (fun _ _ => Nat.zero_lt_one)
    coord (radius := 3*T) (by positivity) close
  have box := registered_radius_three_payment (n:=n) (slots:=1) tp
    (registeredReturnCount_bounds n M L sheets).1
  simp only [Nat.mul_one,NNReal.coe_ofNat,mul_assoc] at card box
  simpa only [T,NNReal.coe_ofNat,mul_assoc] using card.trans box

set_option maxHeartbeats 4500000 in
theorem ReachedGaussianPartition.registered_feedback_count
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (sheets : ℕ) (w : Pos) (bumps : E₀.PhysicalBumps R w)
    (sheetCap : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ sheets)
    (step d : Pos) (spacing : (step:ℝ) = (d:ℝ)*site.amplitude^par.β) (point : M) :
    let live := Finset.univ.filter (E₀.registeredFeedbackLive R step d par.β point)
    (live.card:ℝ) ≤ (registeredReturnCount n M L sheets:ℝ) *
      (9^n*site.amplitude^(-(blockExponent stage/1024))) := by
  classical
  intro live
  let T := site.amplitude^(-(par.β+par.β))
  have exactBox := E₀.registered_feedback_box R par sheets w bumps sheetCap step d spacing point
  refine exactBox.trans ?_
  simpa only [T,NNReal.coe_ofNat,mul_assoc] using mul_le_mul_of_nonneg_left
    (registered_active_reserve_count par site.positive site.small)
    (Nat.cast_nonneg (α:=ℝ) (registeredReturnCount n M L sheets))

/-- The direct absolute sum over the occupied fine lattice boxes. This
bounds the majorant, and makes no assertion of a lower bound on the error. -/
theorem ReachedGaussianPartition.registered_fine_live_budget
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (sheets : ℕ) (w : Pos) (bumps : E₀.PhysicalBumps R w)
    (sheetCap : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ sheets)
    (step d : Pos) (spacing : (step:ℝ) = (d:ℝ)*site.amplitude^par.β)
    (fine : (d:ℝ)^2 = site.amplitude^(blockExponent stage+2*par.β))
    (dim : 2 ≤ n) (point : M) :
    let live := Finset.univ.filter (E₀.registeredFeedbackLive R step d par.β point)
    let τ := site.amplitude^par.β
    let e := blockExponent stage - (n:ℝ)*par.β
    (live.card:ℝ)*((d:ℝ)^2*τ^(n-2)) ≤
      (registeredReturnCount n M L sheets:ℝ)*9^n*site.amplitude^e ∧
      par.β+par.η < e ∧ e < 9/8 := by
  classical
  intro live τ e
  have hp := site.positive
  have hs := site.small
  let T := site.amplitude^(-(par.β+par.β))
  have large : 1 ≤ T := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hp hs
      (show -(par.β+par.β) ≤ (0:ℝ) by linarith only [par.beta_pos])
  have box : (2*((2:ℝ≥0):ℝ)*T+5)^n ≤ 9^n*site.amplitude^(-(par.β+par.β)*(n:ℝ)) := by
    rw [Real.rpow_mul_natCast hp.le,← mul_pow,NNReal.coe_ofNat]
    exact pow_le_pow_left₀ (by linarith only [large]) (by dsimp only [T] at large; linarith only [large]) n
  have det := par.determinant_loss
  unfold physicalFeedbackMargin at det
  have b := blockExponent_pos stage
  refine ⟨?_,by dsimp only [e]; linarith only [det,b,par.fine_width,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) par.beta_pos.le],
    by dsimp only [e]; linarith only [blockExponent_le stage,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) par.beta_pos.le]⟩
  have count := E₀.registered_feedback_box R par sheets w bumps sheetCap step d spacing point
  have price := count.trans (mul_le_mul_of_nonneg_left box (Nat.cast_nonneg _))
  have tp : 0 < τ := Real.rpow_pos_of_pos hp _
  refine (mul_le_mul_of_nonneg_right price
    (mul_nonneg (sq_nonneg (d:ℝ)) (pow_nonneg tp.le (n-2)))).trans_eq ?_
  have paid : (d:ℝ)^2*τ^(n-2) = site.amplitude^(blockExponent stage+par.β*(n:ℝ)) := by
    rw [fine,Real.rpow_add hp,show 2*par.β = par.β*((2:ℕ):ℝ) by norm_num <;> ring,
      Real.rpow_mul_natCast hp.le,mul_assoc,← pow_add,show 2+(n-2) = n by omega,
      Real.rpow_add hp,Real.rpow_mul_natCast hp.le]
  rw [paid,← mul_assoc, mul_assoc _ (site.amplitude^(-(par.β+par.β)*(n:ℝ))),
    ← Real.rpow_add hp,show -(par.β+par.β)*(n:ℝ)+(blockExponent stage+par.β*(n:ℝ)) = e by
      dsimp only [e]; ring]

#print axioms ReachedGaussianPartition.registered_fine_live_budget

private theorem registered_feedback_mass_budget {I : Type*} [Fintype I]
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    {x h : ℝ} (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (hp : 0 < h) (one : h ≤ 1) (d : Pos) (width : (d:ℝ)^2 = h^x)
    (live : I → Prop) [DecidablePred live] (num : ℕ)
    (card : ((Finset.univ.filter live).card:ℝ) ≤ (num:ℝ)*(9^n*h^(-(blockExponent stage/1024))))
    (angles : I → ℕ) (weight cost : ∀ j, Fin (angles j) → ℝ)
    (positive : ∀ j a, 0 < weight j a)
    (mass K A : ℝ) (mn : 0 ≤ mass) (kn : 0 ≤ K) (an : 0 ≤ A)
    (total : ∀ j, ∑ a, weight j a ≤ mass)
    (entry : h ≤ fixedSourceThreshold ((num:ℝ)*9^n*(K*(mass*A))) (blockExponent stage/1024) 128)
    (paid : ∀ j a, cost j a ≤ if live j then A*h^(-((1021/1024:ℝ)*blockExponent stage)) else 0) :
    (K*(∑ j, ∑ a, weight j a * cost j a))*(d:ℝ)^2 ≤ 128*h^(par.β+par.η) := by
  let b := blockExponent stage
  let price := A*h^(-((1021/1024:ℝ)*b))
  have pn : 0 ≤ price := mul_nonneg an (Real.rpow_nonneg hp.le _)
  have each (j : I) : ∑ a, weight j a * cost j a ≤ if live j then mass*price else 0 := by
    by_cases hj : live j
    · rw [if_pos hj]
      apply le_trans _ (mul_le_mul_of_nonneg_right (total j) pn)
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
        (by simpa only [if_pos hj] using paid j a) (positive j a).le
    · rw [if_neg hj]
      exact Finset.sum_nonpos fun a _ => mul_nonpos_of_nonneg_of_nonpos
        (positive j a).le (by simpa only [if_neg hj] using paid j a)
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => each j)
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at sum
  apply registered_reserve_paid par band hp one d width
  calc
    _ ≤ K*((num:ℝ)*(9^n*h^(-(b/1024)))*(mass*price)) :=
      mul_le_mul_of_nonneg_left (sum.trans
        (mul_le_mul_of_nonneg_right card (mul_nonneg mn pn))) kn
    _ = ((num:ℝ)*9^n*(K*(mass*A))) * h^(-((511/512:ℝ)*b)) := by
      dsimp only [price]
      rw [show -((511/512:ℝ)*b) = -(b/1024) + -((1021/1024:ℝ)*b) by ring,
        Real.rpow_add hp]
      ring
    _ ≤ _ := (registered_reserve_entry stage _ (by positivity :
      0 ≤ (num:ℝ)*9^n*(K*(mass*A)))).2 h hp entry

/-- The extra one in the denominator of the original entry threshold
makes the feedback fraction strictly less than one half. -/
theorem registered_feedback_fraction {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (flight radius : ℝ) (fee : ℕ → ℝ × ℝ) (J : ℕ) {h : ℝ} (hp : 0 < h)
    (entry : h ≤ physicalSharedDensityEntry par flight radius fee J) :
    let ε := 128*h^(par.β+par.η)
    let η := ε/(1/2+ε)
    η < 1/2 ∧ η/(1-η) = 2*ε ∧ ∀ B : ℝ, 1/2+ε ≤ B → ε ≤ η*B := by
  intro ε η
  let K := 128*physicalSharedTailPrice J fee
  have first : 1 ≤ physicalSharedTailPrice J fee := by
    simpa using physicalSharedTailPrice_prefix J fee (p:=0) (Nat.zero_le _)
  have big : 128 ≤ K := by dsimp only [K]; linarith only [first]
  have pos : 0 < K+1 := by linarith only [big]
  have gain := add_pos par.beta_pos par.eta_pos
  have under : h ≤ ((min 1 ((1:ℝ)/2))/(K+1))^(par.β+par.η)⁻¹ :=
    (entry.trans (min_le_right _ _)).trans (min_le_right _ _)
  have bound := Real.rpow_le_rpow hp.le under gain.le
  rw [Real.rpow_inv_rpow (div_nonneg (by norm_num) pos.le) gain.ne'] at bound
  have charge := (le_div_iff₀ pos).mp (bound.trans
    (div_le_div_of_nonneg_right (min_le_right _ _) pos.le))
  have rp := Real.rpow_pos_of_pos hp (par.β+par.η)
  have strict : ε < 1/2 := by
    dsimp only [ε]
    rw [mul_comm]
    exact (mul_lt_mul_of_pos_left (by linarith only [big] : 128 < K+1) rp).trans_le charge
  have ep : 0 < ε := by dsimp only [ε]; positivity
  have dp : 0 < 1/2+ε := by positivity
  have small : η < 1/2 := (div_lt_iff₀ dp).mpr (by linarith only [strict])
  refine ⟨small,?_,?_⟩
  · rw [div_eq_iff (show 1-η ≠ 0 by linarith only [small])]
    dsimp only [η]
    field_simp [dp.ne'] <;> ring
  · intro B hb
    exact (div_mul_cancel₀ ε dp.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left hb (div_pos ep dp).le)

set_option maxHeartbeats 6000000 in
/-- Remove the angular mass from the paid position estimate without an
inverse mass in the price. The original lattice Jacobian and strength
remain, and the source-chart cutoff implies the exact sheet test. -/
theorem ReachedGaussianPartition.registered_feedback_node
    (step d : Pos) (β : ℝ) (j : E₀.registeredSheetIndex R step)
    (T U : FixedGaussianMaterial site) (src : U.source = T.source) (body : U.body = T.body)
    (home : T.source = owner j.1.val)
    (held : T.chart.symm '' T.body ⊆ tsupport (E₀.amplitude R j.1))
    {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} (Q : OriginalAngularAtoms ν)
    (F G : GlobalSamplingPrimary Θ n M) (l : Fin Q.count)
    (jac strength : ℝ) (jp : 0 ≤ jac) (sp : 0 ≤ strength)
    (ξ : StrongDual ℝ X) (C «D» : Y) (A₀ A₁ : X →L[ℝ] Y) (ρ A : ℝ)
    (ob : OpenPartialHomeomorph M X) (maximal : ob ∈ IsManifold.maximalAtlas IM ∞ M)
    (z : X) (hz : z ∈ ob.target) :
    let loc := (Fintype.equivFin (E₀.chargedGridIndex R j.1 step)).symm j.2
    let c := physicalLatticeSite (step:ℝ) loc.2.val
    let amp := Real.sqrt jac*Real.sqrt (Q.weight l*strength)
    let t := (T.chart : M → X) ∘ ob.symm
    let B := (2:ℝ)^(0+1:ℕ)*A*(‖(d:ℝ) • «D»‖ + ‖A₀‖*ρ) +
      (2:ℝ)^(0+1:ℕ)*A*(‖(-(d:ℝ)) • C‖ + ‖A₁‖*ρ)
    let slope := (|(d:ℝ)| + ‖ξ‖) * |B| * ‖fderiv ℝ t z‖
    (∀ y ∈ T.body, ∀ k, |(y-c) k| ≤ (d:ℝ)*(3/site.amplitude^β)) →
    (Q.positions F).realPosition l = amp • T.onManifold T.nativeReal →
    (Q.positions F).imagPosition l = amp • T.onManifold T.nativeImag →
    (Q.positions G).realPosition l = amp • U.onManifold U.nativeReal →
    (Q.positions G).imagPosition l = amp • U.onManifold U.nativeImag →
    (∀ u v : X,
      let read := fun (W : FixedGaussianMaterial site) (w : X) =>
        registeredNativeGram (site:=site) W (c+(d:ℝ) • w) u v
      ForcingJet 0 ⟨1,one_pos⟩ univ (GaussianPrimary.offset c d '' T.body)
        (read U - read T) (registeredGaugeGramPrice 0 d ξ C «D» A₀ A₁ ρ A u v)) →
    ∀ cap : ℝ, 0 ≤ cap →
      (ob.symm z ∈ T.chart.symm '' T.body → jac*strength*slope^2 ≤ cap) →
      registeredGaugeSlotLoad F G (Q.point l) ob z d ≤
        if E₀.registeredFeedbackLive R step d β (ob.symm z) j then cap else 0 := by
  classical
  intro loc c amp t B slope tight fr fi gr gi jet cap nn bound
  have h := registered_gauge_slot_load T U src body (Q.positions F) (Q.positions G) l amp
    fr fi gr gi c d ξ C «D» A₀ A₁ ρ A jet ob maximal z hz
  rw [Q.registered_slot_mass] at h
  apply le_of_mul_le_mul_left _ (Q.positive l)
  refine h.trans ?_
  by_cases hit : ob.symm z ∈ T.chart.symm '' T.body
  · have kept : E₀.registeredFeedbackLive R step d β (ob.symm z) j := by
      refine ⟨held hit,?_⟩
      obtain ⟨y,hy,eq⟩ := hit
      have back : site.chart (owner j.1.val) (ob.symm z) = y := by
        rw [← eq,← home]
        exact T.chart.right_inv (T.target hy)
      change ∀ k, |(site.chart (owner j.1.val) (ob.symm z)-c) k| ≤ _
      rw [back]
      exact tight y hy
    rw [if_pos hit,if_pos kept]
    change (amp*slope)^2 ≤ Q.weight l * cap
    apply le_trans _ (mul_le_mul_of_nonneg_left (bound hit) (Q.positive l).le)
    dsimp only [amp]
    rw [mul_pow,mul_pow,Real.sq_sqrt jp,Real.sq_sqrt (mul_nonneg (Q.positive l).le sp)]
    exact le_of_eq (by ring)
  · rw [if_neg hit]
    exact mul_nonneg (Q.positive l).le (by split <;> first | exact nn | exact le_rfl)

#print axioms ReachedGaussianPartition.registered_feedback_node

set_option maxHeartbeats 22000000 in
/-- The two inputs of registered_resolve_grid on the actual centers.
The only local price test is on unweighted angular pairs. The threshold
uses the total law mass, independently of the number of cubature nodes. -/
theorem ReachedGaussianPartition.registered_feedback_rows (order : ℕ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (p : ℕ) (C : ℝ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    {x : ℝ} (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (spacing : (step:ℝ) = Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (J : ℕ) (fit : p ≤ J) (w : Pos) (bumps : E₀.PhysicalBumps R w)
    (fee : ℕ → ℝ × ℝ) (flight : ℝ) (flightNN : 0 ≤ flight)
    (length : (1+flight)*site.amplitude^(blockExponent stage/2-par.β-par.η)/128 ≤ (w:ℝ))
    (entry : site.amplitude ≤ physicalSharedDensityEntry par flight site.atlas.radius fee J)
    (source : ∀ (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) k, k ≤ p →
      WeightedJetBound (J-k) w (E₀.equation R i).domain
        (fun y => (w:ℝ)^k • (E₀.sharedTargets R order C k).densityRead R E₀ order k C i a y)
        (fee k).2)
    (m₀ : ↥E₀.labels → ℕ) (slots : ∀ i, Fin (m₀ i) ≃ Fin (R i.val).packet.count)
    (count : ℕ) (number : ∀ i, m₀ i ≤ count) (M₀ γ : ℝ) (positive : 0 < γ)
    (value : ∀ (i : ↥E₀.labels) y, y ∈ (E₀.equation R i).domain →
      ‖(R i.val).packet.templateRaw (slots i) y‖ ≤ M₀)
    (margin : ∀ (i : ↥E₀.labels) y, y ∈ (E₀.equation R i).domain →
      ∀ l : Fin (m₀ i), ∀ u : X, ‖u‖=1 →
        let q := (R i.val).packet.templateRaw (slots i) y l
        ∃ k, γ ≤ inner ℝ (q.2.1 (q.1 k)) u)
    (nativeWidth : Pos) (unit : ℝ)
    (mtj : ∀ i : ↥E₀.labels, (R i.val).packet.PhysicalMeanPrice (slots i) site (owner i.val)
      J nativeWidth C unit (keepFloor:=true))
    (observed : ∀ i : ↥E₀.labels, (E₀.equation R i).domain ⊆ site.obs (owner i.val))
    (mass A : ℝ) (mn : 0 ≤ mass) (an : 0 ≤ A)
    (law : ∀ i, (E₀.gaussian R order i).law₀.real univ ≤ mass) :
    let d : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let frozen := fun i : ↥E₀.labels => E₀.chargedGridPrimary R order p C par band i d step
    let I₀ := E₀.registeredSheetIndex R step
    let loc := fun i : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R i.1 step)).symm i.2
    let c := fun i : I₀ => physicalLatticeSite (step:ℝ) (loc i).2.val
    let e := fun i : I₀ => site.chart (owner i.1.val)
    let B := fun i : I₀ => E₀.actualStrength R order p C i.1 (loc i).1 d (c i)
    let read := fun (i : I₀) (F : ChartForm X) =>
      E₀.actualResponse R order i.1 (loc i).1 (c i)
        (integerFeedbackStressRead (E₀.equation R i.1).stress F)
    let prior := fun (ob : OpenPartialHomeomorph M X) (y : X) (j : I₀) =>
      (atoms j.1 j.2).diagonal (frozen j.1 j.2) ob y
    let measured := fun (ob : OpenPartialHomeomorph M X) (y : X) (j : I₀) =>
      (atoms j.1 j.2).diagonal (prim j.1 j.2) ob y
    let response := fun i j => read i (measured (e i) (c i) j - prior (e i) (c i) j)
    let ε := 128*site.amplitude^(par.β+par.η)
    let η := ε/(1/2+ε)
    let K := |materialSheetPrice (StrongDual ℝ S) n count M₀ γ positive 0| * ‖integerFeedbackStressRead tensor‖
    let num := registeredReturnCount n M L count
    let cap := fixedSourceThreshold ((num:ℝ)*9^n*(K*(mass*A))) (blockExponent stage/1024) 128
    0 < cap ∧ η < 1/2 ∧ η/(1-η) = 2*ε ∧
      (∀ i a (z : (E₀.equation R i).domain), 0 < E₀.actualStrength R order p C i a d z.val) ∧
      (site.amplitude ≤ cap →
        (∀ i j : I₀, ∀ a : Fin (atoms j.1 j.2).count,
          registeredGaugeSlotLoad (frozen j.1 j.2) (prim j.1 j.2)
            ((atoms j.1 j.2).point a) (e i) (c i) d ≤
            if E₀.registeredFeedbackLive R step d par.β ((e i).symm (c i)) j then
              A*site.amplitude^(-((1021/1024:ℝ)*blockExponent stage)) else 0) →
        ∀ i, ∑ j, |response i j| ≤ η * B i) := by
  classical
  intro d frozen I₀ loc c e B read prior measured response ε η K num cap
  have kn : 0 ≤ K := mul_nonneg (abs_nonneg _) (norm_nonneg _)
  have capPos : 0 < cap := (registered_reserve_entry stage ((num:ℝ)*9^n*(K*(mass*A)))
    (by positivity)).1
  have fraction := registered_feedback_fraction par flight site.atlas.radius fee J site.positive entry
  have reserve (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) (z : (E₀.equation R i).domain) :
      1/2+ε ≤ E₀.actualStrength R order p C i a d z.val :=
    E₀.registered_density_reserve R order p J fit C i a w fee par flight flightNN
      site.amplitude site.positive site.small length entry x band (source i a)
      (slots i) nativeWidth unit (mtj i) d ⟨d.property.le,le_rfl⟩ z (observed i z.property)
  refine ⟨capPos,fraction.1,fraction.2.1,?_,?_⟩
  · intro i a z
    have ep : 0 ≤ ε := mul_nonneg (by norm_num) (Real.rpow_nonneg site.positive.le _)
    exact lt_of_lt_of_le (by linarith only [ep]) (reserve i a z)
  intro under paid i
  have hit : c i ∈ (E₀.equation R i.1).domain :=
    (E₀.buffer i.1.val).2.trans inter_subset_left
      ((mem_physicalLatticeSites (Metric.closedBall (R i.1.val).center (E₀.width i.1.val))
        (isCompact_closedBall _ _) step _).mp (loc i).2.property)
  let z : (E₀.equation R i.1).domain := ⟨c i,hit⟩
  have sheetCap (j : ↥E₀.labels) : (R j.val).packet.count ≤ count := by
    have eq := Fintype.card_congr (slots j)
    rw [Fintype.card_fin,Fintype.card_fin] at eq
    exact eq.ge.trans (number j)
  let point := (e i).symm (c i)
  have counted := E₀.registered_feedback_count R par count w bumps sheetCap step d spacing point
  have bound := E₀.registered_feedback_absolute R order step atoms frozen prim i.1 (loc i).1 z d
    (slots i.1) count (number i.1) M₀ γ positive (value i.1) (margin i.1)
  refine bound.trans (le_trans ?_ (fraction.2.2 (B i) (reserve i.1 (loc i).1 z)))
  exact registered_feedback_mass_budget par band site.positive site.small d
    (Real.sq_sqrt (Real.rpow_nonneg site.positive.le _))
    (E₀.registeredFeedbackLive R step d par.β point) num counted
    (fun j : I₀ => (atoms j.1 j.2).count) (fun j => (atoms j.1 j.2).weight)
    (fun j a => registeredGaugeSlotLoad (frozen j.1 j.2) (prim j.1 j.2)
      ((atoms j.1 j.2).point a) (e i) (c i) d)
    (fun j => (atoms j.1 j.2).positive) mass K A mn kn an
    (fun j => (atoms j.1 j.2).mass.trans_le (law j.1)) under (paid i)

#print axioms OriginalAngularAtoms.registered_slot_mass
#print axioms ReachedGaussianPartition.registered_feedback_absolute
#print axioms ReachedGaussianPartition.registered_feedback_count
#print axioms registered_feedback_fraction
#print axioms ReachedGaussianPartition.registered_feedback_rows

end GaugeFeedbackRows
end GaugeCubatureResolve
end UniformCore
end RegisteredCoreCost
end TransitionPrice
end FailedRadialRoom
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
