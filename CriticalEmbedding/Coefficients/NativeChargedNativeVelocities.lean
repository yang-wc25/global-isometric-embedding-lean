import CriticalEmbedding.Coefficients.NativeChargedGridMeanAndCount

/-!
# Charged Sitewise Native Velocities & Observed Velocity Windows

Extracted cleanly from `NativeSmoothedShapeElection.lean` (`section ReachedPhysicalCoefficients`),
with zero dependence on `NativeMeasuredSmoothedShape`, `NativePurchasedShapeHistory`, or
`OriginalTerminalTemplates`, preserving exact namespaces and public signatures.
-/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option profiler true
set_option profiler.threshold 500
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Set Function Filter Bundle Manifold Matrix MeasureTheory Module Metric GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal ENNReal Matrix.Norms.Elementwise

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.GaussianPrimary
  _root_.CriticalEmbedding.Convergence _root_.CriticalEmbedding.Convergence.Smoothing
  _root_.CriticalEmbedding.Correction.Phase1
  GlobalEmbedding.Offline GlobalEmbedding.Upgrade _root_.CriticalEmbedding.Installation
  _root_.CriticalEmbedding.Installation.PolarGap
  _root_.CriticalEmbedding.Installation.NativeAccelerationJets
  _root_.CriticalEmbedding.Installation.DonorGramJets
  _root_.CriticalEmbedding.NewBatch01 _root_.CriticalEmbedding.NewBatch06
  _root_.CriticalEmbedding.NewBatch09
  _root_.CriticalEmbedding.SignedPencils.P04
open scoped NativeRadialOperators
open IsManifold

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance nativeMark_borel (k : ℕ) : BorelSpace (NativeMarkSource 96 k) := by
  unfold NativeMarkSource CriticalEmbedding.Coefficients.Continuation.RectPivotData
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [CompactSpace M]
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "PacketTarget" => CriticalEmbedding.E (criticalDim n)

section ReachedPhysicalCoefficients

variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M→L}
  {tensor : S≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {metric : S≃L[ℝ] StrongDual ℝ S} {H : L→Type*}
  {law : ∀ i,H i→∀ k,Measure (NativeMarkSource 96 k)} {body : ∀ i,H i→∀ k,Set (NativeMarkSource 96 k)} {r : ℝ}
  (R : ∀ x:M,OriginalSpatialSiteRoom (h:=h) site (owner x) tensor metric (law (owner x)) (body (owner x)) r x)
  (E₀ : ReachedGaussianPartition R)

private lemma originalSiteLatticeWeight_realField_apply {I₁ : Type*} [Fintype I₁] {angle : I₁ → Type*}
    [∀ i, MeasurableSpace (angle i)] {law₁ : ∀ i, Measure (angle i)} {points : I₁ → ℕ}
    (atoms : ∀ i, Fin (points i) → OriginalAngularAtoms (law₁ i))
    (prim : ∀ i, Fin (points i) → GlobalSamplingPrimary (angle i) n M)
    (waves : (Σ j : (Σ i : I₁, Fin (points i)), Fin (atoms j.1 j.2).count) → ℝ)
    (a : Fin (originalSiteLatticeWeight atoms prim waves).count) :
    let layout := Σ j : (Σ i : I₁, Fin (points i)), Fin 1 × Fin (atoms j.1 j.2).count
    let enum : Fin (originalSiteLatticeWeight atoms prim waves).count ≃ layout := (Fintype.equivFin layout).symm
    (originalSiteLatticeWeight atoms prim waves).realField a =
      ((atoms (enum a).1.1 (enum a).1.2).positions (prim (enum a).1.1 (enum a).1.2)).realPosition (enum a).2.2 :=
  rfl

private lemma originalSiteLatticeWeight_imagField_apply {I₁ : Type*} [Fintype I₁] {angle : I₁ → Type*}
    [∀ i, MeasurableSpace (angle i)] {law₁ : ∀ i, Measure (angle i)} {points : I₁ → ℕ}
    (atoms : ∀ i, Fin (points i) → OriginalAngularAtoms (law₁ i))
    (prim : ∀ i, Fin (points i) → GlobalSamplingPrimary (angle i) n M)
    (waves : (Σ j : (Σ i : I₁, Fin (points i)), Fin (atoms j.1 j.2).count) → ℝ)
    (a : Fin (originalSiteLatticeWeight atoms prim waves).count) :
    let layout := Σ j : (Σ i : I₁, Fin (points i)), Fin 1 × Fin (atoms j.1 j.2).count
    let enum : Fin (originalSiteLatticeWeight atoms prim waves).count ≃ layout := (Fintype.equivFin layout).symm
    (originalSiteLatticeWeight atoms prim waves).imagField a =
      ((atoms (enum a).1.1 (enum a).1.2).positions (prim (enum a).1.1 (enum a).1.2)).imagPosition (enum a).2.2 :=
  rfl

private lemma forcingJet_pair_congr_width_fee {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {N : ℕ} {d₁ d₂ : {s : ℝ // 0 < s}} {O K : Set Model} {f₁ f₂ : Model → V} {c₁ c₂ : ℝ}
    (hd : d₁ = d₂) (hc : c₁ = c₂)
    (h : ForcingJet N d₁ O K f₁ c₁ ∧ ForcingJet N d₁ O K f₂ c₁) :
    ForcingJet N d₂ O K f₁ c₂ ∧ ForcingJet N d₂ O K f₂ c₂ := by
  subst hd; subst hc; exact h

/-- Opaque-parameter core proof with zero `let`-binders in the return type and zero
references to `originalSiteLatticeWeight` or `Fintype.equivFin`, preventing `whnf`
zeta-explosion during `obtain` and `grid_cover_with_data` unification. -/
private theorem ReachedGaussianPartition.charged_sitewise_native_velocities_abstract [DecidableEq L]
    (order p N sheets angles : ℕ) (C : ℝ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    {x : ℝ} (band : x = blockExponent stage ∨ x = blockExponent stage + 2 * par.β)
    (small : site.amplitude ≤ 1) (step : {s : ℝ // 0 < s}) (spacing : (step : ℝ) = Real.sqrt (site.amplitude ^ x) * site.amplitude ^ par.β)
    (w : {s : ℝ // 0 < s}) (within : Real.sqrt (site.amplitude ^ x) ≤ (w : ℝ)) (bumps : E₀.PhysicalBumps R w)
    (siteSmall : (site.scale : ℝ) ≤ 1) (sheetBound : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ sheets)
    (cut : ∀ i : ↥E₀.labels, (R i.val).ground.cut = physicalGroundCutoff n)
    (rate value : ℝ) (positive : 0 < rate) (early : ∀ i : ↥E₀.labels, (R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted : ∀ i a, E₀.admitsBand R order par x site.amplitude i a)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) → OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleBound : ∀ i l, (atoms i l).count ≤ angles) (other : (ℕ ⊕ ℕ) → M → ℝ) (waveReg : (ℕ ⊕ ℕ) → ℝ)
    (U : MixedPhysicalWeight (ℕ ⊕ ℕ) n M)
    (room : Fin U.weight.count → ↥E₀.labels)
    (slot : ∀ a : Fin U.weight.count, Fin (Fintype.card (E₀.chargedGridIndex R (room a) step)))
    (pick : ∀ a : Fin U.weight.count, E₀.chargedGridIndex R (room a) step)
    (angle : ∀ a : Fin U.weight.count, Fin (atoms (room a) (slot a)).count)
    (phaseData : Fin U.weight.count → L × Model × StrongDual ℝ Model)
    (roomData : Fin U.weight.count → ↥E₀.labels)
    (hRoomData : ∀ a, roomData a = room a)
    (inj : Injective (fun a : Fin U.weight.count => (room a, (pick a).1.val, (angle a).val, -(pick a).2.val)))
    (hLabel : ∀ a : Fin U.weight.count, U.label a = Finsupp.single (Sum.inl a.val) 1)
    (hReal : ∀ a : Fin U.weight.count, U.weight.realField a =
      ((atoms (room a) (slot a)).positions
        (E₀.chargedBandPrimary R order p C par band (room a) (pick a).1
          ⟨Real.sqrt (site.amplitude ^ x), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
          (((step : ℝ) / Real.sqrt (site.amplitude ^ x)) ^ n)
          (physicalLatticeSite (step : ℝ) (pick a).2.val))).realPosition (angle a))
    (hImag : ∀ a : Fin U.weight.count, U.weight.imagField a =
      ((atoms (room a) (slot a)).positions
        (E₀.chargedBandPrimary R order p C par band (room a) (pick a).1
          ⟨Real.sqrt (site.amplitude ^ x), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
          (((step : ℝ) / Real.sqrt (site.amplitude ^ x)) ^ n)
          (physicalLatticeSite (step : ℝ) (pick a).2.val))).imagPosition (angle a))
    (hImagSmooth : ∀ a : Fin U.weight.count, ContMDiff IM 𝓘(ℝ, PacketTarget) ∞ (U.weight.imagField a))
    (hPhase : ∀ a : Fin U.weight.count, phaseData a =
      ⟨owner (room a).val, physicalLatticeSite (step : ℝ) (pick a).2.val,
        (((E₀.gaussian R order (room a)).menu (pick a).1).mark ((atoms (room a) (slot a)).point (angle a))
          (Real.sqrt (site.amplitude ^ x), physicalLatticeSite (step : ℝ) (pick a).2.val)).frequency⟩)
    (hwReg : ∀ a : Fin U.weight.count, waveReg (.inl a.val) = (Real.sqrt (site.amplitude ^ x)) ^ 2) :
    ∃ cover : MixedPrimaryCover site U,
      cover.countRate = (primaryGridCountRate n (physicalMaterialOverlap (n := n) M L * sheets * angles) 2 2).coefficient ∧
      cover.loss = (primaryGridCountRate n (physicalMaterialOverlap (n := n) M L * sheets * angles) 2 2).loss * ⟨par.β, par.beta_pos.le⟩ ∧
      ∃ src : Fin U.weight.count → FixedGaussianMaterial site,
        E₀.ChargedBufferedLayout R cover src phaseData roomData ∧
        (∀ a : Fin U.weight.count, cover.body a ⊆ closedBall (physicalLatticeSite (step : ℝ) (pick a).2.val)
          (Real.sqrt (n : ℝ) * (Real.sqrt (site.amplitude ^ x) * (2 / site.amplitude ^ par.β)))) ∧
        ∀ a : Fin U.weight.count,
          let d : {s : ℝ // 0 < s} := ⟨Real.sqrt (site.amplitude ^ x), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
          let e := site.chart (cover.source a)
          let φ := fun key => (chargedPhaseRegister src other key) ∘ (e.symm : Model → M)
          let tab := WeightCarrierTable.integer U.weight U.label φ waveReg
          let fee := (Real.sqrt ((atoms (room a) (slot a)).weight (angle a)) *
            Real.sqrt ((((step : ℝ) / (d : ℝ)) ^ n) * ((R (room a).val).packet.density (pick a).1 : ℝ) *
              max 0 (E₀.actualStrength R order p C (room a) (pick a).1 d (physicalLatticeSite (step : ℝ) (pick a).2.val)))) *
            ((2 : ℝ) ^ (N + 1) * materialNativeAmplitudePrice site.atlas ⟨site.window, site.closed, site.inside⟩ (N + 1) *
              ((groundParameterMenu n rate value positive).positionPrice (N + 1) : ℝ)) *
            (1 + (2 : ℝ) ^ N * ‖(src a).frequency‖)
          cover.source a = owner (room a).val ∧ (src a).source = cover.source a ∧
            (src a).center = physicalLatticeSite (step : ℝ) (pick a).2.val ∧ (src a).width = d ∧ ‖(src a).frequency‖ ≤ value ∧
            e.symm '' cover.body a ⊆ site.window (cover.source a) ∧
            ∃ O : Set Model, IsOpen O ∧ cover.body a ⊆ O ∧ O ⊆ e.target ∧
              ForcingJet N d O (cover.body a) (fun z => (fullIntegerVelocityOperators tab e z (some a)).1) fee ∧
              ForcingJet N d O (cover.body a) (fun z => (fullIntegerVelocityOperators tab e z (some a)).2) fee := by
  classical
  let d : {s : ℝ // 0 < s} := ⟨Real.sqrt (site.amplitude ^ x), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
  let center := fun a : Fin U.weight.count => physicalLatticeSite (step : ℝ) (pick a).2.val
  let jac := ((step : ℝ) / (d : ℝ)) ^ n
  let magnitude := fun a : Fin U.weight.count => Real.sqrt ((atoms (room a) (slot a)).weight (angle a)) *
    Real.sqrt (jac * ((R (room a).val).packet.density (pick a).1 : ℝ) *
      max 0 (E₀.actualStrength R order p C (room a) (pick a).1 d (center a)))
  have hc (a : Fin U.weight.count) : center a ∈ (E₀.equation R (room a)).domain := by
    apply ((E₀.buffer (room a).val).2.trans inter_subset_left)
    exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp (pick a).2.property
  have receipt (a : Fin U.weight.count) := E₀.charged_site_sampled_material_with_buffer R order p N C
    (room a) (pick a).1 (cut _) rate value positive (early _) par band site.positive small (admitted _ _)
    w within bumps siteSmall (center a) (hc a) jac (atoms (room a) (slot a)) (angle a)
  let src : Fin U.weight.count → FixedGaussianMaterial site := fun a => (receipt a).choose
  have srcSpec (a : Fin U.weight.count) := (receipt a).choose_spec
  have bodies (a : Fin U.weight.count) := E₀.charged_grid_position_body R order p C par band site.positive
    (room a) (pick a).1 (admitted _ _) (center a) (hc a) jac (atoms (room a) (slot a)) (angle a)
  have bodiesU (a : Fin U.weight.count) :
      let e := site.chart (owner (room a).val)
      let B := E₀.chargedGridBody R order par (x := x) site.positive (room a) (pick a).1 (center a)
      IsClosed (e.symm '' B) ∧ B ⊆ e.target ∧ tsupport (U.weight.realField a) ⊆ e.symm '' B ∧
      tsupport (U.weight.imagField a) ⊆ e.symm '' B ∧ e.symm '' B ⊆ tsupport (E₀.amplitude R (room a)) ∧
      ∀ cap : ℝ≥0, (∀ y ∈ tsupport ((E₀.gaussian R order (room a)).menu (pick a).1).cutoff, ∀ k : Fin n, |y k| ≤ cap) →
        ∀ z ∈ B, ∀ k : Fin n, |(z - center a) k| ≤ (d : ℝ) * ((cap : ℝ) / site.amplitude ^ par.β) := by
    rw [hReal a, hImag a]
    exact bodies a
  obtain ⟨cover, countEq, lossEq, _, sourceId, bodyId⟩ := E₀.grid_cover_with_data R order par (x := x) small
    step spacing w bumps sheets angles sheetBound U room pick (fun a => (angle a).val)
    (fun a => (angle a).isLt.trans_le (angleBound _ _)) inj hLabel bodiesU
  refine ⟨cover, countEq, lossEq, src, ?_, ?_, ?_⟩
  · constructor
    · intro a
      obtain ⟨sourceEq, centerEq, _, frequencies, _, inOriginal, _, _⟩ := srcSpec a
      rw [hPhase a, sourceId, bodyId]
      exact ⟨rfl, sourceEq, centerEq, frequencies, inOriginal⟩
    · intro a
      obtain ⟨sourceEq, _, _, _, wideBody, _, _, _⟩ := srcSpec a
      rw [hRoomData a]
      refine ⟨sourceEq, wideBody, ?_⟩
      change (site.chart (src a).source).symm '' cover.body a ⊆ tsupport (E₀.amplitude R (room a))
      rw [sourceEq, bodyId]
      exact (bodies a).2.2.2.2.1
  · intro a z hz
    rw [bodyId] at hz
    let cap : ℝ := (d : ℝ) * (2 / site.amplitude ^ par.β)
    have nonnegative : 0 ≤ cap := mul_nonneg d.property.le (div_nonneg (by norm_num) (Real.rpow_pos_of_pos site.positive _).le)
    have coord (k : Fin n) : |(z - center a) k| ≤ cap := by
      apply (bodies a).2.2.2.2.2 (2 : ℝ≥0) _ z hz k
      intro v hv k
      have q : v ∈ Metric.closedBall (0 : Model) 2 := (R (room a).val).ground.cutSupport hv
      have q' : ‖v‖ ≤ ((2 : ℝ≥0) : ℝ) := by
        simpa only [Metric.mem_closedBall, dist_zero_right, NNReal.coe_ofNat] using q
      exact (PiLp.norm_apply_le v k).trans q'
    have squared : ‖z - center a‖ ^ 2 ≤ (n : ℝ) * cap ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc
        ∑ k : Fin n, ‖(z - center a) k‖ ^ 2 ≤ ∑ _k : Fin n, cap ^ 2 := by
          apply Finset.sum_le_sum
          intro k _
          exact pow_le_pow_left₀ (norm_nonneg _) (by simpa only [Real.norm_eq_abs] using coord k) 2
        _ = (n : ℝ) * cap ^ 2 := by simp
    change dist z (center a) ≤ Real.sqrt (n : ℝ) * cap
    simpa only [dist_eq_norm, Real.sqrt_sq (norm_nonneg (z - center a)),
      Real.sqrt_mul (Nat.cast_nonneg n : (0 : ℝ) ≤ n), Real.sqrt_sq nonnegative] using Real.sqrt_le_sqrt squared
  intro a d' e φ tab fee
  obtain ⟨sourceEq, centerEq, widthEq, _, _, _, carried, F, _, dataWidth, dataFreq, freqCap, profileEq, realEq, imagEq⟩ := srcSpec a
  dsimp only [d', e, φ, tab]
  clear d' e φ tab
  rw [sourceId, bodyId]
  let e := site.chart (owner (room a).val)
  let φ := fun key => (chargedPhaseRegister src other key) ∘ (e.symm : Model → M)
  let tab := WeightCarrierTable.integer U.weight U.label φ waveReg
  have tagged : φ (.inl a.val) = (src a).extension.phase ∘ (e.symm : Model → M) := by
    simp only [φ, chargedPhaseRegister, a.isLt, ↓reduceDIte]
  have re : EqOn ((U.weight.realField a) ∘ (e.symm : Model → M))
      (magnitude a • GaussianPrimary.realPosition F.frequency F.realShape F.imagShape F.center F.spatial) F.native := by
    intro z hz
    change U.weight.realField a (e.symm z) = magnitude a • _
    rw [hReal a, realEq]
    exact congrArg (fun y : PacketTarget => magnitude a • y) (F.realPosition hz)
  have im : EqOn ((U.weight.imagField a) ∘ (e.symm : Model → M))
      (magnitude a • GaussianPrimary.imagPosition F.frequency F.realShape F.imagShape F.center F.spatial) F.native := by
    intro z hz
    change U.weight.imagField a (e.symm z) = magnitude a • _
    rw [hImag a, imagEq]
    exact congrArg (fun y : PacketTarget => magnitude a • y) (F.imagPosition hz)
  have smallD : (F.spatial : ℝ) ≤ 1 := (congrArg Subtype.val dataWidth).le.trans (admitted (room a) (pick a).1).1
  have phase := F.phase
  rw [← tagged] at phase
  have wkey : waveReg (.inl a.val) = (F.spatial : ℝ) ^ 2 := (hwReg a).trans F.width
  have native := sampled_gaussian_native_velocity (W := U.weight) a (.inl a.val) tab φ waveReg
    (hLabel a) e (original_mixed_chart_maximal (site := site) _) (hImagSmooth a) N F.spatial smallD wkey
    F.native F.normalized (E₀.chargedGridBody R order par (x := x) site.positive (room a) (pick a).1 (center a))
    F.openNative F.openNormalized F.marked F.target F.center F.frequency F.realShape F.imagShape
    (magnitude a) (F.profile : ℝ) F.maps phase re im F.realJets F.imagJets
  have hfreq : ‖(src a).frequency‖ ≤ value := by
    rw [← dataFreq]
    exact freqCap
  refine ⟨rfl, sourceEq, centerEq, widthEq, hfreq, carried,
    F.native, F.openNative, F.marked, F.target, ?_⟩
  have nonneg : 0 ≤ magnitude a := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hfee : |magnitude a| * (F.profile : ℝ) * (1 + (2 : ℝ) ^ N * ‖F.frequency‖) = fee := by
    dsimp only [fee, magnitude]
    rw [abs_of_nonneg nonneg, profileEq, dataFreq]
  change ForcingJet N d F.native _ (fun z => (fullIntegerVelocityOperators tab e z (some a)).1) fee ∧
    ForcingJet N d F.native _ (fun z => (fullIntegerVelocityOperators tab e z (some a)).2) fee
  exact forcingJet_pair_congr_width_fee dataWidth hfee native

/-- The same support register and both native velocity operators of each elected
physical letter. Each price retains its original positive angular weight and
spatial density. The phases outside the registered primary letters are free. -/
theorem ReachedGaussianPartition.charged_sitewise_native_velocities_with_center_radius [DecidableEq L]
    (order p N sheets angles : ℕ) (C : ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (small:site.amplitude≤1) (step:{s:ℝ//0<s}) (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (within:Real.sqrt (site.amplitude^x)≤(w:ℝ)) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀i a,E₀.admitsBand R order par x site.amplitude i a)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleBound:∀i l,(atoms i l).count≤angles) (other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ) :
    let d : {s:ℝ//0<s} := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let prim := fun i => E₀.chargedGridPrimary R order p C par band i d step
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
    let layout := Σj:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))),Fin 1 × Fin (atoms j.1 j.2).count
    let enum : Fin U.weight.count ≃ layout := (Fintype.equivFin layout).symm
    let room := fun a:Fin U.weight.count=>(enum a).1.1
    let pick := fun a:Fin U.weight.count=>(Fintype.equivFin (E₀.chargedGridIndex R (room a) step)).symm (enum a).1.2
    let center := fun a:Fin U.weight.count=>physicalLatticeSite (step:ℝ) (pick a).2.val
    let jac := ((step:ℝ)/(d:ℝ))^n
    let magnitude := fun a:Fin U.weight.count=>Real.sqrt ((atoms (room a) (enum a).1.2).weight (enum a).2.2) *
      Real.sqrt (jac*((R (room a).val).packet.density (pick a).1:ℝ)*
        max 0 (E₀.actualStrength R order p C (room a) (pick a).1 d (center a)))
    let tariff := (2:ℝ)^(N+1)*materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)*
      ((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    let count := primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*angles) 2 2
    ∃cover:MixedPrimaryCover site U, cover.countRate=count.coefficient ∧ cover.loss=count.loss*⟨par.β,par.beta_pos.le⟩ ∧
      ∃src:Fin U.weight.count→FixedGaussianMaterial site,
      E₀.ChargedBufferedLayout R cover src (E₀.chargedGridPhaseData R order step d atoms) (E₀.chargedGridRoom R order step atoms) ∧
      (∀a:Fin U.weight.count,cover.body a⊆closedBall (center a)
        (Real.sqrt (n:ℝ)*((d:ℝ)*(2/site.amplitude^par.β)))) ∧
      ∀a:Fin U.weight.count,
        let e := site.chart (cover.source a)
        let φ := fun key=>(chargedPhaseRegister src other key) ∘ (e.symm:Model→M)
        let tab := WeightCarrierTable.integer U.weight U.label φ (chargedWaveRegister U.weight.count d later)
        let fee := magnitude a * tariff * (1+(2:ℝ)^N*‖(src a).frequency‖)
        cover.source a=owner (room a).val ∧ (src a).source=cover.source a ∧
          (src a).center=center a ∧ (src a).width=d ∧ ‖(src a).frequency‖≤value ∧
          e.symm '' cover.body a⊆site.window (cover.source a) ∧
          ∃O:Set Model,IsOpen O ∧ cover.body a⊆O ∧ O⊆e.target ∧
            ForcingJet N d O (cover.body a) (fun z=>(fullIntegerVelocityOperators tab e z (some a)).1) fee ∧
            ForcingJet N d O (cover.body a) (fun z=>(fullIntegerVelocityOperators tab e z (some a)).2) fee := by
  classical
  intro d prim U layout enum room pick center jac magnitude tariff count
  let sites (i : ↥E₀.labels) := physicalLatticeSites (closedBall (R i.val).center (E₀.width i.val))
    (isCompact_closedBall _ _) step
  have inj : Injective (fun a : Fin U.weight.count => (room a, (pick a).1.val, (enum a).2.2.val, -(pick a).2.val)) :=
    (gaussian_site_register_injective (fun i : ↥E₀.labels => (R i.val).packet.count)
      sites (fun i l => (atoms i l).count)).comp enum.injective
  exact E₀.charged_sitewise_native_velocities_abstract R order p N sheets angles C par band
    small step spacing w within bumps siteSmall sheetBound cut rate value positive early admitted atoms
    angleBound other (chargedWaveRegister U.weight.count d later) U room (fun a => (enum a).1.2) pick
    (fun a => (enum a).2.2) (E₀.chargedGridPhaseData R order step d atoms)
    (E₀.chargedGridRoom R order step atoms) (fun _ => rfl) inj (fun _ => rfl)
    (fun a => originalSiteLatticeWeight_realField_apply atoms prim (fun _ => (d : ℝ) ^ 2) a)
    (fun a => originalSiteLatticeWeight_imagField_apply atoms prim (fun _ => (d : ℝ) ^ 2) a)
    (fun a => by
      rw [originalSiteLatticeWeight_imagField_apply atoms prim (fun _ => (d : ℝ) ^ 2) a]
      exact ((atoms (room a) (enum a).1.2).positions (prim (room a) (enum a).1.2)).imagSmooth (enum a).2.2)
    (fun _ => rfl) (fun a => by simp only [chargedWaveRegister, a.isLt, ↓reduceIte])

theorem ReachedGaussianPartition.charged_sitewise_native_velocities_on_buffer [DecidableEq L]
    (order p N sheets angles : ℕ) (C : ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (small:site.amplitude≤1) (step:{s:ℝ//0<s}) (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (within:Real.sqrt (site.amplitude^x)≤(w:ℝ)) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀i a,E₀.admitsBand R order par x site.amplitude i a)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleBound:∀i l,(atoms i l).count≤angles) (other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ) :
    let d : {s:ℝ//0<s} := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let prim := fun i => E₀.chargedGridPrimary R order p C par band i d step
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
    let layout := Σj:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))),Fin 1 × Fin (atoms j.1 j.2).count
    let enum : Fin U.weight.count ≃ layout := (Fintype.equivFin layout).symm
    let room := fun a:Fin U.weight.count=>(enum a).1.1
    let pick := fun a:Fin U.weight.count=>(Fintype.equivFin (E₀.chargedGridIndex R (room a) step)).symm (enum a).1.2
    let center := fun a:Fin U.weight.count=>physicalLatticeSite (step:ℝ) (pick a).2.val
    let jac := ((step:ℝ)/(d:ℝ))^n
    let magnitude := fun a:Fin U.weight.count=>Real.sqrt ((atoms (room a) (enum a).1.2).weight (enum a).2.2) *
      Real.sqrt (jac*((R (room a).val).packet.density (pick a).1:ℝ)*
        max 0 (E₀.actualStrength R order p C (room a) (pick a).1 d (center a)))
    let tariff := (2:ℝ)^(N+1)*materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)*
      ((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    let count := primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*angles) 2 2
    ∃cover:MixedPrimaryCover site U, cover.countRate=count.coefficient ∧ cover.loss=count.loss*⟨par.β,par.beta_pos.le⟩ ∧
      ∃src:Fin U.weight.count→FixedGaussianMaterial site,
      E₀.ChargedBufferedLayout R cover src (E₀.chargedGridPhaseData R order step d atoms) (E₀.chargedGridRoom R order step atoms) ∧
      ∀a:Fin U.weight.count,
        let e := site.chart (cover.source a)
        let φ := fun key=>(chargedPhaseRegister src other key) ∘ (e.symm:Model→M)
        let tab := WeightCarrierTable.integer U.weight U.label φ (chargedWaveRegister U.weight.count d later)
        let fee := magnitude a * tariff * (1+(2:ℝ)^N*‖(src a).frequency‖)
        cover.source a=owner (room a).val ∧ (src a).source=cover.source a ∧
          (src a).center=center a ∧ (src a).width=d ∧ ‖(src a).frequency‖≤value ∧
          e.symm '' cover.body a⊆site.window (cover.source a) ∧
          ∃O:Set Model,IsOpen O ∧ cover.body a⊆O ∧ O⊆e.target ∧
            ForcingJet N d O (cover.body a) (fun z=>(fullIntegerVelocityOperators tab e z (some a)).1) fee ∧
            ForcingJet N d O (cover.body a) (fun z=>(fullIntegerVelocityOperators tab e z (some a)).2) fee := by
  classical
  intro d prim U layout enum room pick center jac magnitude tariff count
  let sites (i : ↥E₀.labels) := physicalLatticeSites (closedBall (R i.val).center (E₀.width i.val))
    (isCompact_closedBall _ _) step
  have inj : Injective (fun a : Fin U.weight.count => (room a, (pick a).1.val, (enum a).2.2.val, -(pick a).2.val)) :=
    (gaussian_site_register_injective (fun i : ↥E₀.labels => (R i.val).packet.count)
      sites (fun i l => (atoms i l).count)).comp enum.injective
  obtain ⟨cover, countEq, lossEq, src, hBuf, _, rows⟩ :=
    E₀.charged_sitewise_native_velocities_abstract R order p N sheets angles C par band
      small step spacing w within bumps siteSmall sheetBound cut rate value positive early admitted atoms
      angleBound other (chargedWaveRegister U.weight.count d later) U room (fun a => (enum a).1.2) pick
      (fun a => (enum a).2.2) (E₀.chargedGridPhaseData R order step d atoms)
      (E₀.chargedGridRoom R order step atoms) (fun _ => rfl) inj (fun _ => rfl)
      (fun a => originalSiteLatticeWeight_realField_apply atoms prim (fun _ => (d : ℝ) ^ 2) a)
      (fun a => originalSiteLatticeWeight_imagField_apply atoms prim (fun _ => (d : ℝ) ^ 2) a)
      (fun a => by
        rw [originalSiteLatticeWeight_imagField_apply atoms prim (fun _ => (d : ℝ) ^ 2) a]
        exact ((atoms (room a) (enum a).1.2).positions (prim (room a) (enum a).1.2)).imagSmooth (enum a).2.2)
      (fun _ => rfl) (fun a => by simp only [chargedWaveRegister, a.isLt, ↓reduceIte])
  exact ⟨cover, countEq, lossEq, src, hBuf, rows⟩

theorem ReachedGaussianPartition.charged_sitewise_native_velocities_with_mark [DecidableEq L]
    (order p N sheets angles : ℕ) (C : ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (small:site.amplitude≤1) (step:{s:ℝ//0<s}) (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (within:Real.sqrt (site.amplitude^x)≤(w:ℝ)) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀i a,E₀.admitsBand R order par x site.amplitude i a)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleBound:∀i l,(atoms i l).count≤angles) (other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ) :
    let d : {s:ℝ//0<s} := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let prim := fun i => E₀.chargedGridPrimary R order p C par band i d step
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
    let layout := Σj:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))),Fin 1 × Fin (atoms j.1 j.2).count
    let enum : Fin U.weight.count ≃ layout := (Fintype.equivFin layout).symm
    let room := fun a:Fin U.weight.count=>(enum a).1.1
    let pick := fun a:Fin U.weight.count=>(Fintype.equivFin (E₀.chargedGridIndex R (room a) step)).symm (enum a).1.2
    let center := fun a:Fin U.weight.count=>physicalLatticeSite (step:ℝ) (pick a).2.val
    let jac := ((step:ℝ)/(d:ℝ))^n
    let magnitude := fun a:Fin U.weight.count=>Real.sqrt ((atoms (room a) (enum a).1.2).weight (enum a).2.2) *
      Real.sqrt (jac*((R (room a).val).packet.density (pick a).1:ℝ)*
        max 0 (E₀.actualStrength R order p C (room a) (pick a).1 d (center a)))
    let tariff := (2:ℝ)^(N+1)*materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)*
      ((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    let count := primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*angles) 2 2
    ∃cover:MixedPrimaryCover site U, cover.countRate=count.coefficient ∧ cover.loss=count.loss*⟨par.β,par.beta_pos.le⟩ ∧
      ∃src:Fin U.weight.count→FixedGaussianMaterial site,
      ChargedPhaseLayout cover src (E₀.chargedGridPhaseData R order step d atoms) ∧
      ∀a:Fin U.weight.count,
        let e := site.chart (cover.source a)
        let φ := fun key=>(chargedPhaseRegister src other key) ∘ (e.symm:Model→M)
        let tab := WeightCarrierTable.integer U.weight U.label φ (chargedWaveRegister U.weight.count d later)
        let fee := magnitude a * tariff * (1+(2:ℝ)^N*‖(src a).frequency‖)
        cover.source a=owner (room a).val ∧ (src a).source=cover.source a ∧
          (src a).center=center a ∧ (src a).width=d ∧ ‖(src a).frequency‖≤value ∧
          e.symm '' cover.body a⊆site.window (cover.source a) ∧
          ∃O:Set Model,IsOpen O ∧ cover.body a⊆O ∧ O⊆e.target ∧
            ForcingJet N d O (cover.body a) (fun z=>(fullIntegerVelocityOperators tab e z (some a)).1) fee ∧
            ForcingJet N d O (cover.body a) (fun z=>(fullIntegerVelocityOperators tab e z (some a)).2) fee := by
  classical
  intro d prim U layout enum room pick center jac magnitude tariff count
  let sites (i : ↥E₀.labels) := physicalLatticeSites (closedBall (R i.val).center (E₀.width i.val))
    (isCompact_closedBall _ _) step
  have inj : Injective (fun a : Fin U.weight.count => (room a, (pick a).1.val, (enum a).2.2.val, -(pick a).2.val)) :=
    (gaussian_site_register_injective (fun i : ↥E₀.labels => (R i.val).packet.count)
      sites (fun i l => (atoms i l).count)).comp enum.injective
  obtain ⟨cover, hc, hl, src, geometry, _, prices⟩ :=
    E₀.charged_sitewise_native_velocities_abstract R order p N sheets angles C par band
      small step spacing w within bumps siteSmall sheetBound cut rate value positive early admitted atoms
      angleBound other (chargedWaveRegister U.weight.count d later) U room (fun a => (enum a).1.2) pick
      (fun a => (enum a).2.2) (E₀.chargedGridPhaseData R order step d atoms)
      (E₀.chargedGridRoom R order step atoms) (fun _ => rfl) inj (fun _ => rfl)
      (fun a => originalSiteLatticeWeight_realField_apply atoms prim (fun _ => (d : ℝ) ^ 2) a)
      (fun a => originalSiteLatticeWeight_imagField_apply atoms prim (fun _ => (d : ℝ) ^ 2) a)
      (fun a => by
        rw [originalSiteLatticeWeight_imagField_apply atoms prim (fun _ => (d : ℝ) ^ 2) a]
        exact ((atoms (room a) (enum a).1.2).positions (prim (room a) (enum a).1.2)).imagSmooth (enum a).2.2)
      (fun _ => rfl) (fun a => by simp only [chargedWaveRegister, a.isLt, ↓reduceIte])
  exact ⟨cover, hc, hl, src, geometry.1, prices⟩

theorem ReachedGaussianPartition.charged_sitewise_native_velocities_with_waves [DecidableEq L]
    (order p N sheets angles : ℕ) (C : ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (small:site.amplitude≤1) (step:{s:ℝ//0<s}) (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (within:Real.sqrt (site.amplitude^x)≤(w:ℝ)) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀i a,E₀.admitsBand R order par x site.amplitude i a)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleBound:∀i l,(atoms i l).count≤angles) (other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ) :
    let d : {s:ℝ//0<s} := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let prim := fun i => E₀.chargedGridPrimary R order p C par band i d step
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
    let layout := Σj:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))),Fin 1 × Fin (atoms j.1 j.2).count
    let enum : Fin U.weight.count ≃ layout := (Fintype.equivFin layout).symm
    let room := fun a:Fin U.weight.count=>(enum a).1.1
    let pick := fun a:Fin U.weight.count=>(Fintype.equivFin (E₀.chargedGridIndex R (room a) step)).symm (enum a).1.2
    let center := fun a:Fin U.weight.count=>physicalLatticeSite (step:ℝ) (pick a).2.val
    let jac := ((step:ℝ)/(d:ℝ))^n
    let magnitude := fun a:Fin U.weight.count=>Real.sqrt ((atoms (room a) (enum a).1.2).weight (enum a).2.2) *
      Real.sqrt (jac*((R (room a).val).packet.density (pick a).1:ℝ)*
        max 0 (E₀.actualStrength R order p C (room a) (pick a).1 d (center a)))
    let tariff := (2:ℝ)^(N+1)*materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)*
      ((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    let count := primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*angles) 2 2
    ∃cover:MixedPrimaryCover site U, cover.countRate=count.coefficient ∧ cover.loss=count.loss*⟨par.β,par.beta_pos.le⟩ ∧
      ∃src:Fin U.weight.count→FixedGaussianMaterial site,∀a:Fin U.weight.count,
        let e := site.chart (cover.source a)
        let φ := fun key=>(chargedPhaseRegister src other key) ∘ (e.symm:Model→M)
        let tab := WeightCarrierTable.integer U.weight U.label φ (chargedWaveRegister U.weight.count d later)
        let fee := magnitude a * tariff * (1+(2:ℝ)^N*‖(src a).frequency‖)
        cover.source a=owner (room a).val ∧ (src a).source=cover.source a ∧
          (src a).center=center a ∧ (src a).width=d ∧ ‖(src a).frequency‖≤value ∧
          e.symm '' cover.body a⊆site.window (cover.source a) ∧
          ∃O:Set Model,IsOpen O ∧ cover.body a⊆O ∧ O⊆e.target ∧
            ForcingJet N d O (cover.body a) (fun z=>(fullIntegerVelocityOperators tab e z (some a)).1) fee ∧
            ForcingJet N d O (cover.body a) (fun z=>(fullIntegerVelocityOperators tab e z (some a)).2) fee := by
  classical
  intro d prim U layout enum room pick center jac magnitude tariff count
  let sites (i : ↥E₀.labels) := physicalLatticeSites (closedBall (R i.val).center (E₀.width i.val))
    (isCompact_closedBall _ _) step
  have inj : Injective (fun a : Fin U.weight.count => (room a, (pick a).1.val, (enum a).2.2.val, -(pick a).2.val)) :=
    (gaussian_site_register_injective (fun i : ↥E₀.labels => (R i.val).packet.count)
      sites (fun i l => (atoms i l).count)).comp enum.injective
  obtain ⟨cover, hc, hl, src, _, _, vel⟩ :=
    E₀.charged_sitewise_native_velocities_abstract R order p N sheets angles C par band
      small step spacing w within bumps siteSmall sheetBound cut rate value positive early admitted atoms
      angleBound other (chargedWaveRegister U.weight.count d later) U room (fun a => (enum a).1.2) pick
      (fun a => (enum a).2.2)
      (fun a => ⟨owner (room a).val, center a,
        (((E₀.gaussian R order (room a)).menu (pick a).1).mark ((atoms (room a) (enum a).1.2).point (enum a).2.2)
          ((d : ℝ), center a)).frequency⟩)
      room (fun _ => rfl) inj (fun _ => rfl)
      (fun a => originalSiteLatticeWeight_realField_apply atoms prim (fun _ => (d : ℝ) ^ 2) a)
      (fun a => originalSiteLatticeWeight_imagField_apply atoms prim (fun _ => (d : ℝ) ^ 2) a)
      (fun a => by
        rw [originalSiteLatticeWeight_imagField_apply atoms prim (fun _ => (d : ℝ) ^ 2) a]
        exact ((atoms (room a) (enum a).1.2).positions (prim (room a) (enum a).1.2)).imagSmooth (enum a).2.2)
      (fun _ => rfl) (fun a => by simp only [chargedWaveRegister, a.isLt, ↓reduceIte])
  exact ⟨cover, hc, hl, src, vel⟩

/-- The same support register and both native velocity operators of each elected
physical letter. Each price retains its original positive angular weight and
spatial density. The phases outside the registered primary letters are free. -/
theorem ReachedGaussianPartition.charged_sitewise_native_velocities [DecidableEq L]
    (order p N sheets angles : ℕ) (C : ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (small:site.amplitude≤1) (step:{s:ℝ//0<s}) (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (within:Real.sqrt (site.amplitude^x)≤(w:ℝ)) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀i a,E₀.admitsBand R order par x site.amplitude i a)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleBound:∀i l,(atoms i l).count≤angles) (other:(ℕ⊕ℕ)→M→ℝ) :
    let d : {s:ℝ//0<s} := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let prim := fun i => E₀.chargedGridPrimary R order p C par band i d step
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
    let layout := Σj:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))),Fin 1 × Fin (atoms j.1 j.2).count
    let enum : Fin U.weight.count ≃ layout := (Fintype.equivFin layout).symm
    let room := fun a:Fin U.weight.count=>(enum a).1.1
    let pick := fun a:Fin U.weight.count=>(Fintype.equivFin (E₀.chargedGridIndex R (room a) step)).symm (enum a).1.2
    let center := fun a:Fin U.weight.count=>physicalLatticeSite (step:ℝ) (pick a).2.val
    let jac := ((step:ℝ)/(d:ℝ))^n
    let magnitude := fun a:Fin U.weight.count=>Real.sqrt ((atoms (room a) (enum a).1.2).weight (enum a).2.2) *
      Real.sqrt (jac*((R (room a).val).packet.density (pick a).1:ℝ)*
        max 0 (E₀.actualStrength R order p C (room a) (pick a).1 d (center a)))
    let tariff := (2:ℝ)^(N+1)*materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)*
      ((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    let count := primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*angles) 2 2
    ∃cover:MixedPrimaryCover site U, cover.countRate=count.coefficient ∧ cover.loss=count.loss*⟨par.β,par.beta_pos.le⟩ ∧
      ∃src:Fin U.weight.count→FixedGaussianMaterial site,∀a:Fin U.weight.count,
        let e := site.chart (cover.source a)
        let φ := fun key=>(chargedPhaseRegister src other key) ∘ (e.symm:Model→M)
        let tab := WeightCarrierTable.integer U.weight U.label φ (fun _=>(d:ℝ)^2)
        let fee := magnitude a * tariff * (1+(2:ℝ)^N*‖(src a).frequency‖)
        cover.source a=owner (room a).val ∧ (src a).source=cover.source a ∧
          (src a).center=center a ∧ (src a).width=d ∧ ‖(src a).frequency‖≤value ∧
          e.symm '' cover.body a⊆site.window (cover.source a) ∧
          ∃O:Set Model,IsOpen O ∧ cover.body a⊆O ∧ O⊆e.target ∧
            ForcingJet N d O (cover.body a) (fun z=>(fullIntegerVelocityOperators tab e z (some a)).1) fee ∧
            ForcingJet N d O (cover.body a) (fun z=>(fullIntegerVelocityOperators tab e z (some a)).2) fee := by
  classical
  intro d prim U layout enum room pick center jac magnitude tariff count
  let sites (i : ↥E₀.labels) := physicalLatticeSites (closedBall (R i.val).center (E₀.width i.val))
    (isCompact_closedBall _ _) step
  have inj : Injective (fun a : Fin U.weight.count => (room a, (pick a).1.val, (enum a).2.2.val, -(pick a).2.val)) :=
    (gaussian_site_register_injective (fun i : ↥E₀.labels => (R i.val).packet.count)
      sites (fun i l => (atoms i l).count)).comp enum.injective
  obtain ⟨cover, hc, hl, src, _, _, vel⟩ :=
    E₀.charged_sitewise_native_velocities_abstract R order p N sheets angles C par band
      small step spacing w within bumps siteSmall sheetBound cut rate value positive early admitted atoms
      angleBound other (fun _ => (d : ℝ) ^ 2) U room (fun a => (enum a).1.2) pick
      (fun a => (enum a).2.2)
      (fun a => ⟨owner (room a).val, center a,
        (((E₀.gaussian R order (room a)).menu (pick a).1).mark ((atoms (room a) (enum a).1.2).point (enum a).2.2)
          ((d : ℝ), center a)).frequency⟩)
      room (fun _ => rfl) inj (fun _ => rfl)
      (fun a => originalSiteLatticeWeight_realField_apply atoms prim (fun _ => (d : ℝ) ^ 2) a)
      (fun a => originalSiteLatticeWeight_imagField_apply atoms prim (fun _ => (d : ℝ) ^ 2) a)
      (fun a => by
        rw [originalSiteLatticeWeight_imagField_apply atoms prim (fun _ => (d : ℝ) ^ 2) a]
        exact ((atoms (room a) (enum a).1.2).positions (prim (room a) (enum a).1.2)).imagSmooth (enum a).2.2)
      (fun _ => rfl) (fun _ => rfl)
  exact ⟨cover, hc, hl, src, vel⟩


end ReachedPhysicalCoefficients

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
