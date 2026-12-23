import CriticalEmbedding.Coefficients.NativeChargedGridMeanAndCount

/-!
# Opaque-Parameter Core for Charged Sitewise Native Velocities

Isolates `charged_site_sampled_material_with_buffer` behind an opaque structure `ChargedSiteReceipt`
(hiding `powerGaussianFamily` and `materialAmplitudePrimary` and eliminating all `Classical.choose`
and 10-nested-`let` expansions from the main loop), and proves the opaque-parameter core
`charged_sitewise_native_velocities_abstract` with zero `originalSiteLatticeWeight` or
`Fintype.equivFin` references.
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

private lemma forcingJet_pair_congr_width_fee {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {N : ℕ} {d₁ d₂ : {s : ℝ // 0 < s}} {O K : Set Model} {f₁ f₂ : Model → V} {c₁ c₂ : ℝ}
    (hd : d₁ = d₂) (hc : c₁ = c₂)
    (h : ForcingJet N d₁ O K f₁ c₁ ∧ ForcingJet N d₁ O K f₂ c₁) :
    ForcingJet N d₂ O K f₁ c₂ ∧ ForcingJet N d₂ O K f₂ c₂ := by
  subst hd; subst hc; exact h

/-- Single-node real field projection for `originalSiteLatticeWeight`, keeping the node
opaque so `congrArg` never duplicates `enum a` in dependent terms. -/
def siteRealAt {I₁ : Type*} {angle : I₁ → Type*} [∀ i, MeasurableSpace (angle i)]
    {law₁ : ∀ i, Measure (angle i)} {points : I₁ → ℕ}
    (atoms : ∀ i, Fin (points i) → OriginalAngularAtoms (law₁ i))
    (prim : ∀ i, Fin (points i) → GlobalSamplingPrimary (angle i) n M)
    (node : Σ j : (Σ i : I₁, Fin (points i)), Fin 1 × Fin (atoms j.1 j.2).count) :
    M → PacketTarget :=
  ((atoms node.1.1 node.1.2).positions (prim node.1.1 node.1.2)).realPosition node.2.2

/-- Single-node imaginary field projection for `originalSiteLatticeWeight`. -/
def siteImagAt {I₁ : Type*} {angle : I₁ → Type*} [∀ i, MeasurableSpace (angle i)]
    {law₁ : ∀ i, Measure (angle i)} {points : I₁ → ℕ}
    (atoms : ∀ i, Fin (points i) → OriginalAngularAtoms (law₁ i))
    (prim : ∀ i, Fin (points i) → GlobalSamplingPrimary (angle i) n M)
    (node : Σ j : (Σ i : I₁, Fin (points i)), Fin 1 × Fin (atoms j.1 j.2).count) :
    M → PacketTarget :=
  ((atoms node.1.1 node.1.2).positions (prim node.1.1 node.1.2)).imagPosition node.2.2

theorem originalSiteLatticeWeight_realField_eq_siteRealAt {I₁ : Type*} [Fintype I₁] {angle : I₁ → Type*}
    [∀ i, MeasurableSpace (angle i)] {law₁ : ∀ i, Measure (angle i)} {points : I₁ → ℕ}
    (atoms : ∀ i, Fin (points i) → OriginalAngularAtoms (law₁ i))
    (prim : ∀ i, Fin (points i) → GlobalSamplingPrimary (angle i) n M)
    (waves : (Σ j : (Σ i : I₁, Fin (points i)), Fin (atoms j.1 j.2).count) → ℝ)
    (a : Fin (originalSiteLatticeWeight atoms prim waves).count) :
    (originalSiteLatticeWeight atoms prim waves).realField a =
      siteRealAt atoms prim ((Fintype.equivFin _).symm a) := rfl

theorem originalSiteLatticeWeight_imagField_eq_siteImagAt {I₁ : Type*} [Fintype I₁] {angle : I₁ → Type*}
    [∀ i, MeasurableSpace (angle i)] {law₁ : ∀ i, Measure (angle i)} {points : I₁ → ℕ}
    (atoms : ∀ i, Fin (points i) → OriginalAngularAtoms (law₁ i))
    (prim : ∀ i, Fin (points i) → GlobalSamplingPrimary (angle i) n M)
    (waves : (Σ j : (Σ i : I₁, Fin (points i)), Fin (atoms j.1 j.2).count) → ℝ)
    (a : Fin (originalSiteLatticeWeight atoms prim waves).count) :
    (originalSiteLatticeWeight atoms prim waves).imagField a =
      siteImagAt atoms prim ((Fintype.equivFin _).symm a) := rfl

theorem ReachedGaussianPartition.chargedGridPrimary_eq
    (order p : ℕ) (C : ℝ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    {x : ℝ} (band : x = blockExponent stage ∨ x = blockExponent stage + 2 * par.β)
    (i : ↥E₀.labels) (d : ℝ) (step : {s : ℝ // 0 < s})
    (l : Fin (Fintype.card (E₀.chargedGridIndex R i step)))
    (pick : E₀.chargedGridIndex R i step)
    (hPick : pick = (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l) :
    E₀.chargedGridPrimary R order p C par band i d step l =
      E₀.chargedBandPrimary R order p C par band i pick.1 d
        (((step : ℝ) / d) ^ n) (physicalLatticeSite (step : ℝ) pick.2.val) := by
  subst hPick
  unfold ReachedGaussianPartition.chargedGridPrimary
  rfl

private theorem ReachedGaussianPartition.chargedGridPhaseAt_eq
    (order : ℕ) (step : {t : ℝ // 0 < t}) (d : ℝ)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) → OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (node : Σ q : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))), Fin 1 × Fin (atoms q.1 q.2).count)
    (pick : E₀.chargedGridIndex R node.1.1 step)
    (hPick : pick = (Fintype.equivFin (E₀.chargedGridIndex R node.1.1 step)).symm node.1.2) :
    E₀.chargedGridPhaseAt R order step d atoms node =
      ⟨owner node.1.1.val, physicalLatticeSite (step : ℝ) pick.2.val,
        (((E₀.gaussian R order node.1.1).menu pick.1).mark ((atoms node.1.1 node.1.2).point node.2.2)
          (d, physicalLatticeSite (step : ℝ) pick.2.val)).frequency⟩ := by
  subst hPick
  rfl

/-- Flat existential-free receipt for a single site, hiding `powerGaussianFamily` and
`materialAmplitudePrimary` behind opaque fields `realField0`/`imagField0`. -/
private structure ChargedSiteReceipt
    (order p N : ℕ) (C : ℝ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    (rate value : ℝ) (positive : 0 < rate)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage + 2 * par.β)
    (c : Model) (jac : ℝ)
    (atoms : OriginalAngularAtoms (E₀.gaussian R order i).law₀) (j : Fin atoms.count) where
  src : FixedGaussianMaterial site
  sourceEq : src.source = owner i.val
  centerEq : src.center = c
  widthEq : src.width = ⟨Real.sqrt (site.amplitude ^ x), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
  freqEq : src.frequency = (((E₀.gaussian R order i).menu a).mark (atoms.point j)
    (Real.sqrt (site.amplitude ^ x), c)).frequency
  bodyEq : src.body = Metric.closedBall (R i.val).center (E₀.width i.val)
  inOriginal : E₀.chargedGridBody R order par (x := x) site.positive i a c ⊆ src.body
  carried : (site.chart (owner i.val)).symm '' E₀.chargedGridBody R order par (x := x) site.positive i a c ⊆
    site.window (owner i.val)
  realField0 : M → PacketTarget
  imagField0 : M → PacketTarget
  data : SampledGaussianMaterial (site.chart (owner i.val))
    (E₀.chargedGridBody R order par (x := x) site.positive i a c)
    realField0 imagField0 (src.extension.phase ∘ ((site.chart (owner i.val)).symm : Model → M))
    ((Real.sqrt (site.amplitude ^ x)) ^ 2) N
  dataWidth : data.spatial = ⟨Real.sqrt (site.amplitude ^ x), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
  dataFreq : data.frequency = src.frequency
  freqCap : ‖data.frequency‖ ≤ value
  profileEq : (data.profile : ℝ) =
    (2 : ℝ) ^ (N + 1) * materialNativeAmplitudePrice site.atlas ⟨site.window, site.closed, site.inside⟩ (N + 1) *
      ((groundParameterMenu n rate value positive).positionPrice (N + 1) : ℝ)
  realEq : (atoms.positions (E₀.chargedBandPrimary R order p C par band i a
      (Real.sqrt (site.amplitude ^ x)) jac c)).realPosition j =
    (Real.sqrt (atoms.weight j) *
      Real.sqrt (jac * ((R i.val).packet.density a : ℝ) *
        max 0 (E₀.actualStrength R order p C i a
          (Real.sqrt (site.amplitude ^ x)) c))) •
      realField0
  imagEq : (atoms.positions (E₀.chargedBandPrimary R order p C par band i a
      (Real.sqrt (site.amplitude ^ x)) jac c)).imagPosition j =
    (Real.sqrt (atoms.weight j) *
      Real.sqrt (jac * ((R i.val).packet.density a : ℝ) *
        max 0 (E₀.actualStrength R order p C i a
          (Real.sqrt (site.amplitude ^ x)) c))) •
      imagField0

private theorem ReachedGaussianPartition.charged_site_receipt_nonempty
    (order p N : ℕ) (C : ℝ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    (cut : (R i.val).ground.cut = physicalGroundCutoff n) (rate value : ℝ)
    (positive : 0 < rate) (early : (R i.val).packet.PolynomialGaussianBounds r rate value)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage + 2 * par.β)
    (small : site.amplitude ≤ 1) (admitted : E₀.admitsBand R order par x site.amplitude i a)
    (w : {t : ℝ // 0 < t}) (within : Real.sqrt (site.amplitude ^ x) ≤ (w : ℝ))
    (bumps : E₀.PhysicalBumps R w) (siteSmall : (site.scale : ℝ) ≤ 1)
    (c : Model) (hc : c ∈ (E₀.equation R i).domain) (jac : ℝ)
    (atoms : OriginalAngularAtoms (E₀.gaussian R order i).law₀) (j : Fin atoms.count) :
    Nonempty (ChargedSiteReceipt R E₀ order p N C i a rate value positive par band c jac atoms j) := by
  have h := E₀.charged_site_sampled_material_with_buffer R order p N C i a cut rate value positive early
    par band site.positive small admitted w within bumps siteSmall c hc jac atoms j
  rcases h with ⟨src, hSrc, hCtr, hW, hFreq, hBody, hInOrig, hCarried, data, _, hDW, hDF, hFC, hProf, hRe, hIm⟩
  exact ⟨⟨src, hSrc, hCtr, hW, hFreq, hBody, hInOrig, hCarried, _, _, data, hDW, hDF, hFC, hProf, hRe, hIm⟩⟩

/-- Opaque-parameter core proof with zero `let`-binders in the return type, zero
`Classical.choose` expressions, and zero references to `originalSiteLatticeWeight` or
`Fintype.equivFin`. -/
theorem ReachedGaussianPartition.charged_sitewise_native_velocities_abstract [DecidableEq L]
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
          (Real.sqrt (site.amplitude ^ x))
          (((step : ℝ) / Real.sqrt (site.amplitude ^ x)) ^ n)
          (physicalLatticeSite (step : ℝ) (pick a).2.val))).realPosition (angle a))
    (hImag : ∀ a : Fin U.weight.count, U.weight.imagField a =
      ((atoms (room a) (slot a)).positions
        (E₀.chargedBandPrimary R order p C par band (room a) (pick a).1
          (Real.sqrt (site.amplitude ^ x))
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
  let d : {s : ℝ // 0 < s} := ⟨Real.sqrt (site.amplitude ^ x), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
  let center := fun a : Fin U.weight.count => physicalLatticeSite (step : ℝ) (pick a).2.val
  let jac := ((step : ℝ) / (d : ℝ)) ^ n
  let magnitude := fun a : Fin U.weight.count => Real.sqrt ((atoms (room a) (slot a)).weight (angle a)) *
    Real.sqrt (jac * ((R (room a).val).packet.density (pick a).1 : ℝ) *
      max 0 (E₀.actualStrength R order p C (room a) (pick a).1 d (center a)))
  have hc (a : Fin U.weight.count) : center a ∈ (E₀.equation R (room a)).domain := by
    apply ((E₀.buffer (room a).val).2.trans inter_subset_left)
    exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp (pick a).2.property
  have hPack : Nonempty (∀ a : Fin U.weight.count,
      ChargedSiteReceipt R E₀ order p N C (room a) (pick a).1 rate value positive par band (center a) jac
        (atoms (room a) (slot a)) (angle a)) :=
    ⟨fun a => Classical.choice (E₀.charged_site_receipt_nonempty R order p N C (room a) (pick a).1 (cut _)
      rate value positive (early _) par band small (admitted _ _) w within bumps siteSmall
      (center a) (hc a) jac (atoms (room a) (slot a)) (angle a))⟩
  obtain ⟨pack⟩ := hPack
  let src : Fin U.weight.count → FixedGaussianMaterial site := fun a => (pack a).src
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
      rw [hPhase a, sourceId, bodyId]
      exact ⟨rfl, (pack a).sourceEq, (pack a).centerEq, (pack a).freqEq, (pack a).inOriginal⟩
    · intro a
      rw [hRoomData a]
      refine ⟨(pack a).sourceEq, (pack a).bodyEq, ?_⟩
      change (site.chart (src a).source).symm '' cover.body a ⊆ tsupport (E₀.amplitude R (room a))
      rw [(pack a).sourceEq, bodyId]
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
  dsimp only [e, φ, tab]
  clear e φ tab
  rw [sourceId, bodyId]
  let e := site.chart (owner (room a).val)
  let φ := fun key => (chargedPhaseRegister src other key) ∘ (e.symm : Model → M)
  let tab := WeightCarrierTable.integer U.weight U.label φ waveReg
  let F := (pack a).data
  have tagged : φ (.inl a.val) = (src a).extension.phase ∘ (e.symm : Model → M) := by
    simp only [φ, chargedPhaseRegister, a.isLt, ↓reduceDIte]
  have re : EqOn ((U.weight.realField a) ∘ (e.symm : Model → M))
      (magnitude a • GaussianPrimary.realPosition F.frequency F.realShape F.imagShape F.center F.spatial) F.native := by
    intro z hz
    change U.weight.realField a (e.symm z) = magnitude a • _
    rw [hReal a, (pack a).realEq]
    exact congrArg (fun y : PacketTarget => magnitude a • y) (F.realPosition hz)
  have im : EqOn ((U.weight.imagField a) ∘ (e.symm : Model → M))
      (magnitude a • GaussianPrimary.imagPosition F.frequency F.realShape F.imagShape F.center F.spatial) F.native := by
    intro z hz
    change U.weight.imagField a (e.symm z) = magnitude a • _
    rw [hImag a, (pack a).imagEq]
    exact congrArg (fun y : PacketTarget => magnitude a • y) (F.imagPosition hz)
  have smallD : (F.spatial : ℝ) ≤ 1 := (congrArg Subtype.val (pack a).dataWidth).le.trans (admitted (room a) (pick a).1).1
  have phase : EqOn (φ (.inl a.val)) (GaussianPrimary.phase F.frequency F.center) F.native :=
    fun z hz => (congrFun tagged z).trans (F.phase hz)
  have wkey : waveReg (.inl a.val) = (F.spatial : ℝ) ^ 2 := (hwReg a).trans F.width
  have sameKey : tab.phase a = materialIntegerPhase (Finsupp.single (.inl a.val) 1) φ waveReg :=
    congrArg (fun m => materialIntegerPhase m φ waveReg) (hLabel a)
  have native := sampled_gaussian_native_velocity (W := U.weight) a (.inl a.val) tab φ waveReg
    sameKey e (original_mixed_chart_maximal (site := site) _) (hImagSmooth a) N F.spatial smallD wkey
    F.native F.normalized (E₀.chargedGridBody R order par (x := x) site.positive (room a) (pick a).1 (center a))
    F.openNative F.openNormalized F.marked F.target F.center F.frequency F.realShape F.imagShape
    (magnitude a) (F.profile : ℝ) F.maps phase re im F.realJets F.imagJets
  have hfreq : ‖(src a).frequency‖ ≤ value := by
    rw [← (pack a).dataFreq]
    exact (pack a).freqCap
  refine ⟨rfl, (pack a).sourceEq, (pack a).centerEq, (pack a).widthEq, hfreq, (pack a).carried,
    F.native, F.openNative, F.marked, F.target, ?_⟩
  have nonneg : 0 ≤ magnitude a := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hfee : |magnitude a| * (F.profile : ℝ) * (1 + (2 : ℝ) ^ N * ‖F.frequency‖) = fee := by
    dsimp only [fee, magnitude]
    rw [abs_of_nonneg nonneg, (pack a).profileEq, (pack a).dataFreq]
  change ForcingJet N d F.native _ (fun z => (fullIntegerVelocityOperators tab e z (some a)).1) fee ∧
    ForcingJet N d F.native _ (fun z => (fullIntegerVelocityOperators tab e z (some a)).2) fee
  exact forcingJet_pair_congr_width_fee (pack a).dataWidth hfee native

/-- One-line node-indexed adapter feeding opaque `siteRealAt`/`siteImagAt`/`chargedGridPhaseAt`
identities into `charged_sitewise_native_velocities_abstract` with zero unfolding. -/
theorem ReachedGaussianPartition.charged_sitewise_native_velocities_of_node [DecidableEq L]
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
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) → GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (U : MixedPhysicalWeight (ℕ ⊕ ℕ) n M)
    (node : Fin U.weight.count → Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))), Fin 1 × Fin (atoms j.1 j.2).count)
    (pick : ∀ a : Fin U.weight.count, E₀.chargedGridIndex R (node a).1.1 step)
    (hPick : ∀ a : Fin U.weight.count, pick a = (Fintype.equivFin (E₀.chargedGridIndex R (node a).1.1 step)).symm (node a).1.2)
    (hPrim : ∀ a : Fin U.weight.count, prim (node a).1.1 (node a).1.2 =
      E₀.chargedBandPrimary R order p C par band (node a).1.1 (pick a).1 (Real.sqrt (site.amplitude ^ x))
        (((step : ℝ) / Real.sqrt (site.amplitude ^ x)) ^ n) (physicalLatticeSite (step : ℝ) (pick a).2.val))
    (phaseData : Fin U.weight.count → L × Model × StrongDual ℝ Model)
    (roomData : Fin U.weight.count → ↥E₀.labels)
    (hRoomData : ∀ a, roomData a = (node a).1.1)
    (inj : Injective (fun a : Fin U.weight.count => ((node a).1.1, (pick a).1.val, (node a).2.2.val, -(pick a).2.val)))
    (hLabel : ∀ a : Fin U.weight.count, U.label a = Finsupp.single (Sum.inl a.val) 1)
    (hReal : ∀ a : Fin U.weight.count, U.weight.realField a = siteRealAt atoms prim (node a))
    (hImag : ∀ a : Fin U.weight.count, U.weight.imagField a = siteImagAt atoms prim (node a))
    (hPhase : ∀ a : Fin U.weight.count, phaseData a = E₀.chargedGridPhaseAt R order step (Real.sqrt (site.amplitude ^ x)) atoms (node a))
    (hwReg : ∀ a : Fin U.weight.count, waveReg (.inl a.val) = (Real.sqrt (site.amplitude ^ x)) ^ 2) :
    let room := fun a : Fin U.weight.count => (node a).1.1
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
          let fee := (Real.sqrt ((atoms (room a) (node a).1.2).weight (node a).2.2) *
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
              ForcingJet N d O (cover.body a) (fun z => (fullIntegerVelocityOperators tab e z (some a)).2) fee :=
  E₀.charged_sitewise_native_velocities_abstract R order p N sheets angles C par band
    small step spacing w within bumps siteSmall sheetBound cut rate value positive early admitted atoms
    angleBound other waveReg U (fun a => (node a).1.1) (fun a => (node a).1.2) pick (fun a => (node a).2.2)
    phaseData roomData hRoomData inj hLabel
    (fun a => (hReal a).trans (congrArg (fun pr => ((atoms (node a).1.1 (node a).1.2).positions pr).realPosition (node a).2.2) (hPrim a)))
    (fun a => (hImag a).trans (congrArg (fun pr => ((atoms (node a).1.1 (node a).1.2).positions pr).imagPosition (node a).2.2) (hPrim a)))
    (fun a => (hImag a).symm ▸ ((atoms (node a).1.1 (node a).1.2).positions (prim (node a).1.1 (node a).1.2)).imagSmooth (node a).2.2)
    (fun a => (hPhase a).trans (E₀.chargedGridPhaseAt_eq R order step (Real.sqrt (site.amplitude ^ x)) atoms (node a) (pick a) (hPick a)))
    hwReg

end ReachedPhysicalCoefficients

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
