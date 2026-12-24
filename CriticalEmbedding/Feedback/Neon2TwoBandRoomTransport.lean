import CriticalEmbedding.Coefficients.NativeMeasuredNormalCalibration
import CriticalEmbedding.Coefficients.NativeElectionRadialCharges
import CriticalEmbedding.Coefficients.NativePolarOperatorPrice
import CriticalEmbedding.Coefficients.NativeActiveMaterialPartition
import CriticalEmbedding.Convergence.PhysicalPricedQuarticChain
import CriticalEmbedding.Convergence.PhysicalCarrierObservationWindows
import CriticalEmbedding.Convergence.PhysicalSpatialQuarticAssembly
import CriticalEmbedding.Convergence.PhysicalNormalMeanJets
import GlobalEmbedding.Paper.FinitePositiveSpanStability

/-!
# Two-Band Stage-2 Register Relabeling, Coarse Room Transport & Intensity Floor

Modular zero-blocker core extracted from `Neon2TwoBandStage2Bridge.lean` (Sections 1, 2, and 3a:
register relabeling, room shrinking/demand transport, and `stage2_band1_density_floor_and_jets`).
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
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

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev roomDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2300] roomDualSeminorm

private abbrev roomFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev roomFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2300] roomFormNorm roomFormSeminorm

private abbrev roomFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2300] roomFormSpace

private abbrev roomReaderNorm (V S : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] : Norm (ChartForm V →L[ℝ] StrongDual ℝ S) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := ChartForm V) (F := StrongDual ℝ S)

attribute [local instance 2300] roomReaderNorm

universe u v

/-! ## Section 1: Register Relabeling (`Sum.inl ↔ Sum.inr`) & One-Side Phase/Wave Invariance -/

section RegisterTransport

/-- Every imaginary mode of `originalSiteLatticeWeight` is smooth (`ContMDiff ∞`). -/
theorem originalSiteLatticeWeight_imagSmooth {n : ℕ} {M I₁ : Type*} [Fintype I₁]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    {angle : I₁ → Type*} [∀ i, MeasurableSpace (angle i)]
    {law₁ : ∀ i, Measure (angle i)} {points : I₁ → ℕ}
    (atoms : ∀ i, Fin (points i) → OriginalAngularAtoms (law₁ i))
    (prim : ∀ i, Fin (points i) → GlobalSamplingPrimary (angle i) n M)
    (waves : (Σ j : (Σ i : I₁, Fin (points i)), Fin (atoms j.1 j.2).count) → ℝ)
    (l : Fin (originalSiteLatticeWeight atoms prim waves).count) :
    ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞
      ((originalSiteLatticeWeight atoms prim waves).imagField l) := by
  classical
  dsimp only [originalSiteLatticeWeight, originalLatticeWeight]
  exact ((atoms _ _).positions (prim _ _)).imagSmooth _


end RegisterTransport

/-! ## Section 2: Coarse Room Shrinking (`shrinkToRadius`) & Zero-Cost Demand Transport (`withDemand`) -/

section RoomTransport

/-- Shrink the radius of an `OriginalSpatialSiteRoom` from `R.radius` to any `0 < r₂ ≤ R.radius`,
keeping `center, normal, packet, forcing, ground.gate, ground.signedDomain, ground.cut` identical. -/
def originalSpatialSiteRoom_shrinkRadius {n h : ℕ} {L Hh M : Type*} {S : Type} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {i : L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {laws : Hh → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : Hh → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {a : ℝ} {xm : M}
    (R : OriginalSpatialSiteRoom (h := h) site i tensor met laws bodies a xm)
    (r₂ : ℝ) (hr₂pos : 0 < r₂) (hr₂le : r₂ ≤ R.radius) :
    OriginalSpatialSiteRoom (h := h) site i tensor met laws bodies a xm where
  center := R.center
  normal := R.normal
  material := R.material
  inside := R.inside
  tensor_eq := R.tensor_eq
  metric_eq := R.metric_eq
  packet := R.packet
  sample_eq := R.sample_eq
  forcing := R.forcing
  radius := r₂
  positive := hr₂pos
  subset := (Metric.ball_subset_ball hr₂le).trans R.subset
  signed := fun z hz => R.signed z (Metric.ball_subset_ball hr₂le hz)
  source := (closure_mono (Metric.ball_subset_ball hr₂le)).trans R.source
  haar := R.haar
  compact := R.compact
  ground := {
    gate := R.ground.gate
    smoothGate := R.ground.smoothGate
    gateSupport := R.ground.gateSupport
    signedDomain := R.ground.signedDomain
    openSignedDomain := R.ground.openSignedDomain
    gateInside := R.ground.gateInside
    domainInside := R.ground.domainInside
    signed := R.ground.signed
    plateau := fun z hz => R.ground.plateau z (closure_mono (Metric.ball_subset_ball hr₂le) hz)
    cut := R.ground.cut
    smoothCut := R.ground.smoothCut
    compactCut := R.ground.compactCut
    cutSupport := R.ground.cutSupport
    unitCut := R.ground.unitCut
    compactCenter := R.ground.compactCenter.of_isClosed_subset isClosed_closure
      (closure_mono (Metric.ball_subset_ball hr₂le)) }


private def nativeAngularField_withForcing {n k : ℕ} {M Mark : Type*} {S : Type}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup Mark] [NormedSpace ℝ Mark]
    {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
    {N N₂ : NormalMeanChart S k F e σ}
    (hdom : N₂.domain = N.domain) (hstr : N₂.stress = N.stress)
    (hmet : N₂.metric = N.metric) (hrow : N₂.row = N.row)
    {basis : Module.Basis (Fin n) ℝ (E n)} {ξ : E n × Mark → StrongDual ℝ (E n)}
    {o : E n × Mark}
    (A : NativeAngularField N basis (fderiv ℝ N.row) ξ o) :
    NativeAngularField N₂ basis (fderiv ℝ N₂.row) ξ o where
  guard := A.guard
  isOpen_guard := A.isOpen_guard
  anchor := A.anchor
  inDomain := fun p hp => hdom.symm ▸ A.inDomain p hp
  right := A.right
  left := A.left
  hessian := A.hessian
  face := A.face
  smoothRight := A.smoothRight
  smoothLeft := A.smoothLeft
  smoothHessian := A.smoothHessian
  physical := fun p hp => by
    rw [hstr, hmet, hrow]
    exact A.physical p hp

private def materialHaarField_withForcing {n k : ℕ} {M : Type*} {S : Type}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
    {N N₂ : NormalMeanChart S k F e σ}
    (hdom : N₂.domain = N.domain) (hstr : N₂.stress = N.stress)
    (hmet : N₂.metric = N.metric) (hrow : N₂.row = N.row) (hfrm : N₂.frame = N.frame)
    {eb : Module.Basis (Fin n) ℝ (E n)} {j : ℕ} {body : Set (SignedPencils.P04.NativeMarkSource 96 j)}
    {O O₂ : Set (E n)} (hsub : O₂ ⊆ O) {r : ℝ} {mark : E n → body → MeanAngularMark n}
    (H : MaterialHaarField N eb j body O r mark) :
    MaterialHaarField N₂ eb j body O₂ r mark where
  anchor := H.anchor
  frequency := H.frequency
  angular := nativeAngularField_withForcing hdom hstr hmet hrow H.angular
  offset := H.offset
  offsetSmooth := H.offsetSmooth.mono hsub
  inside := fun z hz t => H.inside z (hsub hz) t
  realizes := fun z hz t => by
    have h1 := H.realizes z (hsub hz) t
    cases N with
    | mk dom od ins supp comp buf str met row frm forc mS rS fS foS pos onto van norm sh =>
      cases N₂ with
      | mk dom2 od2 ins2 supp2 comp2 buf2 str2 met2 row2 frm2 forc2 mS2 rS2 fS2 foS2 pos2 onto2 van2 norm2 sh2 =>
        dsimp only at hdom hstr hmet hrow hfrm
        subst hdom; subst hstr; subst hmet; subst hrow; subst hfrm
        exact h1

/-- Transport a `MaterialHaarRoom` across a `NormalMeanChart.forcingPlateau` replacement onto a
smaller open ball `window₂ = Metric.ball y t₂ ⊆ P.window`. -/
def materialHaarRoom_withForcing {n : ℕ} {M Hh : Type*} {S : Type}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
    {μ : Hh → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {body : Hh → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)}
    {N : NormalMeanChart S (criticalDim n - n) F e σ} {y : E n}
    (P : MaterialHaarRoom μ body N y)
    (forcing₂ : E n → StrongDual ℝ S) (hreg₂ : ContDiffOn ℝ ∞ forcing₂ N.domain)
    (t₂ : ℝ) (ht₂ : 0 < t₂) (hclosed : Metric.closedBall y (2 * t₂) ⊆ N.domain)
    (hwinSub : Metric.ball y t₂ ⊆ P.window) :
    MaterialHaarRoom μ body (N.forcingPlateau forcing₂ hreg₂ y t₂ ht₂ hclosed) y where
  count := P.count
  positiveCount := P.positiveCount
  sheet := P.sheet
  arity := P.arity
  mark := P.mark
  graph := P.graph
  coordinates := P.coordinates
  window := Metric.ball y t₂
  openWindow := Metric.isOpen_ball
  atCenter := Metric.mem_ball_self ht₂
  basis := P.basis
  samplingRadius := P.samplingRadius
  radius_pos := P.radius_pos
  original := fun j =>
    materialHaarField_withForcing (N := N) (N₂ := N.forcingPlateau forcing₂ hreg₂ y t₂ ht₂ hclosed)
      rfl rfl rfl rfl rfl hwinSub (P.original j)
  inGraph := hwinSub.trans P.inGraph
  inDomain := hwinSub.trans P.inDomain
  mass := P.mass
  integrable := fun z hz j => P.integrable z (hwinSub hz) j
  regular := fun j => (P.regular j).mono hwinSub

private theorem withDemand_closedBall_subset_domain {n : ℕ} {L Hh M : Type*} {S : Type} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {i : L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {laws : Hh → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : Hh → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {a : ℝ} {xm : M}
    (R : OriginalSpatialSiteRoom (h := criticalDim n - n) site i tensor met laws bodies a xm)
    (d₀ : {t : ℝ // 0 < t}) (hwide : 256 * (d₀ : ℝ) < R.radius) :
    Metric.closedBall R.center (2 * (128 * (d₀ : ℝ))) ⊆ R.normal.domain :=
  (Metric.closedBall_subset_ball (by linarith only [hwide])).trans (R.subset.trans R.packet.inDomain)

private theorem withDemand_ball_subset_window {n : ℕ} {L Hh M : Type*} {S : Type} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {i : L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {laws : Hh → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : Hh → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {a : ℝ} {xm : M}
    (R : OriginalSpatialSiteRoom (h := criticalDim n - n) site i tensor met laws bodies a xm)
    (d₀ : {t : ℝ // 0 < t}) (hwide : 256 * (d₀ : ℝ) < R.radius) :
    Metric.ball R.center (128 * (d₀ : ℝ)) ⊆ R.packet.window :=
  (Metric.ball_subset_ball (by linarith only [hwide, d₀.property])).trans R.subset

private theorem withDemand_forcing_smooth {n : ℕ} {L Hh M : Type*} {S : Type} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {i : L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {laws : Hh → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : Hh → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {a : ℝ} {xm : M}
    (R : OriginalSpatialSiteRoom (h := criticalDim n - n) site i tensor met laws bodies a xm)
    (T_unit : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M))
    (hTsmooth : ContDiffOn ℝ ∞ (chartTensorField (site.chart i) T_unit.val) (site.chart i).target) :
    ContDiffOn ℝ ∞ ((integerFeedbackStressRead tensor) ∘ chartTensorField (site.chart i) T_unit.val)
      R.normal.domain :=
  (integerFeedbackStressRead tensor).contDiff.comp_contDiffOn (hTsmooth.mono R.normal.inside)

private def withDemandGate {n : ℕ} (c : E n) (d₀ : {t : ℝ // 0 < t}) : ContDiffBump c :=
  ⟨128 * (d₀ : ℝ) / 3, 64 * (d₀ : ℝ), by linarith only [d₀.property], by linarith only [d₀.property]⟩

private theorem withDemandGate_tsupport_subset {n : ℕ} (c : E n) (d₀ : {t : ℝ // 0 < t}) :
    tsupport (withDemandGate c d₀ : E n → ℝ) ⊆ Metric.ball c (128 * (d₀ : ℝ)) := by
  rw [(withDemandGate c d₀).tsupport_eq]
  exact Metric.closedBall_subset_ball (by change 64 * (d₀ : ℝ) < 128 * (d₀ : ℝ); linarith only [d₀.property])

private theorem withDemandGate_plateau {n : ℕ} (c : E n) (d₀ : {t : ℝ // 0 < t}) :
    ∀ z ∈ closure (Metric.ball c (32 * (d₀ : ℝ))), (withDemandGate c d₀ : E n → ℝ) =ᶠ[𝓝 z] 1 := fun z hz =>
  (withDemandGate c d₀).eventuallyEq_one_of_mem_ball
    (Metric.closedBall_subset_ball (by change 32 * (d₀ : ℝ) < 128 * (d₀ : ℝ) / 3; linarith only [d₀.property])
      (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall hz))

private theorem physicalGroundCutoff_smooth (n : ℕ) : ContDiff ℝ ∞ (physicalGroundCutoff n) :=
  (⟨1, 2, one_pos, by norm_num⟩ : ContDiffBump (0 : E n)).contDiff

private theorem physicalGroundCutoff_compact (n : ℕ) : HasCompactSupport (physicalGroundCutoff n) :=
  (⟨1, 2, one_pos, by norm_num⟩ : ContDiffBump (0 : E n)).hasCompactSupport

private theorem physicalGroundCutoff_tsupport (n : ℕ) :
    tsupport (physicalGroundCutoff n) ⊆ Metric.closedBall 0 2 :=
  (⟨1, 2, one_pos, by norm_num⟩ : ContDiffBump (0 : E n)).tsupport_eq.subset

private theorem physicalGroundCutoff_unit (n : ℕ) :
    ∀ z : E n, ‖z‖ < 1 → physicalGroundCutoff n z = 1 := fun z hz =>
  (⟨1, 2, one_pos, by norm_num⟩ : ContDiffBump (0 : E n)).one_of_mem_closedBall
    (by simpa only [Metric.mem_closedBall, dist_zero_right] using hz.le)

private theorem closed_ball_closure_compact {n : ℕ} (c : E n) (r : ℝ) :
    IsCompact (closure (Metric.ball c r)) :=
  (isCompact_closedBall c r).of_isClosed_subset isClosed_closure
    (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)

private theorem materialHaarRoom_withForcing_signed {n : ℕ} {M Hh : Type*} {S : Type}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
    {μ : Hh → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {body : Hh → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)}
    {N : NormalMeanChart S (criticalDim n - n) F e σ} {y : E n}
    (P : MaterialHaarRoom μ body N y)
    (forcing₂ : E n → StrongDual ℝ S) (hreg₂ : ContDiffOn ℝ ∞ forcing₂ N.domain)
    (t₂ : ℝ) (ht₂ : 0 < t₂) (hclosed : Metric.closedBall y (2 * t₂) ⊆ N.domain)
    (hwinSub : Metric.ball y t₂ ⊆ P.window)
    {z : E n} (hz : z ∈ Metric.ball y t₂)
    (hs : (P.menu z (hwinSub hz)).Signed) :
    ((materialHaarRoom_withForcing P forcing₂ hreg₂ t₂ ht₂ hclosed hwinSub).menu z hz).Signed :=
  hs

/-- **Zero-Cost Demand Transport for `OriginalSpatialSiteRoom`**:
Given `R` on `site` with `256 * d₀ < R.radius` and ANY smooth symmetric tensor `T_unit`, builds an
`OriginalSpatialSiteRoom` on `site₂ := { site with demand := T_unit }` with radius `32 * d₀`,
window `Metric.ball R.center (128 * d₀) ⊆ R.packet.window`, and `ground.cut = physicalGroundCutoff n`,
preserving `center, count, sheet, arity, mark, samplingRadius, density, templateRaw, sheetPolynomial`
identically! -/
def originalSpatialSiteRoom_withDemand {n : ℕ} {L Hh M : Type*} {S : Type} [Fintype L]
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
    (d₀ : {t : ℝ // 0 < t}) (hwide : 256 * (d₀ : ℝ) < R.radius) :
    OriginalSpatialSiteRoom (h := criticalDim n - n) { site with demand := T_unit } i tensor met
      laws bodies a xm where
  center := R.center
  normal := R.normal.forcingPlateau
    ((integerFeedbackStressRead tensor) ∘ chartTensorField (site.chart i) T_unit.val)
    (withDemand_forcing_smooth R T_unit hTsmooth) R.center (128 * (d₀ : ℝ))
    (mul_pos (by norm_num) d₀.property) (withDemand_closedBall_subset_domain R d₀ hwide)
  material := R.material
  inside := R.inside
  tensor_eq := R.tensor_eq
  metric_eq := R.metric_eq
  packet := materialHaarRoom_withForcing R.packet
    ((integerFeedbackStressRead tensor) ∘ chartTensorField (site.chart i) T_unit.val)
    (withDemand_forcing_smooth R T_unit hTsmooth) (128 * (d₀ : ℝ))
    (mul_pos (by norm_num) d₀.property) (withDemand_closedBall_subset_domain R d₀ hwide)
    (withDemand_ball_subset_window R d₀ hwide)
  sample_eq := R.sample_eq
  forcing := fun z hz =>
    (R.normal.forcingPlateau_germ
      ((integerFeedbackStressRead tensor) ∘ chartTensorField (site.chart i) T_unit.val)
      (withDemand_forcing_smooth R T_unit hTsmooth) R.center (128 * (d₀ : ℝ))
      (mul_pos (by norm_num) d₀.property) (withDemand_closedBall_subset_domain R d₀ hwide)
      z (Metric.ball_subset_closedBall hz)).eq_of_nhds
  radius := 32 * (d₀ : ℝ)
  positive := mul_pos (by norm_num) d₀.property
  subset := Metric.ball_subset_ball (by linarith only [d₀.property])
  signed := fun z hz =>
    materialHaarRoom_withForcing_signed R.packet _ (withDemand_forcing_smooth R T_unit hTsmooth)
      (128 * (d₀ : ℝ)) (mul_pos (by norm_num) d₀.property) (withDemand_closedBall_subset_domain R d₀ hwide)
      (withDemand_ball_subset_window R d₀ hwide) (Metric.ball_subset_ball (by linarith only [d₀.property]) hz)
      (R.signed z (Metric.ball_subset_ball (by linarith only [hwide, d₀.property]) hz))
  haar := R.haar
  compact := R.compact
  source := (closure_mono (Metric.ball_subset_ball (by linarith only [hwide, d₀.property]))).trans R.source
  ground := {
    gate := withDemandGate R.center d₀
    smoothGate := (withDemandGate R.center d₀).contDiff
    gateSupport := withDemandGate_tsupport_subset R.center d₀
    signedDomain := Metric.ball R.center (128 * (d₀ : ℝ))
    openSignedDomain := Metric.isOpen_ball
    gateInside := withDemandGate_tsupport_subset R.center d₀
    domainInside := subset_rfl
    signed := fun z hz =>
      materialHaarRoom_withForcing_signed R.packet _ (withDemand_forcing_smooth R T_unit hTsmooth)
        (128 * (d₀ : ℝ)) (mul_pos (by norm_num) d₀.property) (withDemand_closedBall_subset_domain R d₀ hwide)
        (withDemand_ball_subset_window R d₀ hwide) hz
        (R.signed z (Metric.ball_subset_ball (by linarith only [hwide, d₀.property]) hz))
    plateau := withDemandGate_plateau R.center d₀
    cut := physicalGroundCutoff n
    smoothCut := physicalGroundCutoff_smooth n
    compactCut := physicalGroundCutoff_compact n
    cutSupport := physicalGroundCutoff_tsupport n
    unitCut := physicalGroundCutoff_unit n
    compactCenter := closed_ball_closure_compact R.center (32 * (d₀ : ℝ)) }

/-- Radius of `originalSpatialSiteRoom_withDemand` is literally `32 * d₀`. -/
theorem originalSpatialSiteRoom_withDemand_radius {n : ℕ} {L Hh M : Type*} {S : Type} [Fintype L]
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
    (d₀ : {t : ℝ // 0 < t}) (hwide : 256 * (d₀ : ℝ) < R.radius) :
    (originalSpatialSiteRoom_withDemand R T_unit hTsmooth d₀ hwide).radius = 32 * (d₀ : ℝ) :=
  rfl

/-- Ground cutoff of `originalSpatialSiteRoom_withDemand` is literally `physicalGroundCutoff n`. -/
theorem originalSpatialSiteRoom_withDemand_cut {n : ℕ} {L Hh M : Type*} {S : Type} [Fintype L]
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
    (d₀ : {t : ℝ // 0 < t}) (hwide : 256 * (d₀ : ℝ) < R.radius) :
    (originalSpatialSiteRoom_withDemand R T_unit hTsmooth d₀ hwide).ground.cut =
      physicalGroundCutoff n :=
  rfl

/-- Window inclusion: `(R.withDemand T_unit).packet.window ⊆ R.packet.window`. -/
theorem originalSpatialSiteRoom_withDemand_window_subset {n : ℕ} {L Hh M : Type*} {S : Type}
    [Fintype L] [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, E n) M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {i : L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {laws : Hh → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : Hh → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {a : ℝ} {xm : M}
    (R : OriginalSpatialSiteRoom (h := criticalDim n - n) site i tensor met laws bodies a xm)
    (T_unit : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M))
    (hTsmooth : ContDiffOn ℝ ∞ (chartTensorField (site.chart i) T_unit.val) (site.chart i).target)
    (d₀ : {t : ℝ // 0 < t}) (hwide : 256 * (d₀ : ℝ) < R.radius) :
    (originalSpatialSiteRoom_withDemand R T_unit hTsmooth d₀ hwide).packet.window ⊆
      R.packet.window :=
  withDemand_ball_subset_window R d₀ hwide

/-- Transport `ReachedGaussianPartition` from `R_coarse` (radius `32 * d₀`) to
`R₂ := R.withDemand T_unit` (identical radius `32 * d₀`), preserving `labels, width, gap, part,
amplitudeBase, PhysicalBumps R₂ d₀, chargedGridIndex`! -/
def reachedGaussianPartition_withDemand {n : ℕ} {L M : Type*} {H : L → Type*} {S : Type} [Fintype L]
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
        (by linarith only [hwide xm, d₀.property]))) :
    ReachedGaussianPartition (fun xm =>
      originalSpatialSiteRoom_withDemand (R xm) T_unit (hTsmooth (own xm)) d₀ (hwide xm)) where
  labels := E₀c.labels
  width := E₀c.width
  gap := E₀c.gap
  positiveGap := E₀c.positiveGap
  buffer := E₀c.buffer
  gap_le := E₀c.gap_le
  covers := E₀c.covers
  part := E₀c.part
  subordinate := E₀c.subordinate
  sum := E₀c.sum
  charts := E₀c.charts
  prices := E₀c.prices
  amplitudeBase := E₀c.amplitudeBase
  squares := E₀c.squares

/-- `PhysicalBumps` is preserved verbatim by `reachedGaussianPartition_withDemand`. -/
theorem reachedGaussianPartition_withDemand_bumps {n : ℕ} {L M : Type*} {H : L → Type*} {S : Type} [Fintype L]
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
    (w : ℝ) (hB : E₀c.PhysicalBumps _ w) :
    (reachedGaussianPartition_withDemand R T_unit hTsmooth d₀ hwide E₀c).PhysicalBumps _ w :=
  hB

private theorem gaussian_mark_frequency_eq {n : ℕ} {L Hh M : Type*} {S : Type} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, E n) M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {i : L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {laws : Hh → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : Hh → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {a : ℝ} {xm : M}
    (R : OriginalSpatialSiteRoom (h := criticalDim n - n) site i tensor met laws bodies a xm)
    (part₀ : E n → ℝ) (regular : ContDiff ℝ ∞ part₀) (cc : HasCompactSupport part₀)
    (inside : tsupport part₀ ⊆ R.active) (order : ℕ)
    (j : Fin R.packet.count) (θ : R.packet.commonBody) (z : E n) (hz : z ∈ R.active) (d : ℝ) :
    (((R.gaussian part₀ regular cc inside order).menu j).mark θ (d, z)).frequency =
    (R.packet.original j).frequency
      (z, (R.packet.original j).offset z + R.packet.samplingRadius • (R.packet.key j θ).val) := by
  have hEq : ((R.gaussian part₀ regular cc inside order).menu j).mark θ (d, z) =
      R.packet.sheetPolynomial j 1
        (z, (R.packet.original j).offset z + R.packet.samplingRadius • (R.packet.key j θ).val) d := by
    change R.packet.sheetPolynomial j (R.ground.gate z) _ d = R.packet.sheetPolynomial j 1 _ d
    rw [(R.ground.plateau z (subset_closure hz)).eq_of_nhds]
  rw [hEq]
  dsimp only [MaterialHaarRoom.sheetPolynomial]
  rw [one_smul]

/-- Exact `chargedGridPhaseData` agreement between `E₀_coarse` (used in Joint LLL before `T_unit`)
and `E₀₂ := E₀_coarse.withDemand T_unit` (used in Stage 2) on the EXACT SAME Band-1 `packets₁`! -/
theorem chargedGridPhaseData_withDemand_eq {n : ℕ} {L M : Type*} {H₀ : L → Type*} {S : Type} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, E n) M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {own : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {a : ℝ}
    {laws₀ : ∀ i, H₀ i → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies₀ : ∀ i, H₀ i → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site (own xm) tensor met
      (nativeRadialLaws (laws₀ (own xm))) (nativeRadialBodies (bodies₀ (own xm))) a xm)
    (T_unit : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M))
    (hTsmooth : ∀ o : L, ContDiffOn ℝ ∞ (chartTensorField (site.chart o) T_unit.val) (site.chart o).target)
    (d₀ : {t : ℝ // 0 < t}) (hwide : ∀ xm : M, 256 * (d₀ : ℝ) < (R xm).radius)
    (E₀c : ReachedGaussianPartition
      (H := H₀) (law := fun i => nativeRadialLaws (laws₀ i)) (body := fun i => nativeRadialBodies (bodies₀ i))
      (fun xm => originalSpatialSiteRoom_shrinkRadius (R xm) (32 * (d₀ : ℝ)) (mul_pos (by norm_num) d₀.property)
        (by linarith only [hwide xm, d₀.property])))
    (order degree slots : ℕ) (step₁ : {t : ℝ // 0 < t}) (d₁ : ℝ)
    (arity : ∀ i : ↥E₀c.labels, Fin (R i.val).packet.count → ℕ)
    (layout : ∀ i, (R i.val).packet.arity = fun j => arity i j + 1)
    (packets₁ : ∀ i : ↥E₀c.labels,
      Fin (Fintype.card (E₀c.chargedGridIndex (fun xm =>
        originalSpatialSiteRoom_shrinkRadius (R xm) (32 * (d₀ : ℝ)) (mul_pos (by norm_num) d₀.property)
          (by linarith only [hwide xm, d₀.property])) i step₁)) →
      RadialFixedMomentPacket (arity i) degree slots) :
    let R_c := fun xm => originalSpatialSiteRoom_shrinkRadius (R xm) (32 * (d₀ : ℝ)) (mul_pos (by norm_num) d₀.property)
      (by linarith only [hwide xm, d₀.property])
    let R₂ := fun xm => originalSpatialSiteRoom_withDemand (R xm) T_unit (hTsmooth (own xm)) d₀ (hwide xm)
    let E₀₂ := reachedGaussianPartition_withDemand
      (H := H₀) (laws := fun i => nativeRadialLaws (laws₀ i)) (bodies := fun i => nativeRadialBodies (bodies₀ i))
      R T_unit hTsmooth d₀ hwide E₀c
    let atoms₁ := fun i l => E₀c.radialSiteMomentAtoms R_c order i (arity i) (layout i) (packets₁ i l)
    let atoms₂ := fun i l => E₀₂.radialSiteMomentAtoms R₂ order i (arity i) (layout i) (packets₁ i l)
    ∀ k, E₀₂.chargedGridPhaseData R₂ order step₁ d₁ atoms₂ k =
      E₀c.chargedGridPhaseData R_c order step₁ d₁ atoms₁ k := by
  classical
  intro R_c R₂ E₀₂ atoms₁ atoms₂ k
  dsimp only [ReachedGaussianPartition.chargedGridPhaseData, ReachedGaussianPartition.chargedGridPhaseAt]
  let layoutAll := Σ q : (Σ i : ↥E₀c.labels, Fin (Fintype.card (E₀c.chargedGridIndex R_c i step₁))),
    Fin 1 × Fin slots
  let node := (Fintype.equivFin layoutAll).symm k
  let i := node.1.1
  let l := node.1.2
  let pick := (Fintype.equivFin (E₀c.chargedGridIndex R_c i step₁)).symm l
  let center := physicalLatticeSite (step₁ : ℝ) pick.2.val
  have hInBall : center ∈ Metric.closedBall (R_c i.val).center (E₀c.width i.val) :=
    (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step₁ _).mp pick.2.property
  have hInActiveC : center ∈ (R_c i.val).active := ((E₀c.buffer i.val).2 hInBall).1
  have hInActive2 : center ∈ (R₂ i.val).active := hInActiveC
  refine Prod.ext rfl (Prod.ext rfl ?_)
  rw [gaussian_mark_frequency_eq (R₂ i.val) _ _ _ _ order pick.1 _ center hInActive2 d₁,
      gaussian_mark_frequency_eq (R_c i.val) _ _ _ _ order pick.1 _ center hInActiveC d₁]
  rfl

end RoomTransport

/-! ## Section 3: Sign-Free Stage-2 Intensity Floor (`scalar₂`) & Band-1 Closure -/

section Stage2Band1

private theorem stage2_signed_of_margin {n c : ℕ} (v : Fin c → E n) {r : ℝ} (hr : 0 < r)
    (hmargin : ∀ u : E n, ‖u‖ = 1 → ∃ j, r ≤ inner ℝ (v j) u) :
    ∀ u : E n, u ≠ 0 → ∃ j, 0 < inner ℝ (v j) u := by
  intro u hu
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hunit : ‖(‖u‖⁻¹ : ℝ) • u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  obtain ⟨j, hj⟩ := hmargin _ hunit
  refine ⟨j, ?_⟩
  have hpos : 0 < ‖u‖⁻¹ * inner ℝ (v j) u := by
    simpa only [real_inner_smul_right] using hr.trans_le hj
  by_contra! hle
  exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hn).le hle) hpos

private theorem exists_stage2_single_count_reserve (n c : ℕ) (hc : 0 < c)
    (M₀ γ : ℝ) (hM₀ : 0 ≤ M₀) (hγ : 0 < γ) :
    ∃ R_res : ℝ, 0 < R_res ∧
      ∀ (p : Fin c → E n), (∀ j, ‖p j‖ ≤ M₀ ^ 2) →
        (∀ u : E n, ‖u‖ = 1 → ∃ j, γ ≤ inner ℝ (p j) u) →
        ∀ (a : Fin c) (bound C : ℝ), 0 ≤ bound → R_res * (1 + bound) ≤ C →
          ∀ (vH : E n), ‖vH‖ ≤ M₀ * bound →
            (1 : ℝ) ≤ C * Real.exp (inner ℝ (p a) (matrixExponentialMomentInverse p 0)) +
              inner ℝ (p a) ((matrixExponentialHessian p 0).inverse vH) := by
  classical
  letI : Nonempty (Fin c) := ⟨⟨0, hc⟩⟩
  let W : Set (Fin c → E n) := {p | ∀ u : E n, u ≠ 0 → ∃ j, 0 < inner ℝ (p j) u}
  let K : Set (Fin c → E n) :=
    {p | (∀ j, ‖p j‖ ≤ M₀ ^ 2) ∧ ∀ u : E n, ‖u‖ = 1 → ∃ j, γ ≤ inner ℝ (p j) u}
  have hWopen : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    have hsign : ∀ u : E n, u ≠ 0 → ∃ j, 0 < inner ℝ u (p j) := fun u hu => by
      obtain ⟨j, hj⟩ := hp u hu
      exact ⟨j, by rwa [real_inner_comm]⟩
    obtain ⟨ε, r, hε, hr, hstab⟩ := finite_positive_span_stable p hsign
    filter_upwards [Metric.ball_mem_nhds p hε] with q hq
    have hdist : ‖q - p‖ < ε := by simpa only [dist_eq_norm] using hq
    have hclose (j : Fin c) : ‖q j - p j‖ ≤ ε := (norm_le_pi_norm (q - p) j).trans hdist.le
    exact stage2_signed_of_margin q hr fun u hu => by
      obtain ⟨j, hj⟩ := (hstab q hclose).1 u hu
      exact ⟨j, by rwa [real_inner_comm]⟩
  have hKcompact : IsCompact K := by
    let margins : Set (Fin c → E n) :=
      ⋂ u : {w : E n // ‖w‖ = 1}, ⋃ j : Fin c, {p : Fin c → E n | γ ≤ inner ℝ (p j) u.1}
    have hclosed : IsClosed margins :=
      isClosed_iInter fun u => isClosed_iUnion_of_finite fun j =>
        isClosed_le continuous_const ((continuous_apply j).inner continuous_const)
    have hEq : K = Metric.closedBall (0 : Fin c → E n) (M₀ ^ 2) ∩ margins := by
      ext p
      simp only [K, margins, Set.mem_setOf_eq, Set.mem_inter_iff, Metric.mem_closedBall,
        dist_zero_right, pi_norm_le_iff_of_nonneg (sq_nonneg M₀), Set.mem_iInter, Set.mem_iUnion,
        Subtype.forall]
    rw [hEq]
    exact (isCompact_closedBall _ _).inter_right hclosed
  have hKsub : K ⊆ W := fun p hp => stage2_signed_of_margin p hγ hp.2
  have hInvMomCont : ContinuousOn (fun p : Fin c → E n => matrixExponentialMomentInverse p 0) W :=
    (matrixExponentialMomentInverse_contDiffOn W hWopen id (fun _ => (0 : E n))
      (fun j => (ContinuousLinearMap.proj (R := ℝ) j).contDiff.contDiffOn) contDiffOn_const
      (fun p hp => hp)).continuousOn
  have hGramSmooth : ContDiffOn ℝ ∞ (fun p : Fin c → E n => matrixExponentialHessian p 0) W := by
    have hterm (j : Fin c) : ContDiffOn ℝ ∞
        (fun p : Fin c → E n => InnerProductSpace.rankOne ℝ (p j) (p j)) W := by
      have hpj : ContDiffOn ℝ ∞ (fun p : Fin c → E n => p j) W :=
        (ContinuousLinearMap.proj (R := ℝ) j).contDiff.contDiffOn
      have hdual := (innerSL ℝ).contDiff.comp_contDiffOn hpj
      have hrow := ((ContinuousLinearMap.smulRightL ℝ (E n) (E n)).contDiff.comp_contDiffOn hdual).clm_apply hpj
      exact hrow.congr fun p _ => ContinuousLinearMap.ext fun _ => rfl
    exact (ContDiffOn.sum (s := Finset.univ) (fun j _ => hterm j)).congr fun p _ => by
      simp only [matrixExponentialHessian, inner_zero_right, Real.exp_zero, one_smul]
  have hInvHessCont : ContinuousOn (fun p : Fin c → E n => (matrixExponentialHessian p 0).inverse) W := by
    intro p hp
    have hreg := hGramSmooth.contDiffAt (hWopen.mem_nhds hp)
    have hinv := (matrixExponentialHessian_isInvertible p hp 0).contDiffAt_map_inverse (n := ∞)
    exact (hinv.comp p hreg).continuousAt.continuousWithinAt
  have hQ_ex (a : Fin c) : ∃ Q : ℝ, 0 ≤ Q ∧ ∀ p ∈ K,
      (Real.exp (inner ℝ (p a) (matrixExponentialMomentInverse p 0)))⁻¹ ≤ Q := by
    have hcont : ContinuousOn (fun p : Fin c → E n =>
        (Real.exp (inner ℝ (p a) (matrixExponentialMomentInverse p 0)))⁻¹) K :=
      ((((continuous_apply a).continuousOn.inner hInvMomCont).exp).inv₀
        (fun p _ => (Real.exp_pos _).ne')).mono hKsub
    obtain ⟨B, hB⟩ := hKcompact.exists_bound_of_continuousOn hcont
    refine ⟨max 0 B, le_max_left _ _, fun p hp => ?_⟩
    have hb := hB p hp
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.exp_pos _))] at hb
    exact hb.trans (le_max_right _ _)
  choose Q hQnn hQbound using hQ_ex
  have hH_ex : ∃ Hmax : ℝ, 0 ≤ Hmax ∧ ∀ p ∈ K, ‖(matrixExponentialHessian p 0).inverse‖ ≤ Hmax := by
    obtain ⟨B, hB⟩ := hKcompact.exists_bound_of_continuousOn (hInvHessCont.mono hKsub)
    exact ⟨max 0 B, le_max_left _ _, fun p hp => (hB p hp).trans (le_max_right _ _)⟩
  obtain ⟨Hmax, hHnn, hHbound⟩ := hH_ex
  let Qmax : ℝ := ∑ a : Fin c, Q a
  have hQmaxNN : 0 ≤ Qmax := Finset.sum_nonneg fun a _ => hQnn a
  let R_res : ℝ := (1 + Qmax) * (1 + M₀ ^ 2 * Hmax * M₀)
  have hRpos : 0 < R_res := by dsimp only [R_res]; positivity
  refine ⟨R_res, hRpos, fun p hpN hpM a bound C hbound hC vH hvH => ?_⟩
  have hpK : p ∈ K := ⟨hpN, hpM⟩
  have hwPos : 0 < Real.exp (inner ℝ (p a) (matrixExponentialMomentInverse p 0)) := Real.exp_pos _
  have hQa : Q a ≤ Qmax := Finset.single_le_sum (fun b _ => hQnn b) (Finset.mem_univ a)
  have hInvLe : (Real.exp (inner ℝ (p a) (matrixExponentialMomentInverse p 0)))⁻¹ ≤ Qmax :=
    (hQbound a p hpK).trans hQa
  have hOneLe : 1 ≤ (1 + Qmax) * Real.exp (inner ℝ (p a) (matrixExponentialMomentInverse p 0)) := by
    have h1 : 1 ≤ Qmax * Real.exp (inner ℝ (p a) (matrixExponentialMomentInverse p 0)) := by
      calc (1 : ℝ) = (Real.exp (inner ℝ (p a) (matrixExponentialMomentInverse p 0)))⁻¹ *
            Real.exp (inner ℝ (p a) (matrixExponentialMomentInverse p 0)) := (inv_mul_cancel₀ hwPos.ne').symm
        _ ≤ Qmax * Real.exp (inner ℝ (p a) (matrixExponentialMomentInverse p 0)) :=
            mul_le_mul_of_nonneg_right hInvLe hwPos.le
    nlinarith only [h1, hwPos]
  have hPaid : (1 + M₀ ^ 2 * Hmax * M₀) * (1 + bound) ≤
      C * Real.exp (inner ℝ (p a) (matrixExponentialMomentInverse p 0)) := by
    calc (1 + M₀ ^ 2 * Hmax * M₀) * (1 + bound)
        = (1 + M₀ ^ 2 * Hmax * M₀) * (1 + bound) * 1 := (mul_one _).symm
      _ ≤ (1 + M₀ ^ 2 * Hmax * M₀) * (1 + bound) *
            ((1 + Qmax) * Real.exp (inner ℝ (p a) (matrixExponentialMomentInverse p 0))) :=
          mul_le_mul_of_nonneg_left hOneLe (by positivity)
      _ = R_res * (1 + bound) * Real.exp (inner ℝ (p a) (matrixExponentialMomentInverse p 0)) := by
          dsimp only [R_res]; ring
      _ ≤ C * Real.exp (inner ℝ (p a) (matrixExponentialMomentInverse p 0)) :=
          mul_le_mul_of_nonneg_right hC hwPos.le
  have hResp : |inner ℝ (p a) ((matrixExponentialHessian p 0).inverse vH)| ≤
      M₀ ^ 2 * Hmax * M₀ * bound := by
    calc |inner ℝ (p a) ((matrixExponentialHessian p 0).inverse vH)|
        ≤ ‖p a‖ * ‖(matrixExponentialHessian p 0).inverse vH‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖p a‖ * (‖(matrixExponentialHessian p 0).inverse‖ * ‖vH‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ M₀ ^ 2 * (Hmax * (M₀ * bound)) :=
          mul_le_mul (hpN a) (mul_le_mul (hHbound p hpK) hvH (norm_nonneg _) hHnn)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (sq_nonneg M₀)
      _ = M₀ ^ 2 * Hmax * M₀ * bound := by ring
  have hMargin : 1 + M₀ ^ 2 * Hmax * M₀ * bound ≤ (1 + M₀ ^ 2 * Hmax * M₀) * (1 + bound) := by
    nlinarith only [hbound, show 0 ≤ M₀ ^ 2 * Hmax * M₀ by positivity]
  linarith only [hPaid, hMargin, hResp,
    neg_abs_le (inner ℝ (p a) ((matrixExponentialHessian p 0).inverse vH))]

/-- Pure pre-state positive reserve constant covering every room sheet count `1 ≤ c ≤ sheets`,
depending strictly on `(n, sheets, M₀, γ)`. -/
def stage2UniformReserve (n sheets : ℕ) (M₀ γ : ℝ) (hM₀ : 0 ≤ M₀) (hγ : 0 < γ) : ℝ :=
  1 + ∑ c : Fin sheets,
    (exists_stage2_single_count_reserve n (c.val + 1) (Nat.succ_pos c.val) M₀ γ hM₀ hγ).choose

theorem stage2UniformReserve_pos (n sheets : ℕ) (M₀ γ : ℝ) (hM₀ : 0 ≤ M₀) (hγ : 0 < γ) :
    0 < stage2UniformReserve n sheets M₀ γ hM₀ hγ := by
  unfold stage2UniformReserve
  have hsum : 0 ≤ ∑ c : Fin sheets,
      (exists_stage2_single_count_reserve n (c.val + 1) (Nat.succ_pos c.val) M₀ γ hM₀ hγ).choose :=
    Finset.sum_nonneg fun c _ =>
      (exists_stage2_single_count_reserve n (c.val + 1) (Nat.succ_pos c.val) M₀ γ hM₀ hγ).choose_spec.1.le
  linarith

/-- **Sign-Free Stage-2 Zeroth Intensity Floor**:
For **ANY** smooth symmetric tensor `T_unit` with `‖chartTensorField (site.chart o) T_unit.val z‖ ≤ 1`
on `site.obs o` (**no positivity assumption on `T_unit`!**), choosing
`scalar₂ := stage2UniformReserve n sheets M₀ γ hM₀ hγ * (1 + ‖integerFeedbackStressRead tensor‖)`
guarantees `1 ≤ (E₀₂.sharedTargets R₂ order scalar₂ 0).intensities ...` everywhere! -/
theorem stage2_zero_intensity_floor {n : ℕ} {L M : Type*} {H : L → Type*} {S : Type} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, E n) M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site₂ : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {own : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {laws : ∀ i, H i → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : ∀ i, H i → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {r : ℝ}
    {R₂ : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site₂ (own xm) tensor met
      (laws (own xm)) (bodies (own xm)) r xm}
    (E₀₂ : ReachedGaussianPartition R₂)
    (order sheets : ℕ) (M₀ γ : ℝ) (hM₀ : 0 ≤ M₀) (hγ : 0 < γ)
    (m₀ : ↥E₀₂.labels → ℕ) (slots : ∀ i, Fin (m₀ i) ≃ Fin (R₂ i.val).packet.count)
    (hsize : ∀ i, m₀ i ≤ sheets)
    (hobs : ∀ i : ↥E₀₂.labels, (E₀₂.equation R₂ i).domain ⊆ site₂.obs (own i.val))
    (hnorm : ∀ i : ↥E₀₂.labels, ∀ z ∈ (E₀₂.equation R₂ i).domain,
      ‖(R₂ i.val).packet.templateRaw (slots i) z‖ ≤ M₀)
    (hmargin : ∀ i : ↥E₀₂.labels, ∀ z ∈ (E₀₂.equation R₂ i).domain, ∀ a : Fin (m₀ i),
      ∀ u : E n, ‖u‖ = 1 →
        let p := (R₂ i.val).packet.templateRaw (slots i) z a
        ∃ q, γ ≤ inner ℝ (p.2.1 (p.1 q)) u)
    (hUnit : ∀ o : L, ∀ z ∈ site₂.obs o, ‖chartTensorField (site₂.chart o) site₂.demand.val z‖ ≤ 1) :
    let scalar₂ := stage2UniformReserve n sheets M₀ γ hM₀ hγ *
      (1 + ‖integerFeedbackStressRead tensor‖)
    let G₂ := E₀₂.gaussian R₂ order
    ∀ (i : ↥E₀₂.labels) (a : Fin (R₂ i.val).packet.count) (z : (E₀₂.equation R₂ i).domain),
      (1 : ℝ) ≤ (E₀₂.sharedTargets R₂ order scalar₂ 0).intensities R₂ E₀₂ 0 scalar₂ i z
        ((G₂ i).labels z a).1 ((G₂ i).labels z a).2 := by
  classical
  intro scalar₂ G₂ i a z
  have hcntPos : 0 < m₀ i := by
    have hcard := Fintype.card_congr (slots i)
    rw [Fintype.card_fin, Fintype.card_fin] at hcard
    rw [hcard]
    exact (R₂ i.val).packet.positiveCount
  have hcsLt : m₀ i - 1 < sheets := by have := hsize i; omega
  let cIdx : Fin sheets := ⟨m₀ i - 1, hcsLt⟩
  have hcEq : cIdx.val + 1 = m₀ i := by dsimp only [cIdx]; omega
  let part := materialChartPart (site₂.chart (own i.val)) (E₀₂.part i)
  let Nd := (R₂ i.val).dividedEquation part (E₀₂.charts i).1 (E₀₂.charts i).2.1 (E₀₂.charts i).2.2.1
  let Ad := (R₂ i.val).dividedCover part (E₀₂.charts i).1 (E₀₂.charts i).2.1 (E₀₂.charts i).2.2.1
  let Gd := (R₂ i.val).dividedGaussian part (E₀₂.charts i).1 (E₀₂.charts i).2.1 (E₀₂.charts i).2.2.1 order
  let readings := (R₂ i.val).divided_template_readings part (E₀₂.charts i).1 (E₀₂.charts i).2.1
    (E₀₂.charts i).2.2.1 (slots i) order
  let a₀ : Fin (m₀ i) := (slots i).symm a
  have ha₀ : slots i a₀ = a := (slots i).apply_symm_apply a
  let H : StrongDual ℝ S := (E₀₂.equation R₂ i).readGlobalMeanTensor site₂.demand z.val
  have hReadEq : (E₀₂.sharedTargets R₂ order scalar₂ 0).intensities R₂ E₀₂ 0 scalar₂ i z
      ((G₂ i).labels z a).1 ((G₂ i).labels z a).2 =
      (Ad z).selected 0 scalar₂ H (Gd.labels z (slots i a₀)).1 (Gd.labels z (slots i a₀)).2 := by
    have hzero := E₀₂.sharedTargets_zero R₂ order scalar₂
    have htab := ((R₂ i.val).divided_table_reads part (E₀₂.charts i).1 (E₀₂.charts i).2.1
      (E₀₂.charts i).2.2.1 order scalar₂).1 z 0 H
    change (E₀₂.cover R₂ i z).selected 0 scalar₂
      ((E₀₂.equation R₂ i).readGlobalMeanTensor (E₀₂.sharedTargets R₂ order scalar₂ 0).tensorField z.val)
      ((G₂ i).labels z a).1 ((G₂ i).labels z a).2 = _
    rw [hzero, ha₀]
    exact htab.symm
  rw [hReadEq]
  let Q := (Ad z).menu (Gd.labels z (slots i a₀)).1
  let raw := (R₂ i.val).packet.templateRaw (slots i) z.val a₀
  let p : Fin (m₀ i) → E n := fun j => raw.2.1 (raw.1 j)
  have hQeq : (Ad z).selected 0 scalar₂ H (Gd.labels z (slots i a₀)).1 (Gd.labels z (slots i a₀)).2 =
      scalar₂ * Real.exp (inner ℝ (p a₀) (matrixExponentialMomentInverse p 0)) +
        inner ℝ (p a₀) ((matrixExponentialHessian p 0).inverse (raw.2.1 H)) := by
    have hcol : ∀ j : Fin (m₀ i),
        readings.coordinate z (Nd.projectMean z.val z.property (Q.column (readings.enumeration z a₀ j))) = p j := by
      intro j
      rw [← readings.column z a₀ j, ← readings.read z a₀]
    have hformula := Q.intensity_eq_in_coordinates ((Ad z).signed (Gd.labels z (slots i a₀)).1)
      (readings.enumeration z a₀) (readings.coordinate z)
      (scalar₂ * ((Ad z).guard (Gd.labels z (slots i a₀)).1) ^ 2)
      ((Ad z).mask (Gd.labels z (slots i a₀)).1) H a₀
    have hguard : (Ad z).guard (Gd.labels z (slots i a₀)).1 = 1 := (readings.guard z a₀).symm
    have hmask : (Ad z).mask (Gd.labels z (slots i a₀)).1 = 1 := (readings.mask z a₀).symm
    have hlbl : readings.enumeration z a₀ a₀ = (Gd.labels z (slots i a₀)).2 := readings.label z a₀
    have hreadH : readings.coordinate z (Nd.projectMean z.val z.property H) = raw.2.1 H :=
      (readings.read z a₀ H).symm
    have hfun : (fun j => readings.coordinate z
        (Nd.projectMean z.val z.property (Q.column (readings.enumeration z a₀ j)))) = p :=
      funext hcol
    change Q.intensity (if (0 : ℕ) = 0 then scalar₂ * ((Ad z).guard (Gd.labels z (slots i a₀)).1) ^ 2 else 0)
      ((Ad z).mask (Gd.labels z (slots i a₀)).1) H (Gd.labels z (slots i a₀)).2 = _
    rw [if_pos rfl, ← hlbl, hformula, hfun, hguard, hmask, hreadH]
    ring
  rw [hQeq]
  have hRawN : ‖raw‖ ≤ M₀ := (norm_le_pi_norm ((R₂ i.val).packet.templateRaw (slots i) z.val) a₀).trans
    (hnorm i z.val z.property)
  have hOpN : ‖raw.2.1‖ ≤ M₀ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hRawN)
  have hColN (j : Fin (m₀ i)) : ‖raw.1 j‖ ≤ M₀ :=
    (norm_le_pi_norm raw.1 j).trans ((le_max_left _ _).trans hRawN)
  have hpNorm (j : Fin (m₀ i)) : ‖p j‖ ≤ M₀ ^ 2 := by
    calc ‖raw.2.1 (raw.1 j)‖ ≤ ‖raw.2.1‖ * ‖raw.1 j‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ M₀ * M₀ := mul_le_mul hOpN (hColN j) (norm_nonneg _) hM₀
      _ = M₀ ^ 2 := (sq M₀).symm
  have hHNorm : ‖H‖ ≤ ‖integerFeedbackStressRead tensor‖ := by
    have hread := (E₀₂.equation R₂ i).readGlobalMeanTensor_eq_fixedStressRead site₂.demand z.val
    have hstr : (E₀₂.equation R₂ i).stress = tensor := (R₂ i.val).tensor_eq
    change ‖(E₀₂.equation R₂ i).readGlobalMeanTensor site₂.demand z.val‖ ≤ _
    rw [hread, hstr]
    calc ‖integerFeedbackStressRead tensor (chartTensorField (site₂.chart (own i.val)) site₂.demand.val z.val)‖
        ≤ ‖integerFeedbackStressRead tensor‖ *
            ‖chartTensorField (site₂.chart (own i.val)) site₂.demand.val z.val‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖integerFeedbackStressRead tensor‖ * 1 :=
          mul_le_mul_of_nonneg_left (hUnit (own i.val) z.val (hobs i z.property)) (norm_nonneg _)
      _ = ‖integerFeedbackStressRead tensor‖ := mul_one _
  have hvHNorm : ‖raw.2.1 H‖ ≤ M₀ * ‖integerFeedbackStressRead tensor‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hOpN hHNorm (norm_nonneg _) hM₀)
  have hResLe : (exists_stage2_single_count_reserve n (cIdx.val + 1) (Nat.succ_pos cIdx.val)
      M₀ γ hM₀ hγ).choose ≤ stage2UniformReserve n sheets M₀ γ hM₀ hγ := by
    have hle := Finset.single_le_sum
      (f := fun c : Fin sheets =>
        (exists_stage2_single_count_reserve n (c.val + 1) (Nat.succ_pos c.val) M₀ γ hM₀ hγ).choose)
      (fun c _ => (exists_stage2_single_count_reserve n (c.val + 1) (Nat.succ_pos c.val) M₀ γ hM₀ hγ).choose_spec.1.le)
      (Finset.mem_univ cIdx)
    unfold stage2UniformReserve
    linarith
  have hSpec := (exists_stage2_single_count_reserve n (cIdx.val + 1) (Nat.succ_pos cIdx.val)
    M₀ γ hM₀ hγ).choose_spec.2
  have hCge : (exists_stage2_single_count_reserve n (cIdx.val + 1) (Nat.succ_pos cIdx.val)
      M₀ γ hM₀ hγ).choose * (1 + ‖integerFeedbackStressRead tensor‖) ≤ scalar₂ :=
    mul_le_mul_of_nonneg_right hResLe (by positivity)
  -- Reindex `p : Fin (m₀ i) → E n` along `hcEq : cIdx.val + 1 = m₀ i`.
  let eFin : Fin (cIdx.val + 1) ≃ Fin (m₀ i) := finCongr hcEq
  let p' : Fin (cIdx.val + 1) → E n := p ∘ eFin
  have hp'N : ∀ j, ‖p' j‖ ≤ M₀ ^ 2 := fun j => hpNorm (eFin j)
  have hp'M : ∀ u : E n, ‖u‖ = 1 → ∃ j, γ ≤ inner ℝ (p' j) u := fun u hu => by
    obtain ⟨j, hj⟩ := hmargin i z.val z.property a₀ u hu
    exact ⟨eFin.symm j, by simpa only [p', Function.comp_apply, Equiv.apply_symm_apply] using hj⟩
  have hApply := hSpec p' hp'N hp'M (eFin.symm a₀) ‖integerFeedbackStressRead tensor‖ scalar₂
    (norm_nonneg _) hCge (raw.2.1 H) hvHNorm
  have hSame :
      scalar₂ * Real.exp (inner ℝ (p' (eFin.symm a₀)) (matrixExponentialMomentInverse p' 0)) +
        inner ℝ (p' (eFin.symm a₀)) ((matrixExponentialHessian p' 0).inverse (raw.2.1 H)) =
      scalar₂ * Real.exp (inner ℝ (p a₀) (matrixExponentialMomentInverse p 0)) +
        inner ℝ (p a₀) ((matrixExponentialHessian p 0).inverse (raw.2.1 H)) := by
    have hAux : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (f : Fin k₂ → E n) (b : Fin k₂),
        let ef := finCongr hk
        scalar₂ * Real.exp (inner ℝ ((f ∘ ef) (ef.symm b)) (matrixExponentialMomentInverse (f ∘ ef) 0)) +
          inner ℝ ((f ∘ ef) (ef.symm b)) ((matrixExponentialHessian (f ∘ ef) 0).inverse (raw.2.1 H)) =
        scalar₂ * Real.exp (inner ℝ (f b) (matrixExponentialMomentInverse f 0)) +
          inner ℝ (f b) ((matrixExponentialHessian f 0).inverse (raw.2.1 H)) := by
      rintro k₁ k₂ rfl f b
      rfl
    exact hAux _ _ hcEq p a₀
  rwa [← hSame]

/-- **Stage-2 Coarse `sharedTargets` Jets & Band-1 Intensity Floor**:
Given `ForcingJet J₂ d₀ (site₂.chart o).target (site₂.obs o) (chartTensorField ... T_unit) 1`,
calls `E₀₂.paid_shared_source_jets` at `(w := d₀, v := d₀)` and proves the Band-1 (`d₁ = √(site.δ)`)
intensity floor `1/2 ≤ ∑ k : Fin (p₂ + 1), d₁^k * intensities₂ k` whenever
`site.amplitude ^ par.β * (1 + ∑ s : Fin p₂, |(fees₂ (s.val + 1)).2|) ≤ 1 / 2`! -/
theorem stage2_band1_density_floor_and_jets {n : ℕ} {L M : Type*} {H : L → Type*} {S : Type} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, E n) M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site₂ : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {own : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {laws : ∀ i, H i → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : ∀ i, H i → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {r : ℝ}
    {R₂ : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site₂ (own xm) tensor met
      (laws (own xm)) (bodies (own xm)) r xm}
    (E₀₂ : ReachedGaussianPartition R₂)
    (stage order p₂ J₂ sheets : ℕ) (hp₂ : p₂ ≤ J₂)
    (par : PhysicalFeedbackParameters n stage)
    (hsiteExp : site₂.exponent = blockExponent stage + 2 * par.β)
    (d₀ : {t : ℝ // 0 < t}) (hd₀Eq : (d₀ : ℝ) = Real.sqrt (site₂.amplitude ^ blockExponent stage))
    (hd₀One : (d₀ : ℝ) ≤ 1)
    (bumps : E₀₂.PhysicalBumps R₂ d₀) (siteSmall : (site₂.scale : ℝ) ≤ 1)
    (rate value mass joint M₀ γ slow : ℝ)
    (positive : 0 < rate) (mpos : 1 ≤ mass) (hM₀ : 0 ≤ M₀) (hγ : 0 < γ) (oneSlow : 1 ≤ slow)
    (m₀ : ↥E₀₂.labels → ℕ) (slots : ∀ i, Fin (m₀ i) ≃ Fin (R₂ i.val).packet.count)
    (hsize : ∀ i, m₀ i ≤ sheets)
    (hcut : ∀ i : ↥E₀₂.labels, (R₂ i.val).ground.cut = physicalGroundCutoff n)
    (hdamping : ∀ i : ↥E₀₂.labels, (R₂ i.val).packet.PolynomialGaussianBounds r rate value)
    (hangular : ∀ i : ↥E₀₂.labels, (E₀₂.gaussian R₂ order i).law₀.real Set.univ ≤ mass)
    (hdensity : ∀ (i : ↥E₀₂.labels) a, ((R₂ i.val).packet.density a : ℝ) ≤ mass)
    (hobs : ∀ i : ↥E₀₂.labels, (E₀₂.equation R₂ i).domain ⊆ site₂.obs (own i.val))
    (hnorm : ∀ i : ↥E₀₂.labels, ∀ z ∈ (E₀₂.equation R₂ i).domain,
      ‖(R₂ i.val).packet.templateRaw (slots i) z‖ ≤ M₀)
    (hmargin : ∀ i : ↥E₀₂.labels, ∀ z ∈ (E₀₂.equation R₂ i).domain, ∀ a : Fin (m₀ i),
      ∀ u : E n, ‖u‖ = 1 →
        let p := (R₂ i.val).packet.templateRaw (slots i) z a
        ∃ q, γ ≤ inner ℝ (p.2.1 (p.1 q)) u)
    (hraw : ∀ i : ↥E₀₂.labels,
      WeightedJetBound J₂ d₀ (E₀₂.equation R₂ i).domain ((R₂ i.val).packet.templateRaw (slots i)) slow)
    (hgauss : ∀ (i : ↥E₀₂.labels) K, K ⊆ (R₂ i.val).packet.window →
      (R₂ i.val).packet.JointCoefficientPrice J₂ d₀ K joint)
    (hDemandJet : ∀ o : L, ForcingJet J₂ d₀ (site₂.chart o).target (site₂.obs o)
      (chartTensorField (site₂.chart o) site₂.demand.val) 1) :
    let scalar₂ := stage2UniformReserve n sheets M₀ γ hM₀ hγ *
      (1 + ‖integerFeedbackStressRead tensor‖)
    let fees₂ := physicalSolvedSourcePrices site₂.atlas ⟨site₂.window, site₂.closed, site₂.inside⟩
      tensor J₂ sheets (‖integerFeedbackStressRead tensor‖ * 1) mass joint rate value M₀ γ slow
      scalar₂ positive hγ
    let tail₂ : ℝ := 1 + ∑ s : Fin p₂, |(fees₂ (s.val + 1)).2|
    let target₂ := E₀₂.sharedTargets R₂ order scalar₂
    let G₂ := E₀₂.gaussian R₂ order
    (∀ k ≤ J₂, ∀ i : ↥E₀₂.labels,
      WeightedJetBound (J₂ - k) d₀ (E₀₂.equation R₂ i).domain
        (fun z => (d₀ : ℝ) ^ k • (target₂ k).chartRead i z) (fees₂ k).1 ∧
      ∀ a, WeightedJetBound (J₂ - k) d₀ (E₀₂.equation R₂ i).domain
        (fun z => (d₀ : ℝ) ^ k • (target₂ k).densityRead R₂ E₀₂ order k scalar₂ i a z)
        (fees₂ k).2) ∧
    (site₂.amplitude ^ par.β * tail₂ ≤ 1 / 2 →
      ∀ (i : ↥E₀₂.labels) a (z : (E₀₂.equation R₂ i).domain),
        (1 / 2 : ℝ) ≤ ∑ k : Fin (p₂ + 1), (Real.sqrt site₂.δ) ^ k.val *
          (target₂ k.val).intensities R₂ E₀₂ k.val scalar₂ i z
            ((G₂ i).labels z a).1 ((G₂ i).labels z a).2) := by
  classical
  intro scalar₂ fees₂ tail₂ target₂ G₂
  have hfirst := E₀₂.initial_from_physical_demand R₂ order J₂ scalar₂ d₀ 1 hobs hDemandJet
  have hpaid := E₀₂.paid_shared_source_jets R₂ order J₂ scalar₂
    (‖integerFeedbackStressRead tensor‖ * 1) d₀ d₀ le_rfl hd₀One bumps siteSmall sheets
    rate value mass joint M₀ γ slow positive mpos hγ oneSlow m₀ slots hsize hcut hdamping
    hangular hdensity hnorm hmargin hraw hgauss hfirst
  refine ⟨hpaid, ?_⟩
  intro hTail i a z
  have hUnit : ∀ o : L, ∀ y ∈ site₂.obs o,
      ‖chartTensorField (site₂.chart o) site₂.demand.val y‖ ≤ 1 := fun o y hy => by
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using
      (hDemandJet o).2.2.2 0 (Nat.zero_le _) y hy
  have hFloor0 : (1 : ℝ) ≤ (target₂ 0).intensities R₂ E₀₂ 0 scalar₂ i z
      ((G₂ i).labels z a).1 ((G₂ i).labels z a).2 :=
    stage2_zero_intensity_floor E₀₂ order sheets M₀ γ hM₀ hγ m₀ slots hsize hobs hnorm hmargin hUnit i a z
  let d₁ : ℝ := Real.sqrt site₂.δ
  have hd₁NN : 0 ≤ d₁ := Real.sqrt_nonneg _
  have hRatioEq : d₁ / (d₀ : ℝ) = site₂.amplitude ^ par.β := by
    dsimp only [d₁]
    rw [hd₀Eq]
    have hδeq : site₂.δ = site₂.amplitude ^ blockExponent stage * (site₂.amplitude ^ par.β) ^ 2 := by
      change site₂.amplitude ^ site₂.exponent = _
      rw [hsiteExp, Real.rpow_add site₂.positive, Real.rpow_mul site₂.positive.le,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring_nf
    rw [hδeq, Real.sqrt_mul (Real.rpow_nonneg site₂.positive.le _),
      Real.sqrt_sq (Real.rpow_nonneg site₂.positive.le _)]
    have hd₀Pos : 0 < Real.sqrt (site₂.amplitude ^ blockExponent stage) :=
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site₂.positive _)
    field_simp [hd₀Pos.ne']
  have hRatioNN : 0 ≤ d₁ / (d₀ : ℝ) := by
    rw [hRatioEq]; exact Real.rpow_nonneg site₂.positive.le _
  have hRatioLe1 : d₁ / (d₀ : ℝ) ≤ 1 := by
    rw [hRatioEq]; exact Real.rpow_le_one site₂.positive.le site₂.small par.beta_pos.le
  let q := fun k : ℕ => (target₂ k).intensities R₂ E₀₂ k scalar₂ i z
    ((G₂ i).labels z a).1 ((G₂ i).labels z a).2
  have hTerm (s : Fin p₂) : |d₁ ^ (s.val + 1) * q (s.val + 1)| ≤
      site₂.amplitude ^ par.β * |(fees₂ (s.val + 1)).2| := by
    have hle : s.val + 1 ≤ J₂ := (Nat.succ_le_of_lt s.isLt).trans hp₂
    have hval := ((target₂ (s.val + 1)).densityRead_spec R₂ E₀₂ order (s.val + 1) scalar₂ i a).2 z
    have hnormK : (d₀ : ℝ) ^ (s.val + 1) * |q (s.val + 1)| ≤ (fees₂ (s.val + 1)).2 := by
      simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero, smul_eq_mul, Real.norm_eq_abs,
        abs_mul, abs_of_nonneg (pow_nonneg d₀.property.le _), hval, q] using
        ((hpaid (s.val + 1) hle i).2 a).2 0 (Nat.zero_le _) z.val z.property
    have hpow : (d₁ / (d₀ : ℝ)) ^ (s.val + 1) ≤ site₂.amplitude ^ par.β := by
      rw [pow_succ, ← hRatioEq]
      exact mul_le_of_le_one_left hRatioNN (pow_le_one₀ hRatioNN hRatioLe1)
    calc |d₁ ^ (s.val + 1) * q (s.val + 1)|
        = (d₁ / (d₀ : ℝ)) ^ (s.val + 1) * ((d₀ : ℝ) ^ (s.val + 1) * |q (s.val + 1)|) := by
          rw [abs_mul, abs_of_nonneg (pow_nonneg hd₁NN _), div_pow]
          field_simp [pow_ne_zero _ d₀.property.ne']
      _ ≤ site₂.amplitude ^ par.β * |(fees₂ (s.val + 1)).2| :=
          mul_le_mul hpow (hnormK.trans (le_abs_self _)) (by positivity)
            (Real.rpow_nonneg site₂.positive.le _)
  have hSumLe : |∑ s : Fin p₂, d₁ ^ (s.val + 1) * q (s.val + 1)| ≤ 1 / 2 := by
    rw [← Real.norm_eq_abs]
    calc ‖∑ s : Fin p₂, d₁ ^ (s.val + 1) * q (s.val + 1)‖
        ≤ ∑ s : Fin p₂, ‖d₁ ^ (s.val + 1) * q (s.val + 1)‖ := norm_sum_le _ _
      _ ≤ ∑ s : Fin p₂, site₂.amplitude ^ par.β * |(fees₂ (s.val + 1)).2| :=
          Finset.sum_le_sum fun s _ => by simpa only [Real.norm_eq_abs] using hTerm s
      _ = site₂.amplitude ^ par.β * ∑ s : Fin p₂, |(fees₂ (s.val + 1)).2| := (Finset.mul_sum ..).symm
      _ ≤ site₂.amplitude ^ par.β * tail₂ :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
            (Real.rpow_nonneg site₂.positive.le _)
      _ ≤ 1 / 2 := hTail
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ]
  change (1 / 2 : ℝ) ≤ q 0 + ∑ s : Fin p₂, d₁ ^ (s.val + 1) * q (s.val + 1)
  linarith only [(abs_le.mp hSumLe).1, hFloor0]

end Stage2Band1

end CriticalEmbedding.Feedback.Neon2TwoBandStage2Bridge
