import CriticalEmbedding.Coefficients.NativeMeasuredNormalCalibration
import CriticalEmbedding.Coefficients.NativeElectionRadialCharges
import CriticalEmbedding.Coefficients.NativePolarOperatorPrice
import CriticalEmbedding.Coefficients.NativeActiveMaterialPartition
import CriticalEmbedding.Convergence.PhysicalPricedQuarticChain
import CriticalEmbedding.Convergence.PhysicalCarrierObservationWindows
import CriticalEmbedding.Convergence.PhysicalSpatialQuarticAssembly
import CriticalEmbedding.Convergence.PhysicalNormalMeanJets
import GlobalEmbedding.Paper.FinitePositiveSpanStability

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

end CriticalEmbedding.Feedback.Neon2TwoBandStage2Bridge
