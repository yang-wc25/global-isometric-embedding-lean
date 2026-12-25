import CriticalEmbedding.Feedback.Neon2MainSlotConditioning
import CriticalEmbedding.Feedback.Neon2MainDrivenStages
import CriticalEmbedding.Feedback.Neon2TwoPartitionTemplateData
import CriticalEmbedding.Coefficients.NativeMeasuredRadialTraceData
import CriticalEmbedding.Coefficients.NativeMeasuredAnchoredReadings
import CriticalEmbedding.Coefficients.NativeMeasuredHaarAddressFields

/-!
# Radial-Room Trace to `SlotInverseConditioning` & `KeySlotConditioningWitness` Bridge (`Neon2MainSlotConditioningTrace`)

Closes the final slot-conditioning trace seam connecting:
- `OriginalTerminalTemplates` (`cbk` at full radius `r`, `book = twoPartitionHalfRadius cbk hr` at `r / 2`),
- `OriginalRadialRoomTrace (δ₁ := δ₁) bank R true` (with `HaarMenu.WindowReceipt` and `RegisteredRawWindow`),
- W2's Joint-LLL `Endpoint.SpectralSeparated (R.packet.fieldRatio j_r c θ_r) (h ^ par.η)`,
- `Neon2SlotConditioningAlgebra.cell_halfRadius_conditioning_bounds`,
- `Neon2MainSlotConditioning` (`scaleMaterialHaarRoom`, `slotInverseConditioning_of_scaled_cell`,
  `finite_halfRadius_conditioning_bounds`), and
- `Neon2RootGeometryToHermite.physicalSourceRowGeometry_of_normalMeanChart`

directly into `Neon2MainDrivenStages.KeySlotConditioningWitness` with ZERO edits to
`NativeMeasuredSmoothedShape` or `NativeSmoothedShapeElection`:

1. **`cbk_halfRadius_conditioning_bounds`**:
   Finite aggregation of `cell_halfRadius_conditioning_bounds` over all `(i, side, room, k)` cells of
   `cbk`, yielding Stage-A `(floor, cap_ang, freq, Bβ, B_left)` (before `shapeOrder` and before `I_row`)
   and Stage-B/C `I_row ↦ (B_gram, B_comp)`.
2. **`slotConditioning_of_originalRadialRoomTrace`**:
   From `OriginalRadialRoomTrace bank R true` + `SpectralSeparated (R.packet.fieldRatio j_r c θ_r) ε` +
   `FullMetricRowJetPrice`, builds the 1-slot radially scaled `MaterialHaarRoom` `P_α` satisfying
   `SlotInverseConditioning`, `‖freq‖ ≤ freq`, `‖right‖ ≤ Bβ`, `P_α.window = R.packet.window`, AND
   `(P_α.original 0).frequency (c, ...) = (R.packet.original j_r).frequency (c, ...)`.
3. **`keySlotConditioningWitness_of_radialRoom`**:
   Packages `slotConditioning_of_originalRadialRoomTrace` + `physicalSourceRowGeometry_of_normalMeanChart`
   + local phase `Set.EqOn` directly into `Neon2MainDrivenStages.KeySlotConditioningWitness`!
-/

noncomputable section

set_option autoImplicit false
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 8192
set_option profiler true
set_option profiler.threshold 500

open Set Function Filter Module Manifold IsManifold MeasureTheory Metric Matrix Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade
open scoped BigOperators Classical ContDiff Topology NNReal

namespace CriticalEmbedding.Feedback.Neon2MainSlotConditioningTrace

open CriticalEmbedding.Phase1
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation
open CriticalEmbedding.Incidence.OldRows
open CriticalEmbedding.Incidence.FundedInventory
open CriticalEmbedding.Incidence.MasterGroup CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.Coefficients.NativeStress CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.NewBatch06
open CriticalEmbedding.Coefficients
open CriticalEmbedding.Coefficients.FlagStarRows
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback.Neon2SlotConditioningAlgebra
open CriticalEmbedding.Feedback.Neon2MainSlotConditioning
open CriticalEmbedding.Feedback.Neon2RootGeometryToHermite
open CriticalEmbedding.Feedback.Neon2DelayedHermiteSlotSolver
open CriticalEmbedding.Feedback.Neon2MainDrivenStages
open CriticalEmbedding.Feedback.Neon2TwoPartitionJointLLL

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

section ConditioningTraceBridge

attribute [local irreducible] nominalPacketShape nominalPacketDerivative nominalUnitChartCore originalCutoffBody
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.freeMaterialPacket
  CriticalEmbedding.Coefficients.FlagStarRows.heldChartSquare
  CriticalEmbedding.Stress.referenceNormalFourColumns
  CriticalEmbedding.Coefficients.Continuation.retainedPlaneExponent
  CriticalEmbedding.Incidence.codeDimension
  CriticalEmbedding.Incidence.groupCount
  CriticalEmbedding.Incidence.siteColorBound
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.outputOrbitShape
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.outputOrbitJet
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.ReferenceOutputRoom.SamplingTemplate.nominatedShape

universe uM uL

private theorem forall_of_equiv_apply {α β : Type*} (e : α ≃ β) {P : β → Prop}
    (h : ∀ a : α, P (e a)) (b : β) : P b := by
  have h1 := h (e.symm b)
  rw [e.apply_symm_apply] at h1
  exact h1

private lemma heq_apply_eq {α : ℕ → Type*} {β : Type*} {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    {f₁ : α k₁ → β} {f₂ : α k₂ → β} (hf : HEq f₁ f₂)
    {x₁ : α k₁} {x₂ : α k₂} (hx : HEq x₁ x₂) : f₁ x₁ = f₂ x₂ := by
  cases hk
  cases hf
  cases hx
  rfl

private lemma matchingAngularSpace_smul_heq {a b : ℕ} (h : a = b) (s : ℝ) (v : NativeMarkSource 96 a) :
    HEq (s • v) (s • matchingAngularSpace h v) := by
  cases h; rfl

private lemma complexColumnMark_one_mul_one {n qFrame : ℕ} {M Vg : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
    {Fₙ : M → E (criticalDim n)} {eₙ : OpenPartialHomeomorph M (E n)} {scaleₙ : ℝ}
    (N : NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ)
    (z : E n) (ξ r₀ r₁ : StrongDual ℝ (E n)) (m : ℝ) {lhs : MeanAngularMark n}
    (h : lhs = N.complexColumnMark z ξ r₀ r₁ (1 * m * 1)) :
    lhs = N.complexColumnMark z ξ r₀ r₁ m := by
  rw [h, one_mul, mul_one]

private lemma nativePhysicalRatio_of_stress_metric_eq {n : ℕ} {S : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {s₁ s₂ : S ≃ₗ[ℝ] SymmetricSquare (E n)} {m₁ m₂ : S ≃L[ℝ] StrongDual ℝ S}
    (hs : s₁ = s₂) (hm : m₁ = m₂)
    (eb : Module.Basis (Fin n) ℝ (E n))
    (row : S →L[ℝ] E (criticalDim n - n)) (drow : E n →L[ℝ] S →L[ℝ] E (criticalDim n - n))
    (ξ : StrongDual ℝ (E n)) (bR : Fin 2 → StrongDual ℝ (E n)) (lL : Fin 2 → S)
    (H : Matrix (Fin n) (Fin n) ℂ) :
    nativePhysicalRatio s₁ m₁ eb row drow ξ bR lL H =
      nativePhysicalRatio s₂ m₂ eb row drow ξ bR lL H := by
  subst hs; subst hm; rfl

private lemma pencil_ker_finrank_of_stress_eq {n : ℕ} {S : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {s₁ s₂ : S ≃ₗ[ℝ] SymmetricSquare (E n)} (hs : s₁ = s₂)
    (row : S →L[ℝ] E (criticalDim n - n)) (ξ : StrongDual ℝ (E n))
    (h : Module.finrank ℝ (mixedStressPencil s₂ row ξ).ker = 2) :
    Module.finrank ℝ (mixedStressPencil s₁ row ξ).ker = 2 := by
  subst hs; exact h

private lemma scaled_cell_conditioning_pack
    {n : ℕ} {M : Type uM}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    {Fₙ : M → E (criticalDim n)} {eₙ : OpenPartialHomeomorph M (E n)} {scaleₙ : ℝ}
    {H : Type*} {μ : H → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : H → ∀ k, Set (NativeMarkSource 96 k)}
    {N : NormalMeanChart (StressCoordinateModel n) (criticalDim n - n) Fₙ eₙ scaleₙ} {y : E n}
    (P : MaterialHaarRoom μ body N y)
    (hstd : P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (α : ℝ) (hα : 0 < α)
    (j_slot : Fin P.count) (c : E n) (hc : c ∈ P.window)
    (t : body (P.sheet j_slot) (P.arity j_slot))
    (win_orig : Set (E n)) (hwin : P.window = win_orig)
    (target_freq : StrongDual ℝ (E n))
    (ε floor cap_ang freq Bβ B_gram B_comp B_left : ℝ)
    (j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (E n))
    (met : StressCoordinateModel n ≃L[ℝ] StrongDual ℝ (StressCoordinateModel n))
    (hstress : N.stress = j₀) (hmet : N.metric c = met)
    (row_c : StressCoordinateModel n →L[ℝ] E (criticalDim n - n))
    (drow_c : E n →L[ℝ] StressCoordinateModel n →L[ℝ] E (criticalDim n - n))
    (hrow : N.row c = row_c) (hdrow : fderiv ℝ N.row c = drow_c)
    (ξ₀ : StrongDual ℝ (E n)) (r₀ : Fin 2 → StrongDual ℝ (E n))
    (l₀ : Fin 2 → StressCoordinateModel n) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    (hfreq : (P.original j_slot).frequency (c, (P.original j_slot).offset c + P.samplingRadius • t.val) = ξ₀)
    (hright : (P.original j_slot).angular.right (c, (P.original j_slot).offset c + P.samplingRadius • t.val) = r₀)
    (hleft : (P.original j_slot).angular.left (c, (P.original j_slot).offset c + P.samplingRadius • t.val) = l₀)
    (hhess : (P.original j_slot).angular.hessian (c, (P.original j_slot).offset c + P.samplingRadius • t.val) = H₀)
    (hfreq_tgt : α • ξ₀ = target_freq)
    (hsep : Endpoint.SpectralSeparated (P.slotFieldRatio j_slot c t) ε)
    (hcorank₀ : Module.finrank ℝ (mixedStressPencil N.stress (N.row c)
      ((P.original j_slot).frequency (c, (P.original j_slot).offset c + P.samplingRadius • t.val))).ker = 2)
    (hfloor_bd : ∀ u : E n, floor * ‖u‖ ^ 2 ≤
      markHessianForm (α • H₀) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM u u)
    (him_bd : ‖markHessianForm (α • H₀) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM‖ ≤ cap_ang)
    (hre_bd : ‖markHessianForm (α • H₀) (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM‖ ≤ cap_ang)
    (hfreq_bd : ‖α • ξ₀‖ ≤ freq)
    (hright_bd : ‖(fun l : Fin 2 => (radialGainFactor n α / α) • r₀ l)‖ ≤ Bβ)
    (hleft_bd : ∀ i : Fin 2, ‖(radialGainFactor n α / α)⁻¹ • l₀ i‖ ≤ B_left)
    (hgram_bd :
      let pair := nativePhysicalPair j₀ met (EuclideanSpace.basisFun (Fin n) ℝ).toBasis row_c drow_c ξ₀ r₀ l₀
      gramPriceMajorant n (α • phaseRowGram pair.1 pair.2) ≤ B_gram)
    (hcomp_bd :
      ContinuousLinearMap.opNorm (E := StrongDual ℝ row_c.ker) (F := StrongDual ℝ (E n))
        (σ₁₂ := RingHom.id ℝ) (mixedStressRangeSection j₀ row_c (α • ξ₀)) ≤ B_comp) :
    ∃ (yc : E n) (P_α : MaterialHaarRoom μ body N yc)
      (j_slot' : Fin P_α.count) (hc' : c ∈ P_α.window) (t' : body (P_α.sheet j_slot') (P_α.arity j_slot')),
      P_α.window = win_orig ∧
      Nonempty (SlotInverseConditioning P_α j_slot' c hc' t' ε floor cap_ang B_gram B_comp B_left) ∧
      (P_α.original j_slot').frequency (c, (P_α.original j_slot').offset c + P_α.samplingRadius • t'.val) = target_freq ∧
      ‖(P_α.original j_slot').frequency (c, (P_α.original j_slot').offset c + P_α.samplingRadius • t'.val)‖ ≤ freq ∧
      ‖(P_α.original j_slot').angular.right (c, (P_α.original j_slot').offset c + P_α.samplingRadius • t'.val)‖ ≤ Bβ := by
  subst hrow; subst hdrow
  let Pα := scaleMaterialHaarRoom P α hα
  let tα : body (Pα.sheet j_slot) (Pα.arity j_slot) := t
  refine ⟨y, Pα, j_slot, hc, tα, hwin, ⟨?_⟩, ?_, ?_, ?_⟩
  · refine slotInverseConditioning_of_scaled_cell P hstd α hα j_slot c hc t
      ε floor cap_ang B_gram B_comp B_left hsep hcorank₀ ?_ ?_ ?_ ?_ ?_ ?_
    · dsimp only; rw [hhess]; exact hfloor_bd
    · dsimp only; rw [hhess]; exact him_bd
    · dsimp only; rw [hhess]; exact hre_bd
    · dsimp only; rw [hleft]; exact hleft_bd
    · dsimp only; rw [hfreq, hright, hleft, hstress, hmet, hstd]; exact hgram_bd
    · dsimp only; rw [hstress, hfreq]; exact hcomp_bd
  · change α • (P.original j_slot).frequency (c, (P.original j_slot).offset c + P.samplingRadius • t.val) = target_freq
    rw [hfreq]; exact hfreq_tgt
  · change ‖α • (P.original j_slot).frequency (c, (P.original j_slot).offset c + P.samplingRadius • t.val)‖ ≤ freq
    rw [hfreq]; exact hfreq_bd
  · change ‖fun l : Fin 2 => (radialGainFactor n α / α) •
        (P.original j_slot).angular.right (c, (P.original j_slot).offset c + P.samplingRadius • t.val) l‖ ≤ Bβ
    rw [hright]; exact hright_bd


private lemma build_cell_room_and_conditioning_pack
    {n : ℕ} {M : Type uM}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    {Fₙ : M → E (criticalDim n)} {eₙ : OpenPartialHomeomorph M (E n)} {scaleₙ : ℝ}
    {H : Type*} {μ : H → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : H → ∀ k, Set (NativeMarkSource 96 k)}
    {N : NormalMeanChart (StressCoordinateModel n) (criticalDim n - n) Fₙ eₙ scaleₙ} {y : E n}
    (P_old : MaterialHaarRoom μ body N y)
    (sheet₀ : H) (d₀ : ℕ)
    (mark_cell : E n → body sheet₀ d₀ → MeanAngularMark n)
    (offset : E n → NativeMarkSource 96 d₀)
    (freqFn : E n × NativeMarkSource 96 d₀ → StrongDual ℝ (E n))
    (G_ang : NativeAngularField N (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (fderiv ℝ N.row)
      freqFn (y, offset y))
    (hoffsetSmooth : ContDiffOn ℝ ∞ offset P_old.window)
    (hinside : ∀ z ∈ P_old.window, ∀ t : body sheet₀ d₀, (z, offset z + P_old.samplingRadius • t.val) ∈ G_ang.guard)
    (hrealizes : ∀ z ∈ P_old.window, ∀ t : body sheet₀ d₀,
      let p := (z, offset z + P_old.samplingRadius • t.val)
      mark_cell z t = N.complexColumnMark z (freqFn p) (G_ang.right p 0) (G_ang.right p 1) (G_ang.gaussianMass p))
    (hmass : 0 < compactMaterialHaar (body sheet₀ d₀) (μ sheet₀ d₀) univ)
    (hinteg : ∀ z ∈ P_old.window, Integrable (fun t => N.primaryIntegrand z (mark_cell z t))
      (compactMaterialHaar (body sheet₀ d₀) (μ sheet₀ d₀)))
    (hreg : ContDiffOn ℝ ∞ (fun z => N.primaryColumn z
      (compactMaterialHaar (body sheet₀ d₀) (μ sheet₀ d₀)) (mark_cell z)) P_old.window)
    (α : ℝ) (hα : 0 < α)
    (c : E n) (hc : c ∈ P_old.window) (t_cell : body sheet₀ d₀)
    (win_orig : Set (E n)) (hwin : P_old.window = win_orig)
    (target_freq : StrongDual ℝ (E n))
    (ε floor cap_ang freq Bβ B_gram B_comp B_left : ℝ)
    (j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (E n))
    (met : StressCoordinateModel n ≃L[ℝ] StrongDual ℝ (StressCoordinateModel n))
    (hstress : N.stress = j₀) (hmet : N.metric c = met)
    (row_c : StressCoordinateModel n →L[ℝ] E (criticalDim n - n))
    (drow_c : E n →L[ℝ] StressCoordinateModel n →L[ℝ] E (criticalDim n - n))
    (hrow : N.row c = row_c) (hdrow : fderiv ℝ N.row c = drow_c)
    (ξ₀ : StrongDual ℝ (E n)) (r₀ : Fin 2 → StrongDual ℝ (E n))
    (l₀ : Fin 2 → StressCoordinateModel n) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    (hfreq : freqFn (c, offset c + P_old.samplingRadius • t_cell.val) = ξ₀)
    (hright : G_ang.right (c, offset c + P_old.samplingRadius • t_cell.val) = r₀)
    (hleft : G_ang.left (c, offset c + P_old.samplingRadius • t_cell.val) = l₀)
    (hhess : G_ang.hessian (c, offset c + P_old.samplingRadius • t_cell.val) = H₀)
    (hfreq_tgt : α • ξ₀ = target_freq)
    (hsep : Endpoint.SpectralSeparated
      (nativePhysicalRatio N.stress (N.metric c) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (N.row c) (fderiv ℝ N.row c)
        (freqFn (c, offset c + P_old.samplingRadius • t_cell.val))
        (G_ang.right (c, offset c + P_old.samplingRadius • t_cell.val))
        (G_ang.left (c, offset c + P_old.samplingRadius • t_cell.val))
        (G_ang.hessian (c, offset c + P_old.samplingRadius • t_cell.val))) ε)
    (hcorank₀ : Module.finrank ℝ (mixedStressPencil N.stress (N.row c)
      (freqFn (c, offset c + P_old.samplingRadius • t_cell.val))).ker = 2)
    (hfloor_bd : ∀ u : E n, floor * ‖u‖ ^ 2 ≤
      markHessianForm (α • H₀) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM u u)
    (him_bd : ‖markHessianForm (α • H₀) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM‖ ≤ cap_ang)
    (hre_bd : ‖markHessianForm (α • H₀) (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM‖ ≤ cap_ang)
    (hfreq_bd : ‖α • ξ₀‖ ≤ freq)
    (hright_bd : ‖(fun l : Fin 2 => (radialGainFactor n α / α) • r₀ l)‖ ≤ Bβ)
    (hleft_bd : ∀ i : Fin 2, ‖(radialGainFactor n α / α)⁻¹ • l₀ i‖ ≤ B_left)
    (hgram_bd :
      let pair := nativePhysicalPair j₀ met (EuclideanSpace.basisFun (Fin n) ℝ).toBasis row_c drow_c ξ₀ r₀ l₀
      gramPriceMajorant n (α • phaseRowGram pair.1 pair.2) ≤ B_gram)
    (hcomp_bd :
      ContinuousLinearMap.opNorm (E := StrongDual ℝ row_c.ker) (F := StrongDual ℝ (E n))
        (σ₁₂ := RingHom.id ℝ) (mixedStressRangeSection j₀ row_c (α • ξ₀)) ≤ B_comp) :
    ∃ (yc : E n) (P_α : MaterialHaarRoom μ body N yc)
      (j_slot' : Fin P_α.count) (hc' : c ∈ P_α.window) (t' : body (P_α.sheet j_slot') (P_α.arity j_slot')),
      P_α.window = win_orig ∧
      Nonempty (SlotInverseConditioning P_α j_slot' c hc' t' ε floor cap_ang B_gram B_comp B_left) ∧
      (P_α.original j_slot').frequency (c, (P_α.original j_slot').offset c + P_α.samplingRadius • t'.val) = target_freq ∧
      ‖(P_α.original j_slot').frequency (c, (P_α.original j_slot').offset c + P_α.samplingRadius • t'.val)‖ ≤ freq ∧
      ‖(P_α.original j_slot').angular.right (c, (P_α.original j_slot').offset c + P_α.samplingRadius • t'.val)‖ ≤ Bβ := by
  let P_cell : MaterialHaarRoom μ body N y :=
    { count := 1
      positiveCount := Nat.one_pos
      sheet := fun _ => sheet₀
      arity := fun _ => d₀
      mark := fun _ => mark_cell
      graph := P_old.graph
      coordinates := P_old.coordinates
      window := P_old.window
      openWindow := P_old.openWindow
      atCenter := P_old.atCenter
      basis := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      samplingRadius := P_old.samplingRadius
      radius_pos := P_old.radius_pos
      original := fun _ =>
        { anchor := (y, offset y)
          frequency := freqFn
          angular := G_ang
          offset := offset
          offsetSmooth := hoffsetSmooth
          inside := hinside
          realizes := hrealizes }
      inGraph := P_old.inGraph
      inDomain := P_old.inDomain
      mass := fun _ => hmass
      integrable := fun z hz _ => hinteg z hz
      regular := fun _ => hreg }
  exact scaled_cell_conditioning_pack P_cell rfl α hα 0 c hc t_cell
    win_orig hwin target_freq ε floor cap_ang freq Bβ B_gram B_comp B_left
    j₀ met hstress hmet row_c drow_c hrow hdrow ξ₀ r₀ l₀ H₀
    hfreq hright hleft hhess hfreq_tgt hsep hcorank₀
    hfloor_bd him_bd hre_bd hfreq_bd hright_bd hleft_bd hgram_bd hcomp_bd


set_option diagnostics true in
set_option diagnostics.threshold 200 in
set_option maxHeartbeats 4500000 in
private theorem slotConditioning_of_halfRadius_book
    {n : ℕ} {M : Type uM} {L : Type uL}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [DecidableEq L]
    {pos : 0 < n} {inv : NativeInventory 𝓘(ℝ, E n) M n pos} {Nmin : Fin 2 → ℕ}
    {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
    {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
    {d ds : RetainedSite n (inv.beforePulse + 1) → M → ℝ} {ε δ : ℝ}
    {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {code : Fin ((inv.beforePulse + 1) * colors n) → ℝ}
    {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ}
    {weak : Fin 4 → M → ReferenceAmbient n} {fields : ReferencePulseFields (f := f) weight weak}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _)}
    {B : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f := f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B}
    {parameter : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {names : Fin (criticalDim n - n) ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}
    {atlas : BufferedScalarAtlas L n M}
    {j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (E n)}
    {basis₀ : Module.Basis (Fin n) ℝ (E n)}
    {chart : L → M} {r_half δ₁ : ℝ} {δpos : 0 < δ₁}
    (book : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g)
      (spray := spray) (fields := fields) j₀ basis₀ chart (registeredStressCoordinateMetric n)
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) r_half)
    {δhalf : δ₁ ≤ r_half}
    (bank : book.Anchors δ₁ δpos δhalf)
    {i : L} {site : MixedPhysicalSite Reg L n M} {xm : M} {a : ℝ}
    (R : OriginalSpatialSiteRoom (h := criticalDim n - n) site i j₀ (registeredStressCoordinateMetric n)
      (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g
          (originalCutoffBody atlas chart i)) k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g
          (originalCutoffBody atlas chart i)) k => nativeSamplingUnitBall k)) a xm)
    (trace : OriginalRadialRoomTrace (δ₁ := δ₁) bank R true)
    (j_r : Fin R.packet.count)
    (c : E n) (hc : c ∈ R.packet.window)
    (θ_r : nativeRadialBodies
      (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g
          (originalCutoffBody atlas chart i)) k => nativeSamplingUnitBall k)
      (R.packet.sheet j_r) (R.packet.arity j_r))
    {ε_sep floor cap_ang freq Bβ B_left I_row B_gram B_comp : ℝ} {ord : ℕ}
    (hsep : Endpoint.SpectralSeparated (R.packet.fieldRatio j_r c θ_r) ε_sep)
    (hinv : FullMetricRowJetPrice (R.normal.metric c) ord I_row (R.normal.row c))
    (hStageA :
      ∀ (room : book.rooms i true) (k : (book.template i true room).centers),
        let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) ×
            (E (criticalDim n - n) →L[ℝ] E (criticalDim n - n)) =>
          (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q,
               outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q))
        ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions (E (criticalDim n - n)),
          z_anc ∈ (book.template i true room).window k →
          ∀ w, dist w (nominal z_anc.val) ≤ r_half →
            ∀ scale ∈ Icc (0 : ℝ) r_half,
            ∀ t ∈ nativeSamplingUnitBall ((book.template i true room).cell k).d,
            ∀ α ∈ Icc (1 : ℝ) (1 + r_half),
              let pt := (w, ((book.template i true room).cell k).sectionPoint w + scale • t)
              let ξ := ((book.template i true room).source k.val).chart (1, ((book.template i true room).cell k).angle pt)
              let gain := radialGainFactor n α / α
              (∀ u : E n,
                floor * ‖u‖ ^ 2 ≤ markHessianForm (α • ((book.template i true room).cell k).hessian pt)
                  (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM u u) ∧
              ‖markHessianForm (α • ((book.template i true room).cell k).hessian pt)
                (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM‖ ≤ cap_ang ∧
              ‖markHessianForm (α • ((book.template i true room).cell k).hessian pt)
                (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM‖ ≤ cap_ang ∧
              ‖α • ξ‖ ≤ freq ∧
              ‖(fun l : Fin 2 => gain • ((book.template i true room).cell k).right pt l)‖ ≤ Bβ ∧
              (∀ l : Fin 2, ‖gain⁻¹ • ((book.template i true room).cell k).left pt l‖ ≤ B_left))
    (hStageB :
      ∀ (room : book.rooms i true) (k : (book.template i true room).centers),
        let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) ×
            (E (criticalDim n - n) →L[ℝ] E (criticalDim n - n)) =>
          (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q,
               outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q))
        ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions (E (criticalDim n - n)),
          z_anc ∈ (book.template i true room).window k →
          ∀ w, dist w (nominal z_anc.val) ≤ r_half →
            (∃ R_inv : E (criticalDim n - n) →L[ℝ] StressCoordinateModel n,
              w.2.1.comp R_inv = ContinuousLinearMap.id ℝ (E (criticalDim n - n)) ∧ ‖R_inv‖ ≤ I_row) →
            ∀ scale ∈ Icc (0 : ℝ) r_half,
            ∀ t ∈ nativeSamplingUnitBall ((book.template i true room).cell k).d,
            ∀ α ∈ Icc (1 : ℝ) (1 + r_half),
              let pt := (w, ((book.template i true room).cell k).sectionPoint w + scale • t)
              let ξ := ((book.template i true room).source k.val).chart (1, ((book.template i true room).cell k).angle pt)
              let pair := nativePhysicalPair j₀ (registeredStressCoordinateMetric n)
                (EuclideanSpace.basisFun (Fin n) ℝ).toBasis w.2.1 w.2.2 ξ
                (((book.template i true room).cell k).right pt) (((book.template i true room).cell k).left pt)
              gramPriceMajorant n (α • phaseRowGram pair.1 pair.2) ≤ B_gram ∧
              ContinuousLinearMap.opNorm (E := StrongDual ℝ (w.2.1).ker) (F := StrongDual ℝ (E n))
                (σ₁₂ := RingHom.id ℝ) (mixedStressRangeSection j₀ w.2.1 (α • ξ)) ≤ B_comp) :
    ∃ (yc : E n)
      (P_α : MaterialHaarRoom
        (fun (_ : nominalUnitChartCore (f := f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
            (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g
            (originalCutoffBody atlas chart i)) k => (volume : Measure (NativeMarkSource 96 k)))
        (fun (_ : nominalUnitChartCore (f := f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
            (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g
            (originalCutoffBody atlas chart i)) k => nativeSamplingUnitBall k)
        R.normal yc)
      (j_slot : Fin P_α.count) (hc' : c ∈ P_α.window)
      (t : nativeSamplingUnitBall (P_α.arity j_slot)),
      P_α.window = R.packet.window ∧
      Nonempty (SlotInverseConditioning P_α j_slot c hc' t ε_sep floor cap_ang B_gram B_comp B_left) ∧
      (P_α.original j_slot).frequency (c, (P_α.original j_slot).offset c + P_α.samplingRadius • t.val) =
        (R.packet.original j_r).frequency (c, (R.packet.original j_r).offset c + R.packet.samplingRadius • θ_r.val) ∧
      ‖(P_α.original j_slot).frequency (c, (P_α.original j_slot).offset c + P_α.samplingRadius • t.val)‖ ≤ freq ∧
      ‖(P_α.original j_slot).angular.right (c, (P_α.original j_slot).offset c + P_α.samplingRadius • t.val)‖ ≤ Bβ := by
  let Host := nominalUnitChartCore (f := f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
    (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g
    (originalCutoffBody atlas chart i)
  let laws : Host → ∀ k, Measure (NativeMarkSource 96 k) := fun _ k => volume
  let bodies : Host → ∀ k, Set (NativeMarkSource 96 k) := fun _ k => nativeSamplingUnitBall k
  let met := registeredStressCoordinateMetric n
  let eb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  obtain ⟨y, N, P_old, hx, stamp, kernel, frames, menu, receipt, labels, _, hnormal, _, hwindow, _, _, hfields⟩ := trace
  subst hnormal
  have hcP : c ∈ P_old.window := hwindow ▸ hc
  have hj_r_eq : labels (labels.symm j_r) = j_r := labels.apply_symm_apply j_r
  generalize labels.symm j_r = j_p at hj_r_eq
  subst hj_r_eq
  obtain ⟨read, hread⟩ := hfields j_p
  have hratio_whole := hread.2.2.1
  let draw := read.symm θ_r
  let key_ang := nativeRadialAngularKey _ draw
  let α : ℝ := 1 + P_old.samplingRadius * ((nativeRadialSourceSplit _ draw.val).2 + 1 / 2)
  have hα_mem : α ∈ Icc (1 : ℝ) (1 + P_old.samplingRadius) := by
    have hlo : -(1 / 2 : ℝ) ≤ (nativeRadialSourceSplit _ draw.val).2 := draw.property.2.1
    have hhi : (nativeRadialSourceSplit _ draw.val).2 ≤ 1 / 2 := draw.property.2.2
    have h01 : (0 : ℝ) ≤ (nativeRadialSourceSplit _ draw.val).2 + 1 / 2 ∧
        (nativeRadialSourceSplit _ draw.val).2 + 1 / 2 ≤ 1 := by
      constructor <;> linarith only [hlo, hhi]
    constructor
    · dsimp only [α]; nlinarith only [P_old.radius_pos, h01.1]
    · dsimp only [α]; nlinarith only [P_old.radius_pos, h01.2]
  have hscale_le : P_old.samplingRadius ≤ r_half := by
    rw [menu.radius]; exact menu.scale_le
  have hα_pos : 0 < α := zero_lt_one.trans_le hα_mem.1
  have hα_half : α ∈ Icc (1 : ℝ) (1 + r_half) := ⟨hα_mem.1, hα_mem.2.trans (by linarith only [hscale_le])⟩
  have hscale_half : P_old.samplingRadius ∈ Icc (0 : ℝ) r_half := ⟨P_old.radius_pos.le, hscale_le⟩
  -- Unpack `WindowReceipt` and `RegisteredRawWindow` for slot `j_p`
  let paid := Classical.choice receipt.1
  have hreg_win := receipt.2.1
  let l : bank.Label i true := (menu.index j_p).val
  let fz : book.Address i true := bank.frozen l
  obtain ⟨observer, member, hclose⟩ := hreg_win j_p
  let live : book.Address i true := bank.matched l observer member
  trace "SCT_STEP_1_after_live"
  have hbox := paid.box j_p
  have hinto : P_old.window ⊆ Metric.ball y (paid.radius j_p) := by
    intro z hz; exact mem_iInter.mp (paid.window_eq ▸ hz).2 j_p
  -- Build the 1-slot `MaterialHaarRoom` via `build_cell_room_and_conditioning_pack`
  let T := book.template i true fz.room
  let cell := T.cell fz.center
  let src := T.source fz.center.val
  let stem := (fz.mark, fz.action)
  let jet := frozen_mean_jet R.normal stem
  let offset := fun z => cell.sectionPoint (jet z)
  have hTpaid := T.paid fz.center
  have hscale_r := hTpaid.2.2.1
  have op_g := hTpaid.2.2.2.2.1
  have sm_g := hTpaid.2.2.2.2.2.1
  have hscale_paid := hscale_le.trans hscale_r
  have hrad := hbox.1
  have hdom := hbox.2.1
  have hprice := hbox.2.2
  have hyc : y ∈ Metric.ball y (paid.radius j_p) := Metric.mem_ball_self hrad
  let freqFn : E n × NativeMarkSource 96 cell.d → StrongDual ℝ (E n) :=
    fun p => src.chart (1, cell.angle (frozen_mean_point (N := R.normal) cell stem p))
  trace "SCT_STEP_2_before_Gang"
  have hcenter_dom := hdom hyc
  have hcenter_works := (hprice y hyc).1
  let G_ang : NativeAngularField R.normal eb (fderiv ℝ R.normal.row) freqFn (y, offset y) :=
    frozen_purchased_angular_field (N := R.normal) (hy := hcenter_dom)
      (metric := met) (basis := eb) (source := src) (cell := cell) (stem := stem)
      (opened := op_g) (smooth := sm_g) (works := hcenter_works)
      (registeredStressCoordinateMetric_positive n)
  trace "SCT_STEP_2a_Gang_done"
  have hoffsetSmooth : ContDiffOn ℝ ∞ offset P_old.window := by
    intro z hz
    have hz_box := hinto hz
    have hjet : ContDiffAt ℝ ∞ jet z :=
      (frozen_mean_jet_smooth R.normal stem).contDiffAt
        (R.normal.openDomain.mem_nhds (hdom hz_box))
    have hsection := (hprice z hz_box).1.2.1
    exact (hsection.comp z hjet).contDiffWithinAt
  trace "SCT_STEP_2b_offset_done"
  have hinside_cell : ∀ z ∈ P_old.window, ∀ t : bodies fz.haarSheet cell.d,
      (z, offset z + P_old.samplingRadius • t.val) ∈ G_ang.guard := by
    intro z hz t
    have hz_box := hinto hz
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, fiber⟩ := (hprice z hz_box).1
    have hmember := (fiber P_old.samplingRadius P_old.radius_pos hscale_paid).1 t.property
    exact ⟨hdom hz_box, hmember⟩
  trace "SCT_STEP_3_before_hpaid_at"
  have hpaid_at := fz.haar_gaussian_field_with_pair_at_scale (registry := book) (N := R.normal)
    (registeredStressCoordinateMetric_positive n) R.tensor_eq
    (fun _ k => nativeMark_volume_haar k) (fun _ d => nativeSamplingUnitBall_compact d)
    (fun _ d => nativeSamplingUnitBall_pos d volume)
    y (paid.direction j_p) (paid.radius j_p) hbox P_old.samplingRadius P_old.radius_pos hscale_le
  trace "SCT_STEP_4_before_hrealizes"
  let mark_cell : E n → bodies fz.haarSheet cell.d → MeanAngularMark n :=
    fz.haarMarkAtScale (registry := book) (N := R.normal) P_old.samplingRadius
  have hrealizes_cell : ∀ z ∈ P_old.window, ∀ t : bodies fz.haarSheet cell.d,
      let p := (z, offset z + P_old.samplingRadius • t.val)
      mark_cell z t = R.normal.complexColumnMark z (freqFn p) (G_ang.right p 0) (G_ang.right p 1)
        (G_ang.gaussianMass p) := by
    intro z _ t
    let pt := (jet z, offset z + P_old.samplingRadius • t.val)
    exact complexColumnMark_one_mul_one R.normal z
      (src.chart (1, cell.angle pt)) (cell.right pt 0) (cell.right pt 1)
      (nativeGaussianMass (markHessianForm (cell.hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM))
      rfl
  trace "SCT_STEP_5_before_hratio"
  -- Transport `key_ang` to `t_cell : bodies fz.haarSheet cell.d` via `menu.sourceAngle`
  let t_cell : bodies fz.haarSheet cell.d :=
    ⟨(menu.sourceAngle bank hx stamp kernel frames j_p key_ang.val : NativeMarkSource 96 cell.d),
     menu.sourceAngle_maps bank hx stamp kernel frames j_p key_ang.property⟩
  -- 1. Ratio equality: `nativePhysicalRatio ... = R.packet.fieldRatio (labels j_p) c θ_r`
  have hmet_c : R.normal.metric c = met := congrFun R.metric_eq c
  have hratio_old_fz : P_old.fieldRatio j_p c key_ang =
      fz.sheetRatioAtShift (registry := book) (N := R.normal) c (P_old.samplingRadius • t_cell.val) := by
    have hshift_heq : HEq (P_old.samplingRadius • key_ang.val) (P_old.samplingRadius • t_cell.val) :=
      matchingAngularSpace_smul_heq (menu.arity_eq j_p) P_old.samplingRadius key_ang.val
    exact heq_apply_eq (menu.arity_eq j_p) (menu.ratio_eq j_p c hmet_c) hshift_heq
  let pt_nom := (jet c, cell.sectionPoint (jet c) + P_old.samplingRadius • t_cell.val)
  let ξ_nom := src.chart (1, cell.angle pt_nom)
  let r_nom := cell.right pt_nom
  let l_nom := cell.left pt_nom
  let H_nom := cell.hessian pt_nom
  have hratio_cell :
      nativePhysicalRatio R.normal.stress (R.normal.metric c) eb
        (R.normal.row c) (fderiv ℝ R.normal.row c)
        (freqFn (c, offset c + P_old.samplingRadius • t_cell.val))
        (G_ang.right (c, offset c + P_old.samplingRadius • t_cell.val))
        (G_ang.left (c, offset c + P_old.samplingRadius • t_cell.val))
        (G_ang.hessian (c, offset c + P_old.samplingRadius • t_cell.val)) =
      R.packet.fieldRatio (labels j_p) c θ_r := by
    have h1 :
        nativePhysicalRatio R.normal.stress (R.normal.metric c) eb
          (R.normal.row c) (fderiv ℝ R.normal.row c) ξ_nom r_nom l_nom H_nom =
        fz.sheetRatioAtShift (registry := book) (N := R.normal) c (P_old.samplingRadius • t_cell.val) :=
      nativePhysicalRatio_of_stress_metric_eq R.tensor_eq hmet_c eb (R.normal.row c) (fderiv ℝ R.normal.row c)
        ξ_nom r_nom l_nom H_nom
    have h2 : R.packet.fieldRatio (labels j_p) c θ_r = P_old.fieldRatio j_p c key_ang :=
      hratio_whole.1 c hcP θ_r
    exact h1.trans (hratio_old_fz.symm.trans h2.symm)
  trace "SCT_STEP_6_before_hfreq_old"
  -- 2. Frequency equality with `R.packet.original j_r`
  have hfreq_old : (P_old.original j_p).frequency
        (c, (P_old.original j_p).offset c + P_old.samplingRadius • key_ang.val) = ξ_nom := by
    have htuple := menu.sheet_gaussian_at_shift bank hx stamp kernel frames j_p c hmet_c
      P_old.samplingRadius key_ang.val 1
    simpa only [MaterialHaarRoom.sheetPolynomial, one_smul] using congrArg Prod.fst htuple
  have hfreq_tgt : α • ξ_nom =
      (R.packet.original (labels j_p)).frequency
        (c, (R.packet.original (labels j_p)).offset c + R.packet.samplingRadius • θ_r.val) :=
    (congrArg (α • ·) hfreq_old.symm).trans (hratio_whole.2.2 c hcP θ_r).symm
  trace "SCT_STEP_7_before_hA"
  -- 3. Apply Stage-A & Stage-B/C half-radius conditioning bounds at `(fz.room, fz.center)`
  have hdist_c : dist (jet c) ((live.mark, live.action), live.nominalJetPair book) ≤ r_half :=
    (hclose c hcP).le
  have hA := hStageA fz.room fz.center observer live.selected (jet c) hdist_c
    P_old.samplingRadius hscale_half t_cell.val t_cell.property α hα_half
  trace "SCT_STEP_8_before_hB"
  have hRinv := fullMetricRowJetPrice_rightInverse hinv
  have hB := hStageB fz.room fz.center observer live.selected (jet c) hdist_c hRinv
    P_old.samplingRadius hscale_half t_cell.val t_cell.property α hα_half
  trace "SCT_STEP_9_before_build"
  have hcorank₀ : Module.finrank ℝ (mixedStressPencil R.normal.stress (R.normal.row c)
      (freqFn (c, offset c + P_old.samplingRadius • t_cell.val))).ker = 2 :=
    pencil_ker_finrank_of_stress_eq R.tensor_eq (R.normal.row c) ξ_nom
      (mixedStressPencil_ker_finrank_of_works (hprice c (hinto hcP)).1 (hinside_cell c hcP t_cell).2)
  have hsep_p : Endpoint.SpectralSeparated
      (nativePhysicalRatio R.normal.stress (R.normal.metric c) eb
        (R.normal.row c) (fderiv ℝ R.normal.row c)
        (freqFn (c, offset c + P_old.samplingRadius • t_cell.val))
        (G_ang.right (c, offset c + P_old.samplingRadius • t_cell.val))
        (G_ang.left (c, offset c + P_old.samplingRadius • t_cell.val))
        (G_ang.hessian (c, offset c + P_old.samplingRadius • t_cell.val))) ε_sep :=
    hratio_cell.symm ▸ hsep
  have hfloor_bd : ∀ u : E n, floor * ‖u‖ ^ 2 ≤
      markHessianForm (α • H_nom) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM u u := hA.1
  have him_bd : ‖markHessianForm (α • H_nom) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM‖ ≤ cap_ang := hA.2.1
  have hre_bd : ‖markHessianForm (α • H_nom) (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM‖ ≤ cap_ang := hA.2.2.1
  have hfreq_bd : ‖α • ξ_nom‖ ≤ freq := hA.2.2.2.1
  have hright_bd : ‖(fun l : Fin 2 => (radialGainFactor n α / α) • r_nom l)‖ ≤ Bβ := hA.2.2.2.2.1
  have hleft_bd : ∀ l : Fin 2, ‖(radialGainFactor n α / α)⁻¹ • l_nom l‖ ≤ B_left := hA.2.2.2.2.2
  have hgram_bd :
      let pair := nativePhysicalPair j₀ met eb (jet c).2.1 (jet c).2.2 ξ_nom r_nom l_nom
      gramPriceMajorant n (α • phaseRowGram pair.1 pair.2) ≤ B_gram := hB.1
  have hcomp_bd :
      ContinuousLinearMap.opNorm (E := StrongDual ℝ (jet c).2.1.ker) (F := StrongDual ℝ (E n))
        (σ₁₂ := RingHom.id ℝ) (mixedStressRangeSection j₀ (jet c).2.1 (α • ξ_nom)) ≤ B_comp := hB.2
  exact build_cell_room_and_conditioning_pack (H := Host) (μ := laws) (body := bodies)
    P_old fz.haarSheet cell.d mark_cell offset freqFn G_ang
    hoffsetSmooth hinside_cell hrealizes_cell
    hpaid_at.1 (fun z hz => (hpaid_at.2.2.2 z (hinto hz)).1) (hpaid_at.2.2.1.mono hinto)
    α hα_pos c hcP t_cell R.packet.window hwindow.symm
    ((R.packet.original (labels j_p)).frequency
      (c, (R.packet.original (labels j_p)).offset c + R.packet.samplingRadius • θ_r.val))
    ε_sep floor cap_ang freq Bβ B_gram B_comp B_left j₀ met R.tensor_eq hmet_c
    (jet c).2.1 (jet c).2.2 rfl rfl
    ξ_nom r_nom l_nom H_nom
    rfl rfl rfl rfl hfreq_tgt hsep_p hcorank₀
    hfloor_bd him_bd hre_bd hfreq_bd hright_bd hleft_bd hgram_bd hcomp_bd

/-- **Exact Radial-Room Trace to Scaled 1-Slot `SlotInverseConditioning` Bridge**:
From `trace : OriginalRadialRoomTrace (δ₁ := δ₁) bank R true`, `SpectralSeparated` of
`R.packet.fieldRatio j_r c θ_r`, `FullMetricRowJetPrice`, and the uniform `cbk` half-radius bounds,
constructs a 1-slot radially scaled `MaterialHaarRoom` `P_α` with `P_α.window = R.packet.window`,
`SlotInverseConditioning P_α 0 c hc t_cell ε floor cap_ang B_gram B_comp B_left`,
`‖frequency‖ ≤ freq`, `‖right‖ ≤ Bβ`, AND exact frequency match with `(R.packet.original j_r).frequency`! -/
theorem slotConditioning_of_originalRadialRoomTrace
    {n : ℕ} {M : Type uM} {L : Type uL}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [DecidableEq L]
    {pos : 0 < n} {inv : NativeInventory 𝓘(ℝ, E n) M n pos} {Nmin : Fin 2 → ℕ}
    {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
    {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
    {d ds : RetainedSite n (inv.beforePulse + 1) → M → ℝ} {ε δ : ℝ}
    {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {code : Fin ((inv.beforePulse + 1) * colors n) → ℝ}
    {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ}
    {weak : Fin 4 → M → ReferenceAmbient n} {fields : ReferencePulseFields (f := f) weight weak}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _)}
    {B : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f := f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B}
    {parameter : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {names : Fin (criticalDim n - n) ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}
    {atlas : BufferedScalarAtlas L n M}
    {j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (E n)}
    {basis₀ : Module.Basis (Fin n) ℝ (E n)}
    {chart : L → M} {r δ₁ : ℝ} {δpos : 0 < δ₁}
    (cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g)
      (spray := spray) (fields := fields) j₀ basis₀ chart (registeredStressCoordinateMetric n)
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) r)
    (hr : 0 < r) {δhalf : δ₁ ≤ r / 2}
    (bank : (twoPartitionHalfRadius cbk hr).Anchors δ₁ δpos δhalf)
    {i : L} {site : MixedPhysicalSite Reg L n M} {xm : M} {a : ℝ}
    (R : OriginalSpatialSiteRoom (h := criticalDim n - n) site i j₀ (registeredStressCoordinateMetric n)
      (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g
          (originalCutoffBody atlas chart i)) k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g
          (originalCutoffBody atlas chart i)) k => nativeSamplingUnitBall k)) a xm)
    (trace : OriginalRadialRoomTrace (δ₁ := δ₁) bank R true)
    (j_r : Fin R.packet.count)
    (c : E n) (hc : c ∈ R.packet.window)
    (θ_r : nativeRadialBodies
      (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g
          (originalCutoffBody atlas chart i)) k => nativeSamplingUnitBall k)
      (R.packet.sheet j_r) (R.packet.arity j_r))
    {ε_sep floor cap_ang freq Bβ B_left I_row B_gram B_comp : ℝ} {ord : ℕ}
    (hsep : Endpoint.SpectralSeparated (R.packet.fieldRatio j_r c θ_r) ε_sep)
    (hinv : FullMetricRowJetPrice (R.normal.metric c) ord I_row (R.normal.row c))
    (hStageA :
      ∀ (room : cbk.rooms i true) (k : (cbk.template i true room).centers),
        let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) ×
            (E (criticalDim n - n) →L[ℝ] E (criticalDim n - n)) =>
          (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q,
               outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q))
        ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions (E (criticalDim n - n)),
          z_anc ∈ (cbk.template i true room).window k →
          ∀ w, dist w (nominal z_anc.val) ≤ r / 2 →
            ∀ scale ∈ Icc (0 : ℝ) (r / 2),
            ∀ t ∈ nativeSamplingUnitBall ((cbk.template i true room).cell k).d,
            ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
              let pt := (w, ((cbk.template i true room).cell k).sectionPoint w + scale • t)
              let ξ := ((cbk.template i true room).source k.val).chart (1, ((cbk.template i true room).cell k).angle pt)
              let gain := radialGainFactor n α / α
              (∀ u : E n,
                floor * ‖u‖ ^ 2 ≤ markHessianForm (α • ((cbk.template i true room).cell k).hessian pt)
                  (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM u u) ∧
              ‖markHessianForm (α • ((cbk.template i true room).cell k).hessian pt)
                (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM‖ ≤ cap_ang ∧
              ‖markHessianForm (α • ((cbk.template i true room).cell k).hessian pt)
                (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM‖ ≤ cap_ang ∧
              ‖α • ξ‖ ≤ freq ∧
              ‖(fun l : Fin 2 => gain • ((cbk.template i true room).cell k).right pt l)‖ ≤ Bβ ∧
              (∀ l : Fin 2, ‖gain⁻¹ • ((cbk.template i true room).cell k).left pt l‖ ≤ B_left))
    (hStageB :
      ∀ (room : cbk.rooms i true) (k : (cbk.template i true room).centers),
        let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) ×
            (E (criticalDim n - n) →L[ℝ] E (criticalDim n - n)) =>
          (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q,
               outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q))
        ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions (E (criticalDim n - n)),
          z_anc ∈ (cbk.template i true room).window k →
          ∀ w, dist w (nominal z_anc.val) ≤ r / 2 →
            (∃ R_inv : E (criticalDim n - n) →L[ℝ] StressCoordinateModel n,
              w.2.1.comp R_inv = ContinuousLinearMap.id ℝ (E (criticalDim n - n)) ∧ ‖R_inv‖ ≤ I_row) →
            ∀ scale ∈ Icc (0 : ℝ) (r / 2),
            ∀ t ∈ nativeSamplingUnitBall ((cbk.template i true room).cell k).d,
            ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
              let pt := (w, ((cbk.template i true room).cell k).sectionPoint w + scale • t)
              let ξ := ((cbk.template i true room).source k.val).chart (1, ((cbk.template i true room).cell k).angle pt)
              let pair := nativePhysicalPair j₀ (registeredStressCoordinateMetric n)
                (EuclideanSpace.basisFun (Fin n) ℝ).toBasis w.2.1 w.2.2 ξ
                (((cbk.template i true room).cell k).right pt) (((cbk.template i true room).cell k).left pt)
              gramPriceMajorant n (α • phaseRowGram pair.1 pair.2) ≤ B_gram ∧
              ContinuousLinearMap.opNorm (E := StrongDual ℝ (w.2.1).ker) (F := StrongDual ℝ (E n))
                (σ₁₂ := RingHom.id ℝ) (mixedStressRangeSection j₀ w.2.1 (α • ξ)) ≤ B_comp) :
    ∃ (yc : E n)
      (P_α : MaterialHaarRoom
        (fun (_ : nominalUnitChartCore (f := f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
            (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g
            (originalCutoffBody atlas chart i)) k => (volume : Measure (NativeMarkSource 96 k)))
        (fun (_ : nominalUnitChartCore (f := f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
            (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g
            (originalCutoffBody atlas chart i)) k => nativeSamplingUnitBall k)
        R.normal yc)
      (j_slot : Fin P_α.count) (hc' : c ∈ P_α.window)
      (t : nativeSamplingUnitBall (P_α.arity j_slot)),
      P_α.window = R.packet.window ∧
      Nonempty (SlotInverseConditioning P_α j_slot c hc' t ε_sep floor cap_ang B_gram B_comp B_left) ∧
      (P_α.original j_slot).frequency (c, (P_α.original j_slot).offset c + P_α.samplingRadius • t.val) =
        (R.packet.original j_r).frequency (c, (R.packet.original j_r).offset c + R.packet.samplingRadius • θ_r.val) ∧
      ‖(P_α.original j_slot).frequency (c, (P_α.original j_slot).offset c + P_α.samplingRadius • t.val)‖ ≤ freq ∧
      ‖(P_α.original j_slot).angular.right (c, (P_α.original j_slot).offset c + P_α.samplingRadius • t.val)‖ ≤ Bβ :=
  slotConditioning_of_halfRadius_book (twoPartitionHalfRadius cbk hr) bank R trace
    j_r c hc θ_r hsep hinv hStageA hStageB

/-- **Generic Local Phase Extension to `rim.affine` Pointwise Agreement**:
For ANY `D : LocalMaterialPhase n M` with `D.chart = site.chart o`, `D.phase = GaussianPrimary.phase ξ c`,
and `closedBall c (w / 2) ⊆ D.body`, ANY `ext : MaterialPhaseExtension D` agrees pointwise (`Set.EqOn`)
with `(rim.affine site.center site.scale o ξ (-(ξ c))).phase` on `(site.chart o).symm '' closedBall c (w / 2)`.
Covers BOTH Band 0 (`(src₀ j).extension`) AND Band 1 (`twoPartitionWideBand1Phase`) identically! -/
theorem localPhaseExtension_eqOn_rim_affine
    {n : ℕ} {M : Type uM} {L : Type uL}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L]
    (site : MixedPhysicalSite Reg L n M)
    (rim : MaterialPhaseCollar site.atlas site.window)
    (o : L) (c : E n) (ξ : StrongDual ℝ (E n)) (w : Pos)
    (P_loc : LocalMaterialPhase n M) (ext : MaterialPhaseExtension P_loc)
    (hChart : P_loc.chart = site.chart o)
    (hPhase : P_loc.phase = GaussianPrimary.phase ξ c)
    (hBallBody : Metric.closedBall c ((w : ℝ) / 2) ⊆ P_loc.body)
    (hBallWin : (site.chart o).symm '' Metric.closedBall c ((w : ℝ) / 2) ⊆ site.window o) :
    Set.EqOn ext.phase
      (rim.affine site.center site.scale o ξ (-(ξ c))).phase
      ((site.chart o).symm '' Metric.closedBall c ((w : ℝ) / 2)) := by
  rintro _ ⟨z, hz, rfl⟩
  have hzD : z ∈ P_loc.body := hBallBody hz
  have hzTgt : z ∈ (site.chart o).target := by
    rw [← hChart]
    exact P_loc.inChart (P_loc.bodyIn hzD)
  have h1 : ext.phase ((site.chart o).symm z) = ξ z + (-(ξ c)) := by
    have hA := ext.agrees (ext.bodyIn hzD)
    change ext.phase (P_loc.chart.symm z) = P_loc.phase z at hA
    rw [hChart, hPhase] at hA
    rw [hA]
    change ξ (z - c) = ξ z + (-(ξ c))
    rw [map_sub, sub_eq_add_neg]
  have hpWin : (site.chart o).symm z ∈ site.window o := hBallWin ⟨z, hz, rfl⟩
  have hpRim : (site.chart o).symm z ∈ rim.body o := interior_subset (rim.protects o hpWin)
  have hzRimBody : z ∈ (rim.localAffine site.center site.scale o ξ (-(ξ c))).body :=
    ⟨(site.chart o).symm z, hpRim, (site.chart o).right_inv hzTgt⟩
  have h2 : (rim.affine site.center site.scale o ξ (-(ξ c))).phase ((site.chart o).symm z) =
      ξ z + (-(ξ c)) := by
    exact (rim.affine site.center site.scale o ξ (-(ξ c))).agrees
      ((rim.affine site.center site.scale o ξ (-(ξ c))).bodyIn hzRimBody)
  exact h1.trans h2.symm

private lemma mk_keySlotConditioningWitness
    {n : ℕ} {M : Type uM} {L : Type uL}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L]
    (j : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (E n))
    (site : MixedPhysicalSite Reg L n M)
    (rim : MaterialPhaseCollar site.atlas site.window)
    (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (keyOwner : Reg → L) (keyCenter : Reg → E n) (keyScale : Reg → Pos)
    (stage : ℕ) (par : PhysicalFeedbackParameters n stage)
    (ord : ℕ) (w : Pos)
    {floor cap_ang B_row I_row : ℝ} {freq : ℝ≥0} {Bβ cG G₀ B_gram B_comp B_left : ℝ}
    (key : Reg)
    (x_exp : ℝ)
    (hband : x_exp = blockExponent stage ∨ x_exp = blockExponent stage + 2 * par.β)
    (hdEq : (keyScale key : ℝ) = Real.sqrt (site.amplitude ^ x_exp))
    (hwaveEq : wave key = (keyScale key : ℝ) ^ 2)
    (hδLe : site.δ ≤ (keyScale key : ℝ) ^ 2)
    (Host : Type)
    (law : Host → ∀ l, Measure (NativeMarkSource 96 l))
    (body : Host → ∀ l, Set (NativeMarkSource 96 l))
    (yc : E n)
    (N₁ : NormalMeanChart (StressCoordinateModel n) (criticalDim n - n) site.reference (site.chart (keyOwner key)) site.σ)
    (P : MaterialHaarRoom law body N₁ yc)
    (j_slot : Fin P.count)
    (hc : keyCenter key ∈ P.window)
    (t : body (P.sheet j_slot) (P.arity j_slot))
    (t_row R₀ R_B F₀ E₀ : ℝ)
    (hmet : N₁.metric = (fun _ => registeredStressCoordinateMetric n))
    (hstress : N₁.stress = j)
    (hcond : Nonempty (SlotInverseConditioning P j_slot (keyCenter key) hc t
      (site.amplitude ^ par.η) floor cap_ang B_gram B_comp B_left))
    (hfreqBd : ‖(P.original j_slot).frequency
      (keyCenter key, (P.original j_slot).offset (keyCenter key) + P.samplingRadius • t.val)‖ ≤ (freq : ℝ))
    (hrightBd : ‖(P.original j_slot).angular.right
      (keyCenter key, (P.original j_slot).offset (keyCenter key) + P.samplingRadius • t.val)‖ ≤ Bβ)
    (hrow : PurchasedNormalRowBounds N₁ (registeredStressCoordinateMetric n) ord P.window t_row B_row I_row)
    (hwle : (w : ℝ) ≤ 2 * t_row)
    (hphase : Set.EqOn (phase key)
      (rim.affine site.center site.scale (keyOwner key)
        ((P.original j_slot).frequency
          (keyCenter key, (P.original j_slot).offset (keyCenter key) + P.samplingRadius • t.val))
        (-((P.original j_slot).frequency
          (keyCenter key, (P.original j_slot).offset (keyCenter key) + P.samplingRadius • t.val)
          (keyCenter key)))).phase
      ((site.chart (keyOwner key)).symm '' Metric.closedBall (keyCenter key) ((w : ℝ) / 2)))
    (hgeom : PhysicalSourceRowGeometry N₁.stress site.slope
      (site.G ∘ ((site.chart (keyOwner key)).symm : E n → M))
      N₁.frame (fun _ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E (criticalDim n - n)))
      (P.window ∩ (site.chart (keyOwner key)).target) (P.window ∩ (site.chart (keyOwner key)).target)
      w 1 ord cG G₀ R₀ R_B F₀ E₀)
    (hwinObs : P.window ⊆ site.obs (keyOwner key))
    (hballWin : Metric.closedBall (keyCenter key) ((w : ℝ) / 2) ⊆ P.window) :
    KeySlotConditioningWitness.{uM, uL, 0} j site rim phase wave keyOwner keyCenter keyScale
      stage par ord w floor cap_ang B_row I_row freq Bβ cG G₀ B_gram B_comp B_left key :=
  ⟨x_exp, hband, hdEq, hwaveEq, hδLe, Host, law, body, yc, N₁, P, j_slot, hc, t,
    t_row, R₀, R_B, F₀, E₀, hmet, hstress, hcond, hfreqBd, hrightBd,
    hrow, hwle, hphase, hgeom, hwinObs, hballWin⟩

/-- **One-Call `KeySlotConditioningWitness` Assembler (`keySlotConditioningWitness_of_radialRoom`)**:
Combines `slotConditioning_of_originalRadialRoomTrace`, `physicalSourceRowGeometry_of_normalMeanChart`,
and `localPhaseExtension_eqOn_rim_affine` to construct `KeySlotConditioningWitness.{uM, uL, 0}`
directly for ANY Band-0 or Band-1 key whose room carries `OriginalRadialRoomTrace`,
`SpectralSeparated`, `PurchasedNormalRowBounds`, `FirstArrayOrderAt` map bounds, and a local
affine phase extension covering `closedBall c (w / 2)`! -/
theorem keySlotConditioningWitness_of_radialRoom
    {n : ℕ} {M : Type uM} {L : Type uL}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [DecidableEq L]
    {pos : 0 < n} {inv : NativeInventory 𝓘(ℝ, E n) M n pos} {Nmin : Fin 2 → ℕ}
    {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
    {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
    {d ds : RetainedSite n (inv.beforePulse + 1) → M → ℝ} {ε δ : ℝ}
    {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {code : Fin ((inv.beforePulse + 1) * colors n) → ℝ}
    {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ}
    {weak : Fin 4 → M → ReferenceAmbient n} {fields : ReferencePulseFields (f := f) weight weak}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _)}
    {B : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f := f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B}
    {parameter : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {names : Fin (criticalDim n - n) ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}
    {atlas : BufferedScalarAtlas L n M}
    {j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (E n)}
    {basis₀ : Module.Basis (Fin n) ℝ (E n)}
    {chart : L → M} {r δ₁ : ℝ} {δpos : 0 < δ₁}
    (cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g)
      (spray := spray) (fields := fields) j₀ basis₀ chart (registeredStressCoordinateMetric n)
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) r)
    (hr : 0 < r) {δhalf : δ₁ ≤ r / 2}
    (bank : (twoPartitionHalfRadius cbk hr).Anchors δ₁ δpos δhalf)
    {site : MixedPhysicalSite Reg L n M}
    (rim : MaterialPhaseCollar site.atlas site.window)
    (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (keyOwner : Reg → L) (keyCenter : Reg → E n) (keyScale : Reg → Pos)
    (stage : ℕ) (par : PhysicalFeedbackParameters n stage)
    (ord : ℕ) (w : Pos)
    {floor cap_ang B_row I_row : ℝ} {freq : ℝ≥0} {Bβ cG G₀ B_gram B_comp B_left : ℝ}
    (hcG : 0 < cG)
    (key : Reg)
    {x_exp : ℝ} (hband : x_exp = blockExponent stage ∨ x_exp = blockExponent stage + 2 * par.β)
    (hdEq : (keyScale key : ℝ) = Real.sqrt (site.amplitude ^ x_exp))
    (hwaveEq : wave key = (keyScale key : ℝ) ^ 2)
    (hsiteExp : site.exponent = blockExponent stage + 2 * par.β)
    {xm : M} {a_rad : ℝ}
    (R : OriginalSpatialSiteRoom (h := criticalDim n - n) site (keyOwner key) j₀ (registeredStressCoordinateMetric n)
      (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (keyOwner key)) j₀ g
          (originalCutoffBody atlas chart (keyOwner key))) k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (keyOwner key)) j₀ g
          (originalCutoffBody atlas chart (keyOwner key))) k => nativeSamplingUnitBall k)) a_rad xm)
    (trace : OriginalRadialRoomTrace (δ₁ := δ₁) bank R true)
    (j_r : Fin R.packet.count)
    (hc : keyCenter key ∈ R.packet.window)
    (θ_r : nativeRadialBodies
      (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (keyOwner key)) j₀ g
          (originalCutoffBody atlas chart (keyOwner key))) k => nativeSamplingUnitBall k)
      (R.packet.sheet j_r) (R.packet.arity j_r))
    (hsep : Endpoint.SpectralSeparated (R.packet.fieldRatio j_r (keyCenter key) θ_r) (site.amplitude ^ par.η))
    {t_row : ℝ}
    (hRowBounds : PurchasedNormalRowBounds R.normal (registeredStressCoordinateMetric n) ord R.packet.window
      t_row B_row I_row)
    (hWle2t : (w : ℝ) ≤ 2 * t_row)
    (hWinObs : R.packet.window ⊆ site.obs (keyOwner key))
    (hBallWin : Metric.closedBall (keyCenter key) ((w : ℝ) / 2) ⊆ R.packet.window)
    (hPhaseEq : Set.EqOn (phase key)
      (rim.affine site.center site.scale (keyOwner key)
        ((R.packet.original j_r).frequency
          (keyCenter key, (R.packet.original j_r).offset (keyCenter key) + R.packet.samplingRadius • θ_r.val))
        (-((R.packet.original j_r).frequency
          (keyCenter key, (R.packet.original j_r).offset (keyCenter key) + R.packet.samplingRadius • θ_r.val)
          (keyCenter key)))).phase
      ((site.chart (keyOwner key)).symm '' Metric.closedBall (keyCenter key) ((w : ℝ) / 2)))
    (hGram : ∀ z ∈ R.packet.window ∩ (site.chart (keyOwner key)).target, ∀ v : E n,
      cG * ‖v‖ ^ 2 ≤ ‖fderiv ℝ (site.G ∘ ((site.chart (keyOwner key)).symm : E n → M)) z v‖ ^ 2)
    (hPos : ∀ k ≤ ord, ∀ z ∈ R.packet.window ∩ (site.chart (keyOwner key)).target,
      (w : ℝ) ^ k * ‖iteratedFDeriv ℝ (k + 1) (site.G ∘ ((site.chart (keyOwner key)).symm : E n → M)) z‖ ≤ G₀)
    (hStageA :
      ∀ (room : cbk.rooms (keyOwner key) true) (k : (cbk.template (keyOwner key) true room).centers),
        let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) ×
            (E (criticalDim n - n) →L[ℝ] E (criticalDim n - n)) =>
          (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart (keyOwner key)) j₀ w.1)) q,
               outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart (keyOwner key)) j₀ w.1)) q))
        ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions (E (criticalDim n - n)),
          z_anc ∈ (cbk.template (keyOwner key) true room).window k →
          ∀ w_pt, dist w_pt (nominal z_anc.val) ≤ r / 2 →
            ∀ scale ∈ Icc (0 : ℝ) (r / 2),
            ∀ t ∈ nativeSamplingUnitBall ((cbk.template (keyOwner key) true room).cell k).d,
            ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
              let pt := (w_pt, ((cbk.template (keyOwner key) true room).cell k).sectionPoint w_pt + scale • t)
              let ξ := ((cbk.template (keyOwner key) true room).source k.val).chart
                (1, ((cbk.template (keyOwner key) true room).cell k).angle pt)
              let gain := radialGainFactor n α / α
              (∀ u : E n,
                floor * ‖u‖ ^ 2 ≤ markHessianForm (α • ((cbk.template (keyOwner key) true room).cell k).hessian pt)
                  (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM u u) ∧
              ‖markHessianForm (α • ((cbk.template (keyOwner key) true room).cell k).hessian pt)
                (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM‖ ≤ cap_ang ∧
              ‖markHessianForm (α • ((cbk.template (keyOwner key) true room).cell k).hessian pt)
                (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM‖ ≤ cap_ang ∧
              ‖α • ξ‖ ≤ (freq : ℝ) ∧
              ‖(fun l : Fin 2 => gain • ((cbk.template (keyOwner key) true room).cell k).right pt l)‖ ≤ Bβ ∧
              (∀ l : Fin 2, ‖gain⁻¹ • ((cbk.template (keyOwner key) true room).cell k).left pt l‖ ≤ B_left))
    (hStageB :
      ∀ (room : cbk.rooms (keyOwner key) true) (k : (cbk.template (keyOwner key) true room).centers),
        let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) ×
            (E (criticalDim n - n) →L[ℝ] E (criticalDim n - n)) =>
          (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart (keyOwner key)) j₀ w.1)) q,
               outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart (keyOwner key)) j₀ w.1)) q))
        ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions (E (criticalDim n - n)),
          z_anc ∈ (cbk.template (keyOwner key) true room).window k →
          ∀ w_pt, dist w_pt (nominal z_anc.val) ≤ r / 2 →
            (∃ R_inv : E (criticalDim n - n) →L[ℝ] StressCoordinateModel n,
              w_pt.2.1.comp R_inv = ContinuousLinearMap.id ℝ (E (criticalDim n - n)) ∧ ‖R_inv‖ ≤ I_row) →
            ∀ scale ∈ Icc (0 : ℝ) (r / 2),
            ∀ t ∈ nativeSamplingUnitBall ((cbk.template (keyOwner key) true room).cell k).d,
            ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
              let pt := (w_pt, ((cbk.template (keyOwner key) true room).cell k).sectionPoint w_pt + scale • t)
              let ξ := ((cbk.template (keyOwner key) true room).source k.val).chart
                (1, ((cbk.template (keyOwner key) true room).cell k).angle pt)
              let pair := nativePhysicalPair j₀ (registeredStressCoordinateMetric n)
                (EuclideanSpace.basisFun (Fin n) ℝ).toBasis w_pt.2.1 w_pt.2.2 ξ
                (((cbk.template (keyOwner key) true room).cell k).right pt)
                (((cbk.template (keyOwner key) true room).cell k).left pt)
              gramPriceMajorant n (α • phaseRowGram pair.1 pair.2) ≤ B_gram ∧
              ContinuousLinearMap.opNorm (E := StrongDual ℝ (w_pt.2.1).ker) (F := StrongDual ℝ (E n))
                (σ₁₂ := RingHom.id ℝ) (mixedStressRangeSection j₀ w_pt.2.1 (α • ξ)) ≤ B_comp) :
    KeySlotConditioningWitness.{uM, uL, 0} j₀ site rim phase wave keyOwner keyCenter keyScale
      stage par ord w floor cap_ang B_row I_row freq Bβ cG G₀ B_gram B_comp B_left key := by
  have hinv_c : FullMetricRowJetPrice (R.normal.metric (keyCenter key)) ord I_row (R.normal.row (keyCenter key)) := by
    rw [R.metric_eq]
    have h513 := hRowBounds.1 (keyCenter key) hc
    exact ⟨h513.1, h513.2.1, h513.2.2.1, fun k hk => h513.2.2.2 k (hk.trans (Nat.le_add_right ord 513))⟩
  obtain ⟨yc, P_α, j_slot, hc', t_cell, hwinEq, hcond, hfreqEq, hfreqBd, hrightBd⟩ :=
    slotConditioning_of_originalRadialRoomTrace cbk hr bank R trace j_r (keyCenter key) hc θ_r
      hsep hinv_c hStageA hStageB
  have hδLe : site.δ ≤ (keyScale key : ℝ) ^ 2 := by
    rw [hdEq, Real.sq_sqrt (Real.rpow_nonneg site.positive.le _)]
    change site.amplitude ^ site.exponent ≤ site.amplitude ^ x_exp
    rw [hsiteExp]
    apply Real.rpow_le_rpow_of_exponent_ge site.positive site.small
    rcases hband with rfl | rfl
    · linarith only [par.beta_pos]
    · exact le_rfl
  let Ω := P_α.window ∩ (site.chart (keyOwner key)).target
  have hΩopen : IsOpen Ω := P_α.openWindow.inter (site.chart (keyOwner key)).open_target
  have hΩsubDom : Ω ⊆ R.normal.domain := Set.inter_subset_left.trans P_α.inDomain
  have hΩsubWin : Ω ⊆ R.packet.window := Set.inter_subset_left.trans (hwinEq.le)
  have hΩeq : Ω = R.packet.window ∩ (site.chart (keyOwner key)).target := by
    dsimp only [Ω]; rw [hwinEq]
  have hGeom := physicalSourceRowGeometry_of_normalMeanChart site (keyOwner key) R.normal
    (registeredStressCoordinateMetric n) hRowBounds Ω hΩopen hΩsubDom hΩsubWin w hWle2t hcG
    (by rw [hΩeq]; exact hGram) (by rw [hΩeq]; exact hPos)
  have hRowP : PurchasedNormalRowBounds R.normal (registeredStressCoordinateMetric n) ord P_α.window t_row B_row I_row :=
    hwinEq.symm ▸ hRowBounds
  have hWinObsP : P_α.window ⊆ site.obs (keyOwner key) := hwinEq.symm ▸ hWinObs
  have hBallWinP : Metric.closedBall (keyCenter key) ((w : ℝ) / 2) ⊆ P_α.window := hwinEq.symm ▸ hBallWin
  have hPhaseP : Set.EqOn (phase key)
      (rim.affine site.center site.scale (keyOwner key)
        ((P_α.original j_slot).frequency
          (keyCenter key, (P_α.original j_slot).offset (keyCenter key) + P_α.samplingRadius • t_cell.val))
        (-((P_α.original j_slot).frequency
          (keyCenter key, (P_α.original j_slot).offset (keyCenter key) + P_α.samplingRadius • t_cell.val)
          (keyCenter key)))).phase
      ((site.chart (keyOwner key)).symm '' Metric.closedBall (keyCenter key) ((w : ℝ) / 2)) := by
    rw [hfreqEq]
    exact hPhaseEq
  exact mk_keySlotConditioningWitness j₀ site rim phase wave keyOwner keyCenter keyScale
    stage par ord w key x_exp hband hdEq hwaveEq hδLe
    _ _ _ yc R.normal P_α j_slot hc' t_cell t_row
    ((∑ l : Fin (criticalDim n - n), ‖physicalNormalColumnRead R.normal.stress l‖) * B_row)
    (1 + I_row) 2 1
    R.metric_eq R.tensor_eq hcond hfreqBd hrightBd
    hRowP hWle2t hPhaseP hGeom hWinObsP hBallWinP

end ConditioningTraceBridge


end CriticalEmbedding.Feedback.Neon2MainSlotConditioningTrace
