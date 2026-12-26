import CriticalEmbedding.Feedback.Neon2MainSlotConditioning
import CriticalEmbedding.Coefficients.NativeAngularSheetMeans

/-!
# Low-Dependency Core Helpers for `Neon2MainSlotConditioningTrace` (`Neon2MainSlotConditioningTraceCore`)

Zero-`cbk`, zero-`twoPartitionHalfRadius`, zero-`OriginalTerminalTemplates` helpers for building a
1-slot radially scaled `MaterialHaarRoom` and `SlotInverseConditioning` witness from a paid
`NativeMarkedCell` box whose `NormalMeanChart` satisfies `hstress : N.stress = j₀`.

Crucially, `build_cell_room_of_paid_cell` eliminates `hstress : N.stress = j₀` via `cases hstress`
BEFORE invoking `frozen_purchased_angular_field` (whose `source` and `works` parameters require
`N.stress` definitionally), eliminating the 225s `whnf` unification failure completely.
-/

noncomputable section

set_option autoImplicit false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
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
open CriticalEmbedding.Coefficients.NativeStress
open CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.NewBatch06
open CriticalEmbedding.Coefficients
open CriticalEmbedding.Coefficients.FlagStarRows
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback.Neon2SlotConditioningAlgebra
open CriticalEmbedding.Feedback.Neon2DelayedHermiteSlotSolver
open CriticalEmbedding.Feedback.Neon2MainSlotConditioning

universe uM

theorem forall_of_equiv_apply {α β : Type*} (e : α ≃ β) {P : β → Prop}
    (h : ∀ a : α, P (e a)) (b : β) : P b := by
  have h1 := h (e.symm b)
  rw [e.apply_symm_apply] at h1
  exact h1

lemma heq_apply_eq {α : ℕ → Type*} {β : Type*} {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    {f₁ : α k₁ → β} {f₂ : α k₂ → β} (hf : HEq f₁ f₂)
    {x₁ : α k₁} {x₂ : α k₂} (hx : HEq x₁ x₂) : f₁ x₁ = f₂ x₂ := by
  cases hk
  cases hf
  cases hx
  rfl

lemma complexColumnMark_one_mul_one {n qFrame : ℕ} {M Vg : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
    {Fₙ : M → E (criticalDim n)} {eₙ : OpenPartialHomeomorph M (E n)} {scaleₙ : ℝ}
    (N : NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ)
    (z : E n) (ξ r₀ r₁ : StrongDual ℝ (E n)) (m : ℝ) {lhs : MeanAngularMark n}
    (h : lhs = N.complexColumnMark z ξ r₀ r₁ (1 * m * 1)) :
    lhs = N.complexColumnMark z ξ r₀ r₁ m := by
  rw [h, one_mul, mul_one]

lemma nativePhysicalRatio_of_stress_metric_eq {n : ℕ} {S : Type}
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

lemma pencil_ker_finrank_of_stress_eq {n : ℕ} {S : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {s₁ s₂ : S ≃ₗ[ℝ] SymmetricSquare (E n)} (hs : s₁ = s₂)
    (row : S →L[ℝ] E (criticalDim n - n)) (ξ : StrongDual ℝ (E n))
    (h : Module.finrank ℝ (mixedStressPencil s₂ row ξ).ker = 2) :
    Module.finrank ℝ (mixedStressPencil s₁ row ξ).ker = 2 := by
  subst hs; exact h

lemma scaled_cell_conditioning_pack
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
    (hsep : Endpoint.SpectralSeparated
      (nativePhysicalRatio N.stress (N.metric c) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (N.row c) (fderiv ℝ N.row c) ξ₀ r₀ l₀ H₀) ε)
    (hcorank₀ : Module.finrank ℝ (mixedStressPencil N.stress (N.row c) ξ₀).ker = 2)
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
  · have hsepP : Endpoint.SpectralSeparated (P.slotFieldRatio j_slot c t) ε := by
      have hrat : P.slotFieldRatio j_slot c t =
          nativePhysicalRatio N.stress (N.metric c) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
            (N.row c) (fderiv ℝ N.row c) ξ₀ r₀ l₀ H₀ := by
        dsimp only [MaterialHaarRoom.slotFieldRatio]
        rw [hfreq, hright, hleft, hhess, hstd]
      exact hrat.symm ▸ hsep
    have hcorP : Module.finrank ℝ (mixedStressPencil N.stress (N.row c)
        ((P.original j_slot).frequency (c, (P.original j_slot).offset c + P.samplingRadius • t.val))).ker = 2 := by
      rw [hfreq]
      exact hcorank₀
    refine slotInverseConditioning_of_scaled_cell P hstd α hα j_slot c hc t
      ε floor cap_ang B_gram B_comp B_left hsepP hcorP ?_ ?_ ?_ ?_ ?_ ?_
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

private lemma frozen_purchased_angular_field_right {n qFrame : ℕ} {M : Type*} {Fibre : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]
    {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
    {N : NormalMeanChart Fibre qFrame F e σ} {y : E n} {hy : y ∈ N.domain}
    {A P K κ : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [Fintype κ] [DecidableEq κ]
    {C₀ : Fibre →L[ℝ] E qFrame} {dC₀ : E n →L[ℝ] Fibre →L[ℝ] E qFrame}
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre)
    (basis : Module.Basis (Fin n) ℝ (E n))
    (source : NativeCubicCenter 96 N.stress metric basis C₀ dC₀ P K κ)
    (cell : NativeMarkedCell 96 A P (E n) Fibre (E qFrame) (Fin n))
    (stem : A) (opened : IsOpen cell.guard) (smooth : cell.smoothOnGuard)
    {μ : Measure (NativeMarkSource 96 cell.d)} {L₀ : Set (NativeMarkSource 96 cell.d)}
    (works : cell.works N.stress metric basis source μ L₀ (frozen_mean_jet N stem y))
    (hpos : ∀ w : Fibre, w ≠ 0 → 0 < metric w w)
    (p : E n × NativeMarkSource 96 cell.d) :
    (frozen_purchased_angular_field (N := N) (hy := hy) metric basis source cell stem opened smooth works hpos).right p =
      cell.right (frozen_mean_point (N := N) cell stem p) := rfl

private lemma frozen_purchased_angular_field_left {n qFrame : ℕ} {M : Type*} {Fibre : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]
    {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
    {N : NormalMeanChart Fibre qFrame F e σ} {y : E n} {hy : y ∈ N.domain}
    {A P K κ : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [Fintype κ] [DecidableEq κ]
    {C₀ : Fibre →L[ℝ] E qFrame} {dC₀ : E n →L[ℝ] Fibre →L[ℝ] E qFrame}
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre)
    (basis : Module.Basis (Fin n) ℝ (E n))
    (source : NativeCubicCenter 96 N.stress metric basis C₀ dC₀ P K κ)
    (cell : NativeMarkedCell 96 A P (E n) Fibre (E qFrame) (Fin n))
    (stem : A) (opened : IsOpen cell.guard) (smooth : cell.smoothOnGuard)
    {μ : Measure (NativeMarkSource 96 cell.d)} {L₀ : Set (NativeMarkSource 96 cell.d)}
    (works : cell.works N.stress metric basis source μ L₀ (frozen_mean_jet N stem y))
    (hpos : ∀ w : Fibre, w ≠ 0 → 0 < metric w w)
    (p : E n × NativeMarkSource 96 cell.d) :
    (frozen_purchased_angular_field (N := N) (hy := hy) metric basis source cell stem opened smooth works hpos).left p =
      cell.left (frozen_mean_point (N := N) cell stem p) := rfl

private lemma frozen_purchased_angular_field_hessian {n qFrame : ℕ} {M : Type*} {Fibre : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]
    {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
    {N : NormalMeanChart Fibre qFrame F e σ} {y : E n} {hy : y ∈ N.domain}
    {A P K κ : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [Fintype κ] [DecidableEq κ]
    {C₀ : Fibre →L[ℝ] E qFrame} {dC₀ : E n →L[ℝ] Fibre →L[ℝ] E qFrame}
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre)
    (basis : Module.Basis (Fin n) ℝ (E n))
    (source : NativeCubicCenter 96 N.stress metric basis C₀ dC₀ P K κ)
    (cell : NativeMarkedCell 96 A P (E n) Fibre (E qFrame) (Fin n))
    (stem : A) (opened : IsOpen cell.guard) (smooth : cell.smoothOnGuard)
    {μ : Measure (NativeMarkSource 96 cell.d)} {L₀ : Set (NativeMarkSource 96 cell.d)}
    (works : cell.works N.stress metric basis source μ L₀ (frozen_mean_jet N stem y))
    (hpos : ∀ w : Fibre, w ≠ 0 → 0 < metric w w)
    (p : E n × NativeMarkSource 96 cell.d) :
    (frozen_purchased_angular_field (N := N) (hy := hy) metric basis source cell stem opened smooth works hpos).hessian p =
      cell.hessian (frozen_mean_point (N := N) cell stem p) := rfl

/-- Builds the 1-slot radially scaled `MaterialHaarRoom` & `SlotInverseConditioning` directly from
a paid `NativeMarkedCell` + `NativeCubicCenter` box by eliminating `hstress : N.stress = j₀` via
`cases hstress` BEFORE calling `frozen_purchased_angular_field`. -/
lemma build_cell_room_of_paid_cell
    {n : ℕ} {M : Type uM}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    {Fₙ : M → E (criticalDim n)} {eₙ : OpenPartialHomeomorph M (E n)} {scaleₙ : ℝ}
    {H : Type*} {μ : H → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : H → ∀ k, Set (NativeMarkSource 96 k)}
    {N : NormalMeanChart (StressCoordinateModel n) (criticalDim n - n) Fₙ eₙ scaleₙ} {y : E n}
    (P_old : MaterialHaarRoom μ body N y)
    {j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (E n)}
    (hstress : N.stress = j₀)
    {met : StressCoordinateModel n ≃L[ℝ] StrongDual ℝ (StressCoordinateModel n)}
    (hmetPos : ∀ w : StressCoordinateModel n, w ≠ 0 → 0 < met w w)
    {A P_sp K_sp κ : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup P_sp] [NormedSpace ℝ P_sp] [FiniteDimensional ℝ P_sp]
    [NormedAddCommGroup K_sp] [NormedSpace ℝ K_sp] [FiniteDimensional ℝ K_sp]
    [Fintype κ] [DecidableEq κ]
    {C₀ : StressCoordinateModel n →L[ℝ] E (criticalDim n - n)}
    {dC₀ : E n →L[ℝ] StressCoordinateModel n →L[ℝ] E (criticalDim n - n)}
    (sheet₀ : H)
    (src : NativeCubicCenter 96 j₀ met (EuclideanSpace.basisFun (Fin n) ℝ).toBasis C₀ dC₀ P_sp K_sp κ)
    (cell : NativeMarkedCell 96 A P_sp (E n) (StressCoordinateModel n) (E (criticalDim n - n)) (Fin n))
    (stem : A)
    (op_g : IsOpen cell.guard) (sm_g : cell.smoothOnGuard)
    {rad : ℝ} (hrad : 0 < rad)
    (hdom : Metric.ball y rad ⊆ N.domain)
    (hinto : P_old.window ⊆ Metric.ball y rad)
    (hscale_paid : P_old.samplingRadius ≤ cell.scale)
    (hworks : ∀ z ∈ Metric.ball y rad,
      cell.works j₀ met (EuclideanSpace.basisFun (Fin n) ℝ).toBasis src
        (μ sheet₀ cell.d) (body sheet₀ cell.d) (frozen_mean_jet N stem z))
    (mark_cell : E n → body sheet₀ cell.d → MeanAngularMark n)
    (hmark_eq : ∀ z ∈ P_old.window, ∀ t : body sheet₀ cell.d,
      let pt := (frozen_mean_jet N stem z, cell.sectionPoint (frozen_mean_jet N stem z) + P_old.samplingRadius • t.val)
      mark_cell z t = N.complexColumnMark z (src.chart (1, cell.angle pt)) (cell.right pt 0) (cell.right pt 1)
        (1 * nativeGaussianMass (markHessianForm (cell.hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM) * 1))
    (hmass : 0 < compactMaterialHaar (body sheet₀ cell.d) (μ sheet₀ cell.d) univ)
    (hinteg : ∀ z ∈ P_old.window, Integrable (fun t => N.primaryIntegrand z (mark_cell z t))
      (compactMaterialHaar (body sheet₀ cell.d) (μ sheet₀ cell.d)))
    (hreg : ContDiffOn ℝ ∞ (fun z => N.primaryColumn z
      (compactMaterialHaar (body sheet₀ cell.d) (μ sheet₀ cell.d)) (mark_cell z)) P_old.window)
    (α : ℝ) (hα : 0 < α)
    (c : E n) (hc : c ∈ P_old.window) (t_cell : body sheet₀ cell.d)
    (win_orig : Set (E n)) (hwin : P_old.window = win_orig)
    (target_freq : StrongDual ℝ (E n))
    (ε floor cap_ang freq Bβ B_gram B_comp B_left : ℝ)
    (hmet : N.metric c = met)
    (hfreq_tgt :
      let pt := (frozen_mean_jet N stem c, cell.sectionPoint (frozen_mean_jet N stem c) + P_old.samplingRadius • t_cell.val)
      α • src.chart (1, cell.angle pt) = target_freq)
    (hsep :
      let pt := (frozen_mean_jet N stem c, cell.sectionPoint (frozen_mean_jet N stem c) + P_old.samplingRadius • t_cell.val)
      Endpoint.SpectralSeparated
        (nativePhysicalRatio N.stress (N.metric c) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
          (N.row c) (fderiv ℝ N.row c) (src.chart (1, cell.angle pt))
          (cell.right pt) (cell.left pt) (cell.hessian pt)) ε)
    (hfloor_bd :
      let pt := (frozen_mean_jet N stem c, cell.sectionPoint (frozen_mean_jet N stem c) + P_old.samplingRadius • t_cell.val)
      ∀ u : E n, floor * ‖u‖ ^ 2 ≤
        markHessianForm (α • cell.hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM u u)
    (him_bd :
      let pt := (frozen_mean_jet N stem c, cell.sectionPoint (frozen_mean_jet N stem c) + P_old.samplingRadius • t_cell.val)
      ‖markHessianForm (α • cell.hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM‖ ≤ cap_ang)
    (hre_bd :
      let pt := (frozen_mean_jet N stem c, cell.sectionPoint (frozen_mean_jet N stem c) + P_old.samplingRadius • t_cell.val)
      ‖markHessianForm (α • cell.hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM‖ ≤ cap_ang)
    (hfreq_bd :
      let pt := (frozen_mean_jet N stem c, cell.sectionPoint (frozen_mean_jet N stem c) + P_old.samplingRadius • t_cell.val)
      ‖α • src.chart (1, cell.angle pt)‖ ≤ freq)
    (hright_bd :
      let pt := (frozen_mean_jet N stem c, cell.sectionPoint (frozen_mean_jet N stem c) + P_old.samplingRadius • t_cell.val)
      ‖(fun l : Fin 2 => (radialGainFactor n α / α) • cell.right pt l)‖ ≤ Bβ)
    (hleft_bd :
      let pt := (frozen_mean_jet N stem c, cell.sectionPoint (frozen_mean_jet N stem c) + P_old.samplingRadius • t_cell.val)
      ∀ i : Fin 2, ‖(radialGainFactor n α / α)⁻¹ • cell.left pt i‖ ≤ B_left)
    (hgram_bd :
      let pt := (frozen_mean_jet N stem c, cell.sectionPoint (frozen_mean_jet N stem c) + P_old.samplingRadius • t_cell.val)
      let pair := nativePhysicalPair j₀ met (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (N.row c) (fderiv ℝ N.row c)
        (src.chart (1, cell.angle pt)) (cell.right pt) (cell.left pt)
      gramPriceMajorant n (α • phaseRowGram pair.1 pair.2) ≤ B_gram)
    (hcomp_bd :
      let pt := (frozen_mean_jet N stem c, cell.sectionPoint (frozen_mean_jet N stem c) + P_old.samplingRadius • t_cell.val)
      ContinuousLinearMap.opNorm (E := StrongDual ℝ (N.row c).ker) (F := StrongDual ℝ (E n))
        (σ₁₂ := RingHom.id ℝ) (mixedStressRangeSection j₀ (N.row c) (α • src.chart (1, cell.angle pt))) ≤ B_comp) :
    ∃ (yc : E n) (P_α : MaterialHaarRoom μ body N yc)
      (j_slot' : Fin P_α.count) (hc' : c ∈ P_α.window) (t' : body (P_α.sheet j_slot') (P_α.arity j_slot')),
      P_α.window = win_orig ∧
      Nonempty (SlotInverseConditioning P_α j_slot' c hc' t' ε floor cap_ang B_gram B_comp B_left) ∧
      (P_α.original j_slot').frequency (c, (P_α.original j_slot').offset c + P_α.samplingRadius • t'.val) = target_freq ∧
      ‖(P_α.original j_slot').frequency (c, (P_α.original j_slot').offset c + P_α.samplingRadius • t'.val)‖ ≤ freq ∧
      ‖(P_α.original j_slot').angular.right (c, (P_α.original j_slot').offset c + P_α.samplingRadius • t'.val)‖ ≤ Bβ := by
  cases hstress
  let eb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let jet := frozen_mean_jet N stem
  let offset : E n → NativeMarkSource 96 cell.d := fun z => cell.sectionPoint (jet z)
  let freqFn : E n × NativeMarkSource 96 cell.d → StrongDual ℝ (E n) :=
    fun p => src.chart (1, cell.angle (frozen_mean_point (N := N) cell stem p))
  have hyc : y ∈ Metric.ball y rad := Metric.mem_ball_self hrad
  let G_ang := frozen_purchased_angular_field (N := N) (hy := hdom hyc)
    (metric := met) (basis := eb) (source := src) (cell := cell) (stem := stem)
    (opened := op_g) (smooth := sm_g) (works := hworks y hyc) hmetPos
  have hoffsetSmooth : ContDiffOn ℝ ∞ offset P_old.window := by
    intro z hz
    exact ((hworks z (hinto hz)).2.1.comp z
      ((frozen_mean_jet_smooth N stem).contDiffAt (N.openDomain.mem_nhds (hdom (hinto hz))))).contDiffWithinAt
  have hinside : ∀ z ∈ P_old.window, ∀ t : body sheet₀ cell.d,
      (z, offset z + P_old.samplingRadius • t.val) ∈ G_ang.guard := by
    intro z hz t
    have hfiber := (hworks z (hinto hz)).2.2.2.2.2.2.2.2.2.2.2.2.2
    exact ⟨hdom (hinto hz), (hfiber P_old.samplingRadius P_old.radius_pos hscale_paid).1 t.property⟩
  have hrealizes : ∀ z ∈ P_old.window, ∀ t : body sheet₀ cell.d,
      let p := (z, offset z + P_old.samplingRadius • t.val)
      mark_cell z t = N.complexColumnMark z (freqFn p) (G_ang.right p 0) (G_ang.right p 1) (G_ang.gaussianMass p) := by
    intro z hz t
    let pt := (jet z, offset z + P_old.samplingRadius • t.val)
    exact complexColumnMark_one_mul_one N z (src.chart (1, cell.angle pt)) (cell.right pt 0) (cell.right pt 1)
      (nativeGaussianMass (markHessianForm (cell.hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM))
      (hmark_eq z hz t)
  let P_cell : MaterialHaarRoom μ body N y :=
    { count := 1
      positiveCount := Nat.one_pos
      sheet := fun _ => sheet₀
      arity := fun _ => cell.d
      mark := fun _ => mark_cell
      graph := P_old.graph
      coordinates := P_old.coordinates
      window := P_old.window
      openWindow := P_old.openWindow
      atCenter := P_old.atCenter
      basis := eb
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
  let pt_c := (jet c, offset c + P_old.samplingRadius • t_cell.val)
  have hpt_c_guard : pt_c ∈ cell.guard :=
    ((hworks c (hinto hc)).2.2.2.2.2.2.2.2.2.2.2.2.2 P_old.samplingRadius P_old.radius_pos hscale_paid).1 t_cell.property
  have hcorank₀ : Module.finrank ℝ (mixedStressPencil N.stress (N.row c) (src.chart (1, cell.angle pt_c))).ker = 2 := by
    obtain ⟨hang, _, hiff⟩ := (hworks c (hinto hc)).2.2.2.2.2.2.2.2.2.2.2.2.1 pt_c hpt_c_guard
    exact ((hiff (cell.angle pt_c) hang).mpr rfl).1
  have hright_c : (P_cell.original 0).angular.right (c, (P_cell.original 0).offset c + P_cell.samplingRadius • t_cell.val) =
      cell.right pt_c :=
    frozen_purchased_angular_field_right (hy := hdom hyc) met eb src cell stem op_g sm_g (hworks y hyc) hmetPos
      (c, offset c + P_old.samplingRadius • t_cell.val)
  have hleft_c : (P_cell.original 0).angular.left (c, (P_cell.original 0).offset c + P_cell.samplingRadius • t_cell.val) =
      cell.left pt_c :=
    frozen_purchased_angular_field_left (hy := hdom hyc) met eb src cell stem op_g sm_g (hworks y hyc) hmetPos
      (c, offset c + P_old.samplingRadius • t_cell.val)
  have hhess_c : (P_cell.original 0).angular.hessian (c, (P_cell.original 0).offset c + P_cell.samplingRadius • t_cell.val) =
      cell.hessian pt_c :=
    frozen_purchased_angular_field_hessian (hy := hdom hyc) met eb src cell stem op_g sm_g (hworks y hyc) hmetPos
      (c, offset c + P_old.samplingRadius • t_cell.val)
  exact scaled_cell_conditioning_pack P_cell rfl α hα 0 c hc t_cell
    win_orig hwin target_freq ε floor cap_ang freq Bβ B_gram B_comp B_left
    N.stress met rfl hmet (N.row c) (fderiv ℝ N.row c) rfl rfl
    (src.chart (1, cell.angle pt_c)) (cell.right pt_c) (cell.left pt_c) (cell.hessian pt_c)
    rfl hright_c hleft_c hhess_c hfreq_tgt hsep hcorank₀
    hfloor_bd him_bd hre_bd hfreq_bd hright_bd hleft_bd hgram_bd hcomp_bd

end CriticalEmbedding.Feedback.Neon2MainSlotConditioningTrace
