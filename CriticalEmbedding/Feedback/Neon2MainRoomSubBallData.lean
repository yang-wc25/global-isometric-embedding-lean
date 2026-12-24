import CriticalEmbedding.Feedback.Neon2MainRoomSubBallCore
import CriticalEmbedding.Feedback.Neon2MainRadialHaarSpec
import CriticalEmbedding.Feedback.Neon2TwoPartitionTemplateData
import CriticalEmbedding.Coefficients.NativeMeasuredRadialTraceData
import CriticalEmbedding.Coefficients.NativeMeasuredHaarAddressFields
import CriticalEmbedding.Feedback.PositiveProjectionPrice
import CriticalEmbedding.Coefficients.NativeFixedSiteMomentAtoms
import CriticalEmbedding.Coefficients.NativeMeasuredFrozenTemplates
import CriticalEmbedding.Feedback.Neon2MainRatioLipschitz
import CriticalEmbedding.Feedback.Neon2MainCokernelFloor
import CriticalEmbedding.Feedback.Neon2MainCellSlowJets
import CriticalEmbedding.Feedback.Neon2MainTransportRoomBridge
import CriticalEmbedding.Feedback.Neon2FullRadialSubBall

/-!
# Per-Room Sub-Ball Open Cover, Cell-Map Unpacking & Sub-Ball Mean Data (`Neon2MainRoomSubBallData`)

Clean, lightweight bridge between `Neon2MainCbkAggregate` (`cbk` compact-tube bounds + profile
prices) and `Neon2MainRoomTransportPack` (homotopy + continuum transport + `sourceProjection`):

1. **`room_subBall_ang_open_nbhd`**:
   Given `t₀ ∈ (1 / 2 : ℝ) • radialMomentBody arity`, `0 < c_sub_min ≤ 1 / 2`, and
   `0 < ρ_sub ≤ c_sub_min / 2`, builds `e_ang := radialMomentCoordEquiv arity`, `a_ang := e_ang.symm t₀`,
   compact `K_ang := contractedAngularBody (radialMomentCoordinate arity) a_ang ρ_sub`, and open
   `Ω_ang := e_ang ⁻¹' ((fun u => t₀ + c_sub_min • u) '' interior (radialMomentBody arity))` with
   `K_ang ⊆ Ω_ang` and `e_ang '' Ω_ang ⊆ (fun u => t₀ + c_sub_min • u) '' radialMomentBody arity ⊆ radialMomentBody arity`.
2. **`rawGroundColumn_radial_invariance`**:
   Exact algebraic cancellation proving that `radialGaussianParameters n α` leaves the ground-stress
   column `primaryIntegrand` identically equal to `rawGroundColumn` at `α = 1`.
3. **`room_sheet_trace_cell_data`**:
   Unpacks `trace : OriginalRadialRoomTrace bank R true` on sheet `j_r` into explicit affine angular
   maps `(L_s, α₀, L_α)` (`‖L_s‖ ≤ a_scale * M_ang`, `‖L_α‖ ≤ a_scale * M_ang`) and cell-evaluated
   `(H_j, ξ_j, bRight_j, lLeft_j)` matching `R.packet.fieldRatio` and `R.packet.mark`!
4. **`room_subBall_raw_and_cone`**:
   Builds the sub-ball averaged room mean configuration `raw_sub : E n → RoomCfg (StrongDual ℝ (StressCoordinateModel n)) R.packet.count n`
   over `samplingProbability (radialMomentHaar arity)`, proving `ContDiffOn ℝ ∞`, uniform norm bound,
   cone margin `γ / (4 * M_mass)`, `WeightedJetBound N_ord w_big O`, and exact kernel annihilation!
-/

noncomputable section

set_option autoImplicit false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option linter.style.haveILetI false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4096
set_option profiler true
set_option profiler.threshold 500

open Set Function Metric Filter Manifold IsManifold Bundle MeasureTheory Module Submodule Matrix
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical RealInnerProductSpace Pointwise
open scoped ComplexConjugate MatrixOrder ComplexOrder

namespace CriticalEmbedding.Feedback.Neon2MainRoomSubBallData

open CriticalEmbedding CriticalEmbedding.Phase1 CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.GaussianPrimary CriticalEmbedding.Installation
open CriticalEmbedding.Installation.NativeAccelerationJets CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Incidence.OldRows CriticalEmbedding.Incidence.FundedInventory
open CriticalEmbedding.Incidence.MasterGroup CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.FlagStarRows
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Coefficients.NativeStress CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.Feedback.Neon2SubBallQuadrature
open CriticalEmbedding.Feedback.Neon2FullRadialSubBall
open CriticalEmbedding.Feedback.Neon2MainRatioLipschitz
open CriticalEmbedding.Feedback.Neon2MainCokernelFloor
open CriticalEmbedding.Feedback.Neon2MainCellSlowJets
open CriticalEmbedding.Feedback.Neon2MainTransportSubBall
open CriticalEmbedding.Feedback.Neon2MainTransportRoomBridge
open CriticalEmbedding.Feedback.Neon2MainCbkAggregate
open CriticalEmbedding.Feedback.Neon2TwoPartitionJointLLL


local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-! ## Section 2: Trace-Unpacked Sheet Cell Maps & Sub-Ball Averaged `RoomCfg` -/

section TraceCellUnpackAndRaw

attribute [local irreducible] nominalPacketShape nominalPacketDerivative nominalUnitChartCore originalCutoffBody

universe uM uL

private theorem forall_of_equiv_apply {α β : Type*} (e : α ≃ β) {P : β → Prop}
    (h : ∀ a : α, P (e a)) (b : β) : P b := by
  have h1 := h (e.symm b)
  rw [e.apply_symm_apply] at h1
  exact h1

private lemma heq_apply_eq'' {α : ℕ → Type*} {β : Type*} {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    {f₁ : α k₁ → β} {f₂ : α k₂ → β} (hf : HEq f₁ f₂)
    {x₁ : α k₁} {x₂ : α k₂} (hx : HEq x₁ x₂) : f₁ x₁ = f₂ x₂ := by
  cases hk; cases hf; cases hx; rfl

private lemma radial_eq_of_formula {A G : Type*} {rgp : ℝ → G → G} {α₁ α₂ : ℝ}
    {lhs rhs : G} {f : A → G} {x₁ x₂ : A}
    (h : lhs = rgp α₁ (f x₁)) (hα : α₁ = α₂) (hx : x₁ = x₂) (hf : f x₂ = rhs) :
    lhs = rgp α₂ rhs := by
  subst hα; subst hx; subst hf; exact h

private lemma physicalPair_eq_of_formula {T₁ T₂ T₃ T₄ : Type*} [SMul ℝ T₂] [SMul ℝ T₃]
    {α₁ α₂ : ℝ} {lhs : (T₁ × T₂) × T₃} {f : T₄ → (T₁ × T₂) × T₃} {x₁ x₂ : T₄} {rhs : (T₁ × T₂) × T₃}
    (h : lhs = (((f x₁).1.1, α₁ • (f x₁).1.2), α₁ • (f x₁).2))
    (hα : α₁ = α₂) (hx : x₁ = x₂) (hf : f x₂ = rhs) :
    lhs = ((rhs.1.1, α₂ • rhs.1.2), α₂ • rhs.2) := by
  subst hα; subst hx; subst hf; exact h

private lemma matchingAngularSpace_smul_heq {a b : ℕ} (h : a = b) (s : ℝ) (v : NativeMarkSource 96 a) :
    HEq (s • v) (s • matchingAngularSpace h v) := by
  cases h; rfl

private lemma split_change_smul {d₁ d₂ : ℕ}
    (change : NativeMarkSource 96 (d₁ + 1) ≃ₗᵢ[ℝ] NativeMarkSource 96 d₂)
    {r₁ r₂ : ℝ} (hr : r₁ = r₂) (v : NativeMarkSource 96 d₂) :
    nativeRadialSourceSplit d₁ (change.symm (r₁ • v)) =
      (r₂ • (nativeRadialSourceSplit d₁ (change.symm v)).1,
       r₂ * (nativeRadialSourceSplit d₁ (change.symm v)).2) := by
  subst hr
  rw [LinearIsometryEquiv.map_smul, map_smul]
  rfl

private lemma markHessianForm_smul_im {n : ℕ} (α : ℝ) (H : Matrix (Fin n) (Fin n) ℂ) :
    α • markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM =
      markHessianForm (α • H) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM := by
  ext u v
  simp [markHessianForm, materialPhaseBilinear, Matrix.smul_apply, map_smul, Finset.mul_sum,
    smul_eq_mul, mul_left_comm, mul_assoc, mul_comm]

private lemma gram_congr_pair {n : ℕ}
    {H₁ H₂ : Matrix (Fin n) (Fin n) ℂ}
    {P₁ P₂ : Matrix (Fin n) (Fin 2) ℂ × Matrix (Fin n) (Fin 2) ℂ}
    (hH : H₁ = H₂) (hP : P₁ = P₂) :
    twoColumnGram (sqrtWeightedColumns (phaseImaginaryWeight H₁) P₁.1) =
      twoColumnGram (sqrtWeightedColumns (phaseImaginaryWeight H₂) P₂.1) := by
  subst hH; subst hP; rfl

private lemma gramCross_eq_of_gram_eq {n : ℕ} {U₁ U₂ : Matrix (Fin n) (Fin 2) ℂ}
    (h : twoColumnGram U₁ = twoColumnGram U₂) : gramCross U₁ = gramCross U₂ := by
  simp only [gramCross, h]

private lemma gramDet_eq_of_gram_eq {n : ℕ} {U₁ U₂ : Matrix (Fin n) (Fin 2) ℂ}
    (h : twoColumnGram U₁ = twoColumnGram U₂) : gramDet U₁ = gramDet U₂ := by
  simp only [gramDet, h]

private lemma ground_lhs_congr {n : ℕ} {V_H V_g : Type*} [NormedAddCommGroup V_g]
    (massFn : V_H → ℝ)
    {s₁ s₂ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (E n)}
    {ξ₁ ξ₂ : StrongDual ℝ (E n)}
    {H₁ H₂ : V_H} {v0₁ v0₂ v1₁ v1₂ : V_g}
    (hs : s₁ = s₂) (hξ : ξ₁ = ξ₂) (hH : H₁ = H₂) (hv0 : v0₁ = v0₂) (hv1 : v1₁ = v1₂) :
    (massFn H₁ * (1 / 2 : ℝ) * (‖v0₁‖ ^ 2 + ‖v1₁‖ ^ 2)) • mixedStressCovector s₁ ξ₁ ξ₁ =
      (massFn H₂ * (1 / 2 : ℝ) * (‖v0₂‖ ^ 2 + ‖v1₂‖ ^ 2)) • mixedStressCovector s₂ ξ₂ ξ₂ := by
  subst hs; subst hξ; subst hH; subst hv0; subst hv1; rfl

private lemma rawGroundColumn_one_smul {n h : ℕ}
    (j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (E n))
    (met : StressCoordinateModel n ≃L[ℝ] StrongDual ℝ (StressCoordinateModel n))
    (F_fr : E h →L[ℝ] E (criticalDim n)) (C : StressCoordinateModel n →L[ℝ] E h)
    (ξ : StrongDual ℝ (E n)) (r : Fin 2 → StrongDual ℝ (E n)) (H : Matrix (Fin n) (Fin n) ℂ) :
    (nativeGaussianMass (markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM) * (1 / 2 : ℝ) *
      (‖jointPhysicalGround j₀ met C F_fr ξ (r 0)‖ ^ 2 + ‖jointPhysicalGround j₀ met C F_fr ξ (r 1)‖ ^ 2)) •
      mixedStressCovector j₀ ξ ξ =
    rawGroundColumn j₀ met F_fr C ((1 : ℝ) • ξ) r ((1 : ℝ) • H) := by
  simp only [one_smul, rawGroundColumn, jointPhysicalGround]

private def castMarkSourceLIE {a b : ℕ} (hEq : a = b) :
    NativeMarkSource 96 a ≃ₗᵢ[ℝ] NativeMarkSource 96 b :=
  hEq ▸ LinearIsometryEquiv.refl ℝ (NativeMarkSource 96 a)

private lemma castCLM_eq_castMarkSource' {a b : ℕ} (hEq : a = b) (v : NativeMarkSource 96 a) :
    ((castMarkSourceLIE hEq).toContinuousLinearEquiv.toContinuousLinearMap) v =
      castMarkSource hEq v := by
  cases hEq; rfl

/-- **Per-Sheet Trace Unpacking (`room_sheet_trace_cell_data`)**:
Unpacks `trace : OriginalRadialRoomTrace (δ₁ := δ₁) bank R true` on sheet `j_r : Fin R.packet.count`
into explicit cell coordinates `(room, k_cell, z_anc, stem)` and affine angular maps `(L_s, α₀, L_α)`
on `Ang := EuclideanSpace ℝ (Fin (finrank ℝ (radialMomentAmbient arity)))`, proving:
1. `‖L_s‖ ≤ a * M_ang` and `‖L_α‖ ≤ a * M_ang`,
2. `L_s p ∈ K_shift` and `α₀ + L_α p ∈ Icc 1 (1 + r / 2)` for every `p ∈ Ω_ang`,
3. `dist (stem, (R.normal.row z, fderiv ℝ R.normal.row z)) (nominal z_anc.val) ≤ r / 2` on `R.packet.window`,
4. Exact match of `H_j, ξ_j, bRight_j, lLeft_j` with `cell` AND exact match of `twoColumnGram` / `gramCross` / `gramDet`
   with `R.packet.fieldRatio j_r`,
5. Exact ground-column identity `R.normal.primaryIntegrand z (R.packet.mark j_r z θ₁) = rawGroundColumn ...` at `α = 1`! -/
theorem room_sheet_trace_cell_data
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
      (fun idx (_ : nominalUnitChartCore (f := f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore (f := f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) r)
    (hr : 0 < r) {δhalf : δ₁ ≤ r / 2}
    (bank : (twoPartitionHalfRadius cbk hr).Anchors δ₁ δpos δhalf)
    {i : L} {site : MixedPhysicalSite Reg L n M} {xm : M} {a : ℝ}
    (R : OriginalSpatialSiteRoom (h := criticalDim n - n) site i j₀ (registeredStressCoordinateMetric n)
      (nativeRadialLaws (fun (_ : nominalUnitChartCore (f := f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g
          (originalCutoffBody atlas chart i)) k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun (_ : nominalUnitChartCore (f := f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g
          (originalCutoffBody atlas chart i)) k => nativeSamplingUnitBall k)) a xm)
    (trace : OriginalRadialRoomTrace (δ₁ := δ₁) bank R true)
    (arity : Fin R.packet.count → ℕ)
    (hShape : R.packet.arity = fun j => arity j + 1)
    {M_ang : ℝ} (hMang : ‖(radialMomentCoordEquiv arity).toContinuousLinearMap‖ ≤ M_ang)
    (j_r : Fin R.packet.count) :
    let Out := E (criticalDim n - n)
    let met := registeredStressCoordinateMetric n
    let eb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let Stem := (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × (Out →L[ℝ] Out)
    let Raw := Stem × ((StressCoordinateModel n →L[ℝ] Out) × (E n →L[ℝ] StressCoordinateModel n →L[ℝ] Out))
    let e_ang := radialMomentCoordEquiv arity
    let hj : arity j_r + 1 = R.packet.arity j_r := (congrFun hShape j_r).symm
    ∃ (room : cbk.rooms i true) (k : (cbk.template i true room).centers)
      (z_anc : room.val.core ×ˢ orthogonalOutputActions Out),
      z_anc ∈ (cbk.template i true room).window k ∧
      let T := cbk.template i true room
      let cell := T.cell k
      let src := T.source k.val
      let nominal : Stem → Raw := fun q =>
        (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
              (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q,
             outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
              (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q))
      ∃ (stem : Stem)
        (L_s : EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient arity))) →L[ℝ] NativeMarkSource 96 cell.d)
        (α₀ : ℝ)
        (L_α : EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient arity))) →L[ℝ] ℝ),
        0 < R.packet.samplingRadius ∧ R.packet.samplingRadius ≤ r / 2 ∧
        ‖L_s‖ ≤ R.packet.samplingRadius * M_ang ∧ ‖L_α‖ ≤ R.packet.samplingRadius * M_ang ∧
        (∀ x ∈ R.packet.window, dist (stem, (R.normal.row x, fderiv ℝ R.normal.row x)) (nominal z_anc.val) ≤ r / 2) ∧
        (∀ p : EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient arity))),
          ∀ (hp : e_ang p ∈ radialMomentBody arity),
          ∃ t_c ∈ nativeSamplingUnitBall cell.d,
            L_s p = R.packet.samplingRadius • t_c ∧
            α₀ + L_α p ∈ Icc (1 : ℝ) (1 + R.packet.samplingRadius) ∧
            ∀ x ∈ R.packet.window,
              let wx : Raw := (stem, (R.normal.row x, fderiv ℝ R.normal.row x))
              let pt := (wx, cell.sectionPoint wx + L_s p)
              let α := α₀ + L_α p
              let ξ := α • src.chart (1, cell.angle pt)
              let H := α • cell.hessian pt
              let pair := nativePhysicalPair j₀ met eb (R.normal.row x) (fderiv ℝ R.normal.row x) ξ (cell.right pt) (cell.left pt)
              let U := sqrtWeightedColumns (phaseImaginaryWeight H) pair.1
              let θ_u : nativeRadialBodies
                  (fun (_ : nominalUnitChartCore (f := f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                      (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g
                      (originalCutoffBody atlas chart i)) k => nativeSamplingUnitBall k)
                  (R.packet.sheet j_r) (R.packet.arity j_r) :=
                ⟨castMarkSource hj ((e_ang p) j_r),
                  castMarkSource_mem_nativeRadialBodies' hj (hp j_r (mem_univ j_r))⟩
              let field := R.packet.original j_r
              let p_r := (x, field.offset x + R.packet.samplingRadius • θ_u.val)
              let pair_r := nativePhysicalPair R.normal.stress (R.normal.metric x) R.packet.basis
                (R.normal.row x) (fderiv ℝ R.normal.row x)
                (field.frequency p_r) (field.angular.right p_r) (field.angular.left p_r)
              let U_r := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian p_r)) pair_r.1
              twoColumnGram U = twoColumnGram U_r ∧
              gramCross U = gramCross U_r ∧ gramDet U = gramDet U_r ∧
              ξ = field.frequency p_r) ∧
        (∀ x ∈ R.packet.window,
          ∀ θ₁ : nativeRadialBodies
              (fun (_ : nominalUnitChartCore (f := f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                  (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g
                  (originalCutoffBody atlas chart i)) k => nativeSamplingUnitBall k)
              (R.packet.sheet j_r) (R.packet.arity j_r),
            ∃ t₁ ∈ nativeSamplingUnitBall cell.d,
              let wx : Raw := (stem, (R.normal.row x, fderiv ℝ R.normal.row x))
              let pt₁ := (wx, cell.sectionPoint wx + R.packet.samplingRadius • t₁)
              R.normal.primaryIntegrand x (R.packet.mark j_r x θ₁) =
                rawGroundColumn j₀ met (R.normal.frame x) (R.normal.row x)
                  ((1 : ℝ) • src.chart (1, cell.angle pt₁)) (cell.right pt₁) ((1 : ℝ) • cell.hessian pt₁)) := by
  obtain ⟨y, N, P_old, hx, stamp, kernel, frames, menu, receipt, labels, _, hnormal, hReadings,
    hwindow, _, _, hfields⟩ := trace
  subst hnormal
  revert j_r
  refine forall_of_equiv_apply labels fun j_p => ?_
  intro Out met eb Stem Raw e_ang hj
  let Ang := EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient arity)))
  let book := twoPartitionHalfRadius cbk hr
  let change := (hReadings j_p).choose
  have hch_mem := (hReadings j_p).choose_spec.1
  have hch_eq := (hReadings j_p).choose_spec.2
  have hratio_whole := (hfields j_p).choose_spec.2.2.1
  have hBasisP : P_old.basis = eb := menu.basis_eq
  have hBasisR : R.packet.basis = eb := hratio_whole.2.1.trans hBasisP
  have hRadEq : R.packet.samplingRadius = P_old.samplingRadius := R.sample_eq.trans menu.radius.symm
  have hRadPos : 0 < R.packet.samplingRadius := by rw [hRadEq]; exact P_old.radius_pos
  have hRadLe : R.packet.samplingRadius ≤ r / 2 := by rw [hRadEq, menu.radius]; exact menu.scale_le
  let paid := Classical.choice receipt.1
  have hreg_win := receipt.2.1
  let observer := (hreg_win j_p).choose
  have member := (hreg_win j_p).choose_spec.choose
  have hclose := (hreg_win j_p).choose_spec.choose_spec
  let l_lab : bank.Label i true := (menu.index j_p).val
  let fz : book.Address i true := bank.frozen l_lab
  let live : book.Address i true := bank.matched l_lab observer member
  let T := cbk.template i true fz.room
  let cell := T.cell fz.center
  let src := T.source fz.center.val
  let stem : Stem := (fz.mark, fz.action)
  have hScalePaid := (hRadEq.symm.trans_le hRadLe).trans ((half_le_self hr.le).trans (T.paid fz.center).2.2.1)
  let castCLM : NativeMarkSource 96 (arity (labels j_p) + 1) →L[ℝ] NativeMarkSource 96 (R.packet.arity (labels j_p)) :=
    (castMarkSourceLIE hj).toContinuousLinearEquiv.toContinuousLinearMap
  have hCastEq (v : NativeMarkSource 96 (arity (labels j_p) + 1)) : castCLM v = castMarkSource hj v :=
    castCLM_eq_castMarkSource' hj v
  have hCastNorm (v : NativeMarkSource 96 (arity (labels j_p) + 1)) : ‖castCLM v‖ = ‖v‖ :=
    (castMarkSourceLIE hj).norm_map v
  let splitFst : NativeMarkSource 96 (P_old.arity j_p + 1) →L[ℝ] NativeMarkSource 96 (P_old.arity j_p) :=
    (ContinuousLinearMap.fst ℝ _ _).comp (nativeRadialSourceSplit (P_old.arity j_p)).toContinuousLinearEquiv.toContinuousLinearMap
  let splitSnd : NativeMarkSource 96 (P_old.arity j_p + 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ _ _).comp (nativeRadialSourceSplit (P_old.arity j_p)).toContinuousLinearEquiv.toContinuousLinearMap
  let srcAngCLM : NativeMarkSource 96 (P_old.arity j_p) →L[ℝ] NativeMarkSource 96 cell.d :=
    (menu.sourceAngle bank hx stamp kernel frames j_p).toContinuousLinearEquiv.toContinuousLinearMap
  let projJ : radialMomentAmbient arity →L[ℝ] NativeMarkSource 96 (arity (labels j_p) + 1) :=
    ContinuousLinearMap.proj (R := ℝ) (labels j_p)
  let pullJ : Ang →L[ℝ] NativeMarkSource 96 (P_old.arity j_p + 1) :=
    (change.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
      (castCLM.comp (projJ.comp e_ang.toContinuousLinearMap))
  have hPullNorm (p : Ang) : ‖pullJ p‖ ≤ M_ang * ‖p‖ := by
    change ‖change.symm (castCLM ((e_ang p) (labels j_p)))‖ ≤ _
    rw [LinearIsometryEquiv.norm_map, hCastNorm]
    exact (norm_le_pi_norm (e_ang p) (labels j_p)).trans
      ((e_ang.toContinuousLinearMap.le_opNorm p).trans (mul_le_mul_of_nonneg_right hMang (norm_nonneg p)))
  let L_s : Ang →L[ℝ] NativeMarkSource 96 cell.d :=
    R.packet.samplingRadius • (srcAngCLM.comp (splitFst.comp pullJ))
  let α₀ : ℝ := 1 + R.packet.samplingRadius / 2
  let L_α : Ang →L[ℝ] ℝ := R.packet.samplingRadius • (splitSnd.comp pullJ)
  have hLsNorm : ‖L_s‖ ≤ R.packet.samplingRadius * M_ang := by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hRadPos.le ((norm_nonneg _).trans hMang)) fun p => ?_
    change ‖R.packet.samplingRadius • menu.sourceAngle bank hx stamp kernel frames j_p
      (nativeRadialSourceSplit (P_old.arity j_p) (pullJ p)).1‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg hRadPos.le, LinearIsometryEquiv.norm_map]
    exact (mul_le_mul_of_nonneg_left ((norm_nativeRadialSourceSplit_fst_le _ _).trans (hPullNorm p)) hRadPos.le).trans_eq
      (mul_assoc _ _ _).symm
  have hLαNorm : ‖L_α‖ ≤ R.packet.samplingRadius * M_ang := by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hRadPos.le ((norm_nonneg _).trans hMang)) fun p => ?_
    change ‖R.packet.samplingRadius * (nativeRadialSourceSplit (P_old.arity j_p) (pullJ p)).2‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg hRadPos.le]
    have hSndLe : ‖(nativeRadialSourceSplit (P_old.arity j_p) (pullJ p)).2‖ ≤ ‖pullJ p‖ :=
      (norm_le_pi_norm (pullJ p).2 0).trans (le_max_right ‖(pullJ p).1‖ ‖(pullJ p).2‖)
    exact (mul_le_mul_of_nonneg_left (hSndLe.trans (hPullNorm p)) hRadPos.le).trans_eq (mul_assoc _ _ _).symm
  refine ⟨fz.room, fz.center, observer, live.selected, stem, L_s, α₀, L_α, hRadPos, hRadLe, hLsNorm, hLαNorm,
    fun x hxWin => (hclose x (hwindow ▸ hxWin)).le, ?_, ?_⟩
  · -- Part 1: On `e_ang p ∈ radialMomentBody arity`, `L_s p`, `α₀ + L_α p`, and `twoColumnGram U = twoColumnGram U_r`
    intro p hpMem
    let θ_u : nativeRadialBodies
        (fun (_ : nominalUnitChartCore (f := f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
            (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g
            (originalCutoffBody atlas chart i)) k => nativeSamplingUnitBall k)
        (R.packet.sheet (labels j_p)) (R.packet.arity (labels j_p)) :=
      ⟨castMarkSource hj ((e_ang p) (labels j_p)),
        castMarkSource_mem_nativeRadialBodies' hj (hpMem (labels j_p) (mem_univ _))⟩
    have hPullEq : pullJ p = change.symm θ_u.val := by
      change change.symm (castCLM ((e_ang p) (labels j_p))) = change.symm (castMarkSource hj ((e_ang p) (labels j_p)))
      rw [hCastEq]
    have hch := hch_mem θ_u
    let plane_u := nativeRadialSourceSplit (P_old.arity j_p) (change.symm θ_u.val)
    let t_c := menu.sourceAngle bank hx stamp kernel frames j_p plane_u.1
    have htcMem : t_c ∈ nativeSamplingUnitBall cell.d :=
      menu.sourceAngle_maps bank hx stamp kernel frames j_p hch.1
    have hLsEq : L_s p = R.packet.samplingRadius • t_c := by
      change R.packet.samplingRadius • menu.sourceAngle bank hx stamp kernel frames j_p
        (nativeRadialSourceSplit (P_old.arity j_p) (pullJ p)).1 = _
      rw [hPullEq]
    have hαEq : α₀ + L_α p = 1 + R.packet.samplingRadius * (plane_u.2 + 1 / 2) := by
      change (1 + R.packet.samplingRadius / 2) + R.packet.samplingRadius *
        (nativeRadialSourceSplit (P_old.arity j_p) (pullJ p)).2 = _
      rw [hPullEq]; ring
    have hαMem : α₀ + L_α p ∈ Icc (1 : ℝ) (1 + R.packet.samplingRadius) := by
      rw [hαEq]
      have hlo : -(1 / 2 : ℝ) ≤ plane_u.2 := hch.2.1
      have hhi : plane_u.2 ≤ 1 / 2 := hch.2.2
      constructor <;> nlinarith only [hRadPos, hlo, hhi]
    refine ⟨t_c, htcMem, hLsEq, hαMem, fun x hxWin => ?_⟩
    have hαPos : 0 < α₀ + L_α p := zero_lt_one.trans_le hαMem.1
    have hmet_x : R.normal.metric x = met := congrFun R.metric_eq x
    let wx : Raw := (stem, (R.normal.row x, fderiv ℝ R.normal.row x))
    let pt := (wx, cell.sectionPoint wx + L_s p)
    let α := α₀ + L_α p
    have hshift_eq : nativeRadialSourceSplit (P_old.arity j_p)
        (change.symm (R.packet.samplingRadius • θ_u.val)) =
        (P_old.samplingRadius • plane_u.1, P_old.samplingRadius * plane_u.2) :=
      split_change_smul change hRadEq θ_u.val
    have hα_old : 1 + P_old.samplingRadius / 2 +
        (nativeRadialSourceSplit (P_old.arity j_p) (change.symm (R.packet.samplingRadius • θ_u.val))).2 = α := by
      rw [hshift_eq, ← hRadEq]; dsimp only [α]; rw [hαEq]; ring
    have hshift_heq : HEq (P_old.samplingRadius • plane_u.1) (L_s p) := by
      rw [hLsEq, hRadEq]
      exact matchingAngularSpace_smul_heq (menu.arity_eq j_p) P_old.samplingRadius plane_u.1
    have hold_eq : (P_old.original j_p).physicalPairAtShift x (P_old.samplingRadius • plane_u.1) =
        fz.physicalPairAtShift (registry := book) (N := R.normal) x (L_s p) :=
      heq_apply_eq'' (menu.arity_eq j_p) (menu.pair_eq j_p x hmet_x) hshift_heq
    have hpair_all : (R.packet.original (labels j_p)).physicalPairAtShift x (R.packet.samplingRadius • θ_u.val) =
        (((fz.physicalPairAtShift (registry := book) (N := R.normal) x (L_s p)).1.1,
          α • (fz.physicalPairAtShift (registry := book) (N := R.normal) x (L_s p)).1.2),
         α • (fz.physicalPairAtShift (registry := book) (N := R.normal) x (L_s p)).2) :=
      physicalPair_eq_of_formula
        (f := fun v => (P_old.original j_p).physicalPairAtShift x v)
        (hch_eq x (R.packet.samplingRadius • θ_u.val) (hα_old.symm ▸ hαPos)).2
        hα_old (congrArg Prod.fst hshift_eq) hold_eq
    let cellPair := nativePhysicalPair j₀ met eb (R.normal.row x) (fderiv ℝ R.normal.row x)
      (src.chart (1, cell.angle pt)) (cell.right pt) (cell.left pt)
    have hCellScale := nativePhysicalPair_smul_freq j₀ met eb (R.normal.row x) (fderiv ℝ R.normal.row x)
      (α := α) (src.chart (1, cell.angle pt)) (cell.right pt) (cell.left pt)
    have hphys_r := (R.packet.original (labels j_p)).angular.physical
      (x, (R.packet.original (labels j_p)).offset x + R.packet.samplingRadius • θ_u.val)
      ((R.packet.original (labels j_p)).inside x hxWin θ_u)
    have hH_r : (R.packet.original (labels j_p)).angular.hessian (x, (R.packet.original (labels j_p)).offset x + R.packet.samplingRadius • θ_u.val) =
        α • cell.hessian pt :=
      congrArg Prod.snd hpair_all
    have hPairR_eq : nativePhysicalPair R.normal.stress (R.normal.metric x) R.packet.basis
        (R.normal.row x) (fderiv ℝ R.normal.row x)
        ((R.packet.original (labels j_p)).frequency (x, (R.packet.original (labels j_p)).offset x + R.packet.samplingRadius • θ_u.val))
        ((R.packet.original (labels j_p)).angular.right (x, (R.packet.original (labels j_p)).offset x + R.packet.samplingRadius • θ_u.val))
        ((R.packet.original (labels j_p)).angular.left (x, (R.packet.original (labels j_p)).offset x + R.packet.samplingRadius • θ_u.val)) =
        (cellPair.1, α • cellPair.2) :=
      congrArg Prod.fst hpair_all
    have hGramEq : twoColumnGram (sqrtWeightedColumns (phaseImaginaryWeight (α • cell.hessian pt))
        (nativePhysicalPair j₀ met eb (R.normal.row x) (fderiv ℝ R.normal.row x)
          (α • src.chart (1, cell.angle pt)) (cell.right pt) (cell.left pt)).1) =
        twoColumnGram (sqrtWeightedColumns (phaseImaginaryWeight
          ((R.packet.original (labels j_p)).angular.hessian (x, (R.packet.original (labels j_p)).offset x + R.packet.samplingRadius • θ_u.val)))
          (nativePhysicalPair R.normal.stress (R.normal.metric x) R.packet.basis
            (R.normal.row x) (fderiv ℝ R.normal.row x)
            ((R.packet.original (labels j_p)).frequency (x, (R.packet.original (labels j_p)).offset x + R.packet.samplingRadius • θ_u.val))
            ((R.packet.original (labels j_p)).angular.right (x, (R.packet.original (labels j_p)).offset x + R.packet.samplingRadius • θ_u.val))
            ((R.packet.original (labels j_p)).angular.left (x, (R.packet.original (labels j_p)).offset x + R.packet.samplingRadius • θ_u.val))).1) :=
      gram_congr_pair hH_r.symm (hCellScale.trans hPairR_eq.symm)
    have hGauss_old : (P_old.original j_p).gaussianParameters x (P_old.samplingRadius • plane_u.1) =
        fz.gaussianRaw book (L_s p, frozen_mean_host R.normal stem x) :=
      heq_apply_eq'' (menu.arity_eq j_p) (menu.gaussian_eq j_p x hmet_x) hshift_heq
    have hGauss_all : (R.packet.original (labels j_p)).gaussianParameters x (R.packet.samplingRadius • θ_u.val) =
        radialGaussianParameters n α (fz.gaussianRaw book (L_s p, frozen_mean_host R.normal stem x)) :=
      radial_eq_of_formula (rgp := radialGaussianParameters n)
        (f := fun v => (P_old.original j_p).gaussianParameters x v)
        (hch_eq x (R.packet.samplingRadius • θ_u.val) (hα_old.symm ▸ hαPos)).1
        hα_old (congrArg Prod.fst hshift_eq) hGauss_old
    have hFreqEq_r : α • src.chart (1, cell.angle pt) =
        (R.packet.original (labels j_p)).frequency (x, (R.packet.original (labels j_p)).offset x + R.packet.samplingRadius • θ_u.val) :=
      (congrArg Prod.fst hGauss_all).symm
    exact ⟨hGramEq, gramCross_eq_of_gram_eq hGramEq, gramDet_eq_of_gram_eq hGramEq, hFreqEq_r⟩
  · -- Part 2: Exact ground-column identity at `α = 1` for every full-sheet `θ₁`!
    intro x hxWin θ₁
    have hch := hch_mem θ₁
    let plane_u := nativeRadialSourceSplit (P_old.arity j_p) (change.symm θ₁.val)
    let t₁ : NativeMarkSource 96 cell.d := menu.sourceAngle bank hx stamp kernel frames j_p plane_u.1
    have ht1Mem : t₁ ∈ nativeSamplingUnitBall cell.d :=
      menu.sourceAngle_maps bank hx stamp kernel frames j_p hch.1
    refine ⟨t₁, ht1Mem, ?_⟩
    have hmet_x : R.normal.metric x = met := congrFun R.metric_eq x
    let α₁ : ℝ := 1 + P_old.samplingRadius * (plane_u.2 + 1 / 2)
    have hα1Pos : 0 < α₁ := by
      have hlo : -(1 / 2 : ℝ) ≤ plane_u.2 := hch.2.1
      dsimp only [α₁]; nlinarith only [P_old.radius_pos, hlo]
    have hshift_eq : nativeRadialSourceSplit (P_old.arity j_p)
        (change.symm (R.packet.samplingRadius • θ₁.val)) =
        (P_old.samplingRadius • plane_u.1, P_old.samplingRadius * plane_u.2) :=
      split_change_smul change hRadEq θ₁.val
    have hα1_eq : 1 + P_old.samplingRadius / 2 +
        (nativeRadialSourceSplit (P_old.arity j_p) (change.symm (R.packet.samplingRadius • θ₁.val))).2 = α₁ := by
      rw [hshift_eq]; dsimp only [α₁]; ring
    have hshift_heq : HEq (P_old.samplingRadius • plane_u.1) (R.packet.samplingRadius • t₁) := by
      rw [hRadEq]
      exact matchingAngularSpace_smul_heq (menu.arity_eq j_p) P_old.samplingRadius plane_u.1
    have hGauss_old : (P_old.original j_p).gaussianParameters x (P_old.samplingRadius • plane_u.1) =
        fz.gaussianRaw book (R.packet.samplingRadius • t₁, frozen_mean_host R.normal stem x) :=
      heq_apply_eq'' (menu.arity_eq j_p) (menu.gaussian_eq j_p x hmet_x) hshift_heq
    have hGauss_all : (R.packet.original (labels j_p)).gaussianParameters x (R.packet.samplingRadius • θ₁.val) =
        radialGaussianParameters n α₁ (fz.gaussianRaw book (R.packet.samplingRadius • t₁, frozen_mean_host R.normal stem x)) :=
      radial_eq_of_formula (rgp := radialGaussianParameters n)
        (f := fun v => (P_old.original j_p).gaussianParameters x v)
        (hch_eq x (R.packet.samplingRadius • θ₁.val) (hα1_eq.symm ▸ hα1Pos)).1
        hα1_eq (congrArg Prod.fst hshift_eq) hGauss_old
    let wx : Raw := (stem, (R.normal.row x, fderiv ℝ R.normal.row x))
    let pt₁ := (wx, cell.sectionPoint wx + R.packet.samplingRadius • t₁)
    have hPhysPt : NativePhysicalSampleAt j₀ met eb (R.normal.row x) (fderiv ℝ R.normal.row x)
        (src.chart (1, cell.angle pt₁)) (cell.right pt₁) (cell.left pt₁) (cell.hessian pt₁) := by
      have hinto : x ∈ Metric.ball y (paid.radius j_p) := mem_iInter.mp (paid.window_eq ▸ (hwindow ▸ hxWin)).2 j_p
      have hBox1 := ((paid.box j_p).2.2 x hinto).1
      have hph := hBox1.2.2.2.2.2.2.2.2.2.2.2.1
      have hfib := hBox1.2.2.2.2.2.2.2.2.2.2.2.2.2
      have hpt_g : pt₁ ∈ cell.guard := by
        dsimp only [pt₁]; rw [hRadEq]
        exact (hfib P_old.samplingRadius P_old.radius_pos hScalePaid).1 ht1Mem
      exact (hph pt₁ hpt_g).1
    have hReal := (R.packet.original (labels j_p)).realizes x hxWin θ₁
    rw [hReal, R.normal.complexColumnMark_value]
    have hFreqEq := congrArg Prod.fst hGauss_all
    have hImEq := congrArg (fun q => q.2.1) hGauss_all
    have hGv0Eq := congrArg (fun q => q.2.2.2.1) hGauss_all
    have hGv1Eq := congrArg (fun q => q.2.2.2.2) hGauss_all
    have hImSmul := markHessianForm_smul_im α₁ (cell.hessian pt₁)
    have hStressEq : R.normal.stress = j₀ := R.tensor_eq
    have hLHS :
        ((R.packet.original (labels j_p)).angular.gaussianMass
            (x, (R.packet.original (labels j_p)).offset x + R.packet.samplingRadius • θ₁.val) * (1 / 2 : ℝ) *
            R.normal.groundEnergy x
              ((R.packet.original (labels j_p)).frequency (x, (R.packet.original (labels j_p)).offset x + R.packet.samplingRadius • θ₁.val))
              ((R.packet.original (labels j_p)).angular.right (x, (R.packet.original (labels j_p)).offset x + R.packet.samplingRadius • θ₁.val) 0)
              ((R.packet.original (labels j_p)).angular.right (x, (R.packet.original (labels j_p)).offset x + R.packet.samplingRadius • θ₁.val) 1)) •
          mixedStressCovector R.normal.stress
            ((R.packet.original (labels j_p)).frequency (x, (R.packet.original (labels j_p)).offset x + R.packet.samplingRadius • θ₁.val))
            ((R.packet.original (labels j_p)).frequency (x, (R.packet.original (labels j_p)).offset x + R.packet.samplingRadius • θ₁.val)) =
        (nativeGaussianMass (markHessianForm (α₁ • cell.hessian pt₁) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM) * (1 / 2 : ℝ) *
            (‖radialGroundGain n α₁ • jointPhysicalGround j₀ met (R.normal.row x) (R.normal.frame x) (src.chart (1, cell.angle pt₁)) (cell.right pt₁ 0)‖ ^ 2 +
             ‖radialGroundGain n α₁ • jointPhysicalGround j₀ met (R.normal.row x) (R.normal.frame x) (src.chart (1, cell.angle pt₁)) (cell.right pt₁ 1)‖ ^ 2)) •
          mixedStressCovector j₀ (α₁ • src.chart (1, cell.angle pt₁)) (α₁ • src.chart (1, cell.angle pt₁)) := by
      exact ground_lhs_congr nativeGaussianMass hStressEq hFreqEq (hImEq.trans hImSmul) hGv0Eq hGv1Eq
    exact hLHS.trans
      ((rawGroundColumn_radial_invariance j₀ (cell.hessian pt₁) hPhysPt.2.2.1 hPhysPt.2.2.2.2.1
        (src.chart (1, cell.angle pt₁))
        (jointPhysicalGround j₀ met (R.normal.row x) (R.normal.frame x) (src.chart (1, cell.angle pt₁)) (cell.right pt₁ 0))
        (jointPhysicalGround j₀ met (R.normal.row x) (R.normal.frame x) (src.chart (1, cell.angle pt₁)) (cell.right pt₁ 1))
        hα1Pos).trans
        (rawGroundColumn_one_smul j₀ met (R.normal.frame x) (R.normal.row x)
          (src.chart (1, cell.angle pt₁)) (cell.right pt₁) (cell.hessian pt₁)))


end TraceCellUnpackAndRaw

end CriticalEmbedding.Feedback.Neon2MainRoomSubBallData
