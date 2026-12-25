import CriticalEmbedding.Installation.Bridges
import CriticalEmbedding.Feedback.Neon2SubBallQuadrature
import CriticalEmbedding.Feedback.Neon2MainTransportSubBall

/-!
# Per-Room Resonance-Free Sub-Ball Center & Open Sub-Ball Strata (`Neon2MainSubBallRoomStrata`)

Lightweight slice 1 of `Neon2MainSubBallJointElection` (zero `SlotConditioningTrace` / `TwoPartitionMaterialPricing` / `RoomGuardOverlap` imports):
proves `room_resonanceFree_subBall_and_openStrata`.
(The basic room helpers `room_admitsBand_of_window_ball`, `physicalLatticeSites_closedBall_nonempty`,
and `room_gaussian_menu_frequency_eq` are provided by `Neon2MainSubBallEnlargedCovers`.)
-/

noncomputable section

set_option autoImplicit false
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 8192
set_option profiler true
set_option profiler.threshold 500

open Set Function Filter Metric MeasureTheory Manifold IsManifold Bundle Matrix
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal Pointwise

namespace CriticalEmbedding.Feedback.Neon2MainSubBallJointElection

open CriticalEmbedding CriticalEmbedding.Phase1 CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.GaussianPrimary CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Correction.IntegerCarriers
open CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.NewBatch06
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.FlagStarRows
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Incidence.OldRows CriticalEmbedding.Incidence.FundedInventory
open CriticalEmbedding.Incidence.MasterGroup CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.Coefficients.NativeStress CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.Feedback.Neon2SubBallQuadrature
open CriticalEmbedding.Feedback.Neon2MainCbkAggregate
open CriticalEmbedding.Feedback.Neon2QuantitativeTransportBounds
open CriticalEmbedding.Feedback.Neon2MainTransportSubBallCore
open CriticalEmbedding.Feedback.Neon2MainTransportSubBall
open CriticalEmbedding.Feedback.Neon2TwoPartitionJointLLL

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

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-! ## Section 2: Per-Room Resonance-Free Sub-Ball Center & Open Sub-Ball Strata -/

section PerRoomSubBallStrata

universe uM uL

variable {n : ℕ} {M : Type uM} {L : Type uL}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
  [Fintype L] [DecidableEq L]

local notation "X" => E n

private theorem mvt_dist_le_of_weightedJet1 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : X → V} {c : X} {t_room : ℝ} {w_big : Pos} {B : ℝ}
    (hSm : ContDiffOn ℝ ∞ f (ball c t_room))
    (hJet : WeightedJetBound 1 w_big (ball c t_room) f B)
    {z : X} (hz : z ∈ ball c t_room) (ht : 0 < t_room) :
    dist (f z) (f c) ≤ (B / (w_big : ℝ)) * t_room := by
  have hc : c ∈ ball c t_room := mem_ball_self ht
  have hDiff : ∀ y ∈ ball c t_room, DifferentiableAt ℝ f y := fun y hy =>
    (hSm.differentiableOn (by simp) y hy).differentiableAt (isOpen_ball.mem_nhds hy)
  have hDerBd : ∀ y ∈ ball c t_room, ‖fderiv ℝ f y‖ ≤ B / (w_big : ℝ) := fun y hy => by
    have h1 := hJet.2 1 le_rfl y hy
    rw [pow_one, norm_iteratedFDeriv_one] at h1
    exact (le_div_iff₀ w_big.property).mpr (by simpa only [mul_comm] using h1)
  have hMvt := (convex_ball c t_room).norm_image_sub_le_of_norm_fderiv_le
    hDiff hDerBd hc hz
  rw [dist_eq_norm]
  exact hMvt.trans (mul_le_mul_of_nonneg_left (le_of_lt (by simpa only [mem_ball, dist_eq_norm] using hz))
    (div_nonneg hJet.1 w_big.property.le))

-- Abstract the target arity before equality elimination. The room's arity
-- is a projection, so eliminating its specialized equality would attempt
-- to replace a non-variable occurrence throughout a dependent context.
private lemma roomCast_mem_radialBodies {Host : Type*} {s : Host} {d l : ℕ}
    (h : d + 1 = l) {u : NativeMarkSource 96 (d + 1)}
    (hu : u ∈ nativeRadialBody (nativeSamplingUnitBall d)) :
    castMarkSource h u ∈
      nativeRadialBodies (fun (_ : Host) k => nativeSamplingUnitBall k) s l := by
  cases h
  exact hu

private lemma roomCast_dist {d l : ℕ} (h : d + 1 = l)
    (u v : NativeMarkSource 96 (d + 1)) :
    dist (castMarkSource h u) (castMarkSource h v) = dist u v := by
  cases h
  rfl

/-- **Per-Room Resonance-Free Sub-Ball Center & Open Sub-Ball Strata**:
Given uniform `cbk` ratio/transport bounds and Stage-B/C sub-ball constants `(c_sep_min, c_sep_max,
c_sub_min, c_gap_min)`, constructs for ANY room `R` with `OriginalRadialRoomTrace`:
1. `t₀ ∈ (1 / 2 : ℝ) • radialMomentBody arity`,
2. Resonance-free gap `c_gap_min * a` on ALL of `ball c t_room × (t₀ + c_sub_min • radialMomentBody arity)`
   (covering the entire open angular neighborhood `Ω_ang` of `room_subBall_ang_open_nbhd`!),
3. Open sub-ball strata `U_sub : Fin slots → Set (radialMomentBody arity)` pushed forward at
   `ρ_sub = (c_sub_min / 2) * h ^ γ` with Haar measure at least
   `ENNReal.ofReal ((c_sub_min / 2) ^ D_max * reserve * h ^ (par.β / 4))`, AND
4. Exact degree-`deg` pullback: any `node` inside `U_sub` equals `t₀ + ρ_sub • pack.rule.node` for
   a genuine `pack : RadialFixedMomentPacket arity deg slots`! -/
theorem room_resonanceFree_subBall_and_openStrata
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
    {i : L} {site : MixedPhysicalSite Reg L n M} {xm : M} {a : ℝ} (ha : 0 < a)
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
    {sheetsCap arityCap : ℕ}
    (hCntLe : R.packet.count ≤ sheetsCap) (hArityLe : ∀ j, arity j ≤ arityCap)
    {M_H_mat L_ratio I_row M_minus c_U M_U : ℝ} {ord : ℕ}
    (hLrNN : 0 ≤ L_ratio) (hMpos : 0 < M_minus) (hBord : 0 < bank.ordinaryRatioBudget)
    (hinv : ∀ z ∈ R.packet.window, FullMetricRowJetPrice (R.normal.metric z) ord I_row (R.normal.row z))
    (hStageA :
      ∀ (room : cbk.rooms i true) (k : (cbk.template i true room).centers),
        let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) ×
            (E (criticalDim n - n) →L[ℝ] E (criticalDim n - n)) =>
          (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q,
               outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q))
        (∀ z_anc : room.val.core ×ˢ orthogonalOutputActions (E (criticalDim n - n)),
          z_anc ∈ (cbk.template i true room).window k →
          ∀ w, dist w (nominal z_anc.val) ≤ r / 2 →
            ∀ scale ∈ Icc (0 : ℝ) (r / 2),
            ∀ t ∈ nativeSamplingUnitBall ((cbk.template i true room).cell k).d,
            ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
              ∀ i' l' : Fin n,
                ‖(α • ((cbk.template i true room).cell k).hessian
                  (w, ((cbk.template i true room).cell k).sectionPoint w + scale • t)) i' l'‖ ≤ M_H_mat) ∧
        (∀ z₁ z₂ : room.val.core ×ˢ orthogonalOutputActions (E (criticalDim n - n)),
          z₁ ∈ (cbk.template i true room).window k → z₂ ∈ (cbk.template i true room).window k →
          ∀ w₁ w₂, dist w₁ (nominal z₁.val) ≤ r / 2 → dist w₂ (nominal z₂.val) ≤ r / 2 →
            ∀ s₁ ∈ Icc (0 : ℝ) (r / 2), ∀ s₂ ∈ Icc (0 : ℝ) (r / 2),
            ∀ t₁ ∈ nativeSamplingUnitBall ((cbk.template i true room).cell k).d,
            ∀ t₂ ∈ nativeSamplingUnitBall ((cbk.template i true room).cell k).d,
              let p₁ := (w₁, ((cbk.template i true room).cell k).sectionPoint w₁ + s₁ • t₁)
              let p₂ := (w₂, ((cbk.template i true room).cell k).sectionPoint w₂ + s₂ • t₂)
              |nativePhysicalRatio j₀ (registeredStressCoordinateMetric n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
                  w₁.2.1 w₁.2.2 (((cbk.template i true room).source k.val).chart (1, ((cbk.template i true room).cell k).angle p₁))
                  (((cbk.template i true room).cell k).right p₁) (((cbk.template i true room).cell k).left p₁)
                  (((cbk.template i true room).cell k).hessian p₁) -
               nativePhysicalRatio j₀ (registeredStressCoordinateMetric n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
                  w₂.2.1 w₂.2.2 (((cbk.template i true room).source k.val).chart (1, ((cbk.template i true room).cell k).angle p₂))
                  (((cbk.template i true room).cell k).right p₂) (((cbk.template i true room).cell k).left p₂)
                  (((cbk.template i true room).cell k).hessian p₂)| ≤
                L_ratio * (dist w₁ w₂ + dist (s₁ • t₁) (s₂ • t₂))))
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
              let pair := nativePhysicalPair j₀ (registeredStressCoordinateMetric n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
                w.2.1 w.2.2 ξ (((cbk.template i true room).cell k).right pt) (((cbk.template i true room).cell k).left pt)
              let G := α • phaseRowGram pair.1 pair.2
              spectralMinus ((G 0 1).im) G.det.re < 0 ∧
              M_minus ≤ |spectralMinus ((G 0 1).im) G.det.re| ∧
              (∀ v : EuclideanSpace ℂ (Fin 2),
                c_U * ‖v‖ ^ 2 ≤ (star (fun l : Fin 2 => v l) ⬝ᵥ G *ᵥ (fun l : Fin 2 => v l)).re) ∧
              Real.sqrt ((G 0 0).re + (G 1 1).re) ≤ M_U)
    {B_res : ℕ}
    {t_room : ℝ} (htRoom : 0 < t_room) (hBallWin : ball R.center t_room ⊆ R.packet.window)
    {w_big : Pos} {R_row₂ : ℝ}
    (hRowJet1 : WeightedJetBound 1 w_big (ball R.center t_room) R.normal.row R_row₂)
    (hDRowJet1 : WeightedJetBound 1 w_big (ball R.center t_room) (fderiv ℝ R.normal.row) R_row₂)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    {deg slots : ℕ} {reserve : ℝ} (hresPos : 0 < reserve)
    (hStrata : RadialMomentStrata arity deg slots reserve)
    (hSepMax1 :
      (exists_uniform_sheet_subBall_constants n arityCap bank.ordinaryRatioBudget M_minus L_ratio B_res
        hBord hMpos hLrNN).choose_spec.choose * a ≤ 1)
    (hLzCap :
      let c_sep_min := (exists_uniform_sheet_subBall_constants n arityCap bank.ordinaryRatioBudget M_minus L_ratio B_res
        hBord hMpos hLrNN).choose
      (L_ratio * (R_row₂ / (w_big : ℝ))) * t_room ≤ (c_sep_min * a) / (4 * ((B_res : ℝ) + 1) ^ 3)) :
    let hUnif := exists_uniform_sheet_subBall_constants n arityCap bank.ordinaryRatioBudget M_minus L_ratio B_res
      hBord hMpos hLrNN
    let c_sub_min := hUnif.choose_spec.choose_spec.choose
    let c_gap_min := hUnif.choose_spec.choose_spec.choose_spec.choose
    let D_max : ℕ := sheetsCap * Module.finrank ℝ (NativeMarkSource 96 (arityCap + 1))
    let γ : ℝ := par.β / (4 * ((D_max : ℝ) + 1))
    let c_sub_eff : ℝ := c_sub_min / 2
    let ρ_sub : ℝ := c_sub_eff * site.amplitude ^ γ
    ∃ (t₀ : radialMomentAmbient arity) (U_sub : Fin slots → Set (radialMomentBody arity)),
      t₀ ∈ (1 / 2 : ℝ) • radialMomentBody arity ∧
      (∀ j : Fin R.packet.count, ∀ z ∈ ball R.center t_room, ∀ u ∈ radialMomentBody arity,
        ∀ u₁ ≤ B_res, ∀ v₁ ≤ B_res,
          let field := R.packet.original j
          let hj : arity j + 1 = R.packet.arity j := (congrFun hShape j).symm
          let θ_val : NativeMarkSource 96 (R.packet.arity j) := castMarkSource hj (t₀ j + c_sub_min • u j)
          let p := (z, field.offset z + a • θ_val)
          let pair := nativePhysicalPair R.normal.stress (R.normal.metric z) R.packet.basis
            (R.normal.row z) (fderiv ℝ R.normal.row z)
            (field.frequency p) (field.angular.right p) (field.angular.left p)
          let Z := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian p)) pair.1
          c_gap_min * a ≤ |((u₁ : ℝ) + 1) * spectralPlus (gramCross Z) (gramDet Z) +
            ((v₁ : ℝ) + 1) * spectralMinus (gramCross Z) (gramDet Z)|) ∧
      (∀ s : Fin slots, IsOpen (U_sub s) ∧
        ENNReal.ofReal ((c_sub_eff ^ D_max * reserve) * site.amplitude ^ (par.β / 4)) ≤
          radialMomentHaar arity (U_sub s)) ∧
      (∀ node : Fin slots → radialMomentBody arity, (∀ s, node s ∈ U_sub s) →
        ∃ pack : RadialFixedMomentPacket arity deg slots,
          ∀ s, (node s).val = t₀ + ρ_sub • (pack.rule.node s).val) := by
  classical
  let hUnif := exists_uniform_sheet_subBall_constants n arityCap bank.ordinaryRatioBudget M_minus L_ratio B_res
    hBord hMpos hLrNN
  let c_sep_min := hUnif.choose
  let c_sep_max := hUnif.choose_spec.choose
  let c_sub_min := hUnif.choose_spec.choose_spec.choose
  let c_gap_min := hUnif.choose_spec.choose_spec.choose_spec.choose
  have hUnifSpec := hUnif.choose_spec.choose_spec.choose_spec.choose_spec
  have hcSubPos : 0 < c_sub_min := hUnifSpec.2.2.1
  have hcSubHalf : c_sub_min ≤ 1 / 2 := hUnifSpec.2.2.2.1
  let D_max : ℕ := sheetsCap * Module.finrank ℝ (NativeMarkSource 96 (arityCap + 1))
  let γ : ℝ := par.β / (4 * ((D_max : ℝ) + 1))
  let c_sub_eff : ℝ := c_sub_min / 2
  let ρ_sub : ℝ := c_sub_eff * site.amplitude ^ γ
  have hcEffPos : 0 < c_sub_eff := half_pos hcSubPos
  have hcEffHalf : c_sub_eff ≤ 1 / 2 := by dsimp only [c_sub_eff]; linarith only [hcSubHalf]
  have hSubExp := subBall_exponent_reserve par D_max hcEffPos hcEffHalf site.positive site.small
  have hρPos : 0 < ρ_sub := hSubExp.2.1.1
  have hρHalf : ρ_sub ≤ 1 / 2 := hSubExp.2.1.2
  have hDimLe : Module.finrank ℝ (radialMomentAmbient arity) ≤ D_max :=
    radialMomentAmbient_finrank_le arity hCntLe hArityLe
  have hRowSm : ContDiffOn ℝ ∞ R.normal.row (ball R.center t_room) :=
    R.normal.rowSmooth.mono (hBallWin.trans R.packet.inDomain)
  have hDRowSm : ContDiffOn ℝ ∞ (fderiv ℝ R.normal.row) (ball R.center t_room) :=
    (R.normal.rowSmooth.fderiv_of_isOpen R.normal.openDomain (m := ∞) (by simp)).mono
      (hBallWin.trans R.packet.inDomain)
  have hMat (j : Fin R.packet.count) :=
    radialRoom_transport_matrix_and_lip_of_trace cbk hr bank R trace hLrNN hinv hStageA hStageB j
  let castJ (j : Fin R.packet.count) (θ : NativeMarkSource 96 (arity j + 1)) :
      NativeMarkSource 96 (R.packet.arity j) := castMarkSource (congrFun hShape j).symm θ
  let pairOf (j : Fin R.packet.count) (p : E n × NativeMarkSource 96 (arity j + 1)) :=
    let field := R.packet.original j
    let q := (p.1, field.offset p.1 + R.packet.samplingRadius • castJ j p.2)
    let pair := nativePhysicalPair R.normal.stress (R.normal.metric p.1) R.packet.basis
      (R.normal.row p.1) (fderiv ℝ R.normal.row p.1)
      (field.frequency q) (field.angular.right q) (field.angular.left q)
    sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian q)) pair.1
  let plusFn (j : Fin R.packet.count) (p : E n × NativeMarkSource 96 (arity j + 1)) : ℝ :=
    spectralPlus (gramCross (pairOf j p)) (gramDet (pairOf j p))
  let minusFn (j : Fin R.packet.count) (p : E n × NativeMarkSource 96 (arity j + 1)) : ℝ :=
    spectralMinus (gramCross (pairOf j p)) (gramDet (pairOf j p))
  let ratioFn (j : Fin R.packet.count) (p : E n × NativeMarkSource 96 (arity j + 1)) : ℝ :=
    plusFn j p / |minusFn j p|
  have hθOf (j : Fin R.packet.count) (u : NativeMarkSource 96 (arity j + 1))
      (hu : u ∈ nativeRadialBody (nativeSamplingUnitBall (arity j))) :
      castJ j u ∈ nativeRadialBodies
        (fun (_ : nominalUnitChartCore (f := f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
            (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g
            (originalCutoffBody atlas chart i)) k => nativeSamplingUnitBall k)
        (R.packet.sheet j) (R.packet.arity j) := by
    dsimp only [castJ]
    exact roomCast_mem_radialBodies (congrFun hShape j).symm hu
  have hRatioEq (j : Fin R.packet.count) (z' : E n) (hz' : z' ∈ R.packet.window)
      (u : NativeMarkSource 96 (arity j + 1))
      (hu : u ∈ nativeRadialBody (nativeSamplingUnitBall (arity j))) :
      ratioFn j (z', u) = R.packet.fieldRatio j z' ⟨castJ j u, hθOf j u hu⟩ :=
    ((hMat j).1 z' hz' ⟨castJ j u, hθOf j u hu⟩).2.2.2.1.symm
  have hFail (j : Fin R.packet.count) (ε₀ : ℝ) (hε0 : 0 ≤ ε₀) (hε1 : ε₀ ≤ 1) :
      compactMaterialHaar (nativeRadialBody (nativeSamplingUnitBall (arity j)))
        (nativeRadialLaw (volume : Measure (NativeMarkSource 96 (arity j))))
        (spectralFailure (fun u => ratioFn j (R.center, u.val)) ε₀) ≤
        ENNReal.ofReal (bank.ordinaryRatioBudget * ε₀ / a) := by
    have h1 := room_sheet_failure_bound_on_unitBall cbk hr bank R trace arity hShape j
      R.center (hBallWin (mem_ball_self htRoom)) ε₀ hε0 hε1
    have hFunEq : (fun u : nativeRadialBody (nativeSamplingUnitBall (arity j)) => ratioFn j (R.center, u.val)) =
        (fun u : nativeRadialBody (nativeSamplingUnitBall (arity j)) =>
          R.packet.fieldRatio j R.center ⟨castJ j u.val, hθOf j u.val u.property⟩) :=
      funext fun u => hRatioEq j R.center (hBallWin (mem_ball_self htRoom)) u.val u.property
    rw [hFunEq]; exact h1
  have hModel (j : Fin R.packet.count) (p : E n × NativeMarkSource 96 (arity j + 1))
      (hp : p ∈ ball R.center t_room ×ˢ nativeRadialBody (nativeSamplingUnitBall (arity j))) :
      minusFn j p < 0 ∧ M_minus ≤ |minusFn j p| ∧ ratioFn j p = plusFn j p / |minusFn j p| := by
    have hM := (hMat j).1 p.1 (hBallWin hp.1) ⟨castJ j p.2, hθOf j p.2 hp.2⟩
    exact ⟨hM.2.1, hM.2.2.1, rfl⟩
  have hLip (j : Fin R.packet.count) (z' : E n) (hz' : z' ∈ ball R.center t_room)
      (θ₀ : NativeMarkSource 96 (arity j + 1))
      (hθ₀ : θ₀ ∈ (1 / 2 : ℝ) • nativeRadialBody (nativeSamplingUnitBall (arity j)))
      (θ' : NativeMarkSource 96 (arity j + 1))
      (hθ' : θ' ∈ nativeRadialBody (nativeSamplingUnitBall (arity j))) :
      |ratioFn j (z', θ') - ratioFn j (R.center, θ₀)| ≤
        (L_ratio * (R_row₂ / (w_big : ℝ))) * t_room + L_ratio * a * dist θ' θ₀ := by
    have hG := nativeRadialBody_unitBall_geometry (arity j)
    have hθ₀In : θ₀ ∈ nativeRadialBody (nativeSamplingUnitBall (arity j)) := by
      rcases hθ₀ with ⟨u, hu, rfl⟩
      have h0 : (0 : NativeMarkSource 96 (arity j + 1)) ∈ nativeRadialBody (nativeSamplingUnitBall (arity j)) :=
        interior_subset hG.2.2.1
      have hConv := hG.2.1 hu h0 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simpa only [smul_zero, add_zero] using hConv
    rw [hRatioEq j z' (hBallWin hz') θ' hθ', hRatioEq j R.center (hBallWin (mem_ball_self htRoom)) θ₀ hθ₀In]
    have hDistEq : dist (castJ j θ') (castJ j θ₀) = dist θ' θ₀ := by
      dsimp only [castJ]
      exact roomCast_dist (congrFun hShape j).symm θ' θ₀
    have hL := (hMat j).2 z' (hBallWin hz') R.center (hBallWin (mem_ball_self htRoom))
      ⟨castJ j θ', hθOf j θ' hθ'⟩ ⟨castJ j θ₀, hθOf j θ₀ hθ₀In⟩
    have hM1 := mvt_dist_le_of_weightedJet1 hRowSm hRowJet1 hz' htRoom
    have hM2 := mvt_dist_le_of_weightedJet1 hDRowSm hDRowJet1 hz' htRoom
    have hMax : max (dist (R.normal.row z') (R.normal.row R.center))
        (dist (fderiv ℝ R.normal.row z') (fderiv ℝ R.normal.row R.center)) ≤ (R_row₂ / (w_big : ℝ)) * t_room :=
      max_le hM1 hM2
    calc
      |R.packet.fieldRatio j z' ⟨castJ j θ', hθOf j θ' hθ'⟩ -
          R.packet.fieldRatio j R.center ⟨castJ j θ₀, hθOf j θ₀ hθ₀In⟩|
          ≤ L_ratio * (max (dist (R.normal.row z') (R.normal.row R.center))
              (dist (fderiv ℝ R.normal.row z') (fderiv ℝ R.normal.row R.center)) +
              R.packet.samplingRadius * dist (castJ j θ') (castJ j θ₀)) := hL
      _ = L_ratio * (max (dist (R.normal.row z') (R.normal.row R.center))
            (dist (fderiv ℝ R.normal.row z') (fderiv ℝ R.normal.row R.center)) + a * dist θ' θ₀) := by
          rw [R.sample_eq, hDistEq]
      _ ≤ L_ratio * ((R_row₂ / (w_big : ℝ)) * t_room + a * dist θ' θ₀) :=
          mul_le_mul_of_nonneg_left (add_le_add hMax le_rfl) hLrNN
      _ = (L_ratio * (R_row₂ / (w_big : ℝ))) * t_room + L_ratio * a * dist θ' θ₀ := by ring
  have ht₀Ex := hUnifSpec.2.2.2.2.2 R.packet.count arity hArityLe R.center
    t_room a htRoom ha hSepMax1 ratioFn plusFn minusFn (L_ratio * (R_row₂ / (w_big : ℝ)))
    hFail hModel hLip hLzCap
  let t₀ := ht₀Ex.choose
  have ht₀Mem := ht₀Ex.choose_spec.1
  have ht₀Res := ht₀Ex.choose_spec.2
  have hResAll := (ht₀Res c_sub_min hcSubPos le_rfl).2
  have hUEx :=
    subBall_pushforward_radialMomentStrata arity hresPos hStrata ht₀Mem hρPos hρHalf
  let U_sub := hUEx.choose
  have hUopenMeas := hUEx.choose_spec.1
  have hUpull := hUEx.choose_spec.2
  refine ⟨t₀, U_sub, ht₀Mem, ?_, fun s => ⟨(hUopenMeas s).1, ?_⟩, fun node hNode => ?_⟩
  · intro j z' hz' u hu u₁ hu₁ v₁ hv₁
    have hGap := (hResAll j z' hz' u hu u₁ hu₁ v₁ hv₁).1
    simpa only [plusFn, minusFn, pairOf, castJ, R.sample_eq] using hGap
  · have hPow := hSubExp.2.2.2.2 (Module.finrank ℝ (radialMomentAmbient arity)) hDimLe
    have hScale : (c_sub_eff ^ D_max * reserve) * site.amplitude ^ (par.β / 4) ≤
        ρ_sub ^ Module.finrank ℝ (radialMomentAmbient arity) * reserve := by
      calc (c_sub_eff ^ D_max * reserve) * site.amplitude ^ (par.β / 4)
          = (c_sub_eff ^ D_max * site.amplitude ^ (par.β / 4)) * reserve := by ring
        _ ≤ ρ_sub ^ Module.finrank ℝ (radialMomentAmbient arity) * reserve :=
            mul_le_mul_of_nonneg_right hPow hresPos.le
    exact (ENNReal.ofReal_le_ofReal hScale).trans (hUopenMeas s).2
  · have hPack := hUpull node hNode
    exact ⟨hPack.choose, fun s => congrArg Subtype.val (hPack.choose_spec s)⟩

end PerRoomSubBallStrata

end CriticalEmbedding.Feedback.Neon2MainSubBallJointElection
