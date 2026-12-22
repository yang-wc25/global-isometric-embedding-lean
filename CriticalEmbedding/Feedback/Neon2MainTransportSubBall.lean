import CriticalEmbedding.Feedback.Neon2MainRatioLipschitz
import CriticalEmbedding.Feedback.Neon2MainTransportSubBallCore
import CriticalEmbedding.Feedback.Neon2MainSlotConditioningTrace
import CriticalEmbedding.Feedback.Neon2TwoPartitionSubBallBridge

/-!
# Trace-to-SubBall Resonance Gap & Open-Strata Pushforward (`Neon2MainTransportSubBall`)

Connects `OriginalRadialRoomTrace`, `Neon2MainRatioLipschitz`, `Neon2FullRadialSubBall`,
`Neon2MainTransportSubBallCore`, and `Neon2TwoPartitionSubBallBridge`:

1. **Section 1 — Geometry, Dimension Cap & `cbk` Aggregation**:
   - `castMarkSource`: isometric arity cast on `NativeMarkSource 96`.
   - `norm_nativeRadialSourceSplit_fst_le`: `‖(nativeRadialSourceSplit d p).1‖ ≤ ‖p‖`.
   - `nativeRadialBody_unitBall_geometry`: compact, convex, `0 ∈ interior`, unit-ball norm `≤ 1`.
   - `radialMomentAmbient_finrank_le`: `finrank ℝ (radialMomentAmbient arity) ≤ sheets * finrank ℝ (NativeMarkSource 96 (arityCap + 1))`.
   - `norm_vecOfMat2_eq_sqrt_trace`: `‖vecOfMat2 U‖ = Real.sqrt ((twoColumnGram U 0 0).re + (twoColumnGram U 1 1).re)`.
   - `cbk_halfRadius_ratio_and_transport_bounds`: finite aggregation of `cell_halfRadius_ratio_and_transport_bounds`
     across all `(i, side, room, k)` cells of `cbk`.
2. **Section 2 — Per-Room Matrix Bounds, Lipschitz & Uniform Sub-Ball Selection**:
   - `radialRoom_transport_matrix_and_lip_of_trace`: derives `‖H i l‖ ≤ M_H_mat`, `minus < 0`,
     `M_minus ≤ |minus|`, `ratio = plus / |minus|`, `(twoColumnGram U).PosDef`, `c_U`-coercivity,
     `‖vecOfMat2 U‖ ≤ M_U`, AND the exact Lipschitz inequality for `R.packet.fieldRatio` directly
     from `P.RadialGaussianReadings R.packet labels` + `menu.pair_eq` (ZERO `CFC.sqrt` differentiation!).
   - `exists_uniform_sheet_subBall_constants`: aggregates `exists_fullRadial_resonanceFree_subBall`
     at `k = 1` over `d : Fin (arityCap + 1)` to produce ONE uniform Stage-B/C quadruple
     `(c_sep_min, c_sep_max, c_sub_min, c_gap_min)` independent of room sheet count.
   - `exists_room_resonanceFree_subBall_and_strata`: builds each room's resonance-free sub-ball
     center `t₀ ∈ (1 / 2 : ℝ) • radialMomentBody arity` with uniform spectral gap `c_gap_min * a`
     AND pushes forward any `RadialMomentStrata arity deg slots reserve` into open strata `U_sub`
     with exact Haar reserve `ρ_sub ^ finrank * reserve` and exact pulled-back `RadialFixedMomentPacket`!
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option profiler true
set_option profiler.threshold 500

open Set Function Filter Module Manifold IsManifold MeasureTheory Metric Matrix Pointwise
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2MainTransportSubBall

open CriticalEmbedding.Phase1
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation
open CriticalEmbedding.Incidence.OldRows
open CriticalEmbedding.Incidence.FundedInventory
open CriticalEmbedding.Incidence.MasterGroup
open CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.NewBatch06
open CriticalEmbedding.Coefficients
open CriticalEmbedding.Coefficients.FlagStarRows
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback.Neon2QuantitativeTransportBounds
open CriticalEmbedding.Feedback.Neon2SlotConditioningAlgebra
open CriticalEmbedding.Feedback.Neon2MainSlotConditioning
open CriticalEmbedding.Feedback.Neon2MainRatioLipschitz
open CriticalEmbedding.Feedback.Neon2FullRadialSubBall
open CriticalEmbedding.Feedback.Neon2MainTransportSubBallCore
open CriticalEmbedding.Feedback.Neon2TwoPartitionSubBallBridge

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-! ## Section 1: Geometry, Dimension Cap & `cbk` Ratio/Transport Aggregation -/

section GeometryAndAggregation

universe uM uL

/-- Isometric cast between `NativeMarkSource 96 l` and `NativeMarkSource 96 k` along `l = k`. -/
def castMarkSource {l k : ℕ} (h : l = k) :
    NativeMarkSource 96 l ≃ₗᵢ[ℝ] NativeMarkSource 96 k := by
  cases h
  exact LinearIsometryEquiv.refl ℝ _

theorem castMarkSource_heq {l k : ℕ} (h : l = k) (x : NativeMarkSource 96 l) :
    HEq x (castMarkSource h x) := by
  cases h; rfl

theorem norm_nativeRadialSourceSplit_fst_le (d : ℕ) (p : NativeMarkSource 96 (d + 1)) :
    ‖(nativeRadialSourceSplit d p).1‖ ≤ ‖p‖ := by
  change max ‖p.1‖ ‖(fun i : Fin d => p.2 i.succ)‖ ≤ max ‖p.1‖ ‖p.2‖
  refine max_le_max_left ‖p.1‖ ?_
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg p.2)]
  intro i
  exact norm_le_pi_norm p.2 i.succ

/-- Compactness, convexity, `0 ∈ interior`, and unit-ball norm bound `‖u‖ ≤ 1` for
`nativeRadialBody (nativeSamplingUnitBall d)`. -/
theorem nativeRadialBody_unitBall_geometry (d : ℕ) :
    let K := nativeRadialBody (nativeSamplingUnitBall d)
    IsCompact K ∧ Convex ℝ K ∧ (0 : NativeMarkSource 96 (d + 1)) ∈ interior K ∧
      ∀ u ∈ K, ‖u‖ ≤ 1 := by
  intro K
  have hComp : IsCompact K := nativeRadialBody_compact (nativeSamplingUnitBall_compact d)
  have hConv : Convex ℝ K :=
    ((convex_closedBall (0 : NativeMarkSource 96 d) 1).prod
      (convex_Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ))).linear_preimage (nativeRadialSourceSplit d).toLinearMap
  have hZero : (0 : NativeMarkSource 96 (d + 1)) ∈ interior K := by
    apply mem_interior_iff_mem_nhds.mpr
    have op := (Metric.isOpen_ball (x := (0 : NativeMarkSource 96 d)) (ε := 1)).prod
      (isOpen_Ioo (a := (-(1 / 2 : ℝ))) (b := (1 / 2 : ℝ)))
    have h0 : nativeRadialSourceSplit d 0 ∈
        Metric.ball (0 : NativeMarkSource 96 d) 1 ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2 : ℝ) := by
      simp only [map_zero, mem_prod, Metric.mem_ball, dist_self, zero_lt_one, true_and, mem_Ioo]
      constructor <;> norm_num
    filter_upwards [(nativeRadialSourceSplit d).continuous.continuousAt.eventually (op.mem_nhds h0)] with t ht
    exact ⟨Metric.ball_subset_closedBall ht.1, ht.2.1.le, ht.2.2.le⟩
  refine ⟨hComp, hConv, hZero, fun u hu => ?_⟩
  have h1 : ‖(nativeRadialSourceSplit d u).1‖ ≤ 1 := by
    simpa only [nativeSamplingUnitBall, Metric.mem_closedBall, dist_zero_right] using hu.1
  have h2 : |(nativeRadialSourceSplit d u).2| ≤ 1 / 2 := abs_le.mpr hu.2
  have hu1 : ‖u.1‖ ≤ 1 := (le_max_left _ _).trans h1
  have husucc : ‖(fun i : Fin d => u.2 i.succ)‖ ≤ 1 := (le_max_right _ _).trans h1
  have hu2 : ‖u.2‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change ‖(nativeRadialSourceSplit d u).2‖ ≤ 1
      rw [Real.norm_eq_abs]; linarith
    · exact (norm_le_pi_norm (fun j : Fin d => u.2 j.succ) j).trans husucc
  exact max_le hu1 hu2

/-- Uniform ambient dimension ceiling for `radialMomentAmbient arity` whenever `k ≤ sheets`
and `∀ j, arity j ≤ arityCap`. -/
theorem radialMomentAmbient_finrank_le {k sheets arityCap : ℕ} (arity : Fin k → ℕ)
    (hk : k ≤ sheets) (ha : ∀ j, arity j ≤ arityCap) :
    Module.finrank ℝ (radialMomentAmbient arity) ≤
      sheets * Module.finrank ℝ (NativeMarkSource 96 (arityCap + 1)) := by
  have hdim (d : ℕ) : Module.finrank ℝ (NativeMarkSource 96 d) =
      Module.finrank ℝ (RectPivotData (96 - 2) 2 2) + d := by
    unfold NativeMarkSource
    rw [Module.finrank_prod, Module.finrank_fin_fun]
  have hmono (j : Fin k) :
      Module.finrank ℝ (NativeMarkSource 96 (arity j + 1)) ≤
        Module.finrank ℝ (NativeMarkSource 96 (arityCap + 1)) := by
    rw [hdim, hdim]; have := ha j; omega
  calc
    Module.finrank ℝ (radialMomentAmbient arity)
        = ∑ j : Fin k, Module.finrank ℝ (NativeMarkSource 96 (arity j + 1)) := Module.finrank_pi_fintype ℝ
    _ ≤ ∑ _j : Fin k, Module.finrank ℝ (NativeMarkSource 96 (arityCap + 1)) :=
          Finset.sum_le_sum fun j _ => hmono j
    _ = k * Module.finrank ℝ (NativeMarkSource 96 (arityCap + 1)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ ≤ sheets * Module.finrank ℝ (NativeMarkSource 96 (arityCap + 1)) :=
          Nat.mul_le_mul_right _ hk

/-- Exact Hilbert–Schmidt norm identity `‖vecOfMat2 U‖ = √((twoColumnGram U 0 0).re + (twoColumnGram U 1 1).re)`. -/
theorem norm_vecOfMat2_eq_sqrt_trace {n : ℕ} (U : Matrix (Fin n) (Fin 2) ℂ) :
    ‖vecOfMat2 U‖ = Real.sqrt ((twoColumnGram U 0 0).re + (twoColumnGram U 1 1).re) := by
  have hdiag (j : Fin 2) : (twoColumnGram U j j).re = ∑ i : Fin n, ‖U i j‖ ^ 2 := by
    rw [twoColumnGram, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul']
    norm_cast
  have hsq : ‖vecOfMat2 U‖ ^ 2 = (twoColumnGram U 0 0).re + (twoColumnGram U 1 1).re := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right, Fin.sum_univ_two, hdiag 0, hdiag 1]
    simp only [vecOfMat2, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private theorem spectralRatio_radial_scale {α a d : ℝ} (hα : 0 < α) (hd : 0 < d) :
    spectralRatio (α * a) (α ^ 2 * d) = spectralRatio a d := by
  have hsq : Real.sqrt ((α * a) ^ 2 + α ^ 2 * d) = α * Real.sqrt (a ^ 2 + d) := by
    rw [show (α * a) ^ 2 + α ^ 2 * d = α ^ 2 * (a ^ 2 + d) by ring,
      Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα.le]
  have hp : spectralPlus (α * a) (α ^ 2 * d) = α * spectralPlus a d := by
    unfold spectralPlus; rw [hsq]; ring
  have hm : spectralMinus (α * a) (α ^ 2 * d) = α * spectralMinus a d := by
    unfold spectralMinus; rw [hsq]; ring
  unfold spectralRatio
  rw [hp, hm, abs_mul, abs_of_pos hα, mul_div_mul_left _ _ hα.ne']

/-- **Stage-A + Stage-B/C Finite Aggregation of Half-Radius Ratio-Lipschitz & Transport Bounds across `cbk`**:
Produces ONE Stage-A pair `(M_H_mat, L_ratio)` and ONE Stage-B/C map `I_row ↦ (M_minus, c_U, M_U)`
valid uniformly across ALL `(i, side, room, k)` cells of `cbk`! -/
theorem cbk_halfRadius_ratio_and_transport_bounds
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
    {qFrame : ℕ} {names : Fin qFrame ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}
    {atlas : BufferedScalarAtlas L n M}
    {j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (E n)}
    {basis₀ : Module.Basis (Fin n) ℝ (E n)}
    {eb : Module.Basis (Fin n) ℝ (E n)} {chart : L → M} {r : ℝ}
    (cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g)
      (spray := spray) (fields := fields) j₀ basis₀ chart (registeredStressCoordinateMetric n) eb
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) r)
    (hsmoothShape : ∀ i : L, ContinuousOn
      (fun p => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
        (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ (Prod.fst p))
      (nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
        B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)))
    (hsmoothJet : ∀ i : L, ContinuousOn
      (fun p => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
        (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ (Prod.fst p))
      (nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
        B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g (originalCutoffBody atlas chart i))) :
    let Out := E qFrame
    let met := registeredStressCoordinateMetric n
    ∃ M_H_mat L_ratio : ℝ,
      0 < M_H_mat ∧ 0 ≤ L_ratio ∧
      (∀ (i : L) (side : Bool) (room : cbk.rooms i side) (k : (cbk.template i side room).centers),
        let T := cbk.template i side room
        let cell := T.cell k
        let src := T.source k.val
        let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × (Out →L[ℝ] Out) =>
          (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q,
               outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q))
        (∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
          ∀ w, dist w (nominal z_anc.val) ≤ r / 2 →
            ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ nativeSamplingUnitBall cell.d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
              ∀ i' l' : Fin n, ‖(α • cell.hessian (w, cell.sectionPoint w + scale • t)) i' l'‖ ≤ M_H_mat) ∧
        (∀ z₁ z₂ : room.val.core ×ˢ orthogonalOutputActions Out, z₁ ∈ T.window k → z₂ ∈ T.window k →
          ∀ w₁ w₂, dist w₁ (nominal z₁.val) ≤ r / 2 → dist w₂ (nominal z₂.val) ≤ r / 2 →
            ∀ s₁ ∈ Icc (0 : ℝ) (r / 2), ∀ s₂ ∈ Icc (0 : ℝ) (r / 2),
            ∀ t₁ ∈ nativeSamplingUnitBall cell.d, ∀ t₂ ∈ nativeSamplingUnitBall cell.d,
              let p₁ := (w₁, cell.sectionPoint w₁ + s₁ • t₁)
              let p₂ := (w₂, cell.sectionPoint w₂ + s₂ • t₂)
              |nativePhysicalRatio j₀ met eb w₁.2.1 w₁.2.2 (src.chart (1, cell.angle p₁))
                  (cell.right p₁) (cell.left p₁) (cell.hessian p₁) -
               nativePhysicalRatio j₀ met eb w₂.2.1 w₂.2.2 (src.chart (1, cell.angle p₂))
                  (cell.right p₂) (cell.left p₂) (cell.hessian p₂)| ≤
                L_ratio * (dist w₁ w₂ + dist (s₁ • t₁) (s₂ • t₂)))) ∧
      ∀ (I_row : ℝ), 0 ≤ I_row →
        ∃ M_minus c_U M_U : ℝ, 0 < M_minus ∧ 0 < c_U ∧ 0 < M_U ∧
          ∀ (i : L) (side : Bool) (room : cbk.rooms i side) (k : (cbk.template i side room).centers),
            let T := cbk.template i side room
            let cell := T.cell k
            let src := T.source k.val
            let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × (Out →L[ℝ] Out) =>
              (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                    (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q,
                   outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                    (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q))
            ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
              ∀ w, dist w (nominal z_anc.val) ≤ r / 2 →
                (∃ R_inv : Out →L[ℝ] StressCoordinateModel n,
                  w.2.1.comp R_inv = ContinuousLinearMap.id ℝ Out ∧ ‖R_inv‖ ≤ I_row) →
                ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ nativeSamplingUnitBall cell.d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
                  let pt := (w, cell.sectionPoint w + scale • t)
                  let ξ := src.chart (1, cell.angle pt)
                  let pair := nativePhysicalPair j₀ met eb w.2.1 w.2.2 ξ (cell.right pt) (cell.left pt)
                  let G := α • phaseRowGram pair.1 pair.2
                  spectralMinus ((G 0 1).im) G.det.re < 0 ∧
                  M_minus ≤ |spectralMinus ((G 0 1).im) G.det.re| ∧
                  (∀ v : EuclideanSpace ℂ (Fin 2),
                    c_U * ‖v‖ ^ 2 ≤ (star (fun l : Fin 2 => v l) ⬝ᵥ G *ᵥ (fun l : Fin 2 => v l)).re) ∧
                  Real.sqrt ((G 0 0).re + (G 1 1).re) ≤ M_U := by
  classical
  intro Out met
  let Idx := Σ (i : L) (side : Bool) (room : cbk.rooms i side), (cbk.template i side room).centers
  let P_pred : Idx → ℝ → ℝ → Prop := fun idx mh lr =>
    let i := idx.1; let side := idx.2.1; let room := idx.2.2.1; let k := idx.2.2.2
    let T := cbk.template i side room; let cell := T.cell k; let src := T.source k.val
    let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × (Out →L[ℝ] Out) =>
      (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
            (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q,
           outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
            (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q))
    (∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
      ∀ w, dist w (nominal z_anc.val) ≤ r / 2 →
        ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ nativeSamplingUnitBall cell.d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
          ∀ i' l' : Fin n, ‖(α • cell.hessian (w, cell.sectionPoint w + scale • t)) i' l'‖ ≤ mh) ∧
    (∀ z₁ z₂ : room.val.core ×ˢ orthogonalOutputActions Out, z₁ ∈ T.window k → z₂ ∈ T.window k →
      ∀ w₁ w₂, dist w₁ (nominal z₁.val) ≤ r / 2 → dist w₂ (nominal z₂.val) ≤ r / 2 →
        ∀ s₁ ∈ Icc (0 : ℝ) (r / 2), ∀ s₂ ∈ Icc (0 : ℝ) (r / 2),
        ∀ t₁ ∈ nativeSamplingUnitBall cell.d, ∀ t₂ ∈ nativeSamplingUnitBall cell.d,
          let p₁ := (w₁, cell.sectionPoint w₁ + s₁ • t₁)
          let p₂ := (w₂, cell.sectionPoint w₂ + s₂ • t₂)
          |nativePhysicalRatio j₀ met eb w₁.2.1 w₁.2.2 (src.chart (1, cell.angle p₁))
              (cell.right p₁) (cell.left p₁) (cell.hessian p₁) -
           nativePhysicalRatio j₀ met eb w₂.2.1 w₂.2.2 (src.chart (1, cell.angle p₂))
              (cell.right p₂) (cell.left p₂) (cell.hessian p₂)| ≤
            lr * (dist w₁ w₂ + dist (s₁ • t₁) (s₂ • t₂)))
  let Q_pred : Idx → ℝ → ℝ → ℝ → ℝ → Prop := fun idx I_row mm cu mu =>
    let i := idx.1; let side := idx.2.1; let room := idx.2.2.1; let k := idx.2.2.2
    let T := cbk.template i side room; let cell := T.cell k; let src := T.source k.val
    let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × (Out →L[ℝ] Out) =>
      (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
            (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q,
           outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
            (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q))
    ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
      ∀ w, dist w (nominal z_anc.val) ≤ r / 2 →
        (∃ R_inv : Out →L[ℝ] StressCoordinateModel n,
          w.2.1.comp R_inv = ContinuousLinearMap.id ℝ Out ∧ ‖R_inv‖ ≤ I_row) →
        ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ nativeSamplingUnitBall cell.d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
          let pt := (w, cell.sectionPoint w + scale • t)
          let ξ := src.chart (1, cell.angle pt)
          let pair := nativePhysicalPair j₀ met eb w.2.1 w.2.2 ξ (cell.right pt) (cell.left pt)
          let G := α • phaseRowGram pair.1 pair.2
          spectralMinus ((G 0 1).im) G.det.re < 0 ∧
          mm ≤ |spectralMinus ((G 0 1).im) G.det.re| ∧
          (∀ v : EuclideanSpace ℂ (Fin 2),
            cu * ‖v‖ ^ 2 ≤ (star (fun l : Fin 2 => v l) ⬝ᵥ G *ᵥ (fun l : Fin 2 => v l)).re) ∧
          Real.sqrt ((G 0 0).re + (G 1 1).re) ≤ mu
  have hPmono : ∀ idx mh₁ mh₂ lr₁ lr₂, mh₁ ≤ mh₂ → lr₁ ≤ lr₂ → P_pred idx mh₁ lr₁ → P_pred idx mh₂ lr₂ := by
    intro idx mh₁ mh₂ lr₁ lr₂ hmh hlr hP
    refine ⟨fun z_anc hz w hw scale hscale t ht α hα i' l' => (hP.1 z_anc hz w hw scale hscale t ht α hα i' l').trans hmh,
      fun z₁ z₂ hz₁ hz₂ w₁ w₂ hw₁ hw₂ s₁ hs₁ s₂ hs₂ t₁ ht₁ t₂ ht₂ =>
        (hP.2 z₁ z₂ hz₁ hz₂ w₁ w₂ hw₁ hw₂ s₁ hs₁ s₂ hs₂ t₁ ht₁ t₂ ht₂).trans
          (mul_le_mul_of_nonneg_right hlr (add_nonneg dist_nonneg dist_nonneg))⟩
  have hQmono : ∀ idx I mm₁ mm₂ cu₁ cu₂ mu₁ mu₂, mm₂ ≤ mm₁ → cu₂ ≤ cu₁ → mu₁ ≤ mu₂ →
      Q_pred idx I mm₁ cu₁ mu₁ → Q_pred idx I mm₂ cu₂ mu₂ := by
    intro idx I mm₁ mm₂ cu₁ cu₂ mu₁ mu₂ hmm hcu hmu hQ z_anc hz w hw hinv scale hscale t ht α hα
    obtain ⟨h1, h2, h3, h4⟩ := hQ z_anc hz w hw hinv scale hscale t ht α hα
    exact ⟨h1, hmm.trans h2, fun v => (mul_le_mul_of_nonneg_right hcu (sq_nonneg ‖v‖)).trans (h3 v), h4.trans hmu⟩
  have hEach : ∀ idx : Idx, ∃ mh lr : ℝ, 0 < mh ∧ 0 ≤ lr ∧ P_pred idx mh lr ∧
      ∀ I : ℝ, 0 ≤ I → ∃ mm cu mu : ℝ, 0 < mm ∧ 0 < cu ∧ 0 < mu ∧ Q_pred idx I mm cu mu := by
    rintro ⟨i, side, room, k⟩
    obtain ⟨mh, lr, hmh, hlr, h1, h2, hQ⟩ :=
      cell_halfRadius_ratio_and_transport_bounds (cbk.template i side room)
        (registeredStressCoordinateMetric_positive n)
        (hsmoothShape i) (hsmoothJet i) (fun _ d => nativeSamplingUnitBall_compact d) k
    exact ⟨mh, lr, hmh, hlr, ⟨h1, h2⟩, hQ⟩
  obtain ⟨M_H_mat, L_ratio, hMH, hLr, hPall, hQall⟩ :=
    finite_halfRadius_ratio_and_transport_bounds P_pred Q_pred hPmono hQmono hEach
  refine ⟨M_H_mat, L_ratio, hMH, hLr, fun i side room k => hPall ⟨i, side, room, k⟩, fun I hI => ?_⟩
  obtain ⟨M_minus, c_U, M_U, hmm, hcu, hmu, hQ⟩ := hQall I hI
  exact ⟨M_minus, c_U, M_U, hmm, hcu, hmu, fun i side room k => hQ ⟨i, side, room, k⟩⟩

end GeometryAndAggregation

/-! ## Section 2: Trace-to-Matrix/Lipschitz Bridge & Uniform Sub-Ball Selection -/

section TraceAndSubBall

universe uM uL

private lemma heq_apply_eq' {α : ℕ → Type*} {β : Type*} {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    {f₁ : α k₁ → β} {f₂ : α k₂ → β} (hf : HEq f₁ f₂)
    {x₁ : α k₁} {x₂ : α k₂} (hx : HEq x₁ x₂) : f₁ x₁ = f₂ x₂ := by
  cases hk; cases hf; cases hx; rfl

/-- **Exact Trace-to-Matrix & Ratio-Lipschitz Bridge**:
Directly from `trace : OriginalRadialRoomTrace (δ₁ := δ₁) bank R true` (`P.RadialGaussianReadings R.packet labels`
and `menu.pair_eq`) + the `cbk` half-radius bounds, proves for EVERY sheet `j_r : Fin R.packet.count`,
EVERY `z ∈ R.packet.window`, and EVERY `θ`:
1. `‖H i l‖ ≤ M_H_mat`,
2. `spectralMinus (gramCross U) (gramDet U) < 0` and `M_minus ≤ |spectralMinus (gramCross U) (gramDet U)|`,
3. `R.packet.fieldRatio j_r z θ = spectralPlus (gramCross U) (gramDet U) / |spectralMinus (gramCross U) (gramDet U)|`,
4. `(twoColumnGram U).PosDef`, `c_U`-coercivity, and `‖vecOfMat2 U‖ ≤ M_U`,
5. Global ratio Lipschitz bound in `(N.row z, fderiv ℝ N.row z)` and `R.packet.samplingRadius • θ`! -/
theorem radialRoom_transport_matrix_and_lip_of_trace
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
    {M_H_mat L_ratio I_row M_minus c_U M_U : ℝ} {ord : ℕ}
    (hLrNN : 0 ≤ L_ratio)
    (hinv : ∀ z ∈ R.packet.window, FullMetricRowJetPrice (R.normal.metric z) ord I_row (R.normal.row z))
    (hStageA :
      let Out := E (criticalDim n - n)
      let met := registeredStressCoordinateMetric n
      let eb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      ∀ (room : cbk.rooms i true) (k : (cbk.template i true room).centers),
        let T := cbk.template i true room
        let cell := T.cell k
        let src := T.source k.val
        let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × (Out →L[ℝ] Out) =>
          (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q,
               outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q))
        (∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
          ∀ w, dist w (nominal z_anc.val) ≤ r / 2 →
            ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ nativeSamplingUnitBall cell.d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
              ∀ i' l' : Fin n, ‖(α • cell.hessian (w, cell.sectionPoint w + scale • t)) i' l'‖ ≤ M_H_mat) ∧
        (∀ z₁ z₂ : room.val.core ×ˢ orthogonalOutputActions Out, z₁ ∈ T.window k → z₂ ∈ T.window k →
          ∀ w₁ w₂, dist w₁ (nominal z₁.val) ≤ r / 2 → dist w₂ (nominal z₂.val) ≤ r / 2 →
            ∀ s₁ ∈ Icc (0 : ℝ) (r / 2), ∀ s₂ ∈ Icc (0 : ℝ) (r / 2),
            ∀ t₁ ∈ nativeSamplingUnitBall cell.d, ∀ t₂ ∈ nativeSamplingUnitBall cell.d,
              let p₁ := (w₁, cell.sectionPoint w₁ + s₁ • t₁)
              let p₂ := (w₂, cell.sectionPoint w₂ + s₂ • t₂)
              |nativePhysicalRatio j₀ met eb w₁.2.1 w₁.2.2 (src.chart (1, cell.angle p₁))
                  (cell.right p₁) (cell.left p₁) (cell.hessian p₁) -
               nativePhysicalRatio j₀ met eb w₂.2.1 w₂.2.2 (src.chart (1, cell.angle p₂))
                  (cell.right p₂) (cell.left p₂) (cell.hessian p₂)| ≤
                L_ratio * (dist w₁ w₂ + dist (s₁ • t₁) (s₂ • t₂))))
    (hStageB :
      let Out := E (criticalDim n - n)
      let met := registeredStressCoordinateMetric n
      let eb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      ∀ (room : cbk.rooms i true) (k : (cbk.template i true room).centers),
        let T := cbk.template i true room
        let cell := T.cell k
        let src := T.source k.val
        let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × (Out →L[ℝ] Out) =>
          (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q,
               outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q))
        ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
          ∀ w, dist w (nominal z_anc.val) ≤ r / 2 →
            (∃ R_inv : Out →L[ℝ] StressCoordinateModel n,
              w.2.1.comp R_inv = ContinuousLinearMap.id ℝ Out ∧ ‖R_inv‖ ≤ I_row) →
            ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ nativeSamplingUnitBall cell.d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
              let pt := (w, cell.sectionPoint w + scale • t)
              let ξ := src.chart (1, cell.angle pt)
              let pair := nativePhysicalPair j₀ met eb w.2.1 w.2.2 ξ (cell.right pt) (cell.left pt)
              let G := α • phaseRowGram pair.1 pair.2
              spectralMinus ((G 0 1).im) G.det.re < 0 ∧
              M_minus ≤ |spectralMinus ((G 0 1).im) G.det.re| ∧
              (∀ v : EuclideanSpace ℂ (Fin 2),
                c_U * ‖v‖ ^ 2 ≤ (star (fun l : Fin 2 => v l) ⬝ᵥ G *ᵥ (fun l : Fin 2 => v l)).re) ∧
              Real.sqrt ((G 0 0).re + (G 1 1).re) ≤ M_U)
    (j_r : Fin R.packet.count) :
    (∀ z ∈ R.packet.window,
      ∀ θ : nativeRadialBodies
        (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
            (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g
            (originalCutoffBody atlas chart i)) k => nativeSamplingUnitBall k)
        (R.packet.sheet j_r) (R.packet.arity j_r),
        let field := R.packet.original j_r
        let p := (z, field.offset z + R.packet.samplingRadius • θ.val)
        let pair := nativePhysicalPair R.normal.stress (R.normal.metric z) R.packet.basis
          (R.normal.row z) (fderiv ℝ R.normal.row z)
          (field.frequency p) (field.angular.right p) (field.angular.left p)
        let H := field.angular.hessian p
        let U := sqrtWeightedColumns (phaseImaginaryWeight H) pair.1
        (∀ i' l' : Fin n, ‖H i' l'‖ ≤ M_H_mat) ∧
        spectralMinus (gramCross U) (gramDet U) < 0 ∧
        M_minus ≤ |spectralMinus (gramCross U) (gramDet U)| ∧
        R.packet.fieldRatio j_r z θ = spectralPlus (gramCross U) (gramDet U) / |spectralMinus (gramCross U) (gramDet U)| ∧
        (twoColumnGram U).PosDef ∧
        (∀ v : EuclideanSpace ℂ (Fin 2),
          c_U * ‖v‖ ^ 2 ≤ (star (fun l : Fin 2 => v l) ⬝ᵥ twoColumnGram U *ᵥ (fun l : Fin 2 => v l)).re) ∧
        ‖vecOfMat2 U‖ ≤ M_U) ∧
    (∀ z₁ ∈ R.packet.window, ∀ z₂ ∈ R.packet.window,
      ∀ θ₁ θ₂ : nativeRadialBodies
        (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
            (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g
            (originalCutoffBody atlas chart i)) k => nativeSamplingUnitBall k)
        (R.packet.sheet j_r) (R.packet.arity j_r),
        |R.packet.fieldRatio j_r z₁ θ₁ - R.packet.fieldRatio j_r z₂ θ₂| ≤
          L_ratio * (max (dist (R.normal.row z₁) (R.normal.row z₂))
            (dist (fderiv ℝ R.normal.row z₁) (fderiv ℝ R.normal.row z₂)) +
            R.packet.samplingRadius * dist θ₁.val θ₂.val)) := by
  classical
  let book := twoPartitionHalfRadius cbk hr
  let met := registeredStressCoordinateMetric n
  let eb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  obtain ⟨y, N, P_old, hx, stamp, kernel, frames, menu, receipt, labels, _, hnormal, hReadings,
    hwindow, _, _, hfields⟩ := trace
  subst hnormal
  obtain ⟨j_p, rfl⟩ := labels.surjective j_r
  obtain ⟨change, hch_mem, hch_eq⟩ := hReadings j_p
  obtain ⟨_, _, _, hratio_whole, _⟩ := hfields j_p
  have hBasisP : P_old.basis = eb := menu.basis_eq
  have hBasisR : R.packet.basis = eb := hratio_whole.2.1.trans hBasisP
  have hRadEq : R.packet.samplingRadius = P_old.samplingRadius := R.sample_eq.trans menu.radius.symm
  have hScaleLe : P_old.samplingRadius ≤ r / 2 := by rw [menu.radius]; exact menu.scale_le
  have hScaleHalf : P_old.samplingRadius ∈ Icc (0 : ℝ) (r / 2) := ⟨P_old.radius_pos.le, hScaleLe⟩
  have hreg_win := receipt.2.1
  let l_lab : bank.Label i true := (menu.index j_p).val
  let fz : book.Address i true := bank.frozen l_lab
  obtain ⟨observer, member, hclose⟩ := hreg_win j_p
  let live : book.Address i true := bank.matched l_lab observer member
  let T := cbk.template i true fz.room
  let cell := T.cell fz.center
  let src := T.source fz.center.val
  let stem := (fz.mark, fz.action)
  let jet := frozen_mean_jet R.normal stem
  -- Helper unpacking `change.symm θ.val` into `(t_cell ∈ unitBall, α ∈ [1, 1 + r/2])` and exact `G` / `H` / `ratio` equalities!
  have hUnpack (z₀ : E n) (hz₀ : z₀ ∈ R.packet.window)
      (θ₀ : nativeRadialBodies
        (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
            (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g
            (originalCutoffBody atlas chart i)) k => nativeSamplingUnitBall k)
        (R.packet.sheet (labels j_p)) (R.packet.arity (labels j_p))) :
      let plane_u := nativeRadialSourceSplit (P_old.arity j_p) (change.symm θ₀.val)
      let t_cell := menu.sourceAngle bank hx stamp kernel frames j_p plane_u.1
      let α := 1 + P_old.samplingRadius * (plane_u.2 + 1 / 2)
      let pt := (jet z₀, cell.sectionPoint (jet z₀) + P_old.samplingRadius • t_cell)
      let ξ := src.chart (1, cell.angle pt)
      let cellPair := nativePhysicalPair j₀ met eb (jet z₀).2.1 (jet z₀).2.2 ξ (cell.right pt) (cell.left pt)
      let field := R.packet.original (labels j_p)
      let p := (z₀, field.offset z₀ + R.packet.samplingRadius • θ₀.val)
      let pair := nativePhysicalPair R.normal.stress (R.normal.metric z₀) R.packet.basis
        (R.normal.row z₀) (fderiv ℝ R.normal.row z₀)
        (field.frequency p) (field.angular.right p) (field.angular.left p)
      let H := field.angular.hessian p
      let U := sqrtWeightedColumns (phaseImaginaryWeight H) pair.1
      t_cell ∈ nativeSamplingUnitBall cell.d ∧
      α ∈ Icc (1 : ℝ) (1 + r / 2) ∧
      H = α • cell.hessian pt ∧
      twoColumnGram U = α • phaseRowGram cellPair.1 cellPair.2 ∧
      R.packet.fieldRatio (labels j_p) z₀ θ₀ =
        nativePhysicalRatio j₀ met eb (jet z₀).2.1 (jet z₀).2.2 ξ (cell.right pt) (cell.left pt) (cell.hessian pt) := by
    intro plane_u t_cell α pt ξ cellPair field p pair H U
    have hch := hch_mem θ₀
    have hu_mem : plane_u.1 ∈ nativeSamplingUnitBall (P_old.arity j_p) := hch.1
    have ht_mem : t_cell ∈ nativeSamplingUnitBall cell.d :=
      menu.sourceAngle_maps bank hx stamp kernel frames j_p hu_mem
    have h01 : 0 ≤ plane_u.2 + 1 / 2 ∧ plane_u.2 + 1 / 2 ≤ 1 := by
      have hlo := hch.2.1; have hhi := hch.2.2; constructor <;> linarith
    have hα_mem : α ∈ Icc (1 : ℝ) (1 + r / 2) := by
      refine ⟨by dsimp only [α]; nlinarith [P_old.radius_pos], ?_⟩
      dsimp only [α]; nlinarith [P_old.radius_pos, hScaleLe]
    have hα_pos : 0 < α := zero_lt_one.trans_le hα_mem.1
    have hshift_eq : nativeRadialSourceSplit (P_old.arity j_p)
        (change.symm (R.packet.samplingRadius • θ₀.val)) =
        (P_old.samplingRadius • plane_u.1, P_old.samplingRadius * plane_u.2) := by
      rw [hRadEq, map_smul, map_smul]; rfl
    have hα_eq : 1 + P_old.samplingRadius / 2 +
        (nativeRadialSourceSplit (P_old.arity j_p) (change.symm (R.packet.samplingRadius • θ₀.val))).2 = α := by
      rw [hshift_eq]; dsimp only [α]; ring
    have hpair_ch := (hch_eq z₀ (R.packet.samplingRadius • θ₀.val) (hα_eq.symm ▸ hα_pos)).2
    rw [hshift_eq, hα_eq] at hpair_ch
    have hmet_z : R.normal.metric z₀ = met := congrFun R.metric_eq z₀
    have hshift_heq : HEq (P_old.samplingRadius • plane_u.1) (P_old.samplingRadius • t_cell) := by
      have hsm : P_old.samplingRadius • t_cell =
          matchingAngularSpace (menu.arity_eq j_p) (P_old.samplingRadius • plane_u.1) := by
        dsimp only [t_cell, OriginalTerminalTemplates.Anchors.HaarMenu.sourceAngle]
        rw [map_smul]
      rw [hsm]
      exact matchingAngularSpace_heq (menu.arity_eq j_p) (P_old.samplingRadius • plane_u.1)
    have hold_eq : (P_old.original j_p).physicalPairAtShift z₀ (P_old.samplingRadius • plane_u.1) =
        fz.physicalPairAtShift (registry := book) (N := R.normal) z₀ (P_old.samplingRadius • t_cell) :=
      heq_apply_eq' (menu.arity_eq j_p) (menu.pair_eq j_p z₀ hmet_z) hshift_heq
    have hH_eq : H = α • cell.hessian pt := by
      have h1 := congrArg Prod.snd hpair_ch
      have h2 := congrArg Prod.snd hold_eq
      exact h1.trans (congrArg (α • ·) h2)
    have hPair1_eq : pair.1 = cellPair.1 := by
      have h1 := congrArg (fun q => q.1.1) hpair_ch
      have h2 := congrArg (fun q => q.1.1) hold_eq
      have h3 : (field.physicalPairAtShift z₀ (R.packet.samplingRadius • θ₀.val)).1.1 = pair.1 := by
        rfl
      exact h3.symm.trans (h1.trans h2)
    have hPair2_eq : pair.2 = α • cellPair.2 := by
      have h1 := congrArg (fun q => q.1.2) hpair_ch
      have h2 := congrArg (fun q => q.1.2) hold_eq
      have h3 : (field.physicalPairAtShift z₀ (R.packet.samplingRadius • θ₀.val)).1.2 = pair.2 := by
        rfl
      exact h3.symm.trans (h1.trans (congrArg (α • ·) h2))
    have hphys_r := field.angular.physical p (field.inside z₀ hz₀ θ₀)
    have hGram_U : twoColumnGram U = phaseRowGram pair.1 pair.2 :=
      sqrtWeightedColumns_gram_eq_phaseRowGram H pair.1 pair.2
        hphys_r.2.2.1 hphys_r.2.2.2.1 hphys_r.2.2.2.2.1.posSemidef
    have hGram_scale : phaseRowGram pair.1 pair.2 = α • phaseRowGram cellPair.1 cellPair.2 := by
      rw [hPair1_eq, hPair2_eq]
      ext a' b'
      simp [phaseRowGram, Matrix.smul_apply, Matrix.mul_apply, Complex.real_smul, Finset.mul_sum,
        mul_sub, mul_left_comm, mul_comm]
      ring
    have hU_eq : twoColumnGram U = α • phaseRowGram cellPair.1 cellPair.2 := hGram_U.trans hGram_scale
    -- Also compute `twoColumnGram U_fz` for ratio equality
    have hphys_fz : NativePhysicalSampleAt j₀ met eb (jet z₀).2.1 (jet z₀).2.2 ξ
        (cell.right pt) (cell.left pt) (cell.hessian pt) := by
      have hdist : dist (jet z₀) ((live.mark, live.action), live.nominalJetPair book) ≤ r / 2 :=
        (hclose z₀ (hwindow ▸ hz₀)).le
      obtain ⟨paid⟩ := receipt.1
      have hinto : z₀ ∈ Metric.ball y (paid.radius j_p) := mem_iInter.mp (paid.window_eq ▸ (hwindow ▸ hz₀)).2 j_p
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hph, _, hfib⟩ := ((paid.box j_p).2.2 z₀ hinto).1
      have hpt_g : pt ∈ cell.guard := (hfib P_old.samplingRadius P_old.radius_pos
        (hScaleLe.trans ((half_le_self hr.le).trans (T.paid fz.center).2.2.1))).1 ht_mem
      exact (hph pt hpt_g).1
    let U_fz := sqrtWeightedColumns (phaseImaginaryWeight (cell.hessian pt)) cellPair.1
    have hGram_fz : twoColumnGram U_fz = phaseRowGram cellPair.1 cellPair.2 :=
      sqrtWeightedColumns_gram_eq_phaseRowGram (cell.hessian pt) cellPair.1 cellPair.2
        hphys_fz.2.2.1 hphys_fz.2.2.2.1 hphys_fz.2.2.2.2.1.posSemidef
    have hcross : gramCross U = α * gramCross U_fz := by
      unfold gramCross; rw [hU_eq, ← hGram_fz, Matrix.smul_apply, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    have hdet : gramDet U = α ^ 2 * gramDet U_fz := by
      unfold gramDet; rw [hU_eq, ← hGram_fz, Matrix.det_smul, Fintype.card_fin]
      simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.ofReal_pow]
    have hdet_pos : 0 < gramDet U_fz := by
      unfold gramDet; rw [hGram_fz]; exact (Complex.pos_iff.mp hphys_fz.2.2.2.2.2.2.1.det_pos).1
    have hrat_eq : R.packet.fieldRatio (labels j_p) z₀ θ₀ =
        nativePhysicalRatio j₀ met eb (jet z₀).2.1 (jet z₀).2.2 ξ (cell.right pt) (cell.left pt) (cell.hessian pt) := by
      change spectralRatio (gramCross U) (gramDet U) = spectralRatio (gramCross U_fz) (gramDet U_fz)
      rw [hcross, hdet]
      exact spectralRatio_radial_scale hα_pos hdet_pos
    exact ⟨ht_mem, hα_mem, hH_eq, hU_eq, hrat_eq⟩
  refine ⟨fun z₀ hz₀ θ₀ => ?_, fun z₁ hz₁ z₂ hz₂ θ₁ θ₂ => ?_⟩
  · have hU := hUnpack z₀ hz₀ θ₀
    have hdist : dist (jet z₀) ((live.mark, live.action), live.nominalJetPair book) ≤ r / 2 :=
      (hclose z₀ (hwindow ▸ hz₀)).le
    have hRinv := fullMetricRowJetPrice_rightInverse (hinv z₀ hz₀)
    have hA := (hStageA fz.room fz.center).1 observer live.selected (jet z₀) hdist
      P_old.samplingRadius hScaleHalf _ hU.1 _ hU.2.1
    have hB := hStageB fz.room fz.center observer live.selected (jet z₀) hdist hRinv
      P_old.samplingRadius hScaleHalf _ hU.1 _ hU.2.1
    have hphys_r := (R.packet.original (labels j_p)).angular.physical _
      ((R.packet.original (labels j_p)).inside z₀ hz₀ θ₀)
    have hPosU : (twoColumnGram _).PosDef := by
      rw [sqrtWeightedColumns_gram_eq_phaseRowGram _ _ _ hphys_r.2.2.1 hphys_r.2.2.2.1 hphys_r.2.2.2.2.1.posSemidef]
      exact hphys_r.2.2.2.2.2.2.1
    refine ⟨fun i' l' => by rw [hU.2.2.1]; exact hA i' l',
      ?_, ?_, rfl, hPosU, ?_, ?_⟩
    · change spectralMinus ((twoColumnGram _ 0 1).im) (twoColumnGram _).det.re < 0
      rw [hU.2.2.2.1]; exact hB.1
    · change M_minus ≤ |spectralMinus ((twoColumnGram _ 0 1).im) (twoColumnGram _).det.re|
      rw [hU.2.2.2.1]; exact hB.2.1
    · intro v; rw [hU.2.2.2.1]; exact hB.2.2.1 v
    · rw [norm_vecOfMat2_eq_sqrt_trace, hU.2.2.2.1]; exact hB.2.2.2
  · have hU₁ := hUnpack z₁ hz₁ θ₁
    have hU₂ := hUnpack z₂ hz₂ θ₂
    have hdist₁ : dist (jet z₁) ((live.mark, live.action), live.nominalJetPair book) ≤ r / 2 :=
      (hclose z₁ (hwindow ▸ hz₁)).le
    have hdist₂ : dist (jet z₂) ((live.mark, live.action), live.nominalJetPair book) ≤ r / 2 :=
      (hclose z₂ (hwindow ▸ hz₂)).le
    have hLip := (hStageA fz.room fz.center).2 observer observer live.selected live.selected
      (jet z₁) (jet z₂) hdist₁ hdist₂ P_old.samplingRadius hScaleHalf P_old.samplingRadius hScaleHalf
      _ hU₁.1 _ hU₂.1
    rw [hU₁.2.2.2.2, hU₂.2.2.2.2]
    refine hLip.trans ?_
    have hDistJet : dist (jet z₁) (jet z₂) =
        max (dist (R.normal.row z₁) (R.normal.row z₂))
          (dist (fderiv ℝ R.normal.row z₁) (fderiv ℝ R.normal.row z₂)) := by
      change max (dist stem stem)
        (max (dist (R.normal.row z₁) (R.normal.row z₂))
          (dist (fderiv ℝ R.normal.row z₁) (fderiv ℝ R.normal.row z₂))) = _
      rw [dist_self]
      exact max_eq_right (le_max_of_le_left dist_nonneg)
    have hDistShift :
        dist (P_old.samplingRadius •
            menu.sourceAngle bank hx stamp kernel frames j_p
              (nativeRadialSourceSplit (P_old.arity j_p) (change.symm θ₁.val)).1)
          (P_old.samplingRadius •
            menu.sourceAngle bank hx stamp kernel frames j_p
              (nativeRadialSourceSplit (P_old.arity j_p) (change.symm θ₂.val)).1) ≤
        R.packet.samplingRadius * dist θ₁.val θ₂.val := by
      rw [hRadEq, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg P_old.radius_pos.le,
        ← map_sub, LinearIsometryEquiv.norm_map]
      refine mul_le_mul_of_nonneg_left ?_ P_old.radius_pos.le
      have hsub1 : (nativeRadialSourceSplit (P_old.arity j_p) (change.symm θ₁.val)).1 -
          (nativeRadialSourceSplit (P_old.arity j_p) (change.symm θ₂.val)).1 =
          (nativeRadialSourceSplit (P_old.arity j_p) (change.symm (θ₁.val - θ₂.val))).1 := by
        rw [map_sub, map_sub]; rfl
      rw [hsub1]
      calc
        ‖(nativeRadialSourceSplit (P_old.arity j_p) (change.symm (θ₁.val - θ₂.val))).1‖
            ≤ ‖change.symm (θ₁.val - θ₂.val)‖ := norm_nativeRadialSourceSplit_fst_le _ _
        _ = ‖θ₁.val - θ₂.val‖ := LinearIsometryEquiv.norm_map _ _
        _ = dist θ₁.val θ₂.val := (dist_eq_norm _ _).symm
    rw [hDistJet]
    exact mul_le_mul_of_nonneg_left (add_le_add_left hDistShift _) hLrNN

/-- **Uniform Arity-Aggregated Sub-Ball Constants (`exists_uniform_sheet_subBall_constants`)**:
Instantiates `Neon2FullRadialSubBall.exists_fullRadial_resonanceFree_subBall` at `k = 1` over all
`d : Fin (arityCap + 1)` and returns ONE Stage-B/C quadruple `(c_sep_min, c_sep_max, c_sub_min, c_gap_min)`
valid for EVERY room regardless of its sheet count `k`! -/
theorem exists_uniform_sheet_subBall_constants (n arityCap : ℕ)
    (B_ord M_minus L_ratio : ℝ) (B_res : ℕ)
    (hBord : 0 < B_ord) (hMpos : 0 < M_minus) (hLr : 0 ≤ L_ratio) :
    ∃ c_sep_min c_sep_max c_sub_min c_gap_min : ℝ,
      0 < c_sep_min ∧ c_sep_min ≤ c_sep_max ∧ 0 < c_sub_min ∧ c_sub_min ≤ 1 / 2 ∧ 0 < c_gap_min ∧
      ∀ (k : ℕ) (arity : Fin k → ℕ), (∀ j, arity j ≤ arityCap) →
      ∀ (z₀ : E n) (t_room a : ℝ), 0 < t_room → 0 < a → c_sep_max * a ≤ 1 →
      ∀ (ratio plus minus : ∀ j : Fin k, E n × NativeMarkSource 96 (arity j + 1) → ℝ) (L_z : ℝ),
        (∀ j, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
          compactMaterialHaar (nativeRadialBody (nativeSamplingUnitBall (arity j)))
            (nativeRadialLaw (volume : Measure (NativeMarkSource 96 (arity j))))
            (spectralFailure (fun θ => ratio j (z₀, θ.val)) ε) ≤ ENNReal.ofReal (B_ord * ε / a)) →
        (∀ j, ∀ p ∈ ball z₀ t_room ×ˢ nativeRadialBody (nativeSamplingUnitBall (arity j)),
          minus j p < 0 ∧ M_minus ≤ |minus j p| ∧ ratio j p = plus j p / |minus j p|) →
        (∀ j, ∀ z ∈ ball z₀ t_room,
          ∀ θ₀ ∈ (1 / 2 : ℝ) • nativeRadialBody (nativeSamplingUnitBall (arity j)),
          ∀ θ ∈ nativeRadialBody (nativeSamplingUnitBall (arity j)),
          |ratio j (z, θ) - ratio j (z₀, θ₀)| ≤ L_z * t_room + L_ratio * a * dist θ θ₀) →
        L_z * t_room ≤ (c_sep_min * a) / (4 * ((B_res : ℝ) + 1) ^ 3) →
        ∃ t₀ : radialMomentAmbient arity,
          t₀ ∈ (1 / 2 : ℝ) • radialMomentBody arity ∧
          ∀ ρ_sub : ℝ, 0 < ρ_sub → ρ_sub ≤ c_sub_min →
            MapsTo (fun u : radialMomentAmbient arity => t₀ + ρ_sub • u)
              (radialMomentBody arity) (radialMomentBody arity) ∧
            ∀ j : Fin k, ∀ z ∈ ball z₀ t_room, ∀ u ∈ radialMomentBody arity, ∀ u₁ ≤ B_res, ∀ v₁ ≤ B_res,
              let p : E n × NativeMarkSource 96 (arity j + 1) := (z, t₀ j + ρ_sub • u j)
              c_gap_min * a ≤ |((u₁ : ℝ) + 1) * plus j p + ((v₁ : ℝ) + 1) * minus j p| ∧
              ((u₁ : ℝ) + 1) * plus j p + ((v₁ : ℝ) + 1) * minus j p ≠ 0 := by
  classical
  have hEach (d : Fin (arityCap + 1)) :=
    letI : (nativeRadialLaw (volume : Measure (NativeMarkSource 96 d.val))).IsAddHaarMeasure :=
      nativeRadialLaw_haar _
    let hG := nativeRadialBody_unitBall_geometry d.val
    exists_fullRadial_resonanceFree_subBall (k := 1) (X := E n)
      (W := fun _ : Fin 1 => NativeMarkSource 96 (d.val + 1))
      (fun _ => nativeRadialLaw (volume : Measure (NativeMarkSource 96 d.val)))
      (fun _ => nativeRadialBody (nativeSamplingUnitBall d.val))
      (fun _ => hG.1) (fun _ => hG.2.1) (fun _ => hG.2.2.1)
      1 B_ord M_minus L_ratio B_res zero_lt_one (fun _ => hG.2.2.2) hBord hMpos hLr
  choose c_sep c_sub c_gap hcsPos hcsubPos hcsubHalf hcgPos hSpec using hEach
  have hne : (Finset.univ : Finset (Fin (arityCap + 1))).Nonempty := ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_univ _⟩
  let c_sep_min : ℝ := Finset.univ.inf' hne c_sep
  let c_sep_max : ℝ := Finset.univ.sup' hne c_sep
  let c_sub_min : ℝ := Finset.univ.inf' hne c_sub
  let c_gap_min : ℝ := Finset.univ.inf' hne c_gap
  have hSepMinPos : 0 < c_sep_min := (Finset.lt_inf'_iff hne).mpr fun d _ => hcsPos d
  have hSepMinLeMax : c_sep_min ≤ c_sep_max :=
    (Finset.inf'_le c_sep (Finset.mem_univ ⟨0, Nat.succ_pos _⟩)).trans
      (Finset.le_sup' c_sep (Finset.mem_univ ⟨0, Nat.succ_pos _⟩))
  have hSubMinPos : 0 < c_sub_min := (Finset.lt_inf'_iff hne).mpr fun d _ => hcsubPos d
  have hSubMinHalf : c_sub_min ≤ 1 / 2 :=
    (Finset.inf'_le c_sub (Finset.mem_univ ⟨0, Nat.succ_pos _⟩)).trans (hcsubHalf _)
  have hGapMinPos : 0 < c_gap_min := (Finset.lt_inf'_iff hne).mpr fun d _ => hcgPos d
  refine ⟨c_sep_min, c_sep_max, c_sub_min, c_gap_min,
    hSepMinPos, hSepMinLeMax, hSubMinPos, hSubMinHalf, hGapMinPos, ?_⟩
  intro k arity hArity z₀ t_room a ht ha hSepMax1 ratio plus minus L_z hFail hModel hLip hLz
  have hSheet (j : Fin k) :
      ∃ tj : NativeMarkSource 96 (arity j + 1),
        tj ∈ (1 / 2 : ℝ) • nativeRadialBody (nativeSamplingUnitBall (arity j)) ∧
        ∀ ρ_sub : ℝ, 0 < ρ_sub → ρ_sub ≤ c_sub_min →
          MapsTo (fun u => tj + ρ_sub • u)
            (nativeRadialBody (nativeSamplingUnitBall (arity j)))
            (nativeRadialBody (nativeSamplingUnitBall (arity j))) ∧
          ∀ z ∈ ball z₀ t_room, ∀ u ∈ nativeRadialBody (nativeSamplingUnitBall (arity j)),
            ∀ u₁ ≤ B_res, ∀ v₁ ≤ B_res,
              let p : E n × NativeMarkSource 96 (arity j + 1) := (z, tj + ρ_sub • u)
              c_gap_min * a ≤ |((u₁ : ℝ) + 1) * plus j p + ((v₁ : ℝ) + 1) * minus j p| ∧
              ((u₁ : ℝ) + 1) * plus j p + ((v₁ : ℝ) + 1) * minus j p ≠ 0 := by
    let d : Fin (arityCap + 1) := ⟨arity j, Nat.lt_succ_of_le (hArity j)⟩
    have hcs_ge : c_sep_min ≤ c_sep d := Finset.inf'_le c_sep (Finset.mem_univ d)
    have hcs_le : c_sep d ≤ c_sep_max := Finset.le_sup' c_sep (Finset.mem_univ d)
    have hcsub_le : c_sub_min ≤ c_sub d := Finset.inf'_le c_sub (Finset.mem_univ d)
    have hcg_le : c_gap_min ≤ c_gap d := Finset.inf'_le c_gap (Finset.mem_univ d)
    have hFail1 : compactMaterialHaar (nativeRadialBody (nativeSamplingUnitBall d.val))
        (nativeRadialLaw (volume : Measure (NativeMarkSource 96 d.val)))
        (spectralFailure (fun θ => ratio j (z₀, θ.val)) (c_sep d * a)) ≤
        ENNReal.ofReal (B_ord * c_sep d) := by
      have h1 := hFail j (c_sep d * a) (mul_nonneg (hcsPos d).le ha.le)
        ((mul_le_mul_of_nonneg_right hcs_le ha.le).trans hSepMax1)
      have hEq : B_ord * (c_sep d * a) / a = B_ord * c_sep d := by field_simp [ha.ne']
      rwa [hEq] at h1
    have hLz1 : L_z * t_room ≤ (c_sep d * a) / (4 * ((B_res : ℝ) + 1) ^ 3) :=
      hLz.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcs_ge ha.le) (by positivity))
    obtain ⟨t1, ht1Mem, ht1Res⟩ := hSpec d z₀ t_room a ht ha
      (fun _ => ratio j) (fun _ => plus j) (fun _ => minus j) L_z
      (fun _ => hFail1) (fun _ => hModel j) (fun _ => hLip j) hLz1
    refine ⟨t1 0, ht1Mem 0, fun ρ_sub hρpos hρle => ?_⟩
    obtain ⟨hMaps1, hGap1⟩ := ht1Res ρ_sub hρpos (hρle.trans hcsub_le)
    refine ⟨hMaps1 0, fun z hz u hu u₁ hu₁ v₁ hv₁ => ?_⟩
    obtain ⟨hBnd, hNe⟩ := hGap1 0 z hz u hu u₁ hu₁ v₁ hv₁
    exact ⟨(mul_le_mul_of_nonneg_right hcg_le ha.le).trans hBnd, hNe⟩
  choose t₀ ht₀Mem ht₀Spec using hSheet
  have ht₀Body : t₀ ∈ (1 / 2 : ℝ) • radialMomentBody arity := by
    choose u₀ hu₀ hEq using fun j => ht₀Mem j
    exact ⟨u₀, fun j _ => hu₀ j, funext hEq⟩
  refine ⟨t₀, ht₀Body, fun ρ_sub hρpos hρle => ⟨fun u hu j _ => (ht₀Spec j ρ_sub hρpos hρle).1 (hu j (mem_univ j)),
    fun j z hz u hu u₁ hu₁ v₁ hv₁ => (ht₀Spec j ρ_sub hρpos hρle).2 z hz (u j) (hu j (mem_univ j)) u₁ hu₁ v₁ hv₁⟩⟩

/-- **Sub-Ball Pushforward of `RadialMomentStrata` with Exact Haar Scaling & Pullback**:
Pushes any `RadialMomentStrata arity deg slots reserve` through `φ(x) = t₀ + ρ_sub • x` into open
sub-ball strata `U_sub s ⊆ radialMomentBody arity` with Haar measure at least
`ENNReal.ofReal (ρ_sub ^ finrank ℝ (radialMomentAmbient arity) * reserve)`, such that ANY tuple
`node` with `∀ s, node s ∈ U_sub s` pulls back to a genuine degree-`deg` `RadialFixedMomentPacket`! -/
theorem subBall_pushforward_radialMomentStrata {k deg slots : ℕ} (arity : Fin k → ℕ)
    {reserve : ℝ} (hres : 0 < reserve)
    (hStrata : RadialMomentStrata arity deg slots reserve)
    {t₀ : radialMomentAmbient arity} (ht₀ : t₀ ∈ (1 / 2 : ℝ) • radialMomentBody arity)
    {ρ_sub : ℝ} (hρpos : 0 < ρ_sub) (hρle : ρ_sub ≤ 1 / 2) :
    let hComp : IsCompact (radialMomentBody arity) :=
      isCompact_univ_pi fun j => (nativeRadialBody_unitBall_geometry (arity j)).1
    let hConv : Convex ℝ (radialMomentBody arity) :=
      convex_pi fun j _ => (nativeRadialBody_unitBall_geometry (arity j)).2.1
    let hZero : (0 : radialMomentAmbient arity) ∈ interior (radialMomentBody arity) := by
      rw [interior_pi_set Set.finite_univ]
      exact fun j _ => (nativeRadialBody_unitBall_geometry (arity j)).2.2.1
    let hMaps := (convex_half_subBall_mapsTo hConv (interior_subset hZero) ht₀ hρpos hρle).1
    let φ : radialMomentBody arity → radialMomentBody arity := fun x => ⟨t₀ + ρ_sub • x.val, hMaps x.property⟩
    ∃ U_sub : Fin slots → Set (radialMomentBody arity),
      (∀ s, IsOpen (U_sub s) ∧
        ENNReal.ofReal (ρ_sub ^ Module.finrank ℝ (radialMomentAmbient arity) * reserve) ≤
          radialMomentHaar arity (U_sub s)) ∧
      ∀ node : Fin slots → radialMomentBody arity, (∀ s, node s ∈ U_sub s) →
        ∃ pack : RadialFixedMomentPacket arity deg slots,
          ∀ s, node s = φ (pack.rule.node s) := by
  intro hComp hConv hZero hMaps φ
  obtain ⟨U, hU, hPack⟩ := hStrata
  let law : ∀ j : Fin k, Measure (NativeMarkSource 96 (arity j + 1)) :=
    fun j => nativeRadialLaw (volume : Measure (NativeMarkSource 96 (arity j)))
  letI (j : Fin k) : (law j).IsAddHaarMeasure := nativeRadialLaw_haar _
  let μ : Measure (radialMomentAmbient arity) := Measure.pi law
  let U_sub : Fin slots → Set (radialMomentBody arity) :=
    fun s => φ '' (U s ∩ {x : radialMomentBody arity | x.val ∈ interior (radialMomentBody arity)})
  have hPush (s : Fin slots) :=
    convex_subBall_open_and_measure μ hComp hConv hZero ht₀ hρpos hρle (U s) (hU s).1
  refine ⟨U_sub, fun s => ⟨(hPush s).1, ?_⟩, fun node hNode => ?_⟩
  · have hEq : radialMomentHaar arity (U_sub s) =
        ENNReal.ofReal (ρ_sub ^ Module.finrank ℝ (radialMomentAmbient arity)) * radialMomentHaar arity (U s) :=
      (hPush s).2.1
    rw [hEq, ENNReal.ofReal_mul (pow_nonneg hρpos.le _)]
    exact mul_le_mul_left' (hU s).2 _
  · have hPull (s : Fin slots) : ∃ x ∈ U s, node s = φ x := (hPush s).2.2 (node s) (hNode s)
    choose x hxU hxEq using hPull
    obtain ⟨pack, hNodeEq⟩ := hPack x hxU
    exact ⟨pack, fun s => (hxEq s).trans (congrArg φ (congrFun hNodeEq.symm s))⟩

private lemma castMarkSource_mem_nativeRadialBodies {Host : Type*} {s : Host} {d l : ℕ}
    (hEq : d + 1 = l) {u : NativeMarkSource 96 (d + 1)}
    (hu : u ∈ nativeRadialBody (nativeSamplingUnitBall d)) :
    castMarkSource hEq u ∈
      nativeRadialBodies (fun (_ : Host) k => nativeSamplingUnitBall k) s l := by
  cases hEq; exact hu

private lemma sheet_failure_eq_cast {Host : Type*} {s : Host} {d l : ℕ} (hEq : d + 1 = l)
    (f : nativeRadialBodies (fun (_ : Host) k => nativeSamplingUnitBall k) s l → ℝ) (ε₀ : ℝ) :
    compactMaterialHaar (nativeRadialBody (nativeSamplingUnitBall d))
      (nativeRadialLaw (volume : Measure (NativeMarkSource 96 d)))
      (spectralFailure (fun u : nativeRadialBody (nativeSamplingUnitBall d) =>
        f ⟨castMarkSource hEq u.val, castMarkSource_mem_nativeRadialBodies hEq u.property⟩) ε₀) =
    compactMaterialHaar (nativeRadialBodies (fun (_ : Host) k => nativeSamplingUnitBall k) s l)
      (nativeRadialLaws (fun (_ : Host) k => (volume : Measure (NativeMarkSource 96 k))) s l)
      (spectralFailure f ε₀) := by
  cases hEq; rfl

/-- Converts `OriginalRadialRoomTrace.ordinary_sheet_price` directly into the `compactMaterialHaar`
spectral failure measure bound on `nativeRadialBody (nativeSamplingUnitBall (arity j))` along
`hShape : R.packet.arity = fun j => arity j + 1`. -/
theorem room_sheet_failure_bound_on_unitBall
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
    (arity : Fin R.packet.count → ℕ)
    (hShape : R.packet.arity = fun j => arity j + 1)
    (j : Fin R.packet.count) (z₀ : E n) (hz₀ : z₀ ∈ R.packet.window)
    (ε₀ : ℝ) (hε0 : 0 ≤ ε₀) (hε1 : ε₀ ≤ 1) :
    let K := nativeRadialBody (nativeSamplingUnitBall (arity j))
    let hj : arity j + 1 = R.packet.arity j := (congrFun hShape j).symm
    let θOf : K → nativeRadialBodies
        (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
            (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g
            (originalCutoffBody atlas chart i)) k => nativeSamplingUnitBall k)
        (R.packet.sheet j) (R.packet.arity j) :=
      fun u => ⟨castMarkSource hj u.val, castMarkSource_mem_nativeRadialBodies hj u.property⟩
    compactMaterialHaar K (nativeRadialLaw (volume : Measure (NativeMarkSource 96 (arity j))))
      (spectralFailure (fun u : K => R.packet.fieldRatio j z₀ (θOf u)) ε₀) ≤
      ENNReal.ofReal (bank.ordinaryRatioBudget * ε₀ / a) := by
  intro K hj θOf
  have hOrig := trace.ordinary_sheet_price (anchors := bank)
    (fun _ _ => inferInstance) (fun _ _ => nativeSamplingUnitBall_compact _) j z₀ hz₀ ε₀ hε0 hε1
  have hFin : R.packet.sheetLaw j (spectralFailure (R.packet.fieldRatio j z₀) ε₀) ≠ ⊤ := by
    letI : IsFiniteMeasure (R.packet.sheetLaw j) :=
      (compactMaterialHaar_spec _ _ (R.compact j)).1
    exact measure_ne_top _ _
  have hENN : R.packet.sheetLaw j (spectralFailure (R.packet.fieldRatio j z₀) ε₀) ≤
      ENNReal.ofReal (bank.ordinaryRatioBudget * ε₀ / a) := by
    rw [← ENNReal.ofReal_toReal hFin]
    exact ENNReal.ofReal_le_ofReal hOrig
  rw [sheet_failure_eq_cast hj (R.packet.fieldRatio j z₀) ε₀]
  exact hENN

end TraceAndSubBall

#print axioms castMarkSource
#print axioms norm_nativeRadialSourceSplit_fst_le
#print axioms nativeRadialBody_unitBall_geometry
#print axioms radialMomentAmbient_finrank_le
#print axioms norm_vecOfMat2_eq_sqrt_trace
#print axioms cbk_halfRadius_ratio_and_transport_bounds
#print axioms radialRoom_transport_matrix_and_lip_of_trace
#print axioms exists_uniform_sheet_subBall_constants
#print axioms subBall_pushforward_radialMomentStrata
#print axioms room_sheet_failure_bound_on_unitBall

end CriticalEmbedding.Feedback.Neon2MainTransportSubBall
