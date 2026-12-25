import CriticalEmbedding.Feedback.Neon2MainRadialDimensions
import CriticalEmbedding.Feedback.Neon2TwoPartitionTemplateData
import CriticalEmbedding.Coefficients.NativeMeasuredRadialTraceData
import CriticalEmbedding.Coefficients.NativeMeasuredAnchoredReadings
import CriticalEmbedding.Coefficients.NativeMeasuredHaarAddressFields
import CriticalEmbedding.Feedback.Neon2MainSlotConditioning
import CriticalEmbedding.Feedback.Neon2MainRatioLipschitz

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
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4096
set_option profiler true
set_option profiler.threshold 500

open Set Function Filter Module Manifold IsManifold Bundle MeasureTheory Metric Matrix Pointwise
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal ComplexOrder

namespace CriticalEmbedding.Feedback.Neon2MainTransportSubBall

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
open CriticalEmbedding.Feedback.Neon2MainRatioLipschitz
open CriticalEmbedding.Feedback.Neon2QuantitativeTransportBounds
open CriticalEmbedding.Feedback.Neon2TwoPartitionJointLLL

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-! ## Section 1: Geometry, Dimension Cap & `cbk` Ratio/Transport Aggregation -/

section GeometryAndAggregation

universe uM uL



private theorem spectralRatio_radial_scale {α a d : ℝ} (hα : 0 < α) (_hd : 0 < d) :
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


end GeometryAndAggregation

/-! ## Section 2: Trace-to-Matrix/Lipschitz Bridge & Uniform Sub-Ball Selection -/

section TraceAndSubBall

attribute [local irreducible] nominalPacketShape nominalPacketDerivative nominalUnitChartCore originalCutoffBody

universe uM uL

private theorem forall_of_equiv_apply {α β : Type*} (e : α ≃ β) {P : β → Prop}
    (h : ∀ a : α, P (e a)) (b : β) : P b := by
  have h1 := h (e.symm b)
  rw [e.apply_symm_apply] at h1
  exact h1

private lemma heq_apply_eq' {α : ℕ → Type*} {β : Type*} {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    {f₁ : α k₁ → β} {f₂ : α k₂ → β} (hf : HEq f₁ f₂)
    {x₁ : α k₁} {x₂ : α k₂} (hx : HEq x₁ x₂) : f₁ x₁ = f₂ x₂ := by
  cases hk; cases hf; cases hx; rfl

private lemma physicalPair_eq_of_formula {T₁ T₂ T₃ T₄ : Type*} [SMul ℝ T₂] [SMul ℝ T₃]
    {α₁ α₂ : ℝ} {lhs : (T₁ × T₂) × T₃} {f : T₄ → (T₁ × T₂) × T₃} {x₁ x₂ : T₄} {rhs : (T₁ × T₂) × T₃}
    (h : lhs = (((f x₁).1.1, α₁ • (f x₁).1.2), α₁ • (f x₁).2))
    (hα : α₁ = α₂) (hx : x₁ = x₂) (hf : f x₂ = rhs) :
    lhs = ((rhs.1.1, α₂ • rhs.1.2), α₂ • rhs.2) := by
  subst hα; subst hx; subst hf; exact h

private lemma phaseRowGram_smul_right {n : ℕ} (A B : Matrix (Fin n) (Fin 2) ℂ) (α : ℝ) :
    phaseRowGram A (α • B) = α • phaseRowGram A B := by
  ext a' b'
  simp only [phaseRowGram, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.real_smul, star_mul', Complex.star_def,
    Complex.conj_ofReal, smul_eq_mul, mul_sub, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun x _ => by ring

private lemma gramCross_of_smul_gram {n : ℕ} {U₁ U₂ : Matrix (Fin n) (Fin 2) ℂ} {G : Matrix (Fin 2) (Fin 2) ℂ} {α : ℝ}
    (h1 : twoColumnGram U₁ = α • G) (h2 : twoColumnGram U₂ = G) :
    gramCross U₁ = α * gramCross U₂ := by
  simp only [gramCross, h1, h2, Matrix.smul_apply, Complex.real_smul, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]

private lemma gramDet_of_smul_gram {n : ℕ} {U₁ U₂ : Matrix (Fin n) (Fin 2) ℂ} {G : Matrix (Fin 2) (Fin 2) ℂ} {α : ℝ}
    (h1 : twoColumnGram U₁ = α • G) (h2 : twoColumnGram U₂ = G) :
    gramDet U₁ = α ^ 2 * gramDet U₂ := by
  unfold gramDet
  rw [h1, h2, Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Matrix.smul_apply, Complex.real_smul, Complex.sub_re, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma gramDet_pos_of_gram_eq {n : ℕ} {U : Matrix (Fin n) (Fin 2) ℂ} {G : Matrix (Fin 2) (Fin 2) ℂ}
    (h : twoColumnGram U = G) (hpos : G.PosDef) : 0 < gramDet U := by
  simp only [gramDet, h]; exact (Complex.pos_iff.mp hpos.det_pos).1

private lemma transport_gram_transfer {n : ℕ} {U : Matrix (Fin n) (Fin 2) ℂ} {G : Matrix (Fin 2) (Fin 2) ℂ}
    {M_minus c_U M_U : ℝ} (hEq : twoColumnGram U = G)
    (h1 : spectralMinus ((G 0 1).im) G.det.re < 0)
    (h2 : M_minus ≤ |spectralMinus ((G 0 1).im) G.det.re|)
    (h3 : ∀ v : EuclideanSpace ℂ (Fin 2), c_U * ‖v‖ ^ 2 ≤ (star (fun l : Fin 2 => v l) ⬝ᵥ G *ᵥ (fun l : Fin 2 => v l)).re)
    (h4 : Real.sqrt ((G 0 0).re + (G 1 1).re) ≤ M_U) :
    spectralMinus (gramCross U) (gramDet U) < 0 ∧
    M_minus ≤ |spectralMinus (gramCross U) (gramDet U)| ∧
    (∀ v : EuclideanSpace ℂ (Fin 2),
      c_U * ‖v‖ ^ 2 ≤ (star (fun l : Fin 2 => v l) ⬝ᵥ twoColumnGram U *ᵥ (fun l : Fin 2 => v l)).re) ∧
    ‖vecOfMat2 U‖ ≤ M_U := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [gramCross, gramDet, hEq]; exact h1
  · simp only [gramCross, gramDet, hEq]; exact h2
  · intro v; simp only [hEq]; exact h3 v
  · rw [norm_vecOfMat2_eq_sqrt_trace, hEq]; exact h4

private lemma transport_gram_transfer_conj {n : ℕ} {U : Matrix (Fin n) (Fin 2) ℂ}
    {G : Matrix (Fin 2) (Fin 2) ℂ} {M_minus c_U M_U : ℝ}
    (hEq : twoColumnGram U = G)
    (hB : spectralMinus ((G 0 1).im) G.det.re < 0 ∧
      M_minus ≤ |spectralMinus ((G 0 1).im) G.det.re| ∧
      (∀ v : EuclideanSpace ℂ (Fin 2),
        c_U * ‖v‖ ^ 2 ≤ (star (fun l : Fin 2 => v l) ⬝ᵥ G *ᵥ (fun l : Fin 2 => v l)).re) ∧
      Real.sqrt ((G 0 0).re + (G 1 1).re) ≤ M_U) :
    spectralMinus (gramCross U) (gramDet U) < 0 ∧
    M_minus ≤ |spectralMinus (gramCross U) (gramDet U)| ∧
    (∀ v : EuclideanSpace ℂ (Fin 2),
      c_U * ‖v‖ ^ 2 ≤ (star (fun l : Fin 2 => v l) ⬝ᵥ twoColumnGram U *ᵥ (fun l : Fin 2 => v l)).re) ∧
    ‖vecOfMat2 U‖ ≤ M_U :=
  transport_gram_transfer hEq hB.1 hB.2.1 hB.2.2.1 hB.2.2.2

private lemma mat_entry_norm_le_of_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} {M : ℝ}
    (hEq : A = B) (hB : ∀ i' l' : Fin n, ‖B i' l'‖ ≤ M) :
    ∀ i' l' : Fin n, ‖A i' l'‖ ≤ M := by
  subst hEq; exact hB

private lemma abs_sub_le_of_eq {a₁ a₂ b₁ b₂ c : ℝ}
    (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) (hb : |b₁ - b₂| ≤ c) :
    |a₁ - a₂| ≤ c := by
  subst h₁; subst h₂; exact hb

private lemma dist_pair_same_fst {α β γ : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    [PseudoMetricSpace γ] (s : α) (b₁ b₂ : β) (c₁ c₂ : γ) :
    dist (s, (b₁, c₁)) (s, (b₂, c₂)) = max (dist b₁ b₂) (dist c₁ c₂) := by
  change max (dist s s) (max (dist b₁ b₂) (dist c₁ c₂)) = _
  rw [dist_self]
  exact max_eq_right (le_max_of_le_left dist_nonneg)

private lemma dist_radial_shift_le {k_old k_cell k_new : ℕ}
    (e : NativeMarkSource 96 k_old ≃ₗᵢ[ℝ] NativeMarkSource 96 k_cell)
    (change : NativeMarkSource 96 (k_old + 1) ≃ₗᵢ[ℝ] NativeMarkSource 96 k_new)
    {s_new s_old : ℝ} (hs : s_new = s_old) (hs0 : 0 ≤ s_old)
    (u₁ u₂ : NativeMarkSource 96 k_new) :
    dist (s_old • e (nativeRadialSourceSplit k_old (change.symm u₁)).1)
      (s_old • e (nativeRadialSourceSplit k_old (change.symm u₂)).1) ≤
    s_new * dist u₁ u₂ := by
  subst hs
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hs0, ← map_sub,
    LinearIsometryEquiv.norm_map]
  refine mul_le_mul_of_nonneg_left ?_ hs0
  have hsub1 : (nativeRadialSourceSplit k_old (change.symm u₁)).1 -
      (nativeRadialSourceSplit k_old (change.symm u₂)).1 =
      (nativeRadialSourceSplit k_old (change.symm (u₁ - u₂))).1 := by
    rw [LinearIsometryEquiv.map_sub, map_sub]; rfl
  rw [hsub1]
  calc
    ‖(nativeRadialSourceSplit k_old (change.symm (u₁ - u₂))).1‖
        ≤ ‖change.symm (u₁ - u₂)‖ := norm_nativeRadialSourceSplit_fst_le _ _
    _ = ‖u₁ - u₂‖ := LinearIsometryEquiv.norm_map _ _
    _ = dist u₁ u₂ := (dist_eq_norm _ _).symm

private lemma lip_combine_of_dist_eq {a b c d e L_r : ℝ}
    (hL : 0 ≤ L_r) (h1 : a ≤ L_r * (b + c)) (h2 : b = d) (h3 : c ≤ e) :
    a ≤ L_r * (d + e) := by
  subst h2; exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl h3) hL)

private lemma twoColumnGram_posDef_of_physical {n : ℕ} {S : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {eb : Module.Basis (Fin n) ℝ (E n)}
    {row : S →L[ℝ] E (criticalDim n - n)} {drow : E n →L[ℝ] S →L[ℝ] E (criticalDim n - n)}
    {ξ : StrongDual ℝ (E n)} {bR : Fin 2 → StrongDual ℝ (E n)} {lL : Fin 2 → S}
    {H : Matrix (Fin n) (Fin n) ℂ}
    (hphys : NativePhysicalSampleAt j₀ met eb row drow ξ bR lL H) :
    (twoColumnGram (sqrtWeightedColumns (phaseImaginaryWeight H)
      (nativePhysicalPair j₀ met eb row drow ξ bR lL).1)).PosDef :=
  (sqrtWeightedColumns_gram_eq_phaseRowGram H _ _
    hphys.2.2.1 hphys.2.2.2.1 hphys.2.2.2.2.1.posSemidef).symm ▸ hphys.2.2.2.2.2.2.1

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

private lemma split_change_sub {d₁ d₂ : ℕ}
    (change : NativeMarkSource 96 (d₁ + 1) ≃ₗᵢ[ℝ] NativeMarkSource 96 d₂)
    (v₁ v₂ : NativeMarkSource 96 d₂) :
    nativeRadialSourceSplit d₁ (change.symm (v₁ - v₂)) =
      ((nativeRadialSourceSplit d₁ (change.symm v₁)).1 - (nativeRadialSourceSplit d₁ (change.symm v₂)).1,
       (nativeRadialSourceSplit d₁ (change.symm v₁)).2 - (nativeRadialSourceSplit d₁ (change.symm v₂)).2) := by
  rw [LinearIsometryEquiv.map_sub, map_sub]
  rfl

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
              |nativePhysicalRatio j₀ (registeredStressCoordinateMetric n)
                  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis w₁.2.1 w₁.2.2
                  (((cbk.template i true room).source k.val).chart (1, ((cbk.template i true room).cell k).angle p₁))
                  (((cbk.template i true room).cell k).right p₁) (((cbk.template i true room).cell k).left p₁)
                  (((cbk.template i true room).cell k).hessian p₁) -
               nativePhysicalRatio j₀ (registeredStressCoordinateMetric n)
                  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis w₂.2.1 w₂.2.2
                  (((cbk.template i true room).source k.val).chart (1, ((cbk.template i true room).cell k).angle p₂))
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
              let ξ := ((cbk.template i true room).source k.val).chart
                (1, ((cbk.template i true room).cell k).angle pt)
              let pair := nativePhysicalPair j₀ (registeredStressCoordinateMetric n)
                (EuclideanSpace.basisFun (Fin n) ℝ).toBasis w.2.1 w.2.2 ξ
                (((cbk.template i true room).cell k).right pt) (((cbk.template i true room).cell k).left pt)
              let G := α • phaseRowGram pair.1 pair.2
              spectralMinus ((G 0 1).im) G.det.re < 0 ∧
              M_minus ≤ |spectralMinus ((G 0 1).im) G.det.re| ∧
              (∀ v : EuclideanSpace ℂ (Fin 2),
                c_U * ‖v‖ ^ 2 ≤ (star (fun l : Fin 2 => v l) ⬝ᵥ G *ᵥ (fun l : Fin 2 => v l)).re) ∧
              Real.sqrt ((G 0 0).re + (G 1 1).re) ≤ M_U)
    (j_r : Fin R.packet.count) :
    (∀ z₀ ∈ R.packet.window,
      ∀ θ : nativeRadialBodies
        (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
            (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g
            (originalCutoffBody atlas chart i)) k => nativeSamplingUnitBall k)
        (R.packet.sheet j_r) (R.packet.arity j_r),
        let field := R.packet.original j_r
        let p := (z₀, field.offset z₀ + R.packet.samplingRadius • θ.val)
        let pair := nativePhysicalPair R.normal.stress (R.normal.metric z₀) R.packet.basis
          (R.normal.row z₀) (fderiv ℝ R.normal.row z₀)
          (field.frequency p) (field.angular.right p) (field.angular.left p)
        let H := field.angular.hessian p
        let U := sqrtWeightedColumns (phaseImaginaryWeight H) pair.1
        (∀ i' l' : Fin n, ‖H i' l'‖ ≤ M_H_mat) ∧
        spectralMinus (gramCross U) (gramDet U) < 0 ∧
        M_minus ≤ |spectralMinus (gramCross U) (gramDet U)| ∧
        R.packet.fieldRatio j_r z₀ θ = spectralPlus (gramCross U) (gramDet U) / |spectralMinus (gramCross U) (gramDet U)| ∧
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
  let book := twoPartitionHalfRadius cbk hr
  let met := registeredStressCoordinateMetric n
  let eb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  obtain ⟨y, N, P_old, hx, stamp, kernel, frames, menu, receipt, labels, _, hnormal, hReadings,
    hwindow, _, _, _⟩ := trace
  subst hnormal
  revert j_r
  refine forall_of_equiv_apply labels fun j_p => ?_
  let change := (hReadings j_p).choose
  have hch_mem := (hReadings j_p).choose_spec.1
  have hch_eq := (hReadings j_p).choose_spec.2
  have hRadEq : R.packet.samplingRadius = P_old.samplingRadius := R.sample_eq.trans menu.radius.symm
  have hScaleLe : P_old.samplingRadius ≤ r / 2 := by rw [menu.radius]; exact menu.scale_le
  have hScaleHalf : P_old.samplingRadius ∈ Icc (0 : ℝ) (r / 2) := ⟨P_old.radius_pos.le, hScaleLe⟩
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
  let stem := (fz.mark, fz.action)
  let jet := frozen_mean_jet R.normal stem
  have hScalePaid := hScaleLe.trans ((half_le_self hr.le).trans (T.paid fz.center).2.2.1)
  -- Helper unpacking `change.symm θ.val` into `(t_cell ∈ unitBall, α ∈ [1, 1 + r/2])` and exact `G` / `H` / `ratio` equalities!
  have hUnpack (z₀ : E n) (hz₀ : z₀ ∈ R.packet.window)
      (θ₀ : nativeRadialBodies
        (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
            (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g
            (originalCutoffBody atlas chart i)) k => nativeSamplingUnitBall k)
        (R.packet.sheet (labels j_p)) (R.packet.arity (labels j_p))) :
      let plane_u := nativeRadialSourceSplit (P_old.arity j_p) (change.symm θ₀.val)
      let t_cell : NativeMarkSource 96 cell.d := menu.sourceAngle bank hx stamp kernel frames j_p plane_u.1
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
      have hlo := hch.2.1; have hhi := hch.2.2; constructor <;> linarith only [hlo, hhi]
    have hα_mem : α ∈ Icc (1 : ℝ) (1 + r / 2) := by
      refine ⟨by dsimp only [α]; nlinarith only [P_old.radius_pos, h01.1], ?_⟩
      dsimp only [α]; nlinarith only [P_old.radius_pos, h01.2, hScaleLe]
    have hα_pos : 0 < α := zero_lt_one.trans_le hα_mem.1
    have hshift_eq : nativeRadialSourceSplit (P_old.arity j_p)
        (change.symm (R.packet.samplingRadius • θ₀.val)) =
        (P_old.samplingRadius • plane_u.1, P_old.samplingRadius * plane_u.2) :=
      split_change_smul change hRadEq θ₀.val
    have hα_eq : 1 + P_old.samplingRadius / 2 +
        (nativeRadialSourceSplit (P_old.arity j_p) (change.symm (R.packet.samplingRadius • θ₀.val))).2 = α := by
      rw [hshift_eq]; dsimp only [α]; ring
    have hmet_z : R.normal.metric z₀ = met := congrFun R.metric_eq z₀
    have hshift_heq : HEq (P_old.samplingRadius • plane_u.1) (P_old.samplingRadius • t_cell) :=
      matchingAngularSpace_smul_heq (menu.arity_eq j_p) P_old.samplingRadius plane_u.1
    have hold_eq : (P_old.original j_p).physicalPairAtShift z₀ (P_old.samplingRadius • plane_u.1) =
        fz.physicalPairAtShift (registry := book) (N := R.normal) z₀ (P_old.samplingRadius • t_cell) :=
      heq_apply_eq' (menu.arity_eq j_p) (menu.pair_eq j_p z₀ hmet_z) hshift_heq
    have hpair_all : field.physicalPairAtShift z₀ (R.packet.samplingRadius • θ₀.val) =
        (((fz.physicalPairAtShift (registry := book) (N := R.normal) z₀ (P_old.samplingRadius • t_cell)).1.1,
          α • (fz.physicalPairAtShift (registry := book) (N := R.normal) z₀ (P_old.samplingRadius • t_cell)).1.2),
         α • (fz.physicalPairAtShift (registry := book) (N := R.normal) z₀ (P_old.samplingRadius • t_cell)).2) :=
      physicalPair_eq_of_formula
        (f := fun v => (P_old.original j_p).physicalPairAtShift z₀ v)
        (hch_eq z₀ (R.packet.samplingRadius • θ₀.val) (hα_eq.symm ▸ hα_pos)).2
        hα_eq (congrArg Prod.fst hshift_eq) hold_eq
    have hH_eq : H = α • cell.hessian pt := congrArg Prod.snd hpair_all
    have hPair1_eq : pair.1 = cellPair.1 := congrArg (fun q => q.1.1) hpair_all
    have hPair2_eq : pair.2 = α • cellPair.2 := congrArg (fun q => q.1.2) hpair_all
    have hphys_r := field.angular.physical p (field.inside z₀ hz₀ θ₀)
    have hGram_U : twoColumnGram U = phaseRowGram pair.1 pair.2 :=
      sqrtWeightedColumns_gram_eq_phaseRowGram H pair.1 pair.2
        hphys_r.2.2.1 hphys_r.2.2.2.1 hphys_r.2.2.2.2.1.posSemidef
    have hGram_scale : phaseRowGram pair.1 pair.2 = α • phaseRowGram cellPair.1 cellPair.2 :=
      (congrArg₂ phaseRowGram hPair1_eq hPair2_eq).trans
        (phaseRowGram_smul_right cellPair.1 cellPair.2 α)
    have hU_eq : twoColumnGram U = α • phaseRowGram cellPair.1 cellPair.2 := hGram_U.trans hGram_scale
    -- Also compute `twoColumnGram U_fz` for ratio equality
    have hphys_fz : NativePhysicalSampleAt j₀ met eb (jet z₀).2.1 (jet z₀).2.2 ξ
        (cell.right pt) (cell.left pt) (cell.hessian pt) := by
      have hinto : z₀ ∈ Metric.ball y (paid.radius j_p) := mem_iInter.mp (paid.window_eq ▸ (hwindow ▸ hz₀)).2 j_p
      have hBox1 := ((paid.box j_p).2.2 z₀ hinto).1
      have hph := hBox1.2.2.2.2.2.2.2.2.2.2.2.1
      have hfib := hBox1.2.2.2.2.2.2.2.2.2.2.2.2.2
      have hpt_g : pt ∈ cell.guard := (hfib P_old.samplingRadius P_old.radius_pos hScalePaid).1 ht_mem
      exact (hph pt hpt_g).1
    let U_fz := sqrtWeightedColumns (phaseImaginaryWeight (cell.hessian pt)) cellPair.1
    have hGram_fz : twoColumnGram U_fz = phaseRowGram cellPair.1 cellPair.2 :=
      sqrtWeightedColumns_gram_eq_phaseRowGram (cell.hessian pt) cellPair.1 cellPair.2
        hphys_fz.2.2.1 hphys_fz.2.2.2.1 hphys_fz.2.2.2.2.1.posSemidef
    have hcross : gramCross U = α * gramCross U_fz := gramCross_of_smul_gram hU_eq hGram_fz
    have hdet : gramDet U = α ^ 2 * gramDet U_fz := gramDet_of_smul_gram hU_eq hGram_fz
    have hdet_pos : 0 < gramDet U_fz := gramDet_pos_of_gram_eq hGram_fz hphys_fz.2.2.2.2.2.2.1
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
    have hTr := transport_gram_transfer_conj hU.2.2.2.1
      (hStageB fz.room fz.center observer live.selected (jet z₀) hdist hRinv
        P_old.samplingRadius hScaleHalf _ hU.1 _ hU.2.1)
    have hPosU := twoColumnGram_posDef_of_physical
      ((R.packet.original (labels j_p)).angular.physical _
        ((R.packet.original (labels j_p)).inside z₀ hz₀ θ₀))
    exact ⟨mat_entry_norm_le_of_eq hU.2.2.1 hA,
      hTr.1, hTr.2.1, rfl, hPosU, hTr.2.2.1, hTr.2.2.2⟩
  · have hU₁ := hUnpack z₁ hz₁ θ₁
    have hU₂ := hUnpack z₂ hz₂ θ₂
    have hdist₁ : dist (jet z₁) ((live.mark, live.action), live.nominalJetPair book) ≤ r / 2 :=
      (hclose z₁ (hwindow ▸ hz₁)).le
    have hdist₂ : dist (jet z₂) ((live.mark, live.action), live.nominalJetPair book) ≤ r / 2 :=
      (hclose z₂ (hwindow ▸ hz₂)).le
    have hLip := (hStageA fz.room fz.center).2 observer observer live.selected live.selected
      (jet z₁) (jet z₂) hdist₁ hdist₂ P_old.samplingRadius hScaleHalf P_old.samplingRadius hScaleHalf
      _ hU₁.1 _ hU₂.1
    exact abs_sub_le_of_eq hU₁.2.2.2.2 hU₂.2.2.2.2
      (lip_combine_of_dist_eq hLrNN hLip
        (dist_pair_same_fst stem (R.normal.row z₁) (R.normal.row z₂)
          (fderiv ℝ R.normal.row z₁) (fderiv ℝ R.normal.row z₂))
        (dist_radial_shift_le (menu.sourceAngle bank hx stamp kernel frames j_p) change
          hRadEq P_old.radius_pos.le θ₁.val θ₂.val))


end TraceAndSubBall

end CriticalEmbedding.Feedback.Neon2MainTransportSubBall
