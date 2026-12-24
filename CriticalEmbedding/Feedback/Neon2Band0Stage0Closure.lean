import CriticalEmbedding.Feedback.Neon2Stage0GaussianBridge

/-!
# Band-0 (`x = blockExponent stage`) Stage-0 Calibrated Closure & Arbitrary-Order Velocity Bridge

Bridges the unconditional reached-state geometric normal rooms and budgets delivered by
`Neon2UnconditionalGaussianEntrance` into the **Band-0 (`x = blockExponent stage`,
`d₀ = coarse = √(h^e)`, `wave = h^e`, `step₀ = coarse * h^par.β`)** Stage-0 closure
required by the zero-deadlock Two-Band Stage-2 architecture:

1. **Section 1 — Scale Monotonicity & Generic Cost-Book Repricing**:
   - `quarticComponentJet_mono_scale`: downscales `QuarticComponentJet` from `h^e` to `site.δ = h^(e+2β)`.
   - `observedVelocityWindow_mono_rate`: transports `observedVelocityWindow` across any larger
     `ForcingSeedRate` (`r₁.coefficient ≤ r₂.coefficient`, `r₁.loss ≤ r₂.loss`).
   - `materialGridMeanData_reprice_book`: reprices any Stage-0 `MaterialGridMeanData` (with
     `old.value a z = C * site.δ^(-3/2)`) to ANY target `K₁ : NativeGridSeedCosts` (such as
     `twoTierCost₁Padded`) leaving `pricedGridParameters` invariant, whenever `C * h^(1/40) ≤ 3`.

2. **Section 2 — 100%-Public Arbitrary-Scale (`0 ≤ d₀ ≤ v`) Triangle Normal Sources**:
   - `triangle_normal_sources_of_material_prices_at_scale`: constructs `SpatialNormalMeanSources`
     for `means₀` scaled by `d₀ ^ j` at ANY `0 ≤ d₀ ≤ coarse = √(h^e)` (including `d₀ = coarse`
     for Band-0 Stage-0 AND `d₀ = meshFine` for Band-1 Stage-2), using strictly public lemmas
     (`paid_contribution_slot`, `contribution_slot`, `scaled_room_normal_source`).

3. **Section 3 — Unconditional Band-0 Stage-0 Primary, Mean, Receiver & High-Order Velocity Closure**:
   - `band0_calibrated_primary_and_mean_of_radial_rooms`: produces on Band 0 (`x = blockExponent stage`)
     - `raw` with `pricedGridParameters ... raw = par` and exact loss identities,
     - `U₀ : MixedPhysicalWeight (ℕ ⊕ ℕ) n M` (`U₀.weight.mean = 0`, strictly `Sum.inl` labels),
     - `src`, `cover`, `E₀.ChargedBufferedLayout R cover src ...`,
     - concrete `mean₀ : MaterialGridMeanData ... raw U₀ U₀ U₀ 0` with explicit
       `mean₀.value a z = (((grade + 3 : ℕ) : ℝ≥0) * (raw.mean 0).coefficient : ℝ) * site.δ ^ (-3/2)`,
     - `observedVelocityWindow U₀` for all `j : Fin 3` on both physical bands (`e` and `e + 2β`), AND
     - arbitrary-order `N : ℕ` Band-0 native velocity `ForcingJet N d₀` on every mode `a` of `U₀`
       with **zero `N`-growth in the `h`-exponent** (ready for high-order coarse `E_40` jets!).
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
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal TensorProduct

namespace CriticalEmbedding.Feedback.Neon2Band0Stage0Closure

open CriticalEmbedding.Reference
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Coefficients.FlagStarRows
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback.Neon2UnconditionalGaussianEntrance
attribute [local irreducible] nominalPacketShape nominalPacketDerivative nominalUnitChartCore originalCutoffBody
open CriticalEmbedding.Feedback.Neon2Stage0GaussianBridge

universe u v

/-! ## Section 1: Scale Monotonicity & Generic Cost-Book Repricing -/

section ScaleAndRepricing

/-- Downscale a `QuarticComponentJet` from a coarser radius `δ₂` to a finer radius `0 ≤ δ₁ ≤ δ₂`. -/
def quarticComponentJet_mono_scale {n : ℕ} {f : E n → ℝ} {z : E n} {k : ℕ} {δ₁ δ₂ fee : ℝ}
    (h0 : 0 ≤ δ₁) (hle : δ₁ ≤ δ₂) (p : QuarticComponentJet f z k δ₂ fee) :
    QuarticComponentJet f z k δ₁ fee where
  window := p.window
  isOpen := p.isOpen
  mem := p.mem
  reg := p.reg
  bound := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hle k) (norm_nonneg _)).trans p.bound

/-- Monotonicity of `MixedPhysicalSite.observedVelocityWindow` in both coefficient and loss of
`ForcingSeedRate`. -/
theorem observedVelocityWindow_mono_rate {n : ℕ} {κ «ι» M : Type*}
    [DecidableEq κ] [Fintype «ι»] [DecidableEq «ι»]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (L : MixedPhysicalSite κ «ι» n M) (W : MixedPhysicalWeight κ n M)
    (i : «ι») (N : ℕ) (ell : {t : ℝ // 0 < t})
    {r₁ r₂ : ForcingSeedRate} (τ : ℝ) (prior : ℕ) (z : E n)
    (hcoeff : r₁.coefficient ≤ r₂.coefficient) (hloss : r₁.loss ≤ r₂.loss)
    (hτ : 0 ≤ τ)
    (hobs : L.observedVelocityWindow W i N ell r₁ τ prior z) :
    L.observedVelocityWindow W i N ell r₂ τ prior z := by
  obtain ⟨O, fees, hO, hz, hsub, htab, hpays⟩ := hobs
  refine ⟨O, fees, hO, hz, hsub, htab, hpays.nonneg, hpays.bound.trans ?_⟩
  have hExp : -((r₂.loss : ℝ) * τ) ≤ -((r₁.loss : ℝ) * τ) :=
    neg_le_neg (mul_le_mul_of_nonneg_right (show (r₁.loss : ℝ) ≤ (r₂.loss : ℝ) from hloss) hτ)
  have hPow : L.amplitude ^ (-(r₁.loss : ℝ) * τ) ≤ L.amplitude ^ (-(r₂.loss : ℝ) * τ) := by
    have h1 : -(r₁.loss : ℝ) * τ = -((r₁.loss : ℝ) * τ) := by ring
    have h2 : -(r₂.loss : ℝ) * τ = -((r₂.loss : ℝ) * τ) := by ring
    rw [h1, h2]
    exact Real.rpow_le_rpow_of_exponent_ge L.positive L.small hExp
  have hδnn : 0 ≤ L.δ ^ (-3 * (prior : ℝ) / 2) :=
    Real.rpow_nonneg (Real.rpow_nonneg L.positive.le _) _
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (show (r₁.coefficient : ℝ) ≤ (r₂.coefficient : ℝ) from hcoeff) hPow
      (Real.rpow_nonneg L.positive.le _) r₂.coefficient.property)
    hδnn

/-- Reprice a Stage-0 `MaterialGridMeanData` from an auxiliary cost book `raw` to any target cost
book `K₁` (such as `twoTierCost₁Padded`) that shares the same `pricedGridParameters`, has
`mean 0` loss `0` and larger coefficient, larger `meanError 0`, and `3 ≤ K₁.meanMovement 0`,
provided `C * h ^ (1/40) ≤ 3`. -/
def materialGridMeanData_reprice_book {n q : ℕ} {κ «ι» M BIdx F : Type*} {S : Type}
    [DecidableEq κ] [Fintype «ι»] [DecidableEq «ι»] [Fintype BIdx] [DecidableEq BIdx]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (dual : Module.Basis BIdx ℝ (StrongDual ℝ (E n))) (basis : Module.Basis BIdx ℝ F)
    (site : MixedPhysicalSite κ «ι» n M) (phase : κ → M → ℝ) (wave : κ → ℝ)
    (stage m : ℕ) (rates : Fin 3 → MixedInverseRates) (raw K₁ : NativeGridSeedCosts)
    (U V Z : MixedPhysicalWeight κ n M)
    (old : MaterialGridMeanData (q := q) tensor dual basis site phase wave stage m rates raw
      U V Z (0 : Fin 2).castSucc)
    (hParEq : pricedGridParameters (κ := κ) (q := q) tensor dual basis site.atlas
      ⟨site.window, site.closed, site.inside⟩ stage m rates K₁ =
      pricedGridParameters (κ := κ) (q := q) tensor dual basis site.atlas
        ⟨site.window, site.closed, site.inside⟩ stage m rates raw)
    (hMeanCoeff : (raw.mean 0).coefficient ≤ (K₁.mean 0).coefficient)
    (hMeanLossOld : (raw.mean 0).loss = 0)
    (hMeanLossNew : (K₁.mean 0).loss = 0)
    (hMeanErr : raw.meanError 0 ≤ K₁.meanError 0)
    (hMoveGe3 : (3 : ℝ) ≤ (K₁.meanMovement 0 : ℝ))
    (C : ℝ) (hVal : ∀ a z, old.value a z = C * site.δ ^ (-3 / 2 : ℝ))
    (hGate : C * site.amplitude ^ (1 / 40 : ℝ) ≤ 3) :
    MaterialGridMeanData (q := q) tensor dual basis site phase wave stage m rates K₁
      U V Z (0 : Fin 2).castSucc where
  count := old.count
  summands := old.summands
  value := old.value
  error := old.error
  movement := old.movement
  remaining := old.remaining
  paidPosition := by
    intro a z _
    rw [hVal a z]
    change (Real.sqrt site.amplitude) ^ 2 * (C * site.δ ^ (-3 / 2 : ℝ)) ≤
      (K₁.meanMovement 0 : ℝ) *
        (site.amplitude ^ ((((1 : ℕ) : ℝ) + 1) / 2 - 1 / 40) * site.δ ^ (-3 * ((1 : ℕ) : ℝ) / 2))
    rw [Real.sq_sqrt site.positive.le, Nat.cast_one]
    have hδpos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
    have hsplit : site.amplitude = site.amplitude ^ (1 / 40 : ℝ) * site.amplitude ^ (((1 : ℝ) + 1) / 2 - 1 / 40) := by
      rw [← Real.rpow_add site.positive]
      norm_num
    have h3 : -3 * (1 : ℝ) / 2 = -3 / 2 := by ring
    rw [h3]
    calc
      site.amplitude * (C * site.δ ^ (-3 / 2 : ℝ))
          = (C * site.amplitude ^ (1 / 40 : ℝ)) *
              (site.amplitude ^ (((1 : ℝ) + 1) / 2 - 1 / 40) * site.δ ^ (-3 / 2 : ℝ)) := by
            conv_lhs => rw [hsplit]
            ring
      _ ≤ 3 * (site.amplitude ^ (((1 : ℝ) + 1) / 2 - 1 / 40) * site.δ ^ (-3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right hGate
              (mul_nonneg (Real.rpow_nonneg site.positive.le _) (Real.rpow_nonneg hδpos.le _))
      _ ≤ (K₁.meanMovement 0 : ℝ) *
            (site.amplitude ^ (((1 : ℝ) + 1) / 2 - 1 / 40) * site.δ ^ (-3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right hMoveGe3
              (mul_nonneg (Real.rpow_nonneg site.positive.le _) (Real.rpow_nonneg hδpos.le _))
  paidError := by
    intro a z hz k hk
    exact (old.paidError a z hz k hk).trans
      (mul_le_mul_of_nonneg_right (show (raw.meanError 0 : ℝ) ≤ (K₁.meanError 0 : ℝ) from hMeanErr)
        (Real.rpow_nonneg site.positive.le _))
  jets := by
    intro l hl a z hz
    have hl0 : l = 0 := Fin.ext (congrArg Fin.val hl)
    subst l
    obtain ⟨fee, bought, reg⟩ := old.jets 0 rfl a z hz
    refine ⟨fee, ⟨bought.nonneg, ?_⟩, reg⟩
    have hB := bought.bound
    change ∑ u, fee u ≤ ((K₁.mean 0).coefficient : ℝ) *
      site.amplitude ^ (-((K₁.mean 0).loss : ℝ) *
        ((pricedGridParameters (κ := κ) (q := q) tensor dual basis site.atlas
          ⟨site.window, site.closed, site.inside⟩ stage m rates K₁).β +
         (pricedGridParameters (κ := κ) (q := q) tensor dual basis site.atlas
          ⟨site.window, site.closed, site.inside⟩ stage m rates K₁).η)) *
      site.δ ^ (-3 * ((0 : Fin 2).val + 1 : ℕ) / 2 : ℝ)
    change ∑ u, fee u ≤ ((raw.mean 0).coefficient : ℝ) *
      site.amplitude ^ (-((raw.mean 0).loss : ℝ) *
        ((pricedGridParameters (κ := κ) (q := q) tensor dual basis site.atlas
          ⟨site.window, site.closed, site.inside⟩ stage m rates raw).β +
         (pricedGridParameters (κ := κ) (q := q) tensor dual basis site.atlas
          ⟨site.window, site.closed, site.inside⟩ stage m rates raw).η)) *
      site.δ ^ (-3 * ((0 : Fin 2).val + 1 : ℕ) / 2 : ℝ) at hB
    rw [hParEq, hMeanLossNew]
    rw [hMeanLossOld] at hB
    simp only [NNReal.coe_zero, neg_zero, zero_mul, Real.rpow_zero, mul_one] at hB ⊢
    exact hB.trans (mul_le_mul_of_nonneg_right
      (show ((raw.mean 0).coefficient : ℝ) ≤ ((K₁.mean 0).coefficient : ℝ) from hMeanCoeff)
      (Real.rpow_nonneg (Real.rpow_nonneg site.positive.le _) _))

end ScaleAndRepricing

/-! ## Section 2: 100%-Public Arbitrary-Scale (`0 ≤ d₀ ≤ v`) Triangle Normal Sources -/

section ArbitraryScaleNormalSources

private def band0SlotForm (n : ℕ) (f : Fin n × Fin n → ℝ) : ChartForm (E n) :=
  ∑ i : Fin n, ∑ j : Fin n, f (i, j) •
    (((nativeSlotBasis n).coord i).toContinuousLinearMap.smulRight
      ((nativeSlotBasis n).coord j).toContinuousLinearMap)

private theorem band0SlotForm_read (n : ℕ) (f : Fin n × Fin n → ℝ) (i j : Fin n) :
    band0SlotForm n f (nativeSlotBasis n i) (nativeSlotBasis n j) = f (i, j) := by
  classical
  simp [band0SlotForm, ContinuousLinearMap.smulRight_apply, Module.Basis.coord_apply]

private theorem band0ChartForm_eq_of_slots {n : ℕ} {F G : ChartForm (E n)}
    (h : ∀ i j : Fin n, F (nativeSlotBasis n i) (nativeSlotBasis n j) =
      G (nativeSlotBasis n i) (nativeSlotBasis n j)) : F = G := by
  ext u v
  let b := nativeSlotBasis n
  have hu : u = ∑ i : Fin n, (b.repr u i) • b i := (b.sum_repr u).symm
  have hv : v = ∑ j : Fin n, (b.repr v j) • b j := (b.sum_repr v).symm
  conv_lhs => rw [hu, hv]
  conv_rhs => rw [hu, hv]
  simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine congrArg (fun x => b.repr u i * x) (Finset.sum_congr rfl fun j _ => ?_)
  rw [h i j]

private def band0SlotAssembler (n : ℕ) : (Fin n × Fin n → ℝ) →L[ℝ] ChartForm (E n) :=
  LinearMap.toContinuousLinearMap {
    toFun := band0SlotForm n
    map_add' := fun a b => band0ChartForm_eq_of_slots fun i j => by
      simp only [ContinuousLinearMap.add_apply, band0SlotForm_read, Pi.add_apply]
    map_smul' := fun c a => band0ChartForm_eq_of_slots fun i j => by
      simp only [RingHom.id_apply, ContinuousLinearMap.smul_apply, band0SlotForm_read,
        Pi.smul_apply, smul_eq_mul] }

/-- Pure pre-state coefficient price matching `nativeMaterialCoefficientPrice`, constructed strictly
from public definitions. -/
def band0MaterialCoeffPrice (n count J k : ℕ) (ampFee mass joint rate value : ℝ)
    (positive : 0 < rate) : ℝ :=
  let b := nativeSlotBasis n
  ‖band0SlotAssembler n‖ * ∑ a : Fin n × Fin n,
    (count : ℝ) * ∑ s : Fin 4, 2 ^ J * ((max 1 (max ‖b a.1‖ ‖b a.2‖)) ^ 2 * (2 ^ J * ampFee * ampFee)) *
      physicalWidthCoefficientFee mass 0 joint rate value positive a.1
        (maskedMomentSlot (b a.1) (b a.2) s) J (k - maskedMomentDegree s)

theorem band0_contribution_forcing_jet
    {n h : ℕ} {L Hh M : Type*} {S : Type} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {laws : Hh → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : Hh → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {r : ℝ}
    {R : ∀ xm : M, OriginalSpatialSiteRoom (h := h) site (owner xm) tensor metric laws bodies r xm}
    {E₀ : ReachedGaussianPartition R}
    (H₁ : ReachedGaussianTarget R E₀)
    (order j : ℕ) (C : ℝ) (i : ↥E₀.labels)
    (count : ℕ) (counted : (R i.val).packet.count ≤ count)
    (cut : (R i.val).ground.cut = physicalGroundCutoff n)
    (rate value : ℝ) (positive : 0 < rate)
    (early : (R i.val).packet.PolynomialGaussianBounds r rate value)
    (J : ℕ) (w v : {s : ℝ // 0 < s}) (within : (v : ℝ) ≤ w) (one : (v : ℝ) ≤ 1)
    (bumps : E₀.PhysicalBumps R w) (siteSmall : (site.scale : ℝ) ≤ 1)
    (mass density joint : ℝ) (mpos : 1 ≤ mass) (dn : 0 ≤ density)
    (lawMass : (E₀.gaussian R order i).law₀.real Set.univ ≤ mass)
    (sheetMass : ∀ a, ((R i.val).packet.density a : ℝ) ≤ mass)
    (weights : ∀ a, WeightedJetBound J v (E₀.equation R i).domain
      (H₁.densityRead R E₀ order j C i a) (density / (v : ℝ) ^ j))
    (gaussian : ∀ K ⊆ (R i.val).packet.window, (R i.val).packet.JointCoefficientPrice J v K joint) :
    let O := (E₀.equation R i).domain
    let e := site.chart (owner i.val)
    let A := materialNativeAmplitudePrice site.atlas ⟨site.window, site.closed, site.inside⟩ (J + 1)
    ForcingJet J v O O
      (fun z => (v : ℝ) ^ j • chartTensorField e (H₁.contribution R E₀ order j 0 C i).val z)
      ((1 + mass * density) * band0MaterialCoeffPrice n count J 0 A mass joint rate value positive) := by
  classical
  intro O e A
  have openO : IsOpen O := (E₀.equation R i).openDomain
  let b := nativeSlotBasis n
  let gain : ℝ := (v : ℝ) ^ j
  have hgainPos : 0 < gain := pow_pos v.property j
  have hgainLeOne : gain ≤ 1 := pow_le_one₀ v.property.le one
  let am : ℝ := max 1 (mass * (density / gain))
  have hamGain : gain * am ≤ 1 + mass * density := by
    dsimp only [am]
    rw [mul_max_of_nonneg _ _ hgainPos.le]
    refine max_le ?_ ?_
    · linarith [mul_nonneg (zero_le_one.trans mpos) dn]
    · have hEq : gain * (mass * (density / gain)) = mass * density := by
        field_simp [hgainPos.ne']
      linarith [hEq]
  let slotFn : Fin n × Fin n → E n → ℝ := fun a z =>
    gain * chartTensorField e (H₁.contribution R E₀ order j 0 C i).val z (b a.1) (b a.2)
  let unitBill : Fin n × Fin n → ℝ := fun a =>
    (count : ℝ) * ∑ s : Fin 4, 2 ^ J * ((max 1 (max ‖b a.1‖ ‖b a.2‖)) ^ 2 * (2 ^ J * A * A)) *
      physicalWidthCoefficientFee mass 0 joint rate value positive a.1
        (maskedMomentSlot (b a.1) (b a.2) s) J (0 - maskedMomentDegree s)
  have hUnitNN (a : Fin n × Fin n) : 0 ≤ unitBill a := by
    dsimp only [unitBill]
    apply mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun s _ => ?_)
    have hcoeffNN : 0 ≤ physicalWidthCoefficientFee mass 0 joint rate value positive a.1
        (maskedMomentSlot (b a.1) (b a.2) s) J (0 - maskedMomentDegree s) := by
      have hgp : 0 ≤ groundParameterPrice rate value positive (1 / 2) (by norm_num) a.1
          (maskedMomentSlot (b a.1) (b a.2) s) (J + (0 - maskedMomentDegree s)) 0 :=
        (ground_parameter_slot_prices rate value positive (1 / 2) (by norm_num) a.1
          (maskedMomentSlot (b a.1) (b a.2) s) (J + (0 - maskedMomentDegree s)) 0).choose_spec.1.le
      have hinteg : 0 ≤ ∫ y : E n, Real.exp (-(rate / 4) * ‖y‖ ^ 2) :=
        integral_nonneg fun _ => (Real.exp_pos _).le
      have hmass0 : 0 ≤ mass := zero_le_one.trans mpos
      dsimp only [physicalWidthCoefficientFee]
      positivity
    have hA2 : 0 ≤ (2 : ℝ) ^ J * A * A := by
      rw [mul_assoc]
      exact mul_nonneg (by positivity) (mul_self_nonneg A)
    exact mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) hA2)) hcoeffNN
  have hSlot (a : Fin n × Fin n) :
      ContDiffOn ℝ ∞ (slotFn a) O ∧
      WeightedJetBound J v O (slotFn a) ((1 + mass * density) * unitBill a) := by
    have hmask := E₀.selected_mask_prices R i w v bumps within siteSmall (b a.1) (b a.2) J
    have hpaid := H₁.paid_contribution_slot R E₀ order j 0 C i count counted cut rate value positive
      early a.1 a.2 J w v within one O openO Subset.rfl mass (density / gain) joint
      ((max 1 (max ‖b a.1‖ ‖b a.2‖)) ^ 2 * (2 ^ J * A * A)) mpos lawMass sheetMass
      (by simpa only [Nat.add_zero] using weights) (by simpa only [Nat.add_zero] using gaussian) hmask
    have hReg0 : ContDiffOn ℝ ∞ (fun z =>
        chartTensorField e (H₁.contribution R E₀ order j 0 C i).val z (b a.1) (b a.2)) O := by
      simpa only [pow_zero, one_mul] using hpaid.1
    have hJet0 : WeightedJetBound J v O (fun z =>
        chartTensorField e (H₁.contribution R E₀ order j 0 C i).val z (b a.1) (b a.2))
        (am * unitBill a) := by
      have hEqBill :
          (count : ℝ) * ∑ s : Fin 4, 2 ^ J * ((max 1 (max ‖b a.1‖ ‖b a.2‖)) ^ 2 * (2 ^ J * A * A)) *
              physicalWidthCoefficientFee mass (density / gain) joint rate value positive a.1
                (maskedMomentSlot (b a.1) (b a.2) s) J (0 - maskedMomentDegree s) =
            am * unitBill a := by
        have hpiece (s : Fin 4) :
            physicalWidthCoefficientFee mass (density / gain) joint rate value positive a.1
              (maskedMomentSlot (b a.1) (b a.2) s) J (0 - maskedMomentDegree s) =
            am * physicalWidthCoefficientFee mass 0 joint rate value positive a.1
              (maskedMomentSlot (b a.1) (b a.2) s) J (0 - maskedMomentDegree s) := by
          simp only [physicalWidthCoefficientFee, mul_zero, max_eq_left zero_le_one, am]
          ring
        dsimp only [unitBill]
        simp_rw [hpiece]
        rw [← mul_assoc, mul_comm (count : ℝ) am, mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun s _ => by ring
      simpa only [pow_zero, one_mul, hEqBill] using hpaid.2
    have hScaled := weighted_jet_fixed_scalar
      (fun z => chartTensorField e (H₁.contribution R E₀ order j 0 C i).val z (b a.1) (b a.2))
      openO hReg0 Subset.rfl v J hJet0 gain
    refine ⟨contDiffOn_const.mul hReg0, ?_⟩
    rw [abs_of_nonneg hgainPos.le] at hScaled
    have hBnd : gain * (am * unitBill a) ≤ (1 + mass * density) * unitBill a := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hamGain (hUnitNN a)
    exact weightedJetBound_mono_bound hBnd (by simpa only [slotFn, smul_eq_mul] using hScaled)
  have hSumNN : 0 ≤ ∑ a : Fin n × Fin n, (1 + mass * density) * unitBill a :=
    Finset.sum_nonneg fun a _ =>
      mul_nonneg (by linarith [mul_nonneg (zero_le_one.trans mpos) dn]) (hUnitNN a)
  have hEachLe (a : Fin n × Fin n) :
      WeightedJetBound J v O (slotFn a) (∑ a' : Fin n × Fin n, (1 + mass * density) * unitBill a') :=
    weightedJetBound_mono_bound
      (Finset.single_le_sum (fun a' _ =>
        mul_nonneg (by linarith [mul_nonneg (zero_le_one.trans mpos) dn]) (hUnitNN a'))
        (Finset.mem_univ a))
      (hSlot a).2
  have hFam := weighted_jet_finite_family slotFn openO (fun a => (hSlot a).1) Subset.rfl v J
    (∑ a' : Fin n × Fin n, (1 + mass * density) * unitBill a') hSumNN hEachLe
  have hLin := weighted_jet_linear_image (band0SlotAssembler n) (fun z a => slotFn a z) openO
    (contDiffOn_pi.mpr fun a => (hSlot a).1) Subset.rfl v J le_rfl hFam
  have hSame :
      (fun z => band0SlotAssembler n (fun a => slotFn a z)) =
      (fun z => gain • chartTensorField e (H₁.contribution R E₀ order j 0 C i).val z) := by
    funext z
    apply band0ChartForm_eq_of_slots
    intro p₀ p₁
    change band0SlotForm n (fun a => slotFn a z) (b p₀) (b p₁) =
      gain * chartTensorField e (H₁.contribution R E₀ order j 0 C i).val z (b p₀) (b p₁)
    exact band0SlotForm_read n (fun a => slotFn a z) p₀ p₁
  have hRegAll : ContDiffOn ℝ ∞
      (fun z => gain • chartTensorField e (H₁.contribution R E₀ order j 0 C i).val z) O := by
    rw [← hSame]
    exact (band0SlotAssembler n).contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun a => (hSlot a).1)
  have hEqPrice :
      ‖band0SlotAssembler n‖ * (∑ a : Fin n × Fin n, (1 + mass * density) * unitBill a) =
      (1 + mass * density) * band0MaterialCoeffPrice n count J 0 A mass joint rate value positive := by
    dsimp only [band0MaterialCoeffPrice, unitBill]
    rw [← Finset.mul_sum]
    ring
  rw [hSame, hEqPrice] at hLin
  exact ⟨hRegAll, hRegAll.of_le (by simp), hLin⟩

theorem band0_scaled_placed_forcing_read
    {n h : ℕ} {L Hh M : Type*} {S : Type} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {laws : Hh → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : Hh → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {r : ℝ}
    {R : ∀ xm : M, OriginalSpatialSiteRoom (h := h) site (owner xm) tensor metric laws bodies r xm}
    {E₀ : ReachedGaussianPartition R}
    (H₁ : ReachedGaussianTarget R E₀)
    (order k : ℕ) (C gain : ℝ) (i : ↥E₀.labels) :
    let N := E₀.equation R i
    let e := site.chart (owner i.val)
    let δ₀ := N.materialMeanDifference (E₀.cover R i) (E₀.table R order i)
      H₁.tensorField (if k = 0 then C else 0) 0
    ∀ z ∈ N.domain, gain • (-(E₀.part i (e.symm z) • δ₀ z)) =
      (E₀.part i (e.symm z)) • (gain • H₁.chartRead i z) -
        integerFeedbackStressRead N.stress
          (gain • chartTensorField e (H₁.contribution R E₀ order k 0 C i).val z) := by
  classical
  intro N e δ₀ z hz
  let A := E₀.cover R i
  let tab := E₀.table R order i
  let H := fun p : N.domain => N.readGlobalMeanTensor H₁.tensorField p.val
  let b0 := if k = 0 then C else 0
  let p : N.domain := ⟨z, hz⟩
  let lead := tab.operator 0 (H₁.intensities R E₀ k C i) p
  have selected : H₁.intensities R E₀ k C i = fitMeanField A 0 b0 H := by
    funext x v j
    change (A x).selected k C _ v j = (A x).selected 0 b0 _ v j
    by_cases eq : k = 0 <;> simp [PhysicalMeanCover.selected, b0, eq]
  have difference : δ₀ z = lead - H₁.chartRead i z := by
    rw [H₁.same i hz]
    change N.materialMeanDifference A tab H₁.tensorField b0 0 z = _
    rw [NormalMeanChart.materialMeanDifference, dif_pos hz]
    change tab.operator 0 (constructedMeanGrade A H b0 tab.operator 0).2 p -
      (constructedMeanGrade A H b0 tab.operator 0).1 p =
        tab.operator 0 (H₁.intensities R E₀ k C i) p - H p
    have init := constructedMeanGrade_initial A H b0 tab.operator
    rw [init.1, init.2, selected]
  have sq : (materialChartPart e (E₀.amplitude R i) z) ^ 2 = E₀.part i (e.symm z) := by
    rw [materialChartPart_on_target e (E₀.amplitude R i) (N.inside hz)]
    exact (((E₀.amplitude_data R).1 i).2.2.2 (e.symm z)).symm
  have hStressEq :
      integerFeedbackStressRead N.stress
        (chartTensorField e (H₁.contribution R E₀ order k 0 C i).val z) =
      E₀.part i (e.symm z) • lead := by
    apply mean_stress_read_ext N.stress
    intro u v
    let basis := nativeSlotBasis n
    have hu : u = ∑ a : Fin n, (basis.repr u a) • basis a := (basis.sum_repr u).symm
    have hv : v = ∑ b : Fin n, (basis.repr v b) • basis b := (basis.sum_repr v).symm
    have hSlotRead (a b : Fin n) :
        integerFeedbackStressRead N.stress
            (chartTensorField e (H₁.contribution R E₀ order k 0 C i).val z)
            (N.stress.symm (symmetricSquareProduct (E n) (basis a) (basis b))) =
          (E₀.part i (e.symm z) • lead)
            (N.stress.symm (symmetricSquareProduct (E n) (basis a) (basis b))) := by
      rw [integerFeedbackStressRead_product]
      have hSymm :
          chartTensorField e (H₁.contribution R E₀ order k 0 C i).val z (basis b) (basis a) =
          chartTensorField e (H₁.contribution R E₀ order k 0 C i).val z (basis a) (basis b) := by
        have hT := (H₁.contribution R E₀ order k 0 C i).property (e.symm z)
        unfold chartTensorField
        exact hT.eq _ _
      rw [hSymm]
      have hHalf :
          (1 / 2 : ℝ) *
            (chartTensorField e (H₁.contribution R E₀ order k 0 C i).val z (basis a) (basis b) +
             chartTensorField e (H₁.contribution R E₀ order k 0 C i).val z (basis a) (basis b)) =
          chartTensorField e (H₁.contribution R E₀ order k 0 C i).val z (basis a) (basis b) := by
        ring
      rw [hHalf]
      have hcs := H₁.contribution_slot R E₀ order k 0 C i p a b
      have hzero : materialAmplitudeCorrectionSlots (E₀.gaussian R order i)
          (H₁.coefficient R E₀ order k C i) (materialChartPart e (E₀.amplitude R i)) 0 z (a, b) = 0 := by
        simp [materialAmplitudeCorrectionSlots]
      change chartTensorField e (H₁.contribution R E₀ order k 0 C i).val z (basis a) (basis b) = _
      rw [hcs, hzero, add_zero, sq]
      rfl
    have hExpand (F : StrongDual ℝ S) :
        F (N.stress.symm (symmetricSquareProduct (E n) u v)) =
          ∑ a : Fin n, ∑ b : Fin n, basis.repr u a * basis.repr v b *
            F (N.stress.symm (symmetricSquareProduct (E n) (basis a) (basis b))) := by
      conv_lhs => rw [hu, hv]
      change F (N.stress.symm (symmetricSquareQuotient (E n)
        ((∑ a : Fin n, (basis.repr u a) • basis a) ⊗ₜ[ℝ]
         (∑ b : Fin n, (basis.repr v b) • basis b)))) = _
      rw [TensorProduct.sum_tmul, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [TensorProduct.tmul_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, map_smul, map_smul,
        map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
      rfl
    rw [hExpand, hExpand]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hSlotRead a b]
  rw [map_smul, hStressEq, difference]
  ext Q
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.sub_apply, smul_eq_mul]
  ring

theorem band0_normal_source_overlap
    {n h : ℕ} {L Hh M : Type*} {S : Type} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {laws : Hh → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : Hh → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {r : ℝ}
    {R : ∀ xm : M, OriginalSpatialSiteRoom (h := h) site (owner xm) tensor metric laws bodies r xm}
    (E₀ : ReachedGaussianPartition R) (p : ℕ)
    (w : {s : ℝ // 0 < s}) (bumps : E₀.PhysicalBumps R w)
    (cost : Fin (p + 1) → ↥E₀.labels → ℝ) (fee : Fin (p + 1) → ℝ)
    (nonnegative : ∀ j, 0 ≤ fee j) (priced : ∀ j i, cost j i ≤ fee j) (x : M) :
    let I₁ := Fin (p + 1) × ↥E₀.labels
    let enum : Fin (Fintype.card I₁) ≃ I₁ := (Fintype.equivFin I₁).symm
    (∑ a : Fin (Fintype.card I₁), normalMeanOccupiedPrice
      (tsupport (E₀.amplitude R (enum a).2)) x (cost (enum a).1 (enum a).2)) ≤
      (physicalMaterialOverlap (n := n) M L : ℝ) * ∑ j : Fin (p + 1), fee j := by
  classical
  intro I₁ enum
  have count : (Finset.univ.filter
      (fun i : ↥E₀.labels => x ∈ tsupport (E₀.amplitude R i))).card ≤
      physicalMaterialOverlap (n := n) M L := by
    obtain ⟨_, _, _, _, over, support, _⟩ := bumps
    have same (i : ↥E₀.labels) :=
      (materialSquareAmplitude_tsupport E₀.amplitudeBase i).trans (support i)
    change (Finset.univ.filter
      (fun i : ↥E₀.labels => x ∈ tsupport (materialSquareAmplitude E₀.amplitudeBase i))).card ≤ _
    simp_rw [same]
    exact over x
  let f := fun a : I₁ => normalMeanOccupiedPrice (tsupport (E₀.amplitude R a.2)) x (cost a.1 a.2)
  change (∑ a, f (enum a)) ≤ _
  rw [enum.sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  change (∑ i, normalMeanOccupiedPrice (tsupport (E₀.amplitude R i)) x (cost j i)) ≤ _
  calc
    _ ≤ ∑ i : ↥E₀.labels, if x ∈ tsupport (E₀.amplitude R i) then fee j else 0 := by
      refine Finset.sum_le_sum fun i _ => ?_
      unfold normalMeanOccupiedPrice
      split_ifs
      · exact priced j i
      · exact le_rfl
    _ = ((Finset.univ.filter
        (fun i : ↥E₀.labels => x ∈ tsupport (E₀.amplitude R i))).card : ℝ) * fee j := by
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast count) (nonnegative j)

/-- **100%-Public Arbitrary-Scale (`0 ≤ d₀ ≤ v`) Triangle Normal Sources**:
Generalizes `ReachedGaussianPartition.triangle_normal_sources_of_material_prices` from
`d = Real.sqrt site.δ` to ANY `0 ≤ d₀ ≤ Real.sqrt (site.amplitude ^ blockExponent stage)`
(including Band-0 `d₀ = Real.sqrt (site.amplitude ^ blockExponent stage)` with `fit := le_rfl`!). -/
theorem triangle_normal_sources_of_material_prices_at_scale
    {n h q : ℕ} {L Hh M BIdx F₀ : Type*} {S : Type} [Fintype L] [DecidableEq L]
    [Fintype BIdx] [DecidableEq BIdx]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {laws : Hh → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : Hh → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {r : ℝ}
    {R : ∀ xm : M, OriginalSpatialSiteRoom (h := h) site (owner xm) tensor metric laws bodies r xm}
    (E₀ : ReachedGaussianPartition R)
    (βbasis : Module.Basis BIdx ℝ (StrongDual ℝ (E n))) (basis : Module.Basis BIdx ℝ F₀)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wavelength : (ℕ ⊕ ℕ) → ℝ)
    (stage m order p ν sheets : ℕ) (C : ℝ) (rates : Fin 3 → MixedInverseRates)
    (raw : NativeGridSeedCosts)
    (w : {s : ℝ // 0 < s}) (bumps : E₀.PhysicalBumps R w) (siteSmall : (site.scale : ℝ) ≤ 1)
    (counted : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ sheets)
    (cut : ∀ i : ↥E₀.labels, (R i.val).ground.cut = physicalGroundCutoff n)
    (rate value mass joint : ℝ) (positive : 0 < rate) (mpos : 1 ≤ mass)
    (early : ∀ i : ↥E₀.labels, (R i.val).packet.PolynomialGaussianBounds r rate value)
    (lawMass : ∀ i : ↥E₀.labels, (E₀.gaussian R order i).law₀.real Set.univ ≤ mass)
    (sheetMass : ∀ (i : ↥E₀.labels) a, ((R i.val).packet.density a : ℝ) ≤ mass)
    (rowFee frameFee inverseFee : ℝ) (inverseNonnegative : 0 ≤ inverseFee)
    (targetFee densityFee fee : Fin (p + 1) → ℝ)
    (densityNN : ∀ j, 0 ≤ densityFee j) (nonnegative : ∀ j, 0 ≤ fee j)
    (d₀ : ℝ) (hd₀ : 0 ≤ d₀) :
    let J := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc + 2
    let v : {s : ℝ // 0 < s} := ⟨Real.sqrt (site.amplitude ^ blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let I₁ := Fin (p + 1) × ↥E₀.labels
    let enum : Fin (Fintype.card I₁) ≃ I₁ := (Fintype.equivFin I₁).symm
    let means := fun a : Fin (Fintype.card I₁) =>
      materialScaledMean (d₀ ^ (enum a).1.val) (E₀.triangleFields R order p C (enum a).1 (enum a).2)
    (v : ℝ) ≤ w → (v : ℝ) ≤ 1 → d₀ ≤ v → site.δ ≤ 1 → (raw.mean 0).loss = 0 →
    (∀ i : ↥E₀.labels, WeightedJetBound (J + 1) v (E₀.equation R i).domain (E₀.equation R i).row rowFee) →
    (∀ i : ↥E₀.labels, WeightedJetBound (J + 1) v (E₀.equation R i).domain (E₀.equation R i).frame frameFee) →
    (∀ i : ↥E₀.labels, ∀ z ∈ (E₀.equation R i).domain,
      FullMetricRowJetPrice ((E₀.equation R i).metric z) ν inverseFee ((E₀.equation R i).row z)) →
    (∀ (j : Fin (p + 1)) (i : ↥E₀.labels), WeightedJetBound (J + 1) v (E₀.equation R i).domain
      (fun z => (v : ℝ) ^ j.val • (E₀.sharedTargets R order C j.val).chartRead i z) (targetFee j)) →
    (∀ (j : Fin (p + 1)) (i : ↥E₀.labels) a, WeightedJetBound (J + 1) v (E₀.equation R i).domain
      ((E₀.sharedTargets R order C j.val).densityRead R E₀ order j.val C i a)
      (densityFee j / (v : ℝ) ^ j.val)) →
    (∀ i : ↥E₀.labels, ∀ K ⊆ (R i.val).packet.window,
      (R i.val).packet.JointCoefficientPrice (J + 1) v K joint) →
    (let A := materialNativeAmplitudePrice site.atlas ⟨site.window, site.closed, site.inside⟩ (J + 2)
      let primaryFee := fun j : Fin (p + 1) =>
        (1 + mass * densityFee j) *
          band0MaterialCoeffPrice n sheets (J + 1) 0 A mass joint rate value positive
      ∀ (j : Fin (p + 1)) (i : ↥E₀.labels),
        originalMeanGeometryFee (h := h) (E₀.equation R i).stress J rowFee frameFee inverseFee *
          ((2 : ℝ) ^ (J + 1) * (2 ^ (J + 1) * A * A) * targetFee j +
            ‖integerFeedbackStressRead (E₀.equation R i).stress‖ * primaryFee j) ≤ fee j) →
    (physicalMaterialOverlap (n := n) M L : ℝ) * (normalMeanChartPrice site J : ℝ) *
      (∑ j : Fin (p + 1), fee j) ≤ ((raw.mean 0).coefficient : ℝ) →
    Nonempty (SpatialNormalMeanSources (q := q) tensor βbasis basis site phase wavelength stage m rates raw
      (0 : Fin 2).castSucc (Fintype.card I₁) means 0) := by
  classical
  intro J v I₁ enum means within vOne fit small loss rows frames inverses targets densities
    gaussians charge bought
  have made (j : Fin (p + 1)) (i : ↥E₀.labels) :
      ∃ D : NormalMeanChart S h site.G (site.chart (owner i.val)) site.slope,
        ∃ cost : RealizedNormalMean.SourcePrices D J v,
          (site.chart (owner i.val)).symm '' D.support = tsupport (E₀.amplitude R i) ∧
          (site.chart (owner i.val)).symm '' D.support ⊆ site.window (owner i.val) ∧
          tsupport (materialScaledMean (d₀ ^ j.val) (E₀.triangleFields R order p C j i)).field ⊆
            (site.chart (owner i.val)).symm '' D.support ∧
          (∀ z ∈ D.domain, ∀ b ∈ (D.row z).ker, D.forcing z b = 0) ∧
          (∀ z ∈ D.domain, (materialScaledMean (d₀ ^ j.val) (E₀.triangleFields R order p C j i)).field ∘
            ((site.chart (owner i.val)).symm : E n → M) =ᶠ[𝓝 z] D.position) ∧
          cost.positionPrice D ≤ fee j := by
    let N := E₀.equation R i
    let e := site.chart (owner i.val)
    let T := E₀.sharedTargets R order C j.val
    let gain : ℝ := (v : ℝ) ^ j.val
    let A := materialNativeAmplitudePrice site.atlas ⟨site.window, site.closed, site.inside⟩ (J + 2)
    let pFee : ℝ := (1 + mass * densityFee j) *
      band0MaterialCoeffPrice n sheets (J + 1) 0 A mass joint rate value positive
    let B : ℝ := (2 : ℝ) ^ (J + 1) * (2 ^ (J + 1) * A * A) * targetFee j +
      ‖integerFeedbackStressRead N.stress‖ * pFee
    let a := materialChartPart e (E₀.amplitude R i)
    have ra : ContDiff ℝ ∞ a := ((E₀.amplitude_data R).2.2.1 i).1
    have hp : WeightedJetBound (J + 1) v N.domain (fun z : E n => (a z) ^ 2)
        ((2 : ℝ) ^ (J + 1) * A * A) := by
      simpa [scaledMaskedMultiplier, maskedCutDerivativeCount, maskedMomentMultiplier, a, A] using
        E₀.selected_mask_prices R i w v bumps within siteSmall (0 : E n) 0 (J + 1) (0 : Fin 4)
    have mp : ForcingJet (J + 1) v N.domain N.domain (fun z : E n => (a z) ^ 2)
        ((2 : ℝ) ^ (J + 1) * A * A) :=
      ⟨(ra.pow 2).contDiffOn, (ra.pow 2).contDiffOn.of_le (by simp), hp⟩
    have tc : ContDiffOn ℝ ∞ (fun z => gain • T.chartRead i z) N.domain :=
      ((T.smooth i).const_smul gain).contDiffOn
    have tj : ForcingJet (J + 1) v N.domain N.domain (fun z => gain • T.chartRead i z) (targetFee j) :=
      ⟨tc, tc.of_le (by simp), targets j i⟩
    have nj : ForcingJet (J + 1) v N.domain N.domain
        (fun z => gain • chartTensorField e (T.contribution R E₀ order j.val 0 C i).val z) pFee :=
      band0_contribution_forcing_jet T order j.val C i sheets (counted i) (cut i) rate value
        positive (early i) (J + 1) w v within vOne bumps siteSmall mass (densityFee j) joint
        mpos (densityNN j) (lawMass i) (sheetMass i) (densities j i) (gaussians i)
    have force :
        ForcingJet (J + 1) v N.domain N.domain
          (fun z => gain • (-(E₀.part i (e.symm z) •
            N.materialMeanDifference (E₀.cover R i) (E₀.table R order i)
              T.tensorField (if j.val = 0 then C else 0) 0 z))) B := by
      apply ForcingJet.congr N.openDomain Subset.rfl (ForcingJet.sub N.openDomain Subset.rfl
        (ForcingJet.product N.openDomain Subset.rfl mp tj)
        (ForcingJet.linear N.openDomain Subset.rfl (integerFeedbackStressRead N.stress) nj))
      intro z hz
      have square : (a z) ^ 2 = E₀.part i (e.symm z) := by
        change (materialChartPart e (E₀.amplitude R i) z) ^ 2 = _
        rw [materialChartPart_on_target e (E₀.amplitude R i) (N.inside hz)]
        exact (((E₀.amplitude_data R).1 i).2.2.2 (e.symm z)).symm
      change gain • (-(E₀.part i (e.symm z) • _)) = (a z) ^ 2 • _ - _
      rw [square]
      exact band0_scaled_placed_forcing_read T order j.val C gain i z hz
    obtain ⟨D, cost, body, window, support, kernel, germ, price⟩ :=
      T.scaled_room_normal_source R E₀ order j.val J ν C gain (d₀ ^ j.val) (pow_pos v.property _)
        (pow_nonneg hd₀ _) i v (E₀.triangleFields R order p C j)
        (E₀.triangleFields_germs R order p C j) (E₀.triangleFields_support R order p C j i)
        rowFee frameFee inverseFee B inverseNonnegative (rows i) (frames i) (inverses i) force
    refine ⟨D, cost, body, window, support, kernel, germ, ?_⟩
    rw [price]
    change (d₀ ^ j.val / (v : ℝ) ^ j.val) * _ ≤ fee j
    rw [← div_pow]
    apply (mul_le_mul_of_nonneg_left (charge j i)
      (pow_nonneg (div_nonneg hd₀ v.property.le) _)).trans
    exact mul_le_of_le_one_left (nonnegative j)
      (pow_le_one₀ (div_nonneg hd₀ v.property.le) ((div_le_one v.property).mpr fit))
  choose chart cost body window support kernel germ priced using made
  refine ⟨{
    owner := fun a => owner (enum a).2.val
    rank := fun _ => h
    chart := fun a => chart (enum a).1 (enum a).2
    body := fun a => window (enum a).1 (enum a).2
    support := fun a => support (enum a).1 (enum a).2
    kernel := fun a => kernel (enum a).1 (enum a).2
    germ := fun a => germ (enum a).1 (enum a).2
    source := fun a => cost (enum a).1 (enum a).2
    price := ?_ }⟩
  intro b z _
  let tariff : ℝ := normalMeanChartPrice site J
  have sumPrice := band0_normal_source_overlap E₀ p w bumps
    (fun j i => tariff * (cost j i).positionPrice (chart j i)) (fun j => tariff * fee j)
    (fun j => mul_nonneg (normalMeanChartPrice site J).2 (nonnegative j))
    (fun j i => mul_le_mul_of_nonneg_left (priced j i) (normalMeanChartPrice site J).2)
    ((site.chart b).symm z)
  have actual :
      (∑ a : Fin (Fintype.card I₁), normalMeanOccupiedPrice
        ((site.chart (owner (enum a).2.val)).symm '' (chart (enum a).1 (enum a).2).support)
        ((site.chart b).symm z) (tariff * (cost (enum a).1 (enum a).2).positionPrice
          (chart (enum a).1 (enum a).2))) ≤
        (physicalMaterialOverlap (n := n) M L : ℝ) * tariff * (∑ j : Fin (p + 1), fee j) := by
    simp_rw [body]
    have eqn : (physicalMaterialOverlap (n := n) M L : ℝ) * (∑ j : Fin (p + 1), tariff * fee j) =
        (physicalMaterialOverlap (n := n) M L : ℝ) * tariff * (∑ j : Fin (p + 1), fee j) := by
      rw [← Finset.mul_sum]
      ring
    exact sumPrice.trans_eq eqn
  apply actual.trans
  apply bought.trans
  change ((raw.mean 0).coefficient : ℝ) ≤
    ((raw.mean 0).coefficient : ℝ) *
      site.amplitude ^ (-((raw.mean 0).loss : ℝ) *
        ((pricedGridParameters (κ := ℕ ⊕ ℕ) (q := q) tensor βbasis basis site.atlas
          ⟨site.window, site.closed, site.inside⟩ stage m rates raw).β +
         (pricedGridParameters (κ := ℕ ⊕ ℕ) (q := q) tensor βbasis basis site.atlas
          ⟨site.window, site.closed, site.inside⟩ stage m rates raw).η)) *
      site.δ ^ (-1 : ℝ)
  rw [loss]
  simp only [NNReal.coe_zero, zero_mul, neg_zero, Real.rpow_zero, mul_one, Real.rpow_neg_one]
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos site.positive _)).mpr
  exact mul_le_of_le_one_right (raw.mean 0).coefficient.2 small

end ArbitraryScaleNormalSources

/-! ## Section 3: Unconditional Band-0 (`x = blockExponent stage`) Stage-0 Closure -/

section Band0Stage0

/-- **Unconditional Band-0 (`x = blockExponent stage`) Stage-0 Calibrated Primary, Mean, Receiver,
and Arbitrary-Order Native Velocity Closure**.

Produces Band-0 (`d₀ = coarse = √(h^e)`, `wave = h^e`, `step₀ = coarse * h^par.β`) primary weight
`U₀` (with `U₀.weight.mean = 0` and strictly `Sum.inl` labels), buffered cover `cover`, concrete
`mean₀ : MaterialGridMeanData ... raw U₀ U₀ U₀ 0` with explicit `mean₀.value` (immediately
repriceable to `twoTierCost₁Padded` via `materialGridMeanData_reprice_book`), all three
`observedVelocityWindow U₀` certificates on both physical bands, AND arbitrary-order `N : ℕ`
Band-0 native velocity `ForcingJet N d₀` on every mode `a` with zero `N`-growth in `h`-exponent. -/
theorem band0_calibrated_primary_and_mean_of_radial_rooms {n : ℕ} {M : Type u}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, E n) M]
    {«ι» : Type v} [Fintype «ι»] [DecidableEq «ι»]
    {Test : Type*} [Fintype Test]
    {codim₁ : ℕ} {BIdx F₁ : Type*} [Fintype BIdx] [DecidableEq BIdx]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    (dual : Module.Basis BIdx ℝ (StrongDual ℝ (E n))) (normal : Module.Basis BIdx ℝ F₁)
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M}
    {g : Reference.Draft.Metric n M}
    {refF : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ}
    {weak : Fin 4 → M → ReferenceAmbient n}
    {fields : ReferencePulseFields (f := refF) weight weak}
    {hpos : 0 < n} {«D» : NativeInventory 𝓘(ℝ, E n) M n hpos}
    {C : Matrix (Fin (Incidence.FundedInventory.count n))
      (Fin (Incidence.FundedInventory.colors n)) ℝ}
    {ρ sf : Incidence.OldRows.OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
    {d ds : Incidence.FundedInventory.RetainedSite n («D».beforePulse + 1) → M → ℝ}
    {code : Fin ((«D».beforePulse + 1) * Incidence.FundedInventory.colors n) → ℝ}
    {z : NativeInteger n hpos (fun _ => 0)} {mM : Incidence.MasterGroup.MasterChoices n}
    {ε : ℝ} {rawF : «D».Inputs → M → ℝ}
    {B' : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {live : NativePhysicalSprayAt «D» rawF z mM ρ sf θ d ds ε (1 : ℝ) C code (f := refF)
      (materialPulseInterval 4).2.1.le (fun (_ : Incidence.OldRows.OldLine n) (_ : M × ℝ) => (1 : ℝ)) B'}
    {q : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)} {basis₀ eb : Module.Basis (Fin n) ℝ (E n)}
    {chart : «ι» → M} {met : S ≃L[ℝ] StrongDual ℝ S} {radius : ℝ}
    (book : OriginalTerminalTemplates (names := inventoryMeasuredRowNames «D»)
      (atlas := site.atlas) (g := g) (spray := live) (q := q) (fields := fields)
      j₀ basis₀ chart met eb
      (fun _ _ k => (volume : Measure (SignedPencils.P04.NativeMarkSource 96 k)))
      (fun _ _ k => SignedPencils.P04.nativeSamplingUnitBall k) radius)
    {δ₁ : ℝ} {hδ : 0 < δ₁} {hsmall : δ₁ ≤ radius}
    (bank : book.Anchors δ₁ hδ hsmall)
    {tol physical γ scalar : ℝ} {m₁ : ℕ}
    (quote : bank.WeakMaterialQuote tol physical γ scalar m₁)
    (stage : ℕ) (blockGrade degrees : ℕ → ℕ) {coord : ℝ} {angular : ℕ → ℝ}
    (hangInv : bank.RadialAngularInventory degrees
      (fun k => quarticFeedbackBase (blockGrade k) (nativeGridFeedbackDepth n k) (0 : Fin 2).castSucc)
      coord angular)
    (order slots : ℕ)
    (rates : Fin 3 → MixedInverseRates) (costs : NativeGridSeedCosts)
    (dimension : Test → ℕ) (exponent : Test → {s : ℝ // 0 < s})
    (meanPosition meanVelocity : ℝ≥0)
    (slow jointCost rowCost inverseCost epsAt : ℝ)
    (hmean0Loss : (costs.mean 0).loss = 0)
    (hmeanErr : 3 * epsAt ≤ (costs.meanError 0 : ℝ))
    (hcharts : ∀ i, (site.atlas.chart i).toPartialEquiv = extChartAt 𝓘(ℝ, E n) (chart i))
    (hcover : ∀ i, originalCutoffBody site.atlas chart i ⊆ interior (site.window i))
    (par : PhysicalFeedbackParameters n stage)
    (hparEq : par = pricedGridParameters (κ := ℕ ⊕ ℕ) (q := codim₁) j₀ dual normal site.atlas
      ⟨site.window, site.closed, site.inside⟩ stage (blockGrade stage) rates
      (calibratedSpatialMomentGaussianSeedCosts costs site.atlas
        ⟨site.window, site.closed, site.inside⟩ stage (blockGrade stage) 1 1 dimension exponent 1 1 1 1))
    (hsiteExp : site.exponent = blockExponent stage + 2 * par.β)
    {own : M → «ι»}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n)
      (Hh := nominalUnitChartCore basis₀ «D» rawF z mM ρ sf θ d ds ε (1 : ℝ) C code weight
        (fun _ _ => 1) B' q (fun h x => (fields.2.1 h x).2) (chart (own xm)) j₀ g
        (originalCutoffBody site.atlas chart (own xm)))
      site (own xm) j₀ met
      (nativeRadialLaws (fun _ k => (volume : Measure (SignedPencils.P04.NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k => SignedPencils.P04.nativeSamplingUnitBall k))
      (radius * site.amplitude ^ par.β) xm)
    (E₀ : ReachedGaussianPartition
      (H := fun idx => nominalUnitChartCore basis₀ «D» rawF z mM ρ sf θ d ds ε (1 : ℝ) C code weight
        (fun _ _ => 1) B' q (fun h x => (fields.2.1 h x).2) (chart idx) j₀ g
        (originalCutoffBody site.atlas chart idx))
      (owner := own)
      (law := constRadialLaw (fun idx => nominalUnitChartCore basis₀ «D» rawF z mM ρ sf θ d ds ε (1 : ℝ) C code weight
        (fun _ _ => 1) B' q (fun h x => (fields.2.1 h x).2) (chart idx) j₀ g
        (originalCutoffBody site.atlas chart idx)))
      (body := constRadialBody (fun idx => nominalUnitChartCore basis₀ «D» rawF z mM ρ sf θ d ds ε (1 : ℝ) C code weight
        (fun _ _ => 1) B' q (fun h x => (fields.2.1 h x).2) (chart idx) j₀ g
        (originalCutoffBody site.atlas chart idx))) R)
    (htPos : 0 < ((1 + 32 : ℝ) * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640)) / 128)
    (hBumps : E₀.PhysicalBumps R
      (((1 + 32 : ℝ) * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640)) / 128))
    (hAdmits : ∀ x, (x = blockExponent stage ∨ x = blockExponent stage + 2 * par.β) →
      ∀ i a, E₀.admitsBand R order par x site.amplitude i a)
    (hCount : ∀ xm : M, (R xm).packet.count ≤ ∑ o : «ι», Fintype.card (bank.Label o true))
    (hTrace : ∀ xm : M, OriginalRadialRoomTrace (δ₁ := δ₁) bank (R xm) true)
    (hRowBounds : ∀ xm : M,
      let J := quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade stage (blockGrade stage))
        (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc + 3
      let t := (1 + 32 : ℝ) * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640)
      PurchasedNormalRowBounds (R xm).normal met J (R xm).packet.window t rowCost inverseCost)
    (hRoomsAt :
      let J := quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade stage (blockGrade stage))
        (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc + 3
      let w : {s : ℝ // 0 < s} :=
        ⟨((1 + 32 : ℝ) * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640)) / 128, htPos⟩
      ∀ xm : M, (R xm).ground.cut = physicalGroundCutoff n ∧
        (R xm).packet.PolynomialGaussianBounds (radius * site.amplitude ^ par.β) quote.λ
          (radialMaterialValueFee n radius quote.gaussianValue) ∧
        ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real Set.univ ≤
            bank.productMassFee ∧
          ∀ a, ((R xm).packet.density a : ℝ) ≤ bank.productMassFee) ∧
        ∀ Z ⊆ (R xm).packet.window, (R xm).packet.JointCoefficientPrice J w Z
          (radialMaterialJointFee n J radius quote.gaussianValue jointCost))
    (hJets :
      let J := quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade stage (blockGrade stage))
        (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc + 3
      let w : {s : ℝ // 0 < s} :=
        ⟨((1 + 32 : ℝ) * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640)) / 128, htPos⟩
      let fees := quote.radialStageSourceFees ⟨site.window, site.closed, site.inside⟩ stage J slow jointCost
      let target := E₀.sharedTargets R order scalar
      ∀ k ≤ J, ∀ i : ↥E₀.labels, let O := (E₀.equation R i).domain
        WeightedJetBound (J - k) w O (fun z => (w : ℝ) ^ k • (target k).chartRead i z) (fees k).1 ∧
        ∀ a, WeightedJetBound (J - k) w O (fun z => (w : ℝ) ^ k •
          (target k).densityRead R E₀ order k scalar i a z) (fees k).2)
    (hFloor :
      let p := nativeGridFeedbackDepth n stage - 520
      let target := E₀.sharedTargets R order scalar
      let G := E₀.gaussian R order
      ∀ (i : ↥E₀.labels) a (z : (E₀.equation R i).domain),
        (1 / 2 : ℝ) ≤ ∑ k : Fin (p + 1), (Real.sqrt (site.amplitude ^ blockExponent stage)) ^ k.val *
          (target k.val).intensities R E₀ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2)
    (hPrimaryBudget :
      let depth := nativeGridFeedbackDepth n stage
      let p := depth - 520
      let observer := quarticFeedbackBase (blockGrade stage) depth (0 : Fin 2).castSucc
      let J := quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade stage (blockGrade stage))
        depth (0 : Fin 2).castSucc + 3
      quote.RadialPrimaryBudget ⟨site.window, site.closed, site.inside⟩ par p observer J
        (degrees stage) slow jointCost (angular stage) coord epsAt site.amplitude)
    (arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ)
    (layout : ∀ i, (R i.val).packet.arity = fun j => arity i j + 1)
    (step₀ : {t : ℝ // 0 < t})
    (hstep₀ : (step₀ : ℝ) = Real.sqrt (site.amplitude ^ blockExponent stage) * site.amplitude ^ par.β)
    (packets : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step₀)) →
      RadialFixedMomentPacket (arity i) (degrees stage) slots)
    (other : (ℕ ⊕ ℕ) → M → ℝ) (later : (ℕ ⊕ ℕ) → ℝ) :
    let depth := nativeGridFeedbackDepth n stage
    let p := depth - 520
    let m := blockGrade stage
    let grade := quarticFeedbackBase m depth (0 : Fin 2).castSucc
    let geometry : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let d₀ : {t : ℝ // 0 < t} :=
      ⟨Real.sqrt (site.amplitude ^ blockExponent stage),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let band₀ : blockExponent stage = blockExponent stage ∨
        blockExponent stage = blockExponent stage + 2 * par.β := Or.inl rfl
    let atoms := fun i l => E₀.radialSiteMomentAtoms R order i (arity i) (layout i) (packets i l)
    let prim := fun i => E₀.chargedGridPrimary R order p scalar par band₀ i d₀ step₀
    let U₀ : MixedPhysicalWeight (ℕ ⊕ ℕ) n M :=
      ⟨originalSiteLatticeWeight atoms prim (fun _ => (d₀ : ℝ) ^ 2), sampledPrimaryLabel⟩
    let wave := chargedWaveRegister U₀.weight.count d₀ later
    ∃ (raw : NativeGridSeedCosts),
      pricedGridParameters (κ := ℕ ⊕ ℕ) (q := codim₁) j₀ dual normal site.atlas geometry stage m rates raw = par ∧
      raw.primaryCount.loss = (n : ℝ≥0) * 2 + finiteSpectralCalibration n dimension exponent ∧
      raw.primary.loss = ((n : ℝ≥0) * 2 + finiteSpectralCalibration n dimension exponent) +
        quarticFeedbackOrder m depth ∧
      (∀ i, (raw.mean i).loss = (costs.mean i).loss) ∧
      raw.meanError = costs.meanError ∧
      let bookOut := prepaidGridBook (κ := ℕ ⊕ ℕ) («ι» := «ι») (q := codim₁) (M := M) j₀ dual normal m depth
        (fun j => (rates j).buffered) (raw.physicalAtlasPrices site.atlas site.window site.closed site.inside stage m)
        (nativeGridCountRate «ι» n)
      ∃ (src : Fin U₀.weight.count → FixedGaussianMaterial site),
        let phase := chargedPhaseRegister src other
        let installed := site.withMaterialPhases phase wave
        ∃ (cover : MixedPrimaryCover installed U₀),
          cover.countRate = raw.primaryCount.coefficient ∧
          cover.loss = ((n : ℝ≥0) * 2) * ⟨par.β, par.beta_pos.le⟩ ∧
          (cover.loss : ℝ) ≤ (raw.primaryCount.loss : ℝ) * (par.β + par.η) ∧
          E₀.ChargedBufferedLayout R cover src
            (E₀.chargedGridPhaseData R order step₀ d₀ atoms)
            (E₀.chargedGridRoom R order step₀ atoms) ∧
          U₀.weight.mean = 0 ∧
          (∀ a : Fin U₀.weight.count, U₀.label a = Finsupp.single (.inl a.val) 1) ∧
          (∃ mean₀ : MaterialGridMeanData (q := codim₁) j₀ dual normal site phase wave
              stage m rates raw U₀ U₀ U₀ (0 : Fin 2).castSucc,
            ∀ a z, mean₀.value a z =
              ((((grade + 3 : ℕ) : ℝ≥0) * (raw.mean 0).coefficient : ℝ≥0) : ℝ) *
                site.δ ^ (-3 / 2 : ℝ)) ∧
          (∀ j : Fin 3, ∀ y : ℝ, (y = blockExponent stage ∨ y = blockExponent stage + 2 * par.β) →
            ∀ o : «ι», ∀ z ∈ site.obs o,
              let v : {t : ℝ // 0 < t} :=
                ⟨Real.sqrt (site.amplitude ^ y), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
              installed.observedVelocityWindow U₀ o (quarticFeedbackSourceOrder m depth j) v
                (bookOut.2 0) (par.β + par.η) 0 z) ∧
          (∀ N : ℕ, ∃ coverN : MixedPrimaryCover site U₀,
            coverN.countRate = (primaryGridCountRate n (physicalMaterialOverlap (n := n) M «ι» *
              (∑ o : «ι», Fintype.card (bank.Label o true)) * slots) 2 2).coefficient ∧
            coverN.loss = (primaryGridCountRate n (physicalMaterialOverlap (n := n) M «ι» *
              (∑ o : «ι», Fintype.card (bank.Label o true)) * slots) 2 2).loss * ⟨par.β, par.beta_pos.le⟩ ∧
            ∃ srcN : Fin U₀.weight.count → FixedGaussianMaterial site,
              E₀.ChargedBufferedLayout R coverN srcN
                (E₀.chargedGridPhaseData R order step₀ d₀ atoms)
                (E₀.chargedGridRoom R order step₀ atoms) ∧
              ∀ a : Fin U₀.weight.count,
                let e := site.chart (coverN.source a)
                let φ := fun key => (chargedPhaseRegister srcN other key) ∘ (e.symm : E n → M)
                let tab := WeightCarrierTable.integer U₀.weight U₀.label φ wave
                let tariffN := (2 : ℝ) ^ (N + 1) * materialNativeAmplitudePrice site.atlas geometry (N + 1) *
                  ((groundParameterMenu n quote.λ (radialMaterialValueFee n radius quote.gaussianValue)
                    quote.numbers.2.2.2.2.2.2.2.2.1).positionPrice (N + 1) : ℝ)
                let layoutU := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step₀))),
                  Fin 1 × Fin (atoms j.1 j.2).count
                let enumU : Fin U₀.weight.count ≃ layoutU := (Fintype.equivFin layoutU).symm
                let roomU := (enumU a).1.1
                let pickU := (Fintype.equivFin (E₀.chargedGridIndex R roomU step₀)).symm (enumU a).1.2
                let centerU := physicalLatticeSite (step₀ : ℝ) pickU.2.val
                let jacU := ((step₀ : ℝ) / (d₀ : ℝ)) ^ n
                let magU := Real.sqrt ((atoms roomU (enumU a).1.2).weight (enumU a).2.2) *
                  Real.sqrt (jacU * ((R roomU.val).packet.density pickU.1 : ℝ) *
                    max 0 (E₀.actualStrength R order p scalar roomU pickU.1 d₀ centerU))
                let feeN := magU * tariffN * (1 + (2 : ℝ) ^ N * ‖(srcN a).frequency‖)
                ∃ O : Set (E n), IsOpen O ∧ coverN.body a ⊆ O ∧ O ⊆ e.target ∧
                  ForcingJet N d₀ O (coverN.body a) (fun z => (fullIntegerVelocityOperators tab e z (some a)).1) feeN ∧
                  ForcingJet N d₀ O (coverN.body a) (fun z => (fullIntegerVelocityOperators tab e z (some a)).2) feeN) := by
  classical
  subst par
  intro depth p m grade geometry d₀ band₀ atoms prim U₀ wave
  let fixed := pricedGridParameters (κ := ℕ ⊕ ℕ) (q := codim₁) j₀ dual normal site.atlas geometry stage m rates
    (calibratedSpatialMomentGaussianSeedCosts costs site.atlas geometry stage m 1 1 dimension exponent 1 1 1 1)
  let observer : ℕ → ℕ := fun k =>
    quarticFeedbackBase (blockGrade k) (nativeGridFeedbackDepth n k) (0 : Fin 2).castSucc
  let Jₘ := grade + 2
  let J := quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade stage m) depth
    (0 : Fin 2).castSucc + 3
  have hGrades := fixedFlight_grade_inequalities n stage m
  have hShape : observer stage + p + 5 ≤ J := hGrades.1
  have hJmSub : ∀ j ≤ p, Jₘ + 1 ≤ J - j := hGrades.2.1
  have hJmLeJ : Jₘ + 1 ≤ J := hGrades.2.2.1
  have hpLeJ : p ≤ J := hGrades.2.2.2
  let t : ℝ := (1 + 32 : ℝ) * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640)
  let w : {s : ℝ // 0 < s} := ⟨t / 128, htPos⟩
  let sheets : ℕ := ∑ o : «ι», Fintype.card (bank.Label o true)
  let fees : ℕ → ℝ × ℝ := quote.radialStageSourceFees geometry stage J slow jointCost
  let valueFee : ℝ := radialMaterialValueFee n radius quote.gaussianValue
  let jointFee : ℝ := radialMaterialJointFee n J radius quote.gaussianValue jointCost
  have hλPos : 0 < quote.λ := quote.numbers.2.2.2.2.2.2.2.2.1
  have hMassOne : 1 ≤ bank.productMassFee := one_le_pow₀ bank.productMassBase_spec.1
  have hMassNN : 0 ≤ bank.productMassFee := zero_le_one.trans hMassOne
  let massNN : ℝ≥0 := ⟨bank.productMassFee, hMassNN⟩
  have hwOne : (w : ℝ) ≤ 1 := by
    have hpow : site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) ≤ 1 :=
      Real.rpow_le_one site.positive.le site.small
        (by linarith only [blockExponent_pos stage])
    change ((1 + 32 : ℝ) * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640)) / 128 ≤ 1
    linarith only [hpow]
  have hd₀LeW : (d₀ : ℝ) ≤ (w : ℝ) := (hPrimaryBudget.2 (blockExponent stage) (Or.inl rfl)).2
  have hd₀One : (d₀ : ℝ) ≤ 1 := hd₀LeW.trans hwOne
  have hd₀Le2t : (d₀ : ℝ) ≤ 2 * t := by
    have htPos' : 0 < t := by
      have h0 : 0 < t / 128 := htPos
      linarith
    have hwLe2t : (w : ℝ) ≤ 2 * t := by change t / 128 ≤ 2 * t; linarith
    exact hd₀LeW.trans hwLe2t
  -- 1. Build the Band-0 `QuarticComponentJet` estimates at scale `h ^ blockExponent stage`,
  --    then downscale to `site.δ = h ^ (blockExponent stage + 2 * fixed.β)`.
  have hComponents :=
    hangInv.primary_return_on_registered_atoms (bank := bank) fixed site.positive (R := R) E₀
      order p J slots hShape scalar quote.λ valueFee bank.productMassFee hλPos epsAt fees
      hCount (fun xm => (hTrace xm).to_unregistered)
      (fun xm => ⟨(hRoomsAt xm).1, (hRoomsAt xm).2.1, (hRoomsAt xm).2.2.1.1, (hRoomsAt xm).2.2.1.2⟩)
      w hBumps site.smallScale hwOne (fun k hk i a => (hJets k hk i).2 a)
      (blockExponent stage) band₀ (hAdmits (blockExponent stage) band₀) hFloor
      hd₀LeW step₀ hstep₀ arity layout packets
      hPrimaryBudget.1 jointFee (fun i Z hZ => (hRoomsAt i.val).2.2.2 Z hZ)
      hMassOne site.small rfl hcharts hcover (hPrimaryBudget.2 (blockExponent stage) band₀).1
  have hδPos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have hδLeCoarse : site.δ ≤ site.amplitude ^ blockExponent stage := by
    change site.amplitude ^ site.exponent ≤ site.amplitude ^ blockExponent stage
    rw [hsiteExp]
    exact Real.rpow_le_rpow_of_exponent_ge site.positive site.small (by linarith only [fixed.beta_pos])
  have hδLeOne : site.δ ≤ 1 := by
    change site.amplitude ^ site.exponent ≤ 1
    rw [hsiteExp]
    exact Real.rpow_le_one site.positive.le site.small
      (by linarith only [blockExponent_pos stage, fixed.beta_pos])
  -- 2. Prepare Band-0 normal source fees and calibrated `raw` cost book.
  let invFee : ℝ := max 0 inverseCost
  have hInvNN : 0 ≤ invFee := le_max_left 0 inverseCost
  let A_amp : ℝ := materialNativeAmplitudePrice site.atlas geometry (Jₘ + 2)
  let targetFee : Fin (p + 1) → ℝ := fun j => (fees j.val).1
  let densityFee : Fin (p + 1) → ℝ := fun j => |(fees j.val).2|
  let primaryFee : Fin (p + 1) → ℝ := fun j =>
    (1 + bank.productMassFee * densityFee j) *
      band0MaterialCoeffPrice n sheets (Jₘ + 1) 0 A_amp
        bank.productMassFee jointFee quote.λ valueFee hλPos
  let meanFee : Fin (p + 1) → ℝ := fun j =>
    max 0 (originalMeanGeometryFee (h := criticalDim n - n) j₀ Jₘ rowCost 2 invFee *
      ((2 : ℝ) ^ (Jₘ + 1) * (2 ^ (Jₘ + 1) * A_amp * A_amp) * targetFee j +
        ‖integerFeedbackStressRead j₀‖ * primaryFee j))
  have hMeanFeeNN : ∀ j, 0 ≤ meanFee j := fun j => le_max_left _ _
  let meanSourceR : ℝ≥0 := ((physicalMaterialOverlap (n := n) M «ι» : ℝ) *
    (normalMeanChartPrice site Jₘ : ℝ) * (∑ j : Fin (p + 1), meanFee j)).toNNReal
  -- 3. Invoke `charged_grid_priced_primary_receivers_calibrated` on Band 0 (`x = blockExponent stage`).
  obtain ⟨hActEq, hReceivers⟩ :=
    E₀.charged_grid_priced_primary_receivers_calibrated (codim₁ := codim₁) R dual normal
      stage m order p J sheets slots scalar rates costs dimension exponent
      meanSourceR meanPosition meanVelocity quote.λ valueFee hλPos massNN massNN fees
      w hBumps site.smallScale (fun i => hCount i.val) (fun i => (hRoomsAt i.val).1)
      (fun i => (hRoomsAt i.val).2.1) (fun i => (hRoomsAt i.val).2.2.1.1)
      (fun i a => (hRoomsAt i.val).2.2.1.2) (fun i a j hj => (hJets j (hj.trans hpLeJ) i).2 a)
  have hAtomCount : ∀ i l, (atoms i l).count ≤ slots := fun _ _ => le_rfl
  obtain ⟨src, cover, hCntEq, hLossEq, hLossLe, hLayout, hVel⟩ :=
    hReceivers (blockExponent stage) band₀ hd₀LeW (hAdmits (blockExponent stage) band₀)
      step₀ hstep₀ atoms hAtomCount other later
  -- 4. Package calibrated `raw` and verify its exact loss invariants.
  let H₀ := quarticFeedbackOrder m depth
  let massR : ℝ≥0 := ⟨Real.sqrt massNN, Real.sqrt_nonneg _⟩
  let intensityR : ℝ≥0 :=
    ⟨Real.sqrt ((massNN : ℝ) * physicalDensityPolynomialFee p 0 fees), Real.sqrt_nonneg _⟩
  let tariffR : ℝ := (2 : ℝ) ^ (H₀ + 1) * materialNativeAmplitudePrice site.atlas geometry (H₀ + 1) *
    ((groundParameterMenu n quote.λ valueFee hλPos).positionPrice (H₀ + 1) : ℝ)
  let purchased := originalFirstMeanSeedCosts costs grade meanSourceR meanPosition meanVelocity
  let raw := calibratedSpatialMomentGaussianSeedCosts purchased site.atlas geometry stage m
    (physicalMaterialOverlap (n := n) M «ι» * sheets) slots dimension exponent
    massR intensityR tariffR.toNNReal valueFee.toNNReal
  have hLosses := calibrated_twoTier_seedCosts_losses site.atlas geometry stage m
    (physicalMaterialOverlap (n := n) M «ι» * sheets) slots grade dimension exponent
    meanSourceR meanPosition meanVelocity massR intensityR tariffR.toNNReal valueFee.toNNReal costs
  have hMeanReceipt := originalFirstMeanSeedCosts_paid costs grade meanSourceR meanPosition meanVelocity
  have hRawMean0Loss : (raw.mean 0).loss = 0 := (hLosses.2.2.1 0).trans hmean0Loss
  have hRawMean0Bought :
      (physicalMaterialOverlap (n := n) M «ι» : ℝ) * (normalMeanChartPrice site Jₘ : ℝ) *
        (∑ j : Fin (p + 1), meanFee j) ≤ ((raw.mean 0).coefficient : ℝ) :=
    (Real.le_coe_toNNReal _).trans (show (meanSourceR : ℝ) ≤ ((raw.mean 0).coefficient : ℝ) from hMeanReceipt.1)
  have hRawMovement : ((grade + 3 : ℕ) : ℝ≥0) * (raw.mean 0).coefficient ≤ raw.meanMovement 0 :=
    hMeanReceipt.2.2.2.1
  -- 5. Construct Band-0 (`d₀ = coarse`) `SpatialNormalMeanSources` via Section 2.
  let phase := chargedPhaseRegister src other
  let I₁ := Fin (p + 1) × ↥E₀.labels
  let enum : Fin (Fintype.card I₁) ≃ I₁ := (Fintype.equivFin I₁).symm
  let means₀ := fun a : Fin (Fintype.card I₁) =>
    materialScaledMean ((d₀ : ℝ) ^ (enum a).1.val) (E₀.triangleFields R order p scalar (enum a).1 (enum a).2)
  have hRows : ∀ i : ↥E₀.labels,
      WeightedJetBound (Jₘ + 1) d₀ (E₀.equation R i).domain (E₀.equation R i).row rowCost := fun i =>
    weightedJetBound_le_order hJmLeJ (((hRowBounds i.val).2 d₀ hd₀Le2t (E₀.equation R i).domain (R i.val).subset).1)
  have hFrames : ∀ i : ↥E₀.labels,
      WeightedJetBound (Jₘ + 1) d₀ (E₀.equation R i).domain (E₀.equation R i).frame 2 := fun i =>
    weightedJetBound_le_order hJmLeJ (((hRowBounds i.val).2 d₀ hd₀Le2t (E₀.equation R i).domain (R i.val).subset).2.2)
  have hInverses : ∀ i : ↥E₀.labels, ∀ z ∈ (E₀.equation R i).domain,
      FullMetricRowJetPrice ((E₀.equation R i).metric z) (J + 513) invFee ((E₀.equation R i).row z) := by
    intro i z hz
    change FullMetricRowJetPrice ((R i.val).normal.metric z) (J + 513) invFee ((R i.val).normal.row z)
    rw [(R i.val).metric_eq]
    exact fullMetricRowJetPrice_mono (le_max_right 0 inverseCost)
      ((hRowBounds i.val).1 z ((R i.val).subset hz))
  have hTargets : ∀ (j : Fin (p + 1)) (i : ↥E₀.labels),
      WeightedJetBound (Jₘ + 1) d₀ (E₀.equation R i).domain
        (fun z => (d₀ : ℝ) ^ j.val • (E₀.sharedTargets R order scalar j.val).chartRead i z) (targetFee j) := by
    intro j i
    have hjLeP : j.val ≤ p := Nat.lt_succ_iff.mp j.isLt
    exact weightedJetBound_pow_downscale (E₀.equation R i).openDomain
      ((E₀.sharedTargets R order scalar j.val).smooth i).contDiffOn hd₀LeW
      (weightedJetBound_le_order (hJmSub j.val hjLeP) (hJets j.val (hjLeP.trans hpLeJ) i).1)
  have hDensities : ∀ (j : Fin (p + 1)) (i : ↥E₀.labels) a,
      WeightedJetBound (Jₘ + 1) d₀ (E₀.equation R i).domain
        ((E₀.sharedTargets R order scalar j.val).densityRead R E₀ order j.val scalar i a)
        (densityFee j / (d₀ : ℝ) ^ j.val) := by
    intro j i a
    have hjLeP : j.val ≤ p := Nat.lt_succ_iff.mp j.isLt
    exact weightedJetBound_unscale_to_smaller (E₀.equation R i).openDomain
      (((E₀.sharedTargets R order scalar j.val).densityRead_spec R E₀ order j.val scalar i a).1).contDiffOn
      hd₀LeW (weightedJetBound_le_order (hJmSub j.val hjLeP) (hJets j.val (hjLeP.trans hpLeJ) i).2 a)
  have hGaussV : ∀ i : ↥E₀.labels, ∀ K ⊆ (R i.val).packet.window,
      (R i.val).packet.JointCoefficientPrice (Jₘ + 1) d₀ K jointFee := fun i K hK =>
    jointCoefficientPrice_mono_order_scale (R i.val).packet hJmLeJ hd₀LeW ((hRoomsAt i.val).2.2.2 K hK)
  have hCharge :
      ∀ (j : Fin (p + 1)) (i : ↥E₀.labels),
        originalMeanGeometryFee (h := criticalDim n - n) (E₀.equation R i).stress Jₘ rowCost 2 invFee *
          ((2 : ℝ) ^ (Jₘ + 1) * (2 ^ (Jₘ + 1) * A_amp * A_amp) * targetFee j +
            ‖integerFeedbackStressRead (E₀.equation R i).stress‖ * primaryFee j) ≤ meanFee j := by
    intro j i
    rw [(R i.val).tensor_eq]
    exact le_max_right 0 _
  obtain ⟨hSources⟩ :=
    triangle_normal_sources_of_material_prices_at_scale (q := codim₁) E₀ dual normal phase wave
      stage m order p (J + 513) sheets scalar rates raw w hBumps site.smallScale
      (fun i => hCount i.val) (fun i => (hRoomsAt i.val).1) quote.λ valueFee bank.productMassFee
      jointFee hλPos hMassOne (fun i => (hRoomsAt i.val).2.1) (fun i => (hRoomsAt i.val).2.2.1.1)
      (fun i a => (hRoomsAt i.val).2.2.1.2) rowCost 2 invFee hInvNN targetFee densityFee meanFee
      (fun j => abs_nonneg _) hMeanFeeNN (d₀ : ℝ) d₀.property.le
      hd₀LeW hd₀One le_rfl hδLeOne hRawMean0Loss hRows hFrames hInverses hTargets hDensities
      hGaussV hCharge hRawMean0Bought
  -- 6. Build concrete Band-0 `mean₀ : MaterialGridMeanData ... raw U₀ U₀ U₀ 0` with explicit `.value`.
  have hAssembled : (finiteNormalMean Finset.univ means₀).field =
      (E₀.triangleMean R order p scalar d₀).field := by
    funext x
    let f := fun a : I₁ => (d₀ : ℝ) ^ a.1.val • (E₀.triangleFields R order p scalar a.1 a.2).field x
    change (∑ a, f (enum a)) = _
    rw [enum.sum_comp]
    change (∑ a : Fin (p + 1) × ↥E₀.labels, f a) = _
    rw [Fintype.sum_prod_type]
    simp only [f, ReachedGaussianPartition.triangleMean, finiteNormalMean, materialScaledMean,
      Finset.sum_apply, Pi.smul_apply, Finset.smul_sum]
  let continuum : «ι» → E n → ChartForm (E n) := fun o z =>
    ∑ i : ↥E₀.labels, chartTensorField (site.chart o)
      (E₀.integratedRoomTensor R order p scalar fixed band₀ i d₀).val z
  have hRealFine : site.exponent = blockExponent stage +
      2 * (pricedGridParameters (κ := ℕ ⊕ ℕ) (q := codim₁) j₀ dual normal site.atlas geometry
        stage m rates raw).β := by
    rw [hActEq]
    exact hsiteExp
  have hObs : ∀ o : «ι», site.obs o ⊆ CenteredGaussianMenu.sourceInterior site o :=
    observed_inside_physical_source site chart hcharts hcover
  have hMeanErrRaw : 2 * epsAt + epsAt ≤ (raw.meanError 0 : ℝ) := by
    rw [hLosses.2.2.2]
    linarith only [hmeanErr]
  let mean₀ : MaterialGridMeanData (q := codim₁) j₀ dual normal site phase wave
      stage m rates raw U₀ U₀ U₀ (0 : Fin 2).castSucc :=
    originalSiteLatticeWeight_grid_mean (q := codim₁) j₀ dual normal site phase wave
      stage m rates raw means₀ hSources atoms prim (fun _ => (d₀ : ℝ) ^ 2) continuum
      hRealFine hRawMean0Loss hRawMovement (by
        intro o z hz k hk u vVec
        obtain ⟨⟨hfirst⟩, ⟨hsecond⟩⟩ := hComponents o z hz k hk u vVec
        have hfirstδ : QuarticComponentJet
            (fun y => (continuum o y - ∑ i : ↥E₀.labels, ∑ l, (atoms i l).diagonal (prim i l) (site.chart o) y) u vVec)
            z k site.δ ((2 * epsAt * site.amplitude ^ (9 / 8 : ℝ)) * (‖u‖ * ‖vVec‖)) :=
          quarticComponentJet_mono_scale hδPos.le hδLeCoarse hfirst
        have hsecondδ : QuarticComponentJet
            (fun y => (chartTensorField (site.chart o) site.demand.val y -
              chartTensorField (site.chart o)
                (linearStrain (I := 𝓘(ℝ, E n)) site.σ site.reference (E₀.triangleMean R order p scalar d₀).field) y -
              continuum o y) u vVec)
            z k site.δ ((epsAt * site.amplitude ^ (9 / 8 : ℝ)) * (‖u‖ * ‖vVec‖)) :=
          quarticComponentJet_mono_scale hδPos.le hδLeCoarse hsecond
        let e := site.chart o
        let size := ‖u‖ * ‖vVec‖
        let hpow := site.amplitude ^ (9 / 8 : ℝ)
        refine ⟨(2 * epsAt) * hpow * size, epsAt * hpow * size, ?_, ?_, ?_⟩
        · change (2 * epsAt) * hpow * size + epsAt * hpow * size ≤
            ((raw.meanError 0 : ℝ) * site.amplitude ^ (1 + 1 / 8 : ℝ)) * size
          rw [show (1 + 1 / 8 : ℝ) = 9 / 8 by norm_num, ← add_mul, ← add_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hMeanErrRaw (Real.rpow_nonneg site.positive.le _))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        · exact ⟨by simpa only [Pi.sub_apply, ContinuousLinearMap.sub_apply,
            ContinuousLinearMap.sum_apply] using hfirstδ⟩
        · let supplied := fun y => quarticPacketComponent e u vVec site.demand.val y -
            quarticPacketComponent e u vVec (linearStrain (I := 𝓘(ℝ, E n)) site.slope site.G
              (finiteNormalMean Finset.univ means₀).field) y - continuum o y u vVec
          let expected := fun y => (chartTensorField e site.demand.val y - chartTensorField e
            (linearStrain (I := 𝓘(ℝ, E n)) site.σ site.reference
              (E₀.triangleMean R order p scalar d₀).field) y - continuum o y) u vVec
          have htarget : z ∈ e.target := (interior_subset (hObs o hz)).1
          let V := hsecondδ.window ∩ e.target
          have hvo : IsOpen V := hsecondδ.isOpen.inter e.open_target
          have hhere : z ∈ V := ⟨hsecondδ.mem, htarget⟩
          have hsame : EqOn supplied expected V := by
            intro y hy
            have hmax : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M :=
              nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
            have hstrain := mixed_divided_strain_observer site (E₀.triangleMean R order p scalar d₀) e hmax hy.2
            have hval : quarticPacketComponent e u vVec (linearStrain (I := 𝓘(ℝ, E n)) site.slope site.G
                (finiteNormalMean Finset.univ means₀).field) y =
                (chartTensorField e (linearStrain (I := 𝓘(ℝ, E n)) site.σ site.reference
                  (E₀.triangleMean R order p scalar d₀).field) y) u vVec := by
              rw [hAssembled]
              exact congrArg (fun A : ChartForm (E n) => A u vVec) hstrain
            dsimp only [expected, supplied, ContinuousLinearMap.sub_apply]
            exact congrArg (fun b : ℝ => quarticPacketComponent e u vVec site.demand.val y - b - continuum o y u vVec) hval
          refine ⟨⟨V, hvo, hhere, ?_, ?_⟩⟩
          · exact (hsecondδ.reg.mono inter_subset_left).congr_of_mem (fun _ hy => hsame hy) hhere
          · rw [hsame.iteratedFDerivWithin (𝕜 := ℝ) k hhere]
            exact hsecondδ.restrict_bound hvo hhere)
  -- 7. Arbitrary-order `N : ℕ` native velocity jets on Band 0 (zero `N`-loss in `h`-exponent!).
  have hArbVel : ∀ N : ℕ, ∃ coverN : MixedPrimaryCover site U₀,
      coverN.countRate = (primaryGridCountRate n (physicalMaterialOverlap (n := n) M «ι» *
        sheets * slots) 2 2).coefficient ∧
      coverN.loss = (primaryGridCountRate n (physicalMaterialOverlap (n := n) M «ι» *
        sheets * slots) 2 2).loss * ⟨fixed.β, fixed.beta_pos.le⟩ ∧
      ∃ srcN : Fin U₀.weight.count → FixedGaussianMaterial site,
        E₀.ChargedBufferedLayout R coverN srcN
          (E₀.chargedGridPhaseData R order step₀ d₀ atoms)
          (E₀.chargedGridRoom R order step₀ atoms) ∧
        ∀ a : Fin U₀.weight.count,
          let e := site.chart (coverN.source a)
          let φ := fun key => (chargedPhaseRegister srcN other key) ∘ (e.symm : E n → M)
          let tab := WeightCarrierTable.integer U₀.weight U₀.label φ wave
          let tariffN := (2 : ℝ) ^ (N + 1) * materialNativeAmplitudePrice site.atlas geometry (N + 1) *
            ((groundParameterMenu n quote.λ valueFee hλPos).positionPrice (N + 1) : ℝ)
          let layoutU := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step₀))),
            Fin 1 × Fin (atoms j.1 j.2).count
          let enumU : Fin U₀.weight.count ≃ layoutU := (Fintype.equivFin layoutU).symm
          let roomU := (enumU a).1.1
          let pickU := (Fintype.equivFin (E₀.chargedGridIndex R roomU step₀)).symm (enumU a).1.2
          let centerU := physicalLatticeSite (step₀ : ℝ) pickU.2.val
          let jacU := ((step₀ : ℝ) / (d₀ : ℝ)) ^ n
          let magU := Real.sqrt ((atoms roomU (enumU a).1.2).weight (enumU a).2.2) *
            Real.sqrt (jacU * ((R roomU.val).packet.density pickU.1 : ℝ) *
              max 0 (E₀.actualStrength R order p scalar roomU pickU.1 d₀ centerU))
          let feeN := magU * tariffN * (1 + (2 : ℝ) ^ N * ‖(srcN a).frequency‖)
          ∃ O : Set (E n), IsOpen O ∧ coverN.body a ⊆ O ∧ O ⊆ e.target ∧
            ForcingJet N d₀ O (coverN.body a) (fun z => (fullIntegerVelocityOperators tab e z (some a)).1) feeN ∧
            ForcingJet N d₀ O (coverN.body a) (fun z => (fullIntegerVelocityOperators tab e z (some a)).2) feeN := by
    intro N
    obtain ⟨coverN, hcN, hlN, srcN, hlayN, hrowsN⟩ :=
      E₀.charged_sitewise_native_velocities_on_buffer R order p N sheets slots scalar fixed band₀
        site.small step₀ hstep₀ w hd₀LeW hBumps site.smallScale (fun i => hCount i.val)
        (fun i => (hRoomsAt i.val).1) quote.λ valueFee hλPos (fun i => (hRoomsAt i.val).2.1)
        (hAdmits (blockExponent stage) band₀) atoms hAtomCount other later
    exact ⟨coverN, hcN, hlN, srcN, hlayN, fun a => (hrowsN a).2.2.2.2.2.2⟩
  exact ⟨raw, hActEq, hLosses.1, hLosses.2.1, hLosses.2.2.1, hLosses.2.2.2,
    src, cover, hCntEq, hLossEq, hLossLe, hLayout, rfl, fun _ => rfl,
    ⟨mean₀, fun _ _ => rfl⟩, hVel, hArbVel⟩

end Band0Stage0


end CriticalEmbedding.Feedback.Neon2Band0Stage0Closure
