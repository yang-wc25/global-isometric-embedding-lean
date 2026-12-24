import CriticalEmbedding.Coefficients.NativeTriangleMeanObservation
import CriticalEmbedding.Coefficients.NativeActiveMaterialPartition
import CriticalEmbedding.Convergence.PhysicalPricedQuarticChain
import CriticalEmbedding.Convergence.PhysicalCarrierObservationWindows
import CriticalEmbedding.Convergence.PhysicalSpatialQuarticAssembly
import CriticalEmbedding.Convergence.PhysicalNormalMeanJets

/-!
# Band-0 Scale Monotonicity, Cost-Book Repricing & Arbitrary-Scale Triangle Normal Sources

Modular Sections 1 & 2 extracted from `Neon2Band0Stage0Closure.lean` (zero unverified dependencies).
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

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev band0DualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2300] band0DualSeminorm

private abbrev band0FormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev band0FormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2300] band0FormNorm band0FormSeminorm

private abbrev band0FormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2300] band0FormSpace

private abbrev band0ReaderNorm (V S : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] : Norm (ChartForm V →L[ℝ] StrongDual ℝ S) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := ChartForm V) (F := StrongDual ℝ S)

attribute [local instance 2300] band0ReaderNorm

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
    have hl0 : l = 0 := Fin.castSucc_injective _ hl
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
  simp [band0SlotForm, ContinuousLinearMap.smulRight_apply, Module.Basis.coord_apply, Finsupp.single_apply]

private theorem band0ChartForm_eq_of_slots {n : ℕ} {F G : ChartForm (E n)}
    (h : ∀ i j : Fin n, F (nativeSlotBasis n i) (nativeSlotBasis n j) =
      G (nativeSlotBasis n i) (nativeSlotBasis n j)) : F = G := by
  ext u v
  let b := nativeSlotBasis n
  have hu : u = ∑ i : Fin n, (b.repr u i) • b i := (b.sum_repr u).symm
  have hv : v = ∑ j : Fin n, (b.repr v j) • b j := (b.sum_repr v).symm
  conv_lhs => rw [hu, hv]
  conv_rhs => rw [hu, hv]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine congrArg (fun x => b.repr v j * x) (Finset.sum_congr rfl fun i _ => ?_)
  rw [h i j]

private def band0SlotAssembler (n : ℕ) : (Fin n × Fin n → ℝ) →L[ℝ] ChartForm (E n) :=
  LinearMap.toContinuousLinearMap {
    toFun := band0SlotForm n
    map_add' := fun a b => band0ChartForm_eq_of_slots fun i j => by
      simp only [FunLike.coe_add, Pi.add_apply, band0SlotForm_read]
    map_smul' := fun c a => band0ChartForm_eq_of_slots fun i j => by
      simp only [RingHom.id_apply, FunLike.coe_smul, Pi.smul_apply, band0SlotForm_read,
        smul_eq_mul] }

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
    {n h : ℕ} {L M : Type*} {H : L → Type*} {S : Type} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, E n) M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {laws : ∀ i, H i → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : ∀ i, H i → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {r : ℝ}
    {R : ∀ xm : M, OriginalSpatialSiteRoom (h := h) site (owner xm) tensor metric
      (laws (owner xm)) (bodies (owner xm)) r xm}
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
      have hC := (H₁.contribution_regular R E₀ order j 0 C i e
        (original_mixed_chart_maximal (site := site) _)).mono
        (fun z hz => (E₀.equation R i).inside hz)
      exact (hC.clm_apply contDiffOn_const).clm_apply contDiffOn_const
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
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by ring
      have h2 : WeightedJetBound J v O
          (fun z => chartTensorField e (H₁.contribution R E₀ order j 0 C i).val z (b a.1) (b a.2))
          ((count : ℝ) * ∑ s : Fin 4, 2 ^ J * ((max 1 (max ‖b a.1‖ ‖b a.2‖)) ^ 2 * (2 ^ J * A * A)) *
            physicalWidthCoefficientFee mass (density / gain) joint rate value positive a.1
              (maskedMomentSlot (b a.1) (b a.2) s) J (0 - maskedMomentDegree s)) := by
        simpa only [pow_zero, one_mul] using hpaid.2
      rwa [hEqBill] at h2
    have hScaled := weighted_jet_fixed_scalar
      (fun z => chartTensorField e (H₁.contribution R E₀ order j 0 C i).val z (b a.1) (b a.2))
      openO hReg0 Subset.rfl v J hJet0 gain
    refine ⟨contDiffOn_const.mul hReg0, ?_⟩
    rw [abs_of_nonneg hgainPos.le] at hScaled
    have hBnd : gain * (am * unitBill a) ≤ (1 + mass * density) * unitBill a := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hamGain (hUnitNN a)
    have hS : WeightedJetBound J v O (slotFn a) (gain * (am * unitBill a)) := by
      simpa only [slotFn, smul_eq_mul] using hScaled
    exact ⟨hS.1.trans hBnd, fun k hk z hz => (hS.2 k hk z hz).trans hBnd⟩
  have hSumNN : 0 ≤ ∑ a : Fin n × Fin n, (1 + mass * density) * unitBill a :=
    Finset.sum_nonneg fun a _ =>
      mul_nonneg (by linarith [mul_nonneg (zero_le_one.trans mpos) dn]) (hUnitNN a)
  have hEachLe (a : Fin n × Fin n) :
      WeightedJetBound J v O (slotFn a) (∑ a' : Fin n × Fin n, (1 + mass * density) * unitBill a') :=
    let hle := Finset.single_le_sum (fun a' _ =>
      mul_nonneg (by linarith [mul_nonneg (zero_le_one.trans mpos) dn]) (hUnitNN a'))
      (Finset.mem_univ a)
    ⟨(hSlot a).2.1.trans hle, fun k hk z hz => ((hSlot a).2.2 k hk z hz).trans hle⟩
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
  change WeightedJetBound J v O (fun z => band0SlotAssembler n (fun a => slotFn a z)) _ at hLin
  rw [hSame, hEqPrice] at hLin
  exact ⟨hRegAll, hRegAll.of_le (by simp), hLin⟩

theorem band0_scaled_placed_forcing_read
    {n h : ℕ} {L M : Type*} {H : L → Type*} {S : Type} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, E n) M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {laws : ∀ i, H i → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : ∀ i, H i → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {r : ℝ}
    {R : ∀ xm : M, OriginalSpatialSiteRoom (h := h) site (owner xm) tensor metric
      (laws (owner xm)) (bodies (owner xm)) r xm}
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
    change (A x).selected k C (H x) v j = (A x).selected 0 b0 (H x) v j
    by_cases eq : k = 0
    · subst eq
      simp only [b0, ↓reduceIte]
    · simp [PhysicalMeanCover.selected, b0, eq]
  have difference : δ₀ z = lead - H₁.chartRead i z := by
    rw [H₁.same i hz]
    change N.materialMeanDifference A tab H₁.tensorField b0 0 z = _
    rw [NormalMeanChart.materialMeanDifference]
    simp only [hz, ↓reduceDIte]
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
          (chartTensorField e (H₁.contribution R E₀ order k 0 C i).val z (basis a) (basis b) +
           chartTensorField e (H₁.contribution R E₀ order k 0 C i).val z (basis a) (basis b)) / 2 =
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
      rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, map_smul, map_smul,
        map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
      rfl
    rw [hExpand, hExpand]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hSlotRead a b]
  rw [map_smul, hStressEq, difference]
  ext Q
  change gain * -(E₀.part i (e.symm z) * (lead Q - H₁.chartRead i z Q)) =
    E₀.part i (e.symm z) * (gain * H₁.chartRead i z Q) - gain * (E₀.part i (e.symm z) * lead Q)
  ring

theorem band0_normal_source_overlap
    {n h : ℕ} {L M : Type*} {H : L → Type*} {S : Type} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, E n) M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {laws : ∀ i, H i → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : ∀ i, H i → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {r : ℝ}
    {R : ∀ xm : M, OriginalSpatialSiteRoom (h := h) site (owner xm) tensor metric
      (laws (owner xm)) (bodies (owner xm)) r xm}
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
    obtain ⟨_, _, _, _, hOver, support, _⟩ := bumps
    have same (i : ↥E₀.labels) :=
      (materialSquareAmplitude_tsupport E₀.amplitudeBase i).trans (support i)
    change (Finset.univ.filter
      (fun i : ↥E₀.labels => x ∈ tsupport (materialSquareAmplitude E₀.amplitudeBase i))).card ≤ _
    simp_rw [same]
    exact hOver x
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
    {n h q : ℕ} {L M BIdx F₀ : Type*} {H : L → Type*} {S : Type} [Fintype L] [DecidableEq L]
    [Fintype BIdx] [DecidableEq BIdx]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, E n) M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {laws : ∀ i, H i → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : ∀ i, H i → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {r : ℝ}
    {R : ∀ xm : M, OriginalSpatialSiteRoom (h := h) site (owner xm) tensor metric
      (laws (owner xm)) (bodies (owner xm)) r xm}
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
      ∃ D₀ : NormalMeanChart S h site.G (site.chart (owner i.val)) site.slope,
        ∃ cost : RealizedNormalMean.SourcePrices D₀ J v,
          (site.chart (owner i.val)).symm '' D₀.support = tsupport (E₀.amplitude R i) ∧
          (site.chart (owner i.val)).symm '' D₀.support ⊆ site.window (owner i.val) ∧
          tsupport (materialScaledMean (d₀ ^ j.val) (E₀.triangleFields R order p C j i)).field ⊆
            (site.chart (owner i.val)).symm '' D₀.support ∧
          (∀ z ∈ D₀.domain, ∀ b ∈ (D₀.row z).ker, D₀.forcing z b = 0) ∧
          (∀ z ∈ D₀.domain, (materialScaledMean (d₀ ^ j.val) (E₀.triangleFields R order p C j i)).field ∘
            ((site.chart (owner i.val)).symm : E n → M) =ᶠ[𝓝 z] D₀.position) ∧
          cost.positionPrice D₀ ≤ fee j := by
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
      have hsel := E₀.selected_mask_prices R i w v bumps within siteSmall (0 : E n) 0 (J + 1) (0 : Fin 4)
      have hEqFn : scaledMaskedMultiplier a w 0 0 0 = fun z : E n => (a z) ^ 2 := by
        funext z
        change (w : ℝ) ^ (0 : ℕ) * (a z) ^ 2 = (a z) ^ 2
        simp
      rw [hEqFn] at hsel
      simpa only [A, norm_zero, max_self, max_eq_left zero_le_one, one_pow, one_mul] using hsel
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
      dsimp only [Pi.sub_apply, Function.comp_apply]
      rw [square]
      exact band0_scaled_placed_forcing_read T order j.val C gain i z hz
    obtain ⟨D₀, cost, body, window, support, kernel, germ, price⟩ :=
      T.scaled_room_normal_source R E₀ order j.val J ν C gain (d₀ ^ j.val) (pow_pos v.property _)
        (pow_nonneg hd₀ _) i v (E₀.triangleFields R order p C j)
        (E₀.triangleFields_germs R order p C j) (E₀.triangleFields_support R order p C j i)
        rowFee frameFee inverseFee B inverseNonnegative (rows i) (frames i) (inverses i) force
    refine ⟨D₀, cost, body, window, support, kernel, germ, ?_⟩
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
  have hexp : ((1 - 3 * ((((0 : Fin 2).val + 1 : ℕ) : ℝ))) / 2) = (-1 : ℝ) := by norm_num
  change ((raw.mean 0).coefficient : ℝ) ≤
    ((raw.mean 0).coefficient : ℝ) *
      site.amplitude ^ (-((raw.mean 0).loss : ℝ) *
        ((pricedGridParameters (κ := ℕ ⊕ ℕ) (q := q) tensor βbasis basis site.atlas
          ⟨site.window, site.closed, site.inside⟩ stage m rates raw).β +
         (pricedGridParameters (κ := ℕ ⊕ ℕ) (q := q) tensor βbasis basis site.atlas
          ⟨site.window, site.closed, site.inside⟩ stage m rates raw).η)) *
      site.δ ^ ((1 - 3 * ((((0 : Fin 2).val + 1 : ℕ) : ℝ))) / 2)
  rw [loss, hexp]
  simp only [NNReal.coe_zero, zero_mul, neg_zero, Real.rpow_zero, mul_one, Real.rpow_neg_one]
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos site.positive _)).mpr
  exact mul_le_of_le_one_right (raw.mean 0).coefficient.2 small

end ArbitraryScaleNormalSources
end CriticalEmbedding.Feedback.Neon2Band0Stage0Closure
