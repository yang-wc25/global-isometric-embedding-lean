import CriticalEmbedding.Feedback.Neon2UnconditionalGaussianEntrance

/-!
# Unconditional Stage-0 Calibrated Gaussian Primary, Mean & Receiver Bridge

Wires the unconditional reached-state geometric normal rooms and budgets delivered by
`Neon2UnconditionalGaussianEntrance` (`OriginalSpatialSiteRoom`, `ReachedGaussianPartition`,
`PhysicalBumps`, `OriginalRadialRoomTrace ... true`, `PurchasedNormalRowBounds`,
`PolynomialGaussianBounds`, `JointCoefficientPrice`, `WeightedJetBound`, intensity floor,
and `RadialPrimaryBudget`) directly into `NativeSmoothedShapeElection`'s
`primary_return_on_registered_atoms` and `charged_grid_first_mean_and_receivers_calibrated`.

## Main Results
1. **Section 1 — Weighted Jet Scaling, Monotonicity & Fixed-Flight Grade Bounds**:
   - `weightedJetBound_le_order`, `weightedJetBound_mono_scale`, `weightedJetBound_mono_bound`,
     `weightedJetBound_pow_downscale`, `weightedJetBound_unscale_to_smaller`,
     `jointCoefficientPrice_mono_order_scale`, `fullMetricRowJetPrice_mono`,
     `fixedFlight_grade_inequalities`.
   - `calibrated_twoTier_seedCosts_losses`: proves that padding `costs` with ANY target Stage-1
     mean loss `M₁` (such as `Neon2TwoTierUnifiedBudget.twoTierPadLoss`) produces a calibrated
     `raw : NativeGridSeedCosts` whose loss fields match `twoTierCost₁Padded` on every single
     slot, leaving `pricedGridParameters` invariant across the entire two-tier hierarchy.
2. **Section 2 — Room Moment Strata & Unconditional Stage-0 Calibrated Closure**:
   - `exists_radial_moment_strata_for_rooms`: lifts `OriginalRadialRoomTrace.moment_strata`
     uniformly across all rooms `i : ↥E₀.labels`.
   - `stage0_calibrated_primary_and_mean_of_radial_rooms`: given ANY externally selected
     Joint-LLL radial moment packets `packets` (reused verbatim!) and arbitrary right-register
     phases/waves `(other, later)` on `Sum.inr`, unconditionally produces:
     - `raw` with `pricedGridParameters ... raw = par`, exact loss identities,
     - `U : MixedPhysicalWeight (ℕ ⊕ ℕ) n M` supported strictly on `Sum.inl`,
     - `src`, `phase := chargedPhaseRegister src other`, `wave := chargedWaveRegister U.weight.count d later`,
     - `cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U` with
       `cover.countRate = raw.primaryCount.coefficient`,
       `(cover.loss : ℝ) ≤ (raw.primaryCount.loss : ℝ) * (par.β + par.η)`,
       and `E₀.ChargedBufferedLayout R cover src ...`,
     - `Nonempty (MaterialGridMeanData ... site phase wave stage m rates raw U U U 0)`, AND
     - `observedVelocityWindow U` for all three receiver grades `j : Fin 3` on both physical bands!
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

namespace CriticalEmbedding.Feedback.Neon2Stage0GaussianBridge

open CriticalEmbedding.Reference
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
attribute [local irreducible] nominalPacketShape nominalPacketDerivative nominalUnitChartCore originalCutoffBody
open CriticalEmbedding.Coefficients.FlagStarRows
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback.Neon2UnconditionalGaussianEntrance

universe u v

/-! ## Section 1: Weighted Jet Scaling, Monotonicity & Fixed-Flight Arithmetic -/

section WeightedJetHelpers

variable {X₀ Y₀ : Type*} [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
  [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]

theorem weightedJetBound_le_order {J₁ J₂ : ℕ} (hJ : J₁ ≤ J₂)
    {v : {s : ℝ // 0 < s}} {B : Set X₀} {f : X₀ → Y₀} {R : ℝ}
    (h : WeightedJetBound J₂ v B f R) :
    WeightedJetBound J₁ v B f R :=
  ⟨h.1, fun k hk z hz => h.2 k (hk.trans hJ) z hz⟩

theorem weightedJetBound_mono_scale {J : ℕ} {v w : {s : ℝ // 0 < s}} (hvw : (v : ℝ) ≤ (w : ℝ))
    {B : Set X₀} {f : X₀ → Y₀} {R : ℝ}
    (h : WeightedJetBound J w B f R) :
    WeightedJetBound J v B f R := by
  refine ⟨h.1, fun k hk z hz => ?_⟩
  have hpow : (v : ℝ) ^ k ≤ (w : ℝ) ^ k := pow_le_pow_left₀ v.property.le hvw k
  exact (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans (h.2 k hk z hz)

theorem weightedJetBound_mono_bound {J : ℕ} {v : {s : ℝ // 0 < s}} {B : Set X₀}
    {f : X₀ → Y₀} {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂)
    (h : WeightedJetBound J v B f R₁) :
    WeightedJetBound J v B f R₂ :=
  ⟨h.1.trans hR, fun k hk z hz => (h.2 k hk z hz).trans hR⟩

/-- Downscale a weighted jet bound for `(w : ℝ) ^ j • f` from scale `w` to any smaller positive
scale `v ≤ w`, preserving the exact same constant `R` because `(v / w) ^ j ≤ 1`. -/
theorem weightedJetBound_pow_downscale {J j : ℕ} {O : Set X₀} (hO : IsOpen O)
    {f : X₀ → Y₀} (hf : ContDiffOn ℝ ∞ f O) {v w : {s : ℝ // 0 < s}} (hvw : (v : ℝ) ≤ (w : ℝ))
    {R : ℝ} (h : WeightedJetBound J w O (fun z => (w : ℝ) ^ j • f z) R) :
    WeightedJetBound J v O (fun z => (v : ℝ) ^ j • f z) R := by
  have hAtV : WeightedJetBound J v O (fun z => (w : ℝ) ^ j • f z) R :=
    weightedJetBound_mono_scale hvw h
  have hSmoothScaled : ContDiffOn ℝ ∞ (fun z => (w : ℝ) ^ j • f z) O := hf.const_smul _
  let q : ℝ := ((v : ℝ) / (w : ℝ)) ^ j
  have hqPos : 0 ≤ q := pow_nonneg (div_nonneg v.property.le w.property.le) j
  have hqLeOne : q ≤ 1 :=
    pow_le_one₀ (div_nonneg v.property.le w.property.le) ((div_le_one w.property).mpr hvw)
  have hScaled := weighted_jet_fixed_scalar (fun z => (w : ℝ) ^ j • f z) hO hSmoothScaled
    Subset.rfl v J hAtV q
  have hEq : (fun z => q • ((w : ℝ) ^ j • f z)) = (fun z => (v : ℝ) ^ j • f z) := by
    funext z
    rw [smul_smul]
    congr 1
    dsimp only [q]
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero j w.property.ne')]
  rw [hEq] at hScaled
  refine weightedJetBound_mono_bound ?_ hScaled
  rw [abs_of_nonneg hqPos]
  exact mul_le_of_le_one_left h.1 hqLeOne

/-- Unscale a weighted jet bound for `(w : ℝ) ^ j • f` at scale `w` to a weighted jet bound for `f`
at any smaller positive scale `v ≤ w` with bound `|R| / v ^ j` (using `1 / w ^ j ≤ 1 / v ^ j`). -/
theorem weightedJetBound_unscale_to_smaller {J j : ℕ} {O : Set X₀} (hO : IsOpen O)
    {f : X₀ → Y₀} (hf : ContDiffOn ℝ ∞ f O) {v w : {s : ℝ // 0 < s}} (hvw : (v : ℝ) ≤ (w : ℝ))
    {R : ℝ} (h : WeightedJetBound J w O (fun z => (w : ℝ) ^ j • f z) R) :
    WeightedJetBound J v O f (|R| / (v : ℝ) ^ j) := by
  have hDown : WeightedJetBound J v O (fun z => (v : ℝ) ^ j • f z) R :=
    weightedJetBound_pow_downscale hO hf hvw h
  have hScaled := weighted_jet_fixed_scalar (fun z => (v : ℝ) ^ j • f z) hO (hf.const_smul _)
    Subset.rfl v J hDown ((v : ℝ) ^ j)⁻¹
  have hEq : (fun z => ((v : ℝ) ^ j)⁻¹ • ((v : ℝ) ^ j • f z)) = f := by
    funext z
    rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero j v.property.ne'), one_smul]
  rw [hEq] at hScaled
  refine weightedJetBound_mono_bound ?_ hScaled
  have hvjPos : 0 < (v : ℝ) ^ j := pow_pos v.property j
  rw [abs_of_pos (inv_pos.mpr hvjPos), inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (le_abs_self R) hvjPos.le

theorem fullMetricRowJetPrice_mono {S₁ N₁ : Type*}
    [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [NormedAddCommGroup N₁] [NormedSpace ℝ N₁]
    {metric : S₁ ≃L[ℝ] StrongDual ℝ S₁} {order : ℕ} {K₁ K₂ : ℝ} (hK : K₁ ≤ K₂)
    {F : S₁ →L[ℝ] N₁} (h : FullMetricRowJetPrice metric order K₁ F) :
    FullMetricRowJetPrice metric order K₂ F :=
  ⟨h.1, h.2.1, h.2.2.1.trans hK, fun k hk => (h.2.2.2 k hk).trans hK⟩

theorem jointCoefficientPrice_mono_order_scale {n h : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
    {N : NormalMeanChart S h F e σ} {center : E n} {Hh : Type*}
    {laws : Hh → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : Hh → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)}
    (P : MaterialHaarRoom laws bodies N center)
    {J₁ J₂ : ℕ} (hJ : J₁ ≤ J₂) {v w : {s : ℝ // 0 < s}} (hvw : (v : ℝ) ≤ (w : ℝ))
    {Z : Set (E n)} {fee : ℝ} (hP : P.JointCoefficientPrice J₂ w Z fee) :
    P.JointCoefficientPrice J₁ v Z fee := by
  intro a size field same ix
  exact weightedJetBound_mono_scale hvw (weightedJetBound_le_order hJ (hP a size field same ix))

/-- Exact order inequalities for `PaidMaterialGrades.fixedFlight n`: the fixed-flight jet order
`J` simultaneously accommodates the angular-moment observer bound `observer + p + 5 ≤ J`, the
triangular mean order `(observer + 2) + 1 ≤ J - j` for all `j ≤ p`, and `p ≤ J`. -/
theorem fixedFlight_grade_inequalities (n stage m : ℕ) :
    let depth := nativeGridFeedbackDepth n stage
    let p := depth - 520
    let observer := quarticFeedbackBase m depth (0 : Fin 2).castSucc
    let J := quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade stage m) depth
      (0 : Fin 2).castSucc + 3
    observer + p + 5 ≤ J ∧
      (∀ j ≤ p, (observer + 2) + 1 ≤ J - j) ∧
      (observer + 2) + 1 ≤ J ∧
      p ≤ J := by
  intro depth p observer J
  have hobs : observer = m + 2 * (depth + 1) := by
    simp [observer, quarticFeedbackBase]
  have hJ : J = (m + p + 3) + 2 * (depth + 1) + 3 := by
    simp [J, p, depth, PaidMaterialGrades.fixedFlight, quarticFeedbackBase]
  refine ⟨by omega, fun j hj => by omega, by omega, by omega⟩

/-- Loss invariance of the Stage-0 calibrated Gaussian seed costs under padding `(costs.mean 1).loss`
to any prescribed `M₁ : ℝ≥0` (such as `Neon2TwoTierUnifiedBudget.twoTierPadLoss`). -/
theorem calibrated_twoTier_seedCosts_losses {n : ℕ} {M L : Type*} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    {Test : Type*} [Fintype Test]
    (atlas : BufferedScalarAtlas L n M) (geometry : MixedPriceGeometry atlas)
    (stage m multiplicity nodes meanGrade : ℕ)
    (dimension : Test → ℕ) (exponent : Test → {s : ℝ // 0 < s})
    (meanSource meanPosition meanVelocity mass intensity shape frequency : ℝ≥0)
    (costs : NativeGridSeedCosts) :
    let purchased := originalFirstMeanSeedCosts costs meanGrade meanSource meanPosition meanVelocity
    let raw := calibratedSpatialMomentGaussianSeedCosts purchased atlas geometry stage m
      multiplicity nodes dimension exponent mass intensity shape frequency
    raw.primaryCount.loss = (n : ℝ≥0) * 2 + finiteSpectralCalibration n dimension exponent ∧
      raw.primary.loss = ((n : ℝ≥0) * 2 + finiteSpectralCalibration n dimension exponent) +
        quarticFeedbackOrder m (nativeGridFeedbackDepth n stage) ∧
      (∀ i, (raw.mean i).loss = (costs.mean i).loss) ∧
      raw.meanError = costs.meanError := by
  intro purchased raw
  have h1 := calibratedSpatialMomentGaussianSeedCosts_losses purchased atlas geometry stage m
    multiplicity nodes dimension exponent mass intensity shape frequency
  have h2 := originalFirstMeanSeedCosts_paid costs meanGrade meanSource meanPosition meanVelocity
  refine ⟨h1.1, h1.2.1, fun i => (h1.2.2 i).trans (h2.2.2.2.2.2.2.1 i), ?_⟩
  exact h2.2.2.2.2.2.2.2

end WeightedJetHelpers

/-! ## Section 2: Room Moment Strata & Unconditional Stage-0 Calibrated Closure -/

section Stage0Closure

/-- Extract per-room angular arities, `arity + 1` layouts, `RadialMomentStrata`, and velocity
bounds uniformly across all rooms `i : ↥E₀.labels` from `OriginalRadialRoomTrace` and `hstrata`. -/
theorem exists_radial_moment_strata_for_rooms {n : ℕ} {M : Type u}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, E n) M]
    {«ι» : Type v} [Fintype «ι»] [DecidableEq «ι»]
    {atlas : BufferedScalarAtlas «ι» n M} {g : Reference.Draft.Metric n M}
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
      (atlas := atlas) (g := g) (spray := live) (q := q) (fields := fields)
      j₀ basis₀ chart met eb
      (fun _ _ k => (volume : Measure (SignedPencils.P04.NativeMarkSource 96 k)))
      (fun _ _ k => SignedPencils.P04.nativeSamplingUnitBall k) radius)
    {δ₁ : ℝ} {hδ : 0 < δ₁} {hsmall : δ₁ ≤ radius}
    (bank : book.Anchors δ₁ hδ hsmall)
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {own : M → «ι»} {a : ℝ}
    {R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n)
      (Hh := nominalUnitChartCore basis₀ «D» rawF z mM ρ sf θ d ds ε (1 : ℝ) C code weight
        (fun _ _ => 1) B' q (fun h x => (fields.2.1 h x).2) (chart (own xm)) j₀ g
        (originalCutoffBody atlas chart (own xm)))
      site (own xm) j₀ met
      (nativeRadialLaws (fun _ k => (volume : Measure (SignedPencils.P04.NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k => SignedPencils.P04.nativeSamplingUnitBall k)) a xm}
    (E₀ : ReachedGaussianPartition
      (H := fun idx => nominalUnitChartCore basis₀ «D» rawF z mM ρ sf θ d ds ε (1 : ℝ) C code weight
        (fun _ _ => 1) B' q (fun h x => (fields.2.1 h x).2) (chart idx) j₀ g
        (originalCutoffBody atlas chart idx))
      (owner := own)
      (law := constRadialLaw (fun idx => nominalUnitChartCore basis₀ «D» rawF z mM ρ sf θ d ds ε (1 : ℝ) C code weight
        (fun _ _ => 1) B' q (fun h x => (fields.2.1 h x).2) (chart idx) j₀ g
        (originalCutoffBody atlas chart idx)))
      (body := constRadialBody (fun idx => nominalUnitChartCore basis₀ «D» rawF z mM ρ sf θ d ds ε (1 : ℝ) C code weight
        (fun _ _ => 1) B' q (fun h x => (fields.2.1 h x).2) (chart idx) j₀ g
        (originalCutoffBody atlas chart idx))) R)
    (degree slots : ℕ) (reserve velocity : ℝ)
    (hCount : ∀ xm : M, (R xm).packet.count ≤ ∑ o : «ι», Fintype.card (bank.Label o true))
    (hTrace : ∀ xm : M, OriginalRadialRoomTrace (δ₁ := δ₁) bank (R xm) true)
    (hStrata : ∀ c ≤ ∑ o : «ι», Fintype.card (bank.Label o true),
      ∀ arity : Fin c → ℕ, (∀ j, arity j ≤ bank.momentArityBound) →
        RadialMomentStrata arity degree slots reserve ∧
        Real.sqrt ((radialMomentHaar arity).real Set.univ) * Real.sqrt slots ≤ velocity) :
    ∃ (arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ),
      (∀ i, (R i.val).packet.arity = fun j => arity i j + 1) ∧
      (∀ i, RadialMomentStrata (arity i) degree slots reserve) ∧
      (∀ i, Real.sqrt ((radialMomentHaar (arity i)).real Set.univ) * Real.sqrt slots ≤ velocity) := by
  classical
  have each (i : ↥E₀.labels) :=
    (hTrace i.val).to_unregistered.moment_strata degree slots reserve velocity
      (hCount i.val) hStrata
  choose arity hlay hst hvel using each
  exact ⟨arity, hlay, hst, hvel⟩

/-- **Unconditional Stage-0 Calibrated Gaussian Primary, Mean & Receiver Bridge**.

Consumes the exact reached-state normal rooms, partition bumps, Haar trace, row prices,
Gaussian bounds, density jets, intensity floor, and `RadialPrimaryBudget` delivered
unconditionally by `Neon2UnconditionalGaussianEntrance`, together with ANY externally chosen
Joint-LLL radial moment packets `packets` and arbitrary right-register `(other, later)` on
`Sum.inr`, and produces the complete Stage-0 primary weight `U` (strictly `Sum.inl`),
installed phases/waves, buffered cover `cover`, `MaterialGridMeanData` at slot `0`, and
all three receiver `observedVelocityWindow` certificates on the EXACT SAME `par`! -/
theorem stage0_calibrated_primary_and_mean_of_radial_rooms {n : ℕ} {M : Type u}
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
        (1 / 2 : ℝ) ≤ ∑ k : Fin (p + 1), (Real.sqrt site.δ) ^ k.val *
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
    (step : {t : ℝ // 0 < t})
    (hstep : (step : ℝ) = Real.sqrt site.δ * site.amplitude ^ par.β)
    (packets : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      RadialFixedMomentPacket (arity i) (degrees stage) slots)
    (other : (ℕ ⊕ ℕ) → M → ℝ) (later : (ℕ ⊕ ℕ) → ℝ) :
    let depth := nativeGridFeedbackDepth n stage
    let p := depth - 520
    let m := blockGrade stage
    let geometry : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let d : {t : ℝ // 0 < t} := ⟨Real.sqrt site.δ, Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let band : site.exponent = blockExponent stage ∨ site.exponent = blockExponent stage + 2 * par.β :=
      Or.inr hsiteExp
    let atoms := fun i l => E₀.radialSiteMomentAtoms R order i (arity i) (layout i) (packets i l)
    let prim := fun i => E₀.chargedGridPrimary R order p scalar par band i d step
    let U : MixedPhysicalWeight (ℕ ⊕ ℕ) n M :=
      ⟨originalSiteLatticeWeight atoms prim (fun _ => (d : ℝ) ^ 2), sampledPrimaryLabel⟩
    let wave := chargedWaveRegister U.weight.count d later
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
      ∃ (src : Fin U.weight.count → FixedGaussianMaterial site),
        let phase := chargedPhaseRegister src other
        let installed := site.withMaterialPhases phase wave
        ∃ (cover : MixedPrimaryCover installed U),
          cover.countRate = raw.primaryCount.coefficient ∧
          cover.loss = ((n : ℝ≥0) * 2) * ⟨par.β, par.beta_pos.le⟩ ∧
          (cover.loss : ℝ) ≤ (raw.primaryCount.loss : ℝ) * (par.β + par.η) ∧
          E₀.ChargedBufferedLayout R cover src
            (E₀.chargedGridPhaseData R order step d atoms)
            (E₀.chargedGridRoom R order step atoms) ∧
          Nonempty (MaterialGridMeanData (q := codim₁) j₀ dual normal site phase wave
            stage m rates raw U U U (0 : Fin 2).castSucc) ∧
          ∀ j : Fin 3, ∀ y : ℝ, (y = blockExponent stage ∨ y = blockExponent stage + 2 * par.β) →
            ∀ o : «ι», ∀ z ∈ site.obs o,
              let v : {t : ℝ // 0 < t} :=
                ⟨Real.sqrt (site.amplitude ^ y), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
              installed.observedVelocityWindow U o (quarticFeedbackSourceOrder m depth j) v
                (bookOut.2 0) (par.β + par.η) 0 z := by
  classical
  subst par
  intro depth p m geometry d band atoms prim U wave
  let fixed := pricedGridParameters (κ := ℕ ⊕ ℕ) (q := codim₁) j₀ dual normal site.atlas geometry stage m rates
    (calibratedSpatialMomentGaussianSeedCosts costs site.atlas geometry stage m 1 1 dimension exponent 1 1 1 1)
  let observer : ℕ → ℕ := fun k =>
    quarticFeedbackBase (blockGrade k) (nativeGridFeedbackDepth n k) (0 : Fin 2).castSucc
  let grade := observer stage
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
  let v : {s : ℝ // 0 < s} :=
    ⟨Real.sqrt (site.amplitude ^ blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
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
  have hvLeW : (v : ℝ) ≤ (w : ℝ) := (hPrimaryBudget.2 (blockExponent stage) (Or.inl rfl)).2
  have hvOne : (v : ℝ) ≤ 1 := hvLeW.trans hwOne
  have hwLe2t : (w : ℝ) ≤ 2 * t := by
    have htPos' : 0 < t := by
      have h0 : 0 < t / 128 := htPos
      linarith
    change t / 128 ≤ 2 * t
    linarith
  have hvLe2t : (v : ℝ) ≤ 2 * t := hvLeW.trans hwLe2t
  -- 1. Build the exact two-component QuarticComponentJet estimates via `primary_return_on_registered_atoms`.
  have hComponents :=
    hangInv.primary_return_on_registered_atoms (bank := bank) fixed site.positive (R := R) E₀
      order p J slots hShape scalar quote.λ valueFee bank.productMassFee hλPos epsAt fees
      hCount (fun xm => (hTrace xm).to_unregistered)
      (fun xm => ⟨(hRoomsAt xm).1, (hRoomsAt xm).2.1, (hRoomsAt xm).2.2.1.1, (hRoomsAt xm).2.2.1.2⟩)
      w hBumps site.smallScale hwOne (fun k hk i a => (hJets k hk i).2 a)
      site.exponent band (hAdmits site.exponent band) hFloor
      (hPrimaryBudget.2 site.exponent band).2 step hstep arity layout packets
      hPrimaryBudget.1 jointFee (fun i Z hZ => (hRoomsAt i.val).2.2.2 Z hZ)
      hMassOne site.small rfl hcharts hcover (hPrimaryBudget.2 site.exponent band).1
  -- 2. Prepare row, frame, inverse, target, localPrimary, and geometry fees at scale `v ≤ w`.
  let invFee : ℝ := max 0 inverseCost
  have hInvNN : 0 ≤ invFee := le_max_left 0 inverseCost
  let A_amp : ℝ := materialNativeAmplitudePrice site.atlas geometry (Jₘ + 2)
  let targetFee : Fin (p + 1) → ℝ := fun j => (fees j.val).1
  let primaryFee : Fin (p + 1) → ℝ := fun j =>
    (1 + bank.productMassFee * |(fees j.val).2|) *
      nativeMaterialCoefficientPrice n sheets (Jₘ + 1) 0 A_amp
        bank.productMassFee jointFee quote.λ valueFee hλPos
  let meanFee : Fin (p + 1) → ℝ := fun j =>
    max 0 (originalMeanGeometryFee (h := criticalDim n - n) j₀ Jₘ rowCost 2 invFee *
      ((2 : ℝ) ^ (Jₘ + 1) * (2 ^ (Jₘ + 1) * A_amp * A_amp) * targetFee j +
        ‖integerFeedbackStressRead j₀‖ * primaryFee j))
  have hMeanFeeNN : ∀ j, 0 ≤ meanFee j := fun j => le_max_left _ _
  -- 3. Invoke `charged_grid_first_mean_and_receivers_calibrated`.
  obtain ⟨hActEq, hSelect⟩ :=
    E₀.charged_grid_first_mean_and_receivers_calibrated (codim₁ := codim₁) R dual normal
      stage m order p J sheets slots (J + 513) scalar rates costs dimension exponent
      meanPosition meanVelocity quote.λ valueFee hλPos massNN massNN fees w hBumps site.smallScale
      (fun i => hCount i.val) (fun i => (hRoomsAt i.val).1) (fun i => (hRoomsAt i.val).2.1)
      (fun i => (hRoomsAt i.val).2.2.1.1) (fun i a => (hRoomsAt i.val).2.2.1.2)
      rowCost 2 invFee (2 * epsAt) epsAt hInvNN targetFee primaryFee meanFee hMeanFeeNN
      (fun i a j hj => (hJets j (hj.trans hpLeJ) i).2 a)
  -- 4. Discharge all hypotheses of `hSelect`.
  have hRows : ∀ i : ↥E₀.labels,
      WeightedJetBound (Jₘ + 1) v (E₀.equation R i).domain (E₀.equation R i).row rowCost := by
    intro i
    have hR := ((hRowBounds i.val).2 v hvLe2t (E₀.equation R i).domain (R i.val).subset).1
    exact weightedJetBound_le_order hJmLeJ hR
  have hFrames : ∀ i : ↥E₀.labels,
      WeightedJetBound (Jₘ + 1) v (E₀.equation R i).domain (E₀.equation R i).frame 2 := by
    intro i
    have hF := ((hRowBounds i.val).2 v hvLe2t (E₀.equation R i).domain (R i.val).subset).2.2
    exact weightedJetBound_le_order hJmLeJ hF
  have hInverses : ∀ i : ↥E₀.labels, ∀ z ∈ (E₀.equation R i).domain,
      FullMetricRowJetPrice ((E₀.equation R i).metric z) (J + 513) invFee ((E₀.equation R i).row z) := by
    intro i z hz
    change FullMetricRowJetPrice ((R i.val).normal.metric z) (J + 513) invFee ((R i.val).normal.row z)
    rw [(R i.val).metric_eq]
    exact fullMetricRowJetPrice_mono (le_max_right 0 inverseCost)
      ((hRowBounds i.val).1 z ((R i.val).subset hz))
  have hTargets : ∀ (j : Fin (p + 1)) (i : ↥E₀.labels),
      WeightedJetBound (Jₘ + 1) v (E₀.equation R i).domain
        (fun z => (v : ℝ) ^ j.val • (E₀.sharedTargets R order scalar j.val).chartRead i z) (targetFee j) := by
    intro j i
    have hjLeP : j.val ≤ p := Nat.lt_succ_iff.mp j.isLt
    have hOrig := (hJets j.val (hjLeP.trans hpLeJ) i).1
    have hCut : WeightedJetBound (Jₘ + 1) w (E₀.equation R i).domain
        (fun z => (w : ℝ) ^ j.val • (E₀.sharedTargets R order scalar j.val).chartRead i z) (fees j.val).1 :=
      weightedJetBound_le_order (hJmSub j.val hjLeP) hOrig
    exact weightedJetBound_pow_downscale (E₀.equation R i).openDomain
      ((E₀.sharedTargets R order scalar j.val).smooth i).contDiffOn hvLeW hCut
  have hPrimaries := fun (j : Fin (p + 1)) (i : ↥E₀.labels) => by
    have hjLeP : j.val ≤ p := Nat.lt_succ_iff.mp j.isLt
    have hDens : ∀ a, WeightedJetBound (Jₘ + 1 + 0) v (E₀.equation R i).domain
        ((E₀.sharedTargets R order scalar j.val).densityRead R E₀ order j.val scalar i a)
        (|(fees j.val).2| / (v : ℝ) ^ j.val) := by
      intro a
      have hOrig := (hJets j.val (hjLeP.trans hpLeJ) i).2 a
      have hCut : WeightedJetBound (Jₘ + 1) w (E₀.equation R i).domain
          (fun z => (w : ℝ) ^ j.val •
            (E₀.sharedTargets R order scalar j.val).densityRead R E₀ order j.val scalar i a z)
          (fees j.val).2 :=
        weightedJetBound_le_order (hJmSub j.val hjLeP) hOrig
      exact weightedJetBound_unscale_to_smaller (E₀.equation R i).openDomain
        (((E₀.sharedTargets R order scalar j.val).densityRead_spec R E₀ order j.val scalar i a).1).contDiffOn
        hvLeW hCut
    have hJointV : ∀ Z ⊆ (R i.val).packet.window,
        (R i.val).packet.JointCoefficientPrice (Jₘ + 1 + 0) v Z jointFee := fun Z hZ =>
      jointCoefficientPrice_mono_order_scale (R i.val).packet hJmLeJ hvLeW
        ((hRoomsAt i.val).2.2.2 Z hZ)
    exact (E₀.sharedTargets R order scalar j.val).normalized_native_tensor R E₀ order j.val 0 scalar i
      sheets (hCount i.val) (hRoomsAt i.val).1 quote.λ valueFee hλPos (hRoomsAt i.val).2.1
      (Jₘ + 1) w v hvLeW hvOne hBumps site.smallScale bank.productMassFee |(fees j.val).2| jointFee
      hMassOne (abs_nonneg _) (hRoomsAt i.val).2.2.1.1 (hRoomsAt i.val).2.2.1.2 hDens hJointV
  have hCharge :
      ∀ (j : Fin (p + 1)) (i : ↥E₀.labels),
        originalMeanGeometryFee (h := criticalDim n - n) (E₀.equation R i).stress Jₘ rowCost 2 invFee *
          ((2 : ℝ) ^ (Jₘ + 1) * (2 ^ (Jₘ + 1) * A_amp * A_amp) * targetFee j +
            ‖integerFeedbackStressRead (E₀.equation R i).stress‖ * primaryFee j) ≤ meanFee j := by
    intro j i
    have hStress : (E₀.equation R i).stress = j₀ := (R i.val).tensor_eq
    rw [hStress]
    exact le_max_right 0 _
  have hObs : ∀ o : «ι», site.obs o ⊆ CenteredGaussianMenu.sourceInterior site o :=
    observed_inside_physical_source site chart hcharts hcover
  have hJetPair :
      ∀ o : «ι»,
        let ob := site.chart o
        let physical := fun z => ∑ i : ↥E₀.labels,
          chartTensorField ob (E₀.integratedRoomTensor R order p scalar fixed band i d).val z
        let sampled := fun z => ∑ i : ↥E₀.labels, ∑ l, (atoms i l).diagonal (prim i l) ob z
        let leading := chartTensorField ob site.demand.val - chartTensorField ob
          (linearStrain (I := 𝓘(ℝ, E n)) site.σ site.reference (E₀.triangleMean R order p scalar d).field)
        ∀ z ∈ site.obs o, z ∈ CenteredGaussianMenu.sourceInterior site o →
          ∀ k ≤ grade, ∀ u vVec : E n,
            Nonempty (QuarticComponentJet (fun y => (physical y - sampled y) u vVec) z k site.δ
              ((2 * epsAt * site.amplitude ^ (9 / 8 : ℝ)) * (‖u‖ * ‖vVec‖))) ∧
            Nonempty (QuarticComponentJet (fun y => (leading y - physical y) u vVec) z k site.δ
              ((epsAt * site.amplitude ^ (9 / 8 : ℝ)) * (‖u‖ * ‖vVec‖))) := by
    intro o ob physical sampled leading z hz _ k hk u vVec
    exact hComponents o z hz k hk u vVec
  have hAtomCount : ∀ i l, (atoms i l).count ≤ slots := fun _ _ => le_rfl
  obtain ⟨src, cover, hCntEq, hLossEq, hLossLe, hLayout, hMean, hVel⟩ :=
    hSelect hsiteExp hvLeW (hAdmits site.exponent band) hmean0Loss (by linarith only [hmeanErr])
      hObs hRows hFrames hInverses hTargets hPrimaries hCharge step hstep atoms hAtomCount
      hJetPair other later
  -- 5. Package the calibrated `raw` along with its exact loss invariants.
  let H₀ := quarticFeedbackOrder m depth
  let massR : ℝ≥0 := ⟨Real.sqrt massNN, Real.sqrt_nonneg _⟩
  let intensityR : ℝ≥0 :=
    ⟨Real.sqrt ((massNN : ℝ) * physicalDensityPolynomialFee p 0 fees), Real.sqrt_nonneg _⟩
  let tariffR : ℝ := (2 : ℝ) ^ (H₀ + 1) * materialNativeAmplitudePrice site.atlas geometry (H₀ + 1) *
    ((groundParameterMenu n quote.λ valueFee hλPos).positionPrice (H₀ + 1) : ℝ)
  let meanSourceR : ℝ≥0 := ((physicalMaterialOverlap (n := n) M «ι» : ℝ) *
    (returnedVelocityChartPrice (site.atlas.returnedVelocityTransition geometry.window geometry.closed
      geometry.inside (grade + 2)) (grade + 2) : ℝ) * (∑ j : Fin (p + 1), meanFee j)).toNNReal
  let purchased := originalFirstMeanSeedCosts costs grade meanSourceR meanPosition meanVelocity
  let raw := calibratedSpatialMomentGaussianSeedCosts purchased site.atlas geometry stage m
    (physicalMaterialOverlap (n := n) M «ι» * sheets) slots dimension exponent
    massR intensityR tariffR.toNNReal valueFee.toNNReal
  have hLosses := calibrated_twoTier_seedCosts_losses site.atlas geometry stage m
    (physicalMaterialOverlap (n := n) M «ι» * sheets) slots grade dimension exponent
    meanSourceR meanPosition meanVelocity massR intensityR tariffR.toNNReal valueFee.toNNReal costs
  exact ⟨raw, hActEq, hLosses.1, hLosses.2.1, hLosses.2.2.1, hLosses.2.2.2,
    src, cover, hCntEq, hLossEq, hLossLe, hLayout, hMean, hVel⟩

end Stage0Closure


end CriticalEmbedding.Feedback.Neon2Stage0GaussianBridge
