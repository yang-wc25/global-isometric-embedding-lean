import CriticalEmbedding.Feedback.Neon2Band0Stage0Closure
import CriticalEmbedding.Convergence.PhysicalNormalMeanJets

/-!
# Arbitrary-Order `N_Y` Stage-0 Band-0 Mean Jets (`Neon2MainStage0MeanHi`)

Ultra-lightweight zero-`Coefficients/` connector discharging the high-order Stage-0 mean-jet
hypothesis `hMean0_hi` of
`Neon2AttenuatedDrivenClosure.physicalQuarticPacketSolve_of_twoBand_attenuated_driven`:

```lean
∀ a z, z ∈ site.obs a → ∃ mf : ℝ, meanRate₀_hi.Pays site.amplitude site.δ τ 1 mf ∧
  ∀ k ≤ N_Y, (coarse : ℝ) ^ k *
    ‖iteratedFDeriv ℝ (k + 1) ((finiteNormalMean Finset.univ mean₀.summands).field ∘
      ((live_L.chart a).symm : X → M)) z‖ ≤ mf
```

with `meanRate₀_hi := ⟨B_mean_hi, 0⟩` (`meanRate₀_hi.loss = 0`), directly from the SAME Band-0
room-level `triangleFields` (`means a = materialScaledMean (d₀ ^ j.val) (E₀.triangleFields ...)`)
using `RealizedNormalMean.placed_native_velocity`, `placedNormalMean_observed`,
`placedNormalMean_zero_off`, and `normalMean_source_prices_pay` at ANY order `N_Y : ℕ`!
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option profiler true
set_option profiler.threshold 500

open Set Function Metric Manifold IsManifold Bundle Filter GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal

namespace CriticalEmbedding.Feedback.Neon2MainStage0MeanHi

open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Feedback.Neon2Band0Stage0Closure

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

section HighOrderMeanJets

universe uM uL

variable {n h_dim : ℕ} {M : Type uM} {L : Type uL}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [Fintype L] [DecidableEq L]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "X" => E n
local notation "Y" => E (criticalDim n)

private lemma iteratedFDeriv_finiteNormalMean_norm_le {count : ℕ}
    (means : Fin count → QuarticMeanField n M) (e : OpenPartialHomeomorph M X)
    (z : X) (hz : z ∈ e.target) (m : ℕ) :
    ‖iteratedFDeriv ℝ m ((finiteNormalMean Finset.univ means).field ∘ (e.symm : X → M)) z‖ ≤
      ∑ u : Fin count, ‖iteratedFDeriv ℝ m ((means u).field ∘ (e.symm : X → M)) z‖ := by
  have hFun : (finiteNormalMean Finset.univ means).field ∘ (e.symm : X → M) =
      ∑ u : Fin count, ((means u).field ∘ (e.symm : X → M)) := by
    funext x
    change (∑ u : Fin count, (means u).field (e.symm x)) = _
    simp [Finset.sum_apply]
  rw [hFun]
  have hReg (u : Fin count) : ContDiffAt ℝ m ((means u).field ∘ (e.symm : X → M)) z := by
    have hSmooth : ContMDiffAt 𝓘(ℝ, X) 𝓘(ℝ, Y) ∞ (means u).field (e.symm z) := (means u).smooth.contMDiffAt
    have hChart : ContMDiffAt 𝓘(ℝ, X) 𝓘(ℝ, X) ∞ (e.symm : X → M) z :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, X)) e) hz
    exact ((hSmooth.comp z hChart).contDiffAt).of_le (by simp)
  rw [iteratedFDeriv_sum (fun u _ => hReg u)]
  exact norm_sum_le Finset.univ _

/-- **Arbitrary-Order `N_Y` High-Order Band-0 Stage-0 Mean Jet Theorem**:
Given arbitrary-order `N_Y + 1` row/frame/inverse/target/density/Gaussian bounds on the SAME
Band-0 rooms `(R, E₀)` (delivered by `Neon2TwoBandRootEntrance` at `J₂ stage ≥ N_Y + p + 1`),
proves the EXACT zero-loss `meanRate₀_hi.Pays site.amplitude site.δ τ 1 mf` + `∀ k ≤ N_Y`
derivative bound on `finiteNormalMean Finset.univ means` consumed by
`Neon2AttenuatedDrivenClosure.physicalQuarticPacketSolve_of_twoBand_attenuated_driven`! -/
theorem stage0_triangle_mean_hi_jets
    {site : MixedPhysicalSite Reg L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {Hh : Type*}
    {laws : Hh → ∀ k, MeasureTheory.Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : Hh → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {r : ℝ}
    {R : ∀ xm : M, OriginalSpatialSiteRoom (h := h_dim) site (owner xm) tensor metric laws bodies r xm}
    (E₀ : ReachedGaussianPartition R)
    (phase : Reg → M → ℝ) (wavelength : Reg → ℝ)
    (stage order p ν sheets N_Y : ℕ) (C : ℝ) (τ : ℝ) (β_par : ℝ) (hβPos : 0 < β_par)
    (hExp : site.exponent = blockExponent stage + 2 * β_par)
    (w : Pos) (bumps : E₀.PhysicalBumps R w) (siteSmall : (site.scale : ℝ) ≤ 1)
    (counted : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ sheets)
    (cut : ∀ i : ↥E₀.labels, (R i.val).ground.cut = physicalGroundCutoff n)
    (rate value mass joint : ℝ) (positive : 0 < rate) (mpos : 1 ≤ mass)
    (early : ∀ i : ↥E₀.labels, (R i.val).packet.PolynomialGaussianBounds r rate value)
    (lawMass : ∀ i : ↥E₀.labels, (E₀.gaussian R order i).law₀.real Set.univ ≤ mass)
    (sheetMass : ∀ (i : ↥E₀.labels) a, ((R i.val).packet.density a : ℝ) ≤ mass)
    (rowFee frameFee inverseFee : ℝ) (inverseNonnegative : 0 ≤ inverseFee)
    (targetFee densityFee fee : Fin (p + 1) → ℝ)
    (densityNN : ∀ j, 0 ≤ densityFee j) (nonnegative : ∀ j, 0 ≤ fee j)
    (d₀ : ℝ) (hd₀ : 0 ≤ d₀) (B_mean_hi : ℝ≥0) :
    let v : Pos := ⟨Real.sqrt (site.amplitude ^ blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let I₁ := Fin (p + 1) × ↥E₀.labels
    let enum : Fin (Fintype.card I₁) ≃ I₁ := (Fintype.equivFin I₁).symm
    let means := fun a : Fin (Fintype.card I₁) =>
      materialScaledMean (d₀ ^ (enum a).1.val) (E₀.triangleFields R order p C (enum a).1 (enum a).2)
    let meanRate₀_hi : ForcingSeedRate := ⟨B_mean_hi, 0⟩
    (v : ℝ) ≤ (w : ℝ) → (v : ℝ) ≤ 1 → d₀ ≤ (v : ℝ) → site.δ ≤ 1 →
    (∀ i : ↥E₀.labels, WeightedJetBound (N_Y + 1) v (E₀.equation R i).domain (E₀.equation R i).row rowFee) →
    (∀ i : ↥E₀.labels, WeightedJetBound (N_Y + 1) v (E₀.equation R i).domain (E₀.equation R i).frame frameFee) →
    (∀ i : ↥E₀.labels, ∀ z ∈ (E₀.equation R i).domain,
      FullMetricRowJetPrice ((E₀.equation R i).metric z) ν inverseFee ((E₀.equation R i).row z)) →
    (∀ (j : Fin (p + 1)) (i : ↥E₀.labels), WeightedJetBound (N_Y + 1) v (E₀.equation R i).domain
      (fun z => (v : ℝ) ^ j.val • (E₀.sharedTargets R order C j.val).chartRead i z) (targetFee j)) →
    (∀ (j : Fin (p + 1)) (i : ↥E₀.labels) a, WeightedJetBound (N_Y + 1) v (E₀.equation R i).domain
      ((E₀.sharedTargets R order C j.val).densityRead R E₀ order j.val C i a)
      (densityFee j / (v : ℝ) ^ j.val)) →
    (∀ i : ↥E₀.labels, ∀ K ⊆ (R i.val).packet.window,
      (R i.val).packet.JointCoefficientPrice (N_Y + 1) v K joint) →
    (let A := materialNativeAmplitudePrice site.atlas ⟨site.window, site.closed, site.inside⟩ (N_Y + 2)
      let primaryFee := fun j : Fin (p + 1) =>
        (1 + mass * densityFee j) *
          band0MaterialCoeffPrice n sheets (N_Y + 1) 0 A mass joint rate value positive
      ∀ (j : Fin (p + 1)) (i : ↥E₀.labels),
        originalMeanGeometryFee (h := h_dim) (E₀.equation R i).stress N_Y rowFee frameFee inverseFee *
          ((2 : ℝ) ^ (N_Y + 1) * (2 ^ (N_Y + 1) * A * A) * targetFee j +
            ‖integerFeedbackStressRead (E₀.equation R i).stress‖ * primaryFee j) ≤ fee j) →
    (physicalMaterialOverlap (n := n) M L : ℝ) * (normalMeanChartPrice site N_Y : ℝ) *
      (∑ j : Fin (p + 1), fee j) ≤ (B_mean_hi : ℝ) →
    let live := site.withMaterialPhases phase wavelength
    ∀ a z, z ∈ site.obs a → ∃ mf : ℝ, meanRate₀_hi.Pays site.amplitude site.δ τ 1 mf ∧
      ∀ k ≤ N_Y, (v : ℝ) ^ k *
        ‖iteratedFDeriv ℝ (k + 1) ((finiteNormalMean Finset.univ means).field ∘
          ((live.chart a).symm : X → M)) z‖ ≤ mf := by
  classical
  intro v I₁ enum means meanRate₀_hi within vOne fit small rows frames inverses targets densities
    gaussians charge bought live
  have made (j : Fin (p + 1)) (i : ↥E₀.labels) :
      ∃ D : NormalMeanChart S h_dim site.G (site.chart (owner i.val)) site.slope,
        ∃ cost : RealizedNormalMean.SourcePrices D N_Y v,
          (site.chart (owner i.val)).symm '' D.support = tsupport (E₀.amplitude R i) ∧
          (site.chart (owner i.val)).symm '' D.support ⊆ site.window (owner i.val) ∧
          tsupport (materialScaledMean (d₀ ^ j.val) (E₀.triangleFields R order p C j i)).field ⊆
            (site.chart (owner i.val)).symm '' D.support ∧
          (∀ z ∈ D.domain, ∀ b ∈ (D.row z).ker, D.forcing z b = 0) ∧
          (∀ z ∈ D.domain, (materialScaledMean (d₀ ^ j.val) (E₀.triangleFields R order p C j i)).field ∘
            ((site.chart (owner i.val)).symm : X → M) =ᶠ[𝓝 z] D.position) ∧
          cost.positionPrice D ≤ fee j := by
    let N := E₀.equation R i
    let e := site.chart (owner i.val)
    let T := E₀.sharedTargets R order C j.val
    let gain : ℝ := (v : ℝ) ^ j.val
    let A := materialNativeAmplitudePrice site.atlas ⟨site.window, site.closed, site.inside⟩ (N_Y + 2)
    let pFee : ℝ := (1 + mass * densityFee j) *
      band0MaterialCoeffPrice n sheets (N_Y + 1) 0 A mass joint rate value positive
    let B : ℝ := (2 : ℝ) ^ (N_Y + 1) * (2 ^ (N_Y + 1) * A * A) * targetFee j +
      ‖integerFeedbackStressRead N.stress‖ * pFee
    let a := materialChartPart e (E₀.amplitude R i)
    have ra : ContDiff ℝ ∞ a := ((E₀.amplitude_data R).2.2.1 i).1
    have hp : WeightedJetBound (N_Y + 1) v N.domain (fun z : X => (a z) ^ 2)
        ((2 : ℝ) ^ (N_Y + 1) * A * A) := by
      simpa [scaledMaskedMultiplier, maskedCutDerivativeCount, maskedMomentMultiplier, a, A] using
        E₀.selected_mask_prices R i w v bumps within siteSmall (0 : X) 0 (N_Y + 1) (0 : Fin 4)
    have mp : ForcingJet (N_Y + 1) v N.domain N.domain (fun z : X => (a z) ^ 2)
        ((2 : ℝ) ^ (N_Y + 1) * A * A) :=
      ⟨(ra.pow 2).contDiffOn, (ra.pow 2).contDiffOn.of_le (by simp), hp⟩
    have tc : ContDiffOn ℝ ∞ (fun z => gain • T.chartRead i z) N.domain :=
      ((T.smooth i).const_smul gain).contDiffOn
    have tj : ForcingJet (N_Y + 1) v N.domain N.domain (fun z => gain • T.chartRead i z) (targetFee j) :=
      ⟨tc, tc.of_le (by simp), targets j i⟩
    have nj : ForcingJet (N_Y + 1) v N.domain N.domain
        (fun z => gain • chartTensorField e (T.contribution R E₀ order j.val 0 C i).val z) pFee :=
      band0_contribution_forcing_jet T order j.val C i sheets (counted i) (cut i) rate value
        positive (early i) (N_Y + 1) w v within vOne bumps siteSmall mass (densityFee j) joint
        mpos (densityNN j) (lawMass i) (sheetMass i) (densities j i) (gaussians i)
    have force :
        ForcingJet (N_Y + 1) v N.domain N.domain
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
      T.scaled_room_normal_source R E₀ order j.val N_Y ν C gain (d₀ ^ j.val) (pow_pos v.property _)
        (pow_nonneg hd₀ _) i v (E₀.triangleFields R order p C j)
        (E₀.triangleFields_germs R order p C j) (E₀.triangleFields_support R order p C j i)
        rowFee frameFee inverseFee B inverseNonnegative (rows i) (frames i) (inverses i) force
    refine ⟨D, cost, body, window, support, kernel, germ, ?_⟩
    rw [price]
    change (d₀ ^ j.val / (v : ℝ) ^ j.val) * _ ≤ fee j
    rw [← div_pow]
    apply (mul_le_mul_of_nonneg_left (charge j i) (pow_nonneg (div_nonneg hd₀ v.property.le) _)).trans
    exact mul_le_of_le_one_left (nonnegative j)
      (pow_le_one₀ (div_nonneg hd₀ v.property.le) ((div_le_one v.property).mpr fit))
  choose D_at cost_at body_at win_at supp_at ker_at germ_at priced_at using made
  intro b z hz
  let tar : ℝ := normalMeanChartPrice live N_Y
  let bodyOf := fun u : Fin (Fintype.card I₁) =>
    (site.chart (owner (enum u).2.val)).symm '' (D_at (enum u).1 (enum u).2).support
  let x := (live.chart b).symm z
  let pOf := fun u : Fin (Fintype.card I₁) =>
    normalMeanOccupiedPrice (bodyOf u) x
      (tar * (cost_at (enum u).1 (enum u).2).positionPrice (D_at (enum u).1 (enum u).2))
  have table (u : Fin (Fintype.card I₁)) :=
    RealizedNormalMean.placed_native_velocity (D_at (enum u).1 (enum u).2)
      (cost_at (enum u).1 (enum u).2) (means u) (ker_at (enum u).1 (enum u).2) (germ_at (enum u).1 (enum u).2)
  have ppos (u : Fin (Fintype.card I₁)) : 0 ≤ pOf u := by
    have num : 0 ≤ (cost_at (enum u).1 (enum u).2).positionPrice (D_at (enum u).1 (enum u).2) := by
      have hp := (table u).budget.2.1
      have out := (le_div_iff₀ v.property).mp hp
      simpa only [zero_mul] using out
    by_cases hit : x ∈ bodyOf u
    · simp only [pOf, normalMeanOccupiedPrice, if_pos hit]
      exact mul_nonneg (normalMeanChartPrice live N_Y).2 num
    · simp only [pOf, normalMeanOccupiedPrice, if_neg hit, le_rfl]
  have hTarEq : (normalMeanChartPrice live N_Y : ℝ) = (normalMeanChartPrice site N_Y : ℝ) := rfl
  have hSumLe : ∑ u : Fin (Fintype.card I₁), pOf u ≤
      (B_mean_hi : ℝ) * site.amplitude ^ (-(meanRate₀_hi.loss : ℝ) * τ) *
        site.δ ^ ((1 - 3 * (1 : ℝ)) / 2) := by
    have sumPrice := band0_normal_source_overlap E₀ p w bumps
      (fun j i => tar * (cost_at j i).positionPrice (D_at j i)) (fun j => tar * fee j)
      (fun j => mul_nonneg (normalMeanChartPrice live N_Y).2 (nonnegative j))
      (fun j i => mul_le_mul_of_nonneg_left (priced_at j i) (normalMeanChartPrice live N_Y).2) x
    have hEq1 : ∑ u : Fin (Fintype.card I₁), pOf u ≤
        (physicalMaterialOverlap (n := n) M L : ℝ) * tar * (∑ j : Fin (p + 1), fee j) := by
      have hbody : ∀ u, bodyOf u = tsupport (E₀.amplitude R (enum u).2) := fun u => body_at (enum u).1 (enum u).2
      have hre : (∑ u : Fin (Fintype.card I₁), pOf u) =
          ∑ u : Fin (Fintype.card I₁), normalMeanOccupiedPrice (tsupport (E₀.amplitude R (enum u).2)) x
            (tar * (cost_at (enum u).1 (enum u).2).positionPrice (D_at (enum u).1 (enum u).2)) := by
        refine Finset.sum_congr rfl fun u _ => by rw [← hbody u]
      rw [hre]
      have hmul : (physicalMaterialOverlap (n := n) M L : ℝ) * (∑ j : Fin (p + 1), tar * fee j) =
          (physicalMaterialOverlap (n := n) M L : ℝ) * tar * (∑ j : Fin (p + 1), fee j) := by
        rw [← Finset.mul_sum]; ring
      exact sumPrice.trans_eq hmul
    apply hEq1.trans
    rw [hTarEq]
    apply bought.trans
    simp only [meanRate₀_hi, NNReal.coe_zero, neg_zero, zero_mul, Real.rpow_zero, mul_one,
      show (1 - 3 * (1 : ℝ)) / 2 = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos site.positive _)).mpr
      (mul_le_of_le_one_right B_mean_hi.2 small)
  have hd : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have wider : Real.sqrt site.δ ≤ (v : ℝ) := by
    apply Real.sqrt_le_sqrt
    apply Real.rpow_le_rpow_of_exponent_ge site.positive site.small
    change blockExponent stage ≤ site.exponent
    rw [hExp]; linarith only [hβPos]
  have hPays : meanRate₀_hi.Pays site.amplitude site.δ τ 1 (∑ u : Fin (Fintype.card I₁), pOf u / (v : ℝ)) :=
    normalMean_source_prices_pay meanRate₀_hi 1 site.positive hd v.property wider pOf ppos hSumLe
  have hzTgt : z ∈ (live.chart b).target :=
    nativeOuterCutoff_support_in_chart (live.atlas.supportCutoff b) (live.center b) live.scale hz
  refine ⟨∑ u : Fin (Fintype.card I₁), pOf u / (v : ℝ), hPays, ?_⟩
  intro k hk
  have hTri := iteratedFDeriv_finiteNormalMean_norm_le means (live.chart b) z hzTgt (k + 1)
  calc
    (v : ℝ) ^ k * ‖iteratedFDeriv ℝ (k + 1) ((finiteNormalMean Finset.univ means).field ∘
        ((live.chart b).symm : X → M)) z‖
        ≤ (v : ℝ) ^ k * ∑ u : Fin (Fintype.card I₁),
            ‖iteratedFDeriv ℝ (k + 1) ((means u).field ∘ ((live.chart b).symm : X → M)) z‖ :=
          mul_le_mul_of_nonneg_left hTri (pow_nonneg v.property.le k)
    _ = ∑ u : Fin (Fintype.card I₁),
          (v : ℝ) ^ k * ‖iteratedFDeriv ℝ (k + 1) ((means u).field ∘ ((live.chart b).symm : X → M)) z‖ :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ u : Fin (Fintype.card I₁), pOf u / (v : ℝ) := by
        refine Finset.sum_le_sum fun u _ => ?_
        by_cases hit : x ∈ bodyOf u
        · have jet := placedNormalMean_observed live (owner (enum u).2.val)
            (D_at (enum u).1 (enum u).2) (means u) vOne (win_at (enum u).1 (enum u).2)
            (supp_at (enum u).1 (enum u).2) (table u) b z hz k hk
          exact jet.trans_eq (by simp only [pOf, normalMeanOccupiedPrice, if_pos hit, tar]; ring)
        · have off : (live.chart b).symm z ∉ tsupport (means u).field := fun h =>
            hit (supp_at (enum u).1 (enum u).2 h)
          rw [placedNormalMean_zero_off live (means u) b z hz off k, norm_zero, mul_zero]
          simp only [pOf, normalMeanOccupiedPrice, if_neg hit, zero_div, le_rfl]

end HighOrderMeanJets

#print axioms stage0_triangle_mean_hi_jets

end CriticalEmbedding.Feedback.Neon2MainStage0MeanHi
