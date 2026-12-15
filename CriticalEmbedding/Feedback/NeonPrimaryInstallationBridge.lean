import CriticalEmbedding.Feedback.HistoryObservedPrimary
import CriticalEmbedding.Feedback.PhysicalPrimaryDraw
import CriticalEmbedding.Feedback.GridSecondPrimaryMenu
import CriticalEmbedding.Feedback.MeasuredRadialFailure
import CriticalEmbedding.Feedback.PhysicalSiteExponentTransport
import CriticalEmbedding.Feedback.HistoryParameterReserve

/-!
# Same-site primary installation bridge for the measured physical history

At a reached/failed physical state on the original installed atlas, construct
the complete primary stage package on one installed site `live`:

1. `primary : PrimaryFeedbackComponents live m 1 1` with `primary.selected = U`
   (where `U = PhysicalBand.total family s`), yielding
   `QuarticComponentSolve live.chart live.obs 0 0 live.reference m (√h) live.σ h live.δ 1 1 {U.weight}`.
2. `cover : MixedPrimaryCover live U` with `countRate` and `loss` bounded before the state
   (matching `primary_draw_cover` and `GridSecondPrimaryMenu.MenuReceipt.primary_grid`).
3. `nativeFull : U.Native live.chart live.obs (quarticFeedbackOrder m depth) live.δ`
   (and `U.Native live.chart live.obs (m + 2) live.δ`) with `meanPrice = 0` and
   `wordPrice` movement sum bounded by `1 * h^(1/2 - 1/40)` before the state.
4. `observedVelocityWindow` at all three feedback source orders `i : Fin 3`,
   compatible with `MeasuredRadialFailure` forcing Hessian jets on the exact same site `live`.
-/

noncomputable section
open Set Function Filter Metric Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal Classical

namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Convergence.Smoothing Installation Endpoint Correction.Phase1 Correction.IntegerCarriers
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

universe uRoom uTag uTest

private theorem pos33 : (0 : ℝ) < 33 := by norm_num
private theorem pos128 : (0 : ℝ) < 128 := by norm_num

section LocalAnalytic

variable {n : ℕ} {M L : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype L] [DecidableEq L] [T2Space M] [CompactSpace M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ, CriticalEmbedding.E (criticalDim n))
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

private theorem doubleVisitPhase_re_im (d : Pos) (c : X) (ξ : StrongDual ℝ X) (x : X) :
    let d₀ := registeredPrimaryWidth d
    let w : ℝ := (d : ℝ) ^ 2
    (doubleVisitPhase d₀ c ξ x).re = Real.cos (GaussianPrimary.phase ξ c x / w) ∧
    (doubleVisitPhase d₀ c ξ x).im = Real.sin (GaussianPrimary.phase ξ c x / w) := by
  intro d₀ w
  have two : (2 : ℤ) ≠ 0 := by decide
  have hw : w ≠ 0 := pow_ne_zero 2 d.property.ne'
  have hsq : (d₀ : ℝ) ^ 2 = 2 * w := registeredPrimaryWidth_sq d
  have harg : (2 : ℂ) * (Complex.I * ((ξ (x - c) / (2 * w) : ℝ) : ℂ)) =
      ((ξ (x - c) / w : ℝ) : ℂ) * Complex.I := by
    have hr : (2 : ℝ) * (ξ (x - c) / (2 * w)) = ξ (x - c) / w := by
      field_simp [hw]
    calc
      (2 : ℂ) * (Complex.I * ((ξ (x - c) / (2 * w) : ℝ) : ℂ))
          = (((2 : ℝ) * (ξ (x - c) / (2 * w)) : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
      _ = ((ξ (x - c) / w : ℝ) : ℂ) * Complex.I := by rw [hr]
  have hexp : doubleVisitPhase d₀ c ξ x = Complex.exp (((ξ (x - c) / w : ℝ) : ℂ) * Complex.I) := by
    unfold doubleVisitPhase materialIntegerPhase
    rw [Finsupp.prod_single_index (zpow_zero _),
      show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, hsq, ← Complex.exp_nat_mul]
    exact congrArg Complex.exp harg
  rw [hexp]
  exact ⟨Complex.exp_ofReal_mul_I_re _, Complex.exp_ofReal_mul_I_im _⟩

private theorem doubleVisitPhase_re_im_forcingJet (d : Pos) (c : X) (ξ : StrongDual ℝ X)
    (N : ℕ) (O : Set X) :
    let d₀ := registeredPrimaryWidth d
    let w : Pos := ⟨(d : ℝ) ^ 2, sq_pos_of_pos d.property⟩
    ForcingJet N w O O (fun x => (doubleVisitPhase d₀ c ξ x).re) ((max 1 ‖ξ‖) ^ N) ∧
    ForcingJet N w O O (fun x => (doubleVisitPhase d₀ c ξ x).im) ((max 1 ‖ξ‖) ^ N) := by
  intro d₀ w
  have hre : (fun x => (doubleVisitPhase d₀ c ξ x).re) =
      fun x => Real.cos (GaussianPrimary.phase ξ c x / (w : ℝ)) :=
    funext fun x => (doubleVisitPhase_re_im d c ξ x).1
  have him : (fun x => (doubleVisitPhase d₀ c ξ x).im) =
      fun x => Real.sin (GaussianPrimary.phase ξ c x / (w : ℝ)) :=
    funext fun x => (doubleVisitPhase_re_im d c ξ x).2
  rw [hre, him]
  exact ⟨spatialPrimary_affine_trig Real.cos Real.contDiff_cos Real.abs_iteratedDeriv_cos_le_one ξ c w N O O,
    spatialPrimary_affine_trig Real.sin Real.contDiff_sin Real.abs_iteratedDeriv_sin_le_one ξ c w N O O⟩

/-- Convert a `SlowPair` on an open chart domain into `NativePacketBound` for both
real and imaginary fields at any scale `δ ≤ d^2`. -/
private theorem nativePacketBound_of_slowPair
    (e : OpenPartialHomeomorph M X) (f g : M → Y) (J : ℕ) (d : Pos) (c : X)
    (ξ : StrongDual ℝ X) (O : Set X) (op : IsOpen O) (target : O ⊆ e.target)
    {K δ : ℝ} (small : (d : ℝ) ≤ 1) (hδ : 0 ≤ δ) (band : δ ≤ (d : ℝ) ^ 2)
    (pair : SlowPair J (registeredPrimaryWidth d) c ξ O
      (f ∘ (e.symm : X → M)) (g ∘ (e.symm : X → M)) K)
    (y : X) (hy : y ∈ O) :
    let P₀ := 2 * spatialPrimaryNativePrice J ‖ξ‖ K
    NativePacketBound e y J δ f P₀ ∧ NativePacketBound e y J δ g P₀ := by
  intro P₀
  let d₀ := registeredPrimaryWidth d
  let w : Pos := ⟨(d : ℝ) ^ 2, sq_pos_of_pos d.property⟩
  obtain ⟨A, B, jetA, jetB, rep⟩ := pair
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_right jetA.budget.2.1 (sq_pos_of_pos d₀.property)
  have hd_le_d₀ : (d : ℝ) ≤ (d₀ : ℝ) := by
    nlinarith only [registeredPrimaryWidth_sq d, d.property, d₀.property, sq_nonneg (d : ℝ)]
  have hw_le_d : (w : ℝ) ≤ (d : ℝ) := by
    change (d : ℝ) ^ 2 ≤ d
    rw [pow_two]
    exact mul_le_of_le_one_right d.property.le small
  have hw_le_d₀ : (w : ℝ) ≤ (d₀ : ℝ) := hw_le_d.trans hd_le_d₀
  have hw1 : (w : ℝ) ≤ 1 := hw_le_d.trans small
  have scaleJet (u : X → Y) (hu : ForcingJet (J + 1) d₀ O O u ((d₀ : ℝ) ^ 2 * K)) :
      ForcingJet (J + 1) w O O u ((w : ℝ) * (2 * K)) := by
    have ch := hu.change_width (v := w) (U' := O) (Z' := O) le_rfl Subset.rfl Subset.rfl
    have eqc : (d₀ : ℝ) ^ 2 * K = (w : ℝ) * (2 * K) := by
      rw [registeredPrimaryWidth_sq d]; change 2 * (w : ℝ) * K = _; ring
    simpa only [max_eq_left ((div_le_one d₀.property).mpr hw_le_d₀), one_pow, one_mul, eqc] using ch
  have Aw := scaleJet A jetA
  have Bw := scaleJet B jetB
  obtain ⟨cs, sn⟩ := doubleVisitPhase_re_im_forcingJet d c ξ (J + 1) O
  have priceEq :
      (2 : ℝ) ^ (J + 1) * (max 1 ‖ξ‖) ^ (J + 1) * ((w : ℝ) * (2 * K)) +
        (2 : ℝ) ^ (J + 1) * (max 1 ‖ξ‖) ^ (J + 1) * ((w : ℝ) * (2 * K)) =
      (w : ℝ) * P₀ := by
    dsimp only [P₀, spatialPrimaryNativePrice]; ring
  have Rj : ForcingJet (J + 1) w O O (f ∘ (e.symm : X → M)) ((w : ℝ) * P₀) := by
    have raw := ForcingJet.sub op Subset.rfl
      (ForcingJet.product op Subset.rfl cs Aw) (ForcingJet.product op Subset.rfl sn Bw)
    refine (raw.increase (le_of_eq priceEq)).congr op Subset.rfl ?_
    intro x hx
    have hfx := (rep x hx).1
    simpa only [comp_apply, Pi.sub_apply, neg_smul, sub_eq_add_neg] using hfx
  have Ij : ForcingJet (J + 1) w O O (g ∘ (e.symm : X → M)) ((w : ℝ) * P₀) := by
    have raw := ForcingJet.add op Subset.rfl
      (ForcingJet.product op Subset.rfl sn Aw) (ForcingJet.product op Subset.rfl cs Bw)
    refine (raw.increase (le_of_eq priceEq)).congr op Subset.rfl ?_
    intro x hx
    exact (rep x hx).2
  have hP₀ : 0 ≤ P₀ := by
    dsimp only [P₀, spatialPrimaryNativePrice]; positivity
  have convert (u : M → Y) (hu : ForcingJet (J + 1) w O O (u ∘ (e.symm : X → M)) ((w : ℝ) * P₀)) :
      NativePacketBound e y J δ u P₀ := by
    refine ⟨?_, ?_⟩
    · have k0 := hu.budget.2.2 0 (Nat.zero_le _) y hy
      rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at k0
      exact k0.trans (mul_le_of_le_one_left hP₀ hw1)
    · intro k hk
      rw [iteratedFDerivWithin_of_isOpen _ e.open_target (target hy)]
      have k1 := hu.budget.2.2 (k + 1) (Nat.add_le_add_right hk 1) y hy
      have div : (w : ℝ) ^ k * ‖iteratedFDeriv ℝ (k + 1) (u ∘ (e.symm : X → M)) y‖ ≤ P₀ := by
        have factor : (w : ℝ) * ((w : ℝ) ^ k * ‖iteratedFDeriv ℝ (k + 1) (u ∘ (e.symm : X → M)) y‖) ≤
            (w : ℝ) * P₀ := by
          simpa only [pow_succ', mul_assoc] using k1
        exact le_of_mul_le_mul_left factor w.property
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ band _) (norm_nonneg _)).trans div
  exact ⟨convert f Rj, convert g Ij⟩

/-- Transfer `SlowPair`-derived native packet bounds from an owner chart to any observer chart `b`. -/
private theorem observed_native_of_slowPair
    (site : MixedPhysicalSite Reg L n M) (owner b : L) (body : Set M)
    (f g : M → Y) (sf : ContMDiff IM IY ∞ f) (sg : ContMDiff IM IY ∞ g)
    (placed : body ⊆ site.window owner)
    (rf : tsupport f ⊆ body) (rg : tsupport g ⊆ body)
    (J : ℕ) (d : Pos) (c : X) (ξ : StrongDual ℝ X) (O : Set X)
    (op : IsOpen O) (target : O ⊆ (site.chart owner).target)
    (bodyInO : ∀ x ∈ body, site.chart owner x ∈ O)
    {K freq : ℝ} (small : (d : ℝ) ≤ 1) (band : site.δ ≤ (d : ℝ) ^ 2)
    (hf : ‖ξ‖ ≤ freq) (Knn : 0 ≤ K)
    (pair : SlowPair J (registeredPrimaryWidth d) c ξ O
      (f ∘ ((site.chart owner).symm : X → M)) (g ∘ ((site.chart owner).symm : X → M)) K)
    (z : X) (hz : z ∈ site.obs b) :
    let T := site.atlas.integerPacketTransitionCost site.window site.closed site.inside J
    let P := packetTransitionPrice T J * (2 * spatialPrimaryNativePrice J freq K)
    let budget := if (site.chart b).symm z ∈ body then P else 0
    NativePacketBound (site.chart b) z J site.δ f budget ∧
      NativePacketBound (site.chart b) z J site.δ g budget := by
  intro T P budget
  have obs := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) (site.center b) site.scale hz
  have he := nativeChart_mem_maximalAtlas (site.atlas.smoothChart owner) (site.center owner) site.scale
  have hd := nativeChart_mem_maximalAtlas (site.atlas.smoothChart b) (site.center b) site.scale
  have hδ : 0 ≤ site.δ := (Real.rpow_pos_of_pos site.positive _).le
  have hδ1 : site.δ ≤ 1 := band.trans (pow_le_one₀ d.property.le small)
  by_cases active : (site.chart b).symm z ∈ body
  · have mem := placed active
    have src := site.inside owner mem
    let y := site.chart owner ((site.chart b).symm z)
    have hyO : y ∈ O := bodyInO _ active
    obtain ⟨locR, locI⟩ := nativePacketBound_of_slowPair (site.chart owner) f g J d c ξ O
      op target small hδ band pair y hyO
    have widenP : 2 * spatialPrimaryNativePrice J ‖ξ‖ K ≤ 2 * spatialPrimaryNativePrice J freq K := by
      dsimp only [spatialPrimaryNativePrice]
      have hmax : (max 1 ‖ξ‖) ^ (J + 1) ≤ (max 1 freq) ^ (J + 1) :=
        pow_le_pow_left₀ (le_max_of_le_left zero_le_one) (max_le_max_left 1 hf) (J + 1)
      have hm1 : (2 : ℝ) ^ (J + 1) * (max 1 ‖ξ‖) ^ (J + 1) * K ≤
          (2 : ℝ) ^ (J + 1) * (max 1 freq) ^ (J + 1) * K :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax (by positivity)) Knn
      linarith only [hm1]
    have widen {u : M → Y} (h : NativePacketBound (site.chart owner) y J site.δ u
        (2 * spatialPrimaryNativePrice J ‖ξ‖ K)) :
        NativePacketBound (site.chart owner) y J site.δ u (2 * spatialPrimaryNativePrice J freq K) :=
      ⟨h.1.trans widenP, fun q hq => (h.2 q hq).trans widenP⟩
    have tr := site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside J
    have moved (u : M → Y) (su : ContMDiff IM IY ∞ u)
        (bound : NativePacketBound (site.chart owner) y J site.δ u (2 * spatialPrimaryNativePrice J freq K)) :
        NativePacketBound (site.chart b) z J site.δ u P :=
      nativePacketBound_chart_transition (site.chart owner) (site.chart b) he hd u su z obs src
        J site.δ hδ hδ1 T (2 * spatialPrimaryNativePrice J freq K) tr.1
        (fun p hp hpg => tr.2 site.center site.scale site.smallScale owner b z hz mem p hp (by omega))
        bound
    have hbd : budget = P := by
      dsimp only [budget]
      split_ifs
      rfl
    rw [hbd]
    exact ⟨moved f sf (widen locR), moved g sg (widen locI)⟩
  · have hbd : budget = 0 := by
      dsimp only [budget]
      split_ifs
      rfl
    rw [hbd]
    exact ⟨nativePacketBound_off_support f (site.chart b) z obs (fun h => active (rf h)) J site.δ,
      nativePacketBound_off_support g (site.chart b) z obs (fun h => active (rg h)) J site.δ⟩

/-- Transfer an owner-chart homogeneous linear strain estimate to any observer chart `b`,
with zero fee outside the closed support body. -/
private theorem observed_homogeneous_strain_jet
    (site : MixedPhysicalSite Reg L n M) (owner b : L) (body : Set M)
    (f : M → Y) (sf : ContMDiff IM IY ∞ f)
    (closed : IsClosed body) (placed : body ⊆ site.window owner) (rf : tsupport f ⊆ body)
    (m : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (ownerStrain : ∀ y ∈ site.chart owner '' body, ∀ q ≤ m, ∀ a d : X,
      site.δ ^ q * ‖iteratedFDeriv ℝ q (fun t => quarticPacketComponent (site.chart owner) a d
        (linearStrain (I := IM) site.σ site.reference f) t) y‖ ≤ C * ‖a‖ * ‖d‖)
    (z : X) (hz : z ∈ site.obs b) (k : ℕ) (hk : k ≤ m) (u v : X) :
    let A := gaussianProjectionFactor site.atlas site.window site.closed site.inside m
    let charge := if (site.chart b).symm z ∈ body then A * C else 0
    Nonempty (QuarticComponentJet (fun t => quarticPacketComponent (site.chart b) u v
      (linearStrain (I := IM) site.σ site.reference f) t) z k site.δ (charge * (‖u‖ * ‖v‖))) := by
  intro A charge
  let ob := site.chart b
  let e := site.chart owner
  let actual := fun t => quarticPacketComponent ob u v
    (linearStrain (I := IM) site.σ site.reference f) t
  have zt : z ∈ ob.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) (site.center b) site.scale hz
  have hob : ob ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart b) (site.center b) site.scale
  have he : e ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart owner) (site.center owner) site.scale
  by_cases active : (site.chart b).symm z ∈ body
  · have mem := placed active
    have src : ob.symm z ∈ e.source := site.inside owner mem
    let U := ob.target ∩ (ob.symm : X → M) ⁻¹' e.source
    have opU : IsOpen U := ob.isOpen_inter_preimage_symm e.open_source
    have zU : z ∈ U := ⟨zt, src⟩
    let R := (e : M → X) ∘ (ob.symm : X → M)
    have maps : MapsTo R U e.target := fun _ hy => e.map_source hy.2
    have regTensor (ch : OpenPartialHomeomorph M X) (hch : ch ∈ maximalAtlas IM ∞ M) :
        ContDiffOn ℝ ∞ (chartTensorField ch (linearStrain (I := IM) site.σ site.reference f)) ch.target := by
      change ContDiffOn ℝ ∞ (chartTensorField ch (site.σ⁻¹ • metricCrossTerm (I := IM) site.reference f)) ch.target
      rw [chartTensorField_smul]
      exact (chartTensorField_metricCrossTerm_contDiffOn ch hch _ _ site.smooth sf).const_smul site.σ⁻¹
    let tensor := chartTensorField e (linearStrain (I := IM) site.σ site.reference f)
    have early := gaussianProjectionFactor_spec site.atlas site.window site.closed site.inside m
    let T := gaussianProjectionTransition site.atlas site.window site.closed site.inside m
    have tpos : 0 ≤ T := zero_le_one.trans early.1
    have trans := early.2.2.2 site.center site.scale site.smallScale owner b z hz mem
    have hRz : R z ∈ e '' body := ⟨ob.symm z, active, rfl⟩
    have cost := packetTransport_chart_jet e.open_target opU R (maximalTransition_contDiffOn he hob)
      maps tensor (regTensor e he) z zU k site.δ T C
      (Real.rpow_pos_of_pos site.positive _)
      (Real.rpow_le_one site.positive.le site.small site.exponent_nonneg)
      tpos hC (fun p hp hpk => trans p hp (by omega))
      (fun q hq a d => ownerStrain (R z) hRz q (hq.trans hk) a d) u v
    have eqOn : EqOn actual (fun y => tensor (R y) (fderiv ℝ R y u) (fderiv ℝ R y v)) U := by
      intro y hy
      exact quarticPacketComponent_chart_transition e ob he hob
        (linearStrain (I := IM) site.σ site.reference f) y u v hy.1 hy.2
    have scalar : ContDiffOn ℝ ∞ actual ob.target :=
      ((regTensor ob hob).clm_apply (contDiffOn_const (c := u))).clm_apply (contDiffOn_const (c := v))
    have localReg : ContDiffWithinAt ℝ k actual U z :=
      ((scalar z zt).of_le (by simp)).mono inter_subset_left
    have widen : (packetTransportPrice T k * C) * (‖u‖ * ‖v‖) ≤ charge * (‖u‖ * ‖v‖) := by
      have hch : charge = A * C := by
        dsimp only [charge]
        split_ifs
        rfl
      rw [hch]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (early.2.2.1 k hk) hC)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    refine ⟨⟨U, opU, zU, localReg, ?_⟩⟩
    rw [eqOn.iteratedFDerivWithin k zU, iteratedFDerivWithin_of_isOpen k opU zU]
    exact cost.trans widen
  · let U := ob.target ∩ (ob.symm : X → M) ⁻¹' bodyᶜ
    have opU : IsOpen U := ob.isOpen_inter_preimage_symm closed.isOpen_compl
    have zU : z ∈ U := ⟨zt, active⟩
    have eqZero : EqOn actual 0 U := by
      intro t ht
      have off : ob.symm t ∉ tsupport f := fun h => ht.2 (rf h)
      have gone := quarticMetricPath_off_support site.reference f (ob.symm t) off
        (inverseChartTangent ob t u) (inverseChartTangent ob t v)
      rw [deriv_actual_metric_path site.reference f site.smooth sf] at gone
      change site.σ⁻¹ * metricCrossTerm (I := IM) site.reference f (ob.symm t)
        (inverseChartTangent ob t u) (inverseChartTangent ob t v) = 0
      rw [gone, mul_zero]
    have regZero : ContDiffWithinAt ℝ k actual U z :=
      contDiffWithinAt_const.congr_of_mem (fun _ hy => eqZero hy) zU
    refine ⟨⟨U, opU, zU, regZero, ?_⟩⟩
    have hch : charge = 0 := by
      dsimp only [charge]
      split_ifs
      rfl
    rw [hch, zero_mul, eqZero.iteratedFDerivWithin k zU, iteratedFDerivWithin_zero]
    simp

/-- Rescale an owner-chart homogeneous strain bound from an unscaled field `f` to `c • f`
without requiring an external smoothness hypothesis on `f` (when `c > 0`, smoothness is
recovered from `c • f`; when `c = 0`, the strain vanishes identically). -/
private theorem owner_scaled_strain_bound
    (site : MixedPhysicalSite Reg L n M) (owner : L) (body : Set M)
    (u f : M → Y) (su : ContMDiff IM IY ∞ u) {c : ℝ} (hc : 0 ≤ c) (eq : u = c • f)
    (m : ℕ) {E : ℝ} (hE : 0 ≤ E)
    (placed : body ⊆ site.window owner)
    (strain : ∀ y ∈ site.chart owner '' body, ∀ q ≤ m, ∀ a d : X,
      site.δ ^ q * ‖iteratedFDeriv ℝ q (fun t => quarticPacketComponent (site.chart owner) a d
        (linearStrain (I := IM) site.σ site.reference f) t) y‖ ≤ E * ‖a‖ * ‖d‖) :
    ∀ y ∈ site.chart owner '' body, ∀ q ≤ m, ∀ a d : X,
      site.δ ^ q * ‖iteratedFDeriv ℝ q (fun t => quarticPacketComponent (site.chart owner) a d
        (linearStrain (I := IM) site.σ site.reference u) t) y‖ ≤ (c * E) * ‖a‖ * ‖d‖ := by
  intro y hy q hq a d
  by_cases cz : c = 0
  · have uz : u = 0 := by rw [eq, cz, zero_smul]
    have zf : (fun t => quarticPacketComponent (site.chart owner) a d
        (linearStrain (I := IM) site.σ site.reference u) t) = fun _ => (0 : ℝ) := by
      funext t
      have gone := quarticMetricPath_off_support site.reference u ((site.chart owner).symm t)
        (by rw [uz, tsupport_zero]; exact notMem_empty _)
        (inverseChartTangent (site.chart owner) t a) (inverseChartTangent (site.chart owner) t d)
      rw [deriv_actual_metric_path site.reference u site.smooth su] at gone
      change site.σ⁻¹ * metricCrossTerm (I := IM) site.reference u ((site.chart owner).symm t)
        (inverseChartTangent (site.chart owner) t a) (inverseChartTangent (site.chart owner) t d) = 0
      rw [gone, mul_zero]
    rw [zf]
    cases q with
    | zero =>
      simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero, norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg hc hE) (norm_nonneg _)) (norm_nonneg _)
    | succ j =>
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j) (0 : ℝ), Pi.zero_apply, norm_zero, mul_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg hc hE) (norm_nonneg _)) (norm_nonneg _)
  · have sf : ContMDiff IM IY ∞ f := by
      have fEq : f = c⁻¹ • u := by rw [eq, inv_smul_smul₀ cz]
      rw [fEq]
      exact contMDiff_const_rescale u su c⁻¹
    have scaled : (fun t => quarticPacketComponent (site.chart owner) a d
        (linearStrain (I := IM) site.σ site.reference u) t) =
        c • fun t => quarticPacketComponent (site.chart owner) a d
          (linearStrain (I := IM) site.σ site.reference f) t := by
      funext t
      rw [eq]
      exact primary_strain_smul site.reference f sf site.σ c (site.chart owner) a d t
    have he : site.chart owner ∈ maximalAtlas IM ∞ M :=
      nativeChart_mem_maximalAtlas (site.atlas.smoothChart owner) (site.center owner) site.scale
    have hyT : y ∈ (site.chart owner).target := by
      rcases hy with ⟨x, hx, rfl⟩
      exact (site.chart owner).map_source (site.inside owner (placed hx))
    have regT : ContDiffOn ℝ ∞ (chartTensorField (site.chart owner)
        (linearStrain (I := IM) site.σ site.reference f)) (site.chart owner).target := by
      change ContDiffOn ℝ ∞ (chartTensorField (site.chart owner)
        (site.σ⁻¹ • metricCrossTerm (I := IM) site.reference f)) (site.chart owner).target
      rw [chartTensorField_smul]
      exact (chartTensorField_metricCrossTerm_contDiffOn (site.chart owner) he _ _ site.smooth sf).const_smul site.σ⁻¹
    have regAt : ContDiffAt ℝ q (fun t => quarticPacketComponent (site.chart owner) a d
        (linearStrain (I := IM) site.σ site.reference f) t) y :=
      (((regT.clm_apply (contDiffOn_const (c := a))).clm_apply (contDiffOn_const (c := d))).contDiffAt
        ((site.chart owner).open_target.mem_nhds hyT)).of_le (by simp)
    rw [scaled, iteratedFDeriv_const_smul_apply regAt, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
    calc
      site.δ ^ q * (c * ‖iteratedFDeriv ℝ q (fun t => quarticPacketComponent (site.chart owner) a d
          (linearStrain (I := IM) site.σ site.reference f) t) y‖)
          = c * (site.δ ^ q * ‖iteratedFDeriv ℝ q (fun t => quarticPacketComponent (site.chart owner) a d
              (linearStrain (I := IM) site.σ site.reference f) t) y‖) := by ring
      _ ≤ c * (E * ‖a‖ * ‖d‖) := mul_le_mul_of_nonneg_left (strain y hy q hq a d) hc
      _ = (c * E) * ‖a‖ * ‖d‖ := by ring

private theorem primary_movement_threshold {loss η coeff : ℝ}
    (hcoeff : 0 ≤ coeff) (gap : loss + η < 1 / 40) :
    ∃ limit : Pos, (limit : ℝ) < 1 ∧ ∀ h δ : ℝ, 0 < h → h ≤ (limit : ℝ) →
      |Real.sqrt h| ^ (1 : ℕ) * (coeff * h ^ (-(loss + η))) ≤
        1 * (h ^ (((0 : ℝ) + 1) / 2 - 1 / 40) * δ ^ (-3 * (0 : ℝ) / 2)) := by
  have hgap : 0 < 1 / 40 - (loss + η) := sub_pos.mpr gap
  obtain ⟨pos, lt1, paid⟩ := fixedSourceThreshold_spec hcoeff hgap one_pos
  refine ⟨⟨_, pos⟩, lt1, ?_⟩
  intro h δ hp small
  have h1 : coeff * h ^ (1 / 40 - (loss + η)) ≤ 1 := by
    simpa only [one_mul, mul_one, pow_one, mul_comm] using
      paid h 1 hp small one_pos le_rfl 1 le_rfl coeff hcoeff le_rfl
  rw [pow_one, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow]
  have hzero : δ ^ (-3 * (0 : ℝ) / 2) = 1 := by simp
  rw [hzero, mul_one, one_mul]
  have hexp : (1 / 2 : ℝ) + -(loss + η) = (1 / 40 - (loss + η)) + (((0 : ℝ) + 1) / 2 - 1 / 40) := by ring
  calc
    h ^ (1 / 2 : ℝ) * (coeff * h ^ (-(loss + η)))
        = coeff * (h ^ (1 / 2 : ℝ) * h ^ (-(loss + η))) := by ring
    _ = (coeff * h ^ (1 / 40 - (loss + η))) * h ^ (((0 : ℝ) + 1) / 2 - 1 / 40) := by
          rw [← Real.rpow_add hp, hexp, Real.rpow_add hp, mul_assoc]
    _ ≤ 1 * h ^ (((0 : ℝ) + 1) / 2 - 1 / 40) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hp.le _)
    _ = h ^ (((0 : ℝ) + 1) / 2 - 1 / 40) := one_mul _

private theorem primary_comparison_threshold {loss γ coeff : ℝ}
    (hcoeff : 0 ≤ coeff) (gap : 13 / 8 + loss < γ) :
    ∃ limit : Pos, (limit : ℝ) < 1 ∧ ∀ h : ℝ, 0 < h → h ≤ (limit : ℝ) →
      |Real.sqrt h| ^ (1 : ℕ) * (coeff * h ^ (γ - loss)) ≤ 1 * h ^ (2 + 1 / 8 : ℝ) := by
  have hgap : 0 < γ - loss - 13 / 8 := by linarith only [gap]
  obtain ⟨pos, lt1, paid⟩ := fixedSourceThreshold_spec hcoeff hgap one_pos
  refine ⟨⟨_, pos⟩, lt1, ?_⟩
  intro h hp small
  have h1 : coeff * h ^ (γ - loss - 13 / 8) ≤ 1 := by
    simpa only [one_mul, mul_one, pow_one, mul_comm] using
      paid h 1 hp small one_pos le_rfl 1 le_rfl coeff hcoeff le_rfl
  rw [pow_one, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, one_mul]
  have hexp : (1 / 2 : ℝ) + (γ - loss) = (γ - loss - 13 / 8) + (2 + 1 / 8 : ℝ) := by ring
  calc
    h ^ (1 / 2 : ℝ) * (coeff * h ^ (γ - loss))
        = coeff * (h ^ (1 / 2 : ℝ) * h ^ (γ - loss)) := by ring
    _ = (coeff * h ^ (γ - loss - 13 / 8)) * h ^ (2 + 1 / 8 : ℝ) := by
          rw [← Real.rpow_add hp, hexp, Real.rpow_add hp, mul_assoc]
    _ ≤ 1 * h ^ (2 + 1 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hp.le _)
    _ = h ^ (2 + 1 / 8 : ℝ) := one_mul _

private theorem transition_eq_of_atlas {site : MixedPhysicalSite Reg L n M}
    {atlas : BufferedScalarAtlas L n M} {win : MixedPriceGeometry atlas}
    (ha : site.atlas = atlas) (hw : site.window = win.window) (J : ℕ) :
    site.atlas.integerPacketTransitionCost site.window site.closed site.inside J =
      atlas.integerPacketTransitionCost win.window win.closed win.inside J := by
  cases site; dsimp only at ha hw; subst ha; subst hw; rfl

private theorem projectionFactor_eq_of_atlas {site : MixedPhysicalSite Reg L n M}
    {atlas : BufferedScalarAtlas L n M} {win : MixedPriceGeometry atlas}
    (ha : site.atlas = atlas) (hw : site.window = win.window) (m : ℕ) :
    gaussianProjectionFactor site.atlas site.window site.closed site.inside m =
      gaussianProjectionFactor atlas win.window win.closed win.inside m := by
  cases site; dsimp only at ha hw; subst ha; subst hw; rfl

private theorem velocityBudget_eq_of_atlas {site : MixedPhysicalSite Reg L n M}
    {atlas : BufferedScalarAtlas L n M} {win : MixedPriceGeometry atlas}
    (ha : site.atlas = atlas) (hw : site.window = win.window) (m depth : ℕ) :
    returnedVelocityAtlasBudget site.atlas site.window site.closed site.inside m depth =
      returnedVelocityAtlasBudget atlas win.window win.closed win.inside m depth := by
  cases site; dsimp only at ha hw; subst ha; subst hw; rfl

private def transportCollar {A₁ A₂ : BufferedScalarAtlas L n M} {w₁ w₂ : L → Set M}
    (hA : A₁ = A₂) (hw : w₁ = w₂) (c : MaterialPhaseCollar A₂ w₂) : MaterialPhaseCollar A₁ w₁ :=
  hA ▸ hw ▸ c

private theorem owner_strain_of_tsupport
    (site : MixedPhysicalSite Reg L n M) (owner : L) (body : Set M)
    (f : M → Y) (m : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (inSource : body ⊆ (site.chart owner).source)
    (onSupp : ∀ x ∈ site.chart owner '' tsupport f, ∀ q ≤ m, ∀ a d : X,
      site.δ ^ q * ‖iteratedFDeriv ℝ q (fun w => quarticPacketComponent (site.chart owner) a d
        (linearStrain (I := IM) site.σ site.reference f) w) x‖ ≤ C * ‖a‖ * ‖d‖) :
    ∀ x ∈ site.chart owner '' body, ∀ q ≤ m, ∀ a d : X,
      site.δ ^ q * ‖iteratedFDeriv ℝ q (fun w => quarticPacketComponent (site.chart owner) a d
        (linearStrain (I := IM) site.σ site.reference f) w) x‖ ≤ C * ‖a‖ * ‖d‖ := by
  intro x hx q hq a d
  let e := site.chart owner
  by_cases hmem : e.symm x ∈ tsupport f
  · obtain ⟨p, hp, rfl⟩ := hx
    refine onSupp (e p) ⟨p, ?_, rfl⟩ q hq a d
    rwa [e.left_inv (inSource hp)] at hmem
  · obtain ⟨p, hp, rfl⟩ := hx
    have hxt : e p ∈ e.target := e.map_source (inSource hp)
    let W := e.target ∩ (e.symm : X → M) ⁻¹' (tsupport f)ᶜ
    have opW : IsOpen W := e.isOpen_inter_preimage_symm (isClosed_tsupport f).isOpen_compl
    have xW : e p ∈ W := ⟨hxt, hmem⟩
    have eq0 : EqOn (fun w => quarticPacketComponent e a d
        (linearStrain (I := IM) site.σ site.reference f) w) (fun _ => (0 : ℝ)) W := by
      intro w hw
      have z : f =ᶠ[𝓝 (e.symm w)] 0 := notMem_tsupport_iff_eventuallyEq.mp hw.2
      have v0 : actualVelocity (I := IM) f (e.symm w) = 0 := by
        have eqV : actualVelocity (I := IM) f (e.symm w) =
            actualVelocity (I := IM) (0 : M → Y) (e.symm w) := by
          apply ContinuousLinearMap.ext
          intro u
          exact DFunLike.congr_fun (z.mfderiv_eq (I := IM) (I' := IY)) u
        rw [eqV]
        unfold actualVelocity
        simp [Pi.zero_def, mfderiv_const]
      change site.σ⁻¹ * (inner ℝ _ (actualVelocity (I := IM) f (e.symm w) _) +
        inner ℝ (actualVelocity (I := IM) f (e.symm w) _) _) = 0
      simp only [v0, zero_apply, inner_zero_right, inner_zero_left,
        add_zero, mul_zero]
    have hfn : (fun w => quarticPacketComponent e a d
        (linearStrain (I := IM) site.σ site.reference f) w) =ᶠ[𝓝 (e p)] (fun _ => (0 : ℝ)) :=
      Filter.eventuallyEq_of_mem (opW.mem_nhds xW) eq0
    rw [(hfn.iteratedFDeriv ℝ q).eq_of_nhds]
    cases q with
    | zero =>
      simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero, norm_zero]
      exact mul_nonneg (mul_nonneg hC (norm_nonneg _)) (norm_nonneg _)
    | succ k' =>
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k') (0 : ℝ), Pi.zero_apply, norm_zero, mul_zero]
      exact mul_nonneg (mul_nonneg hC (norm_nonneg _)) (norm_nonneg _)

private theorem zero_native_packet (e : OpenPartialHomeomorph M X) (z : X) (m : ℕ) (δ : ℝ) :
    NativePacketBound e z m δ (0 : M → Y) 0 := by
  refine ⟨by simp, ?_⟩
  intro j _
  change δ ^ j * ‖iteratedFDerivWithin ℝ (j + 1) (0 : X → Y) e.target z‖ ≤ 0
  rw [iteratedFDerivWithin_zero]
  simp

private theorem zero_linear_strain (F : M → Y) (σ : ℝ) :
    linearStrain (I := IM) σ F (0 : M → Y) = 0 := by
  funext x; ext u v
  have z : actualVelocity (I := IM) (0 : M → Y) x = 0 := by
    unfold actualVelocity
    simp [Pi.zero_def, mfderiv_const]
  change σ⁻¹ * (inner ℝ _ (actualVelocity (I := IM) (0 : M → Y) x v) +
    inner ℝ (actualVelocity (I := IM) (0 : M → Y) x u) _) = 0
  simp [z]

private theorem zero_component_jet (z : X) (k : ℕ) (δ : ℝ) :
    Nonempty (QuarticComponentJet (fun _ : X => (0 : ℝ)) z k δ 0) := by
  refine ⟨⟨univ, isOpen_univ, mem_univ _, contDiffWithinAt_const, ?_⟩⟩
  rw [show (fun _ : X => (0 : ℝ)) = 0 from rfl, iteratedFDerivWithin_zero]
  simp

/-- Build `PrimaryFeedbackComponents site m K fee` directly on an arbitrary zero-mean
`MixedPhysicalWeight` `U`, preserving `P.selected = U` definitionally. -/
private def primaryComponents_of_homogeneous_bounds
    (site : MixedPhysicalSite Reg L n M) (U : MixedPhysicalWeight Reg n M)
    (m : ℕ) (K fee : ℝ)
    (value : L → X → Fin U.weight.count → ℝ)
    (error : L → X → ℕ → Fin U.weight.count → ℝ)
    (meanZero : U.weight.mean = 0)
    (waveNe : ∀ a, U.weight.wavelength a ≠ 0)
    (realNative : ∀ b z, z ∈ site.obs b → ∀ a,
      NativePacketBound (site.chart b) z (m + 2) site.δ (U.weight.realField a) (value b z a))
    (homogeneous : ∀ b z, z ∈ site.obs b → ∀ a k, k ≤ m → ∀ u v : X,
      Nonempty (QuarticComponentJet (fun y => quarticPacketComponent (site.chart b) u v
        (linearStrain (I := IM) site.σ site.reference (U.weight.realField a)) y)
        z k site.δ (error b z k a * (‖u‖ * ‖v‖))))
    (movement : ∀ b z, z ∈ site.obs b →
      |Real.sqrt site.amplitude| ^ (1 : ℕ) * (∑ a, value b z a) ≤
        K * (site.amplitude ^ (((0 : ℝ) + 1) / 2 - 1 / 40) * site.δ ^ (-3 * (0 : ℝ) / 2)))
    (comparison : ∀ b z, z ∈ site.obs b → ∀ k ≤ m,
      |Real.sqrt site.amplitude| ^ (1 : ℕ) * (∑ a, error b z k a) ≤
        fee * site.amplitude ^ (2 + 1 / 8 : ℝ)) :
    PrimaryFeedbackComponents site m K fee := by
  let mean : QuarticMeanField n M := ⟨U.weight.mean, U.weight.meanSmooth⟩
  let modes : Fin U.weight.count → QuarticModeField n M := fun a =>
    ⟨U.weight.realField a, U.weight.imagField a, U.weight.realSmooth a⟩
  let D₀ : QuarticComponentData n L U.weight.count :=
    { wavelength := U.weight.wavelength
      carrier := fun b a => materialIntegerPhase (U.label a) (site.phase b) (site.wavelength b)
      principal := fun _ _ _ _ _ => 0
      meanValue := fun _ _ => 0
      packetValue := value
      meanError := fun _ _ _ => 0
      packetError := error }
  refine ⟨U.weight.count, D₀, mean, modes, U.label, ?_, ?_, ?_, ?_⟩
  · intro b z _
    refine ⟨by change NativePacketBound _ _ _ _ U.weight.mean 0; rw [meanZero]; exact zero_native_packet _ _ _ _, ?_⟩
    intro k _ u v
    have eq : (fun y => quarticPacketComponent (site.chart b) u v (0 : TensorSection (I := IM) (M := M)) y -
        quarticPacketComponent (site.chart b) u v (linearStrain (I := IM) site.σ site.reference mean.field) y -
        ∑ a, (D₀.carrier b a y * D₀.principal b a u v y).re) = fun _ : X => (0 : ℝ) := by
      funext y
      have hmean : mean.field = (0 : M → Y) := meanZero
      simp [hmean, D₀, zero_linear_strain site.reference site.σ, quarticPacketComponent]
    rw [eq]
    simpa only [D₀, zero_mul] using zero_component_jet z k site.δ
  · intro a b z hz
    refine ⟨realNative b z hz a, ?_⟩
    intro k hk u v
    exact primaryModeGerm_of_homogeneous_strain (modes a) site.reference site.smooth
      (site.chart b) u v z k site.σ site.δ (U.weight.wavelength a) _
      (mul_ne_zero site.scale.property.ne' site.slope_ne) (waveNe a) (D₀.carrier b a)
      (fun y => norm_ne_zero_iff.mp (by rw [show ‖D₀.carrier b a y‖ = 1 from materialIntegerPhase_unit _ _ _ _]; norm_num))
      (homogeneous b z hz a k hk u v).some
  · intro b z hz
    simpa only [D₀, zero_add] using movement b z hz
  · intro b z hz k hk
    simpa only [D₀, zero_add] using comparison b z hz k hk

private theorem primaryComponents_selected_eq
    (site : MixedPhysicalSite Reg L n M) (U : MixedPhysicalWeight Reg n M)
    (m : ℕ) (K fee : ℝ)
    (value : L → X → Fin U.weight.count → ℝ)
    (error : L → X → ℕ → Fin U.weight.count → ℝ)
    (meanZero : U.weight.mean = 0)
    (waveNe : ∀ a, U.weight.wavelength a ≠ 0)
    (realNative : ∀ b z, z ∈ site.obs b → ∀ a,
      NativePacketBound (site.chart b) z (m + 2) site.δ (U.weight.realField a) (value b z a))
    (homogeneous : ∀ b z, z ∈ site.obs b → ∀ a k, k ≤ m → ∀ u v : X,
      Nonempty (QuarticComponentJet (fun y => quarticPacketComponent (site.chart b) u v
        (linearStrain (I := IM) site.σ site.reference (U.weight.realField a)) y)
        z k site.δ (error b z k a * (‖u‖ * ‖v‖))))
    (movement : ∀ b z, z ∈ site.obs b →
      |Real.sqrt site.amplitude| ^ (1 : ℕ) * (∑ a, value b z a) ≤
        K * (site.amplitude ^ (((0 : ℝ) + 1) / 2 - 1 / 40) * site.δ ^ (-3 * (0 : ℝ) / 2)))
    (comparison : ∀ b z, z ∈ site.obs b → ∀ k ≤ m,
      |Real.sqrt site.amplitude| ^ (1 : ℕ) * (∑ a, error b z k a) ≤
        fee * site.amplitude ^ (2 + 1 / 8 : ℝ)) :
    (primaryComponents_of_homogeneous_bounds site U m K fee value error meanZero waveNe
      realNative homogeneous movement comparison).selected = U := rfl

end LocalAnalytic

section PublicPackage

variable {n stage levels : ℕ} {M L : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype L] [DecidableEq L] [T2Space M] [CompactSpace M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ, CriticalEmbedding.E (criticalDim n))
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-- Complete same-site primary installation package ready for the quadratic, cubic,
quartic, and root-assembly stages. Every field is explicit and evaluated at the single
installed site `live`. -/
structure SameSitePrimaryPackage
    (live : MixedPhysicalSite Reg L n M) (m depth : ℕ)
    (count price : ForcingSeedRate) (v : Pos) (τ : ℝ) where
  primary : PrimaryFeedbackComponents live m 1 1
  cover : MixedPrimaryCover live primary.selected
  nativeFull : primary.selected.Native live.chart live.obs (quarticFeedbackOrder m depth) live.δ
  countLe : cover.countRate ≤ count.coefficient
  lossLe : (cover.loss : ℝ) ≤ (count.loss : ℝ) * τ
  meanPriceZero : ∀ b z, nativeFull.meanPrice b z = 0
  wordPriceMovement : ∀ b z, z ∈ live.obs b →
    |Real.sqrt live.amplitude| ^ (1 : ℕ) * ∑ j, nativeFull.wordPrice b z j ≤
      1 * (live.amplitude ^ (((0 : ℝ) + 1) / 2 - 1 / 40) * live.δ ^ (-3 * (0 : ℝ) / 2))
  observedVelocity : ∀ (i : Fin 3) b z, z ∈ live.obs b →
    live.observedVelocityWindow primary.selected b (quarticFeedbackSourceOrder m depth i) v price τ 0 z

namespace SameSitePrimaryPackage

variable {live : MixedPhysicalSite Reg L n M} {m depth : ℕ}
  {count price : ForcingSeedRate} {v : Pos} {τ : ℝ}

/-- The primary weight `U : MixedPhysicalWeight (ℕ ⊕ ℕ) n M`. -/
abbrev U (pkg : SameSitePrimaryPackage live m depth count price v τ) :
    MixedPhysicalWeight Reg n M :=
  pkg.primary.selected

/-- Native packet bounds at order `m + 2`, with identical `meanPrice = 0` and `wordPrice`. -/
def native (pkg : SameSitePrimaryPackage live m depth count price v τ) :
    pkg.U.Native live.chart live.obs (m + 2) live.δ :=
  pkg.nativeFull.lower (by unfold quarticFeedbackOrder; omega)

/-- Native packet bounds at each mixed source order `i : Fin 3`. -/
def nativeAt (pkg : SameSitePrimaryPackage live m depth count price v τ) (i : Fin 3) :
    pkg.U.Native live.chart live.obs (quarticFeedbackSourceOrder m depth i) live.δ :=
  pkg.nativeFull.lower (quarticFeedbackSourceOrder_le m depth i)

/-- The primary `QuarticComponentSolve` with zero forcing and unit prices `K = 1, fee = 1`. -/
theorem solve0 (pkg : SameSitePrimaryPackage live m depth count price v τ) :
    QuarticComponentSolve live.chart live.obs 0 0 live.reference m (Real.sqrt live.amplitude)
      live.σ live.amplitude live.δ 1 1 {pkg.U.weight} :=
  pkg.primary.componentSolve

/-- Rewrite the velocity seed rate without disturbing `primary`, `cover`, or `nativeFull`. -/
def withPrice {price' : ForcingSeedRate} (h : price = price')
    (pkg : SameSitePrimaryPackage live m depth count price v τ) :
    SameSitePrimaryPackage live m depth count price' v τ where
  primary := pkg.primary
  cover := pkg.cover
  nativeFull := pkg.nativeFull
  countLe := pkg.countLe
  lossLe := pkg.lossLe
  meanPriceZero := pkg.meanPriceZero
  wordPriceMovement := pkg.wordPriceMovement
  observedVelocity := h ▸ pkg.observedVelocity

end SameSitePrimaryPackage

/-- From the exact per-slot `SlowPair` and cover hypotheses of `history_observed_primary`
(plus the pre-state loss margin `(count.loss) * (par.β + par.η) + par.η < 1 / 40`),
construct `U.Native` at the full order `quarticFeedbackOrder m depth` (and `m + 2`)
with `meanPrice = 0` and movement sum bounded by `1 * h^(1/2 - 1/40)` before the state. -/
theorem history_primary_native_and_movement
    (atlas : BufferedScalarAtlas L n M) (win : MixedPriceGeometry atlas)
    (par : PhysicalFeedbackParameters n stage) (pos : 0 < levels)
    (m : ℕ) (freq : ℝ) (base atom : Fin levels → ℝ) (an : ∀ t, 0 ≤ atom t)
    (count : ForcingSeedRate)
    (countMargin : (count.loss : ℝ) * (par.β + par.η) + par.η < 1 / 40) :
    let depth := nativeGridFeedbackDepth n stage
    let J := quarticFeedbackOrder m depth
    let τ := par.β + par.η
    let e := blockExponent stage
    ∃ limit : Pos, (limit : ℝ) < 1 ∧
      ∀ site : MixedPhysicalSite Reg L n M,
        site.atlas = atlas → site.window = win.window →
        e + 2 * par.β ≤ site.exponent → site.amplitude ≤ (limit : ℝ) →
      ∀ (family : Fin levels → PhysicalBand n M),
      let h := site.amplitude
      let u := 33 * h ^ (e / 2 - e / 640) / 128
      let s := fun t : Fin levels => (h ^ (e / 4096)) ^ t.val
      let width := fun t : Fin levels => (⟨bandWidth par levels h t.succ.val,
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
      let U := total family s
      ∀ (cover : MixedPrimaryCover site U)
        (center point : Fin (Fintype.card (Label family)) → X)
        (ξ : Fin (Fintype.card (Label family)) → StrongDual ℝ X),
      let owner := cover.source
      cover.countRate ≤ count.coefficient → (cover.loss : ℝ) ≤ (count.loss : ℝ) * τ →
      (∀ j : Fin (Fintype.card (Label family)),
        let t := (read family j).1
        let d := width t
        let ob := site.chart (owner j)
        let O := ball (center j) (8 * u)
        point j ∈ closedBall (center j) (4 * u) ∧
        (∀ x ∈ ob.symm '' cover.body j, x ∈ site.window (owner j) ∧
          ‖ob x - point j‖ ≤ (d : ℝ) * (2 / h ^ par.β)) ∧
        O ⊆ ob.target ∧ 0 ≤ base t ∧ ‖ξ j‖ ≤ freq ∧
        ∃ (weight : ℝ) (f g : M → Y),
          weight ≤ (((d : ℝ) * h ^ par.β) / (d : ℝ)) ^ n * atom t ∧
          U.weight.realField j = Real.sqrt (s t) • Real.sqrt weight • f ∧
          U.weight.imagField j = Real.sqrt (s t) • Real.sqrt weight • g ∧
          SlowPair J (registeredPrimaryWidth d) (point j) (ξ j) O
            (f ∘ (ob.symm : X → M)) (g ∘ (ob.symm : X → M)) (base t * h ^ (-par.η))) →
      ∃ nativeFull : U.Native site.chart site.obs J site.δ,
        (∀ b z, nativeFull.meanPrice b z = 0) ∧
        (∀ b z, z ∈ site.obs b →
          |Real.sqrt h| ^ (1 : ℕ) * ∑ j, nativeFull.wordPrice b z j ≤
            1 * (h ^ (((0 : ℝ) + 1) / 2 - 1 / 40) * site.δ ^ (-3 * (0 : ℝ) / 2))) := by
  intro depth J τ e
  let T := atlas.integerPacketTransitionCost win.window win.closed win.inside J
  have hT1 : 1 ≤ T := (atlas.integerPacketTransitionCost_spec win.window win.closed win.inside J).1
  have hT0 : 0 ≤ T := zero_le_one.trans hT1
  have htr0 : 0 ≤ packetTransitionPrice T J := by unfold packetTransitionPrice; positivity
  let M_base : ℝ := ∑ t : Fin levels, Real.sqrt (atom t) * |base t|
  have hM0 : 0 ≤ M_base := Finset.sum_nonneg fun t _ => mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
  let slotCoeff : ℝ := packetTransitionPrice T J * (2 * spatialPrimaryNativePrice J (max 0 freq) M_base)
  have hslot0 : 0 ≤ slotCoeff := mul_nonneg htr0 (by unfold spatialPrimaryNativePrice; positivity)
  let totalCoeff : ℝ := (count.coefficient : ℝ) * slotCoeff
  have htot0 : 0 ≤ totalCoeff := mul_nonneg count.coefficient.property hslot0
  obtain ⟨limMove, limMoveLt1, payMove⟩ := primary_movement_threshold htot0 countMargin
  obtain ⟨limW, rangeW⟩ := history_velocity_widths (n := n) (stage := stage) (levels := levels) par pos
  refine ⟨⟨min (limMove : ℝ) (limW : ℝ), lt_min limMove.property limW.property⟩,
    (min_le_left _ _).trans_lt limMoveLt1, ?_⟩
  intro site sameAtlas sameWindow expGe entry family h u s width U cover center point ξ owner
    amount loss retained
  have hMove : h ≤ (limMove : ℝ) := entry.trans (min_le_left _ _)
  have hW : h ≤ (limW : ℝ) := entry.trans (min_le_right _ _)
  have hp : 0 < h := site.positive
  have hu1 : h ≤ 1 := site.small
  obtain ⟨_, levelsPaid⟩ := rangeW h hp hW
  have sn : ∀ t : Fin levels, 0 ≤ s t := fun t => pow_nonneg (Real.rpow_nonneg hp.le _) _
  let wordPrice : L → X → Fin (Fintype.card (Label family)) → ℝ := fun b z j =>
    if (site.chart b).symm z ∈ (site.chart (owner j)).symm '' cover.body j then
      slotCoeff * h ^ (-par.η)
    else 0
  have hTrEq : site.atlas.integerPacketTransitionCost site.window site.closed site.inside J = T :=
    transition_eq_of_atlas sameAtlas sameWindow J
  have hboth : ∀ b z, z ∈ site.obs b → ∀ j : Fin (Fintype.card (Label family)),
      NativePacketBound (site.chart b) z J site.δ (U.weight.realField j) (wordPrice b z j) ∧
      NativePacketBound (site.chart b) z J site.δ (U.weight.imagField j) (wordPrice b z j) := by
    intro b z hz j
    let t := (read family j).1
    let d := width t
    let ob := site.chart (owner j)
    let O := ball (center j) (8 * u)
    let body := ob.symm '' cover.body j
    obtain ⟨_, d₀le1, amp, nearby⟩ := levelsPaid t d rfl
    obtain ⟨contact, inBody, target, bn, hf, weight, f, g, wc, re, im, pair⟩ := retained j
    have hd_le_d₀ : (d : ℝ) ≤ (registeredPrimaryWidth d : ℝ) := by
      nlinarith only [registeredPrimaryWidth_sq d, d.property, (registeredPrimaryWidth d).property, sq_nonneg (d : ℝ)]
    have hd1 : (d : ℝ) ≤ 1 := hd_le_d₀.trans d₀le1
    have hband : site.δ ≤ (d : ℝ) ^ 2 := by
      unfold MixedPhysicalSite.δ
      have hsq : (d : ℝ) ^ 2 = h ^ (e + 2 * stepExponent par levels * (t.succ.val : ℝ)) := by
        dsimp only [d, width, bandWidth]
        exact Real.sq_sqrt (Real.rpow_nonneg hp.le _)
      rw [hsq]
      apply Real.rpow_le_rpow_of_exponent_ge hp hu1
      have hlev : (0 : ℝ) < (levels : ℝ) := by exact_mod_cast pos
      have htle : (t.succ.val : ℝ) ≤ (levels : ℝ) := by exact_mod_cast Nat.succ_le_of_lt t.isLt
      have hstep : 2 * stepExponent par levels * (t.succ.val : ℝ) ≤ 2 * par.β := by
        unfold stepExponent
        calc
          2 * (par.β / (levels : ℝ)) * (t.succ.val : ℝ)
              ≤ 2 * (par.β / (levels : ℝ)) * (levels : ℝ) :=
                mul_le_mul_of_nonneg_left htle (mul_nonneg (by norm_num) (div_nonneg par.beta_pos.le hlev.le))
          _ = 2 * par.β := by field_simp [hlev.ne']
      linarith only [expGe, hstep]
    have hgain_nn : 0 ≤ Real.sqrt (s t) * Real.sqrt weight :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hweight_le : weight ≤ atom t := by
      have hfac : ((d : ℝ) * h ^ par.β) / (d : ℝ) = h ^ par.β := by field_simp [d.property.ne']
      rw [hfac] at wc
      exact wc.trans (mul_le_of_le_one_left (an t)
        (pow_le_one₀ (Real.rpow_nonneg hp.le _) (Real.rpow_le_one hp.le hu1 par.beta_pos.le)))
    have hgain_le : Real.sqrt (s t) * Real.sqrt weight ≤ Real.sqrt (atom t) :=
      (mul_le_of_le_one_left (Real.sqrt_nonneg _) ((Real.sqrt_le_sqrt amp.2).trans_eq Real.sqrt_one)).trans
        (Real.sqrt_le_sqrt hweight_le)
    have hK_le : (Real.sqrt (s t) * Real.sqrt weight) * (base t * h ^ (-par.η)) ≤ M_base * h ^ (-par.η) := by
      have hterm : Real.sqrt (atom t) * base t ≤ M_base := by
        have hsing := Finset.single_le_sum (f := fun l : Fin levels => Real.sqrt (atom l) * |base l|)
          (fun l _ => mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) (Finset.mem_univ t)
        rwa [abs_of_nonneg bn] at hsing
      calc
        (Real.sqrt (s t) * Real.sqrt weight) * (base t * h ^ (-par.η))
            = ((Real.sqrt (s t) * Real.sqrt weight) * base t) * h ^ (-par.η) := by ring
        _ ≤ (Real.sqrt (atom t) * base t) * h ^ (-par.η) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hgain_le bn) (Real.rpow_nonneg hp.le _)
        _ ≤ M_base * h ^ (-par.η) :=
              mul_le_mul_of_nonneg_right hterm (Real.rpow_nonneg hp.le _)
    have pairU : SlowPair J (registeredPrimaryWidth d) (point j) (ξ j) O
        (U.weight.realField j ∘ (ob.symm : X → M))
        (U.weight.imagField j ∘ (ob.symm : X → M)) (M_base * h ^ (-par.η)) := by
      have hscaled := history_weighted_slow isOpen_ball pair hgain_nn
      have hreEq : U.weight.realField j ∘ (ob.symm : X → M) =
          (Real.sqrt (s t) * Real.sqrt weight) • (f ∘ (ob.symm : X → M)) := by
        funext x; simp only [comp_apply, re, Pi.smul_apply, smul_smul, t]
      have himEq : U.weight.imagField j ∘ (ob.symm : X → M) =
          (Real.sqrt (s t) * Real.sqrt weight) • (g ∘ (ob.symm : X → M)) := by
        funext x; simp only [comp_apply, im, Pi.smul_apply, smul_smul, t]
      rw [hreEq, himEq]
      exact hscaled.increase hK_le
    have hImSmooth : ContMDiff IM IY ∞ (U.weight.imagField j) := by
      obtain ⟨_, _, himF, _, _⟩ := history_total_fields family s sn j univ (subset_univ _) (subset_univ _)
      rw [himF]
      exact contMDiff_const_rescale _ ((family (read family j).1).primary.imagSmooth (read family j).2) _
    have hbodyInO : ∀ x ∈ body, ob x ∈ O := fun x hx =>
      nearby (center j) (point j) (ob x) contact (inBody x hx).2
    have hobs := observed_native_of_slowPair site (owner j) b body
      (U.weight.realField j) (U.weight.imagField j) (U.weight.realSmooth j) hImSmooth
      (fun x hx => (inBody x hx).1) (cover.realBody j) (cover.imagBody j)
      J d (point j) (ξ j) O isOpen_ball target hbodyInO hd1 hband
      (hf.trans (le_max_right 0 freq)) (mul_nonneg hM0 (Real.rpow_nonneg hp.le _)) pairU z hz
    have hpriceEq : packetTransitionPrice (site.atlas.integerPacketTransitionCost site.window site.closed site.inside J) J *
        (2 * spatialPrimaryNativePrice J (max 0 freq) (M_base * h ^ (-par.η))) =
        slotCoeff * h ^ (-par.η) := by
      rw [hTrEq]
      dsimp only [slotCoeff, spatialPrimaryNativePrice]
      ring
    simpa only [wordPrice, hpriceEq] using hobs
  refine ⟨⟨fun _ _ => 0, wordPrice, fun b z _ => zero_native_packet _ _ _ _, hboth⟩,
    fun _ _ => rfl, ?_⟩
  intro b z hz
  let active := activeIntegerPacketModes site.chart cover.source cover.body b z
  have hsumEq : (∑ j : Fin (Fintype.card (Label family)), wordPrice b z j) =
      (active.card : ℝ) * (slotCoeff * h ^ (-par.η)) := by
    have hf : (∑ j : Fin (Fintype.card (Label family)), wordPrice b z j) =
        ∑ _j ∈ active, (slotCoeff * h ^ (-par.η)) := by
      simp only [wordPrice, active, activeIntegerPacketModes, Finset.sum_filter, owner]
      rfl
    rw [hf, Finset.sum_const, nsmul_eq_mul]
  have hcount : (active.card : ℝ) ≤ (count.coefficient : ℝ) * h ^ (-((count.loss : ℝ) * τ)) := by
    have hc1 := cover.count b z hz
    have hc2 : (cover.countRate : ℝ) ≤ (count.coefficient : ℝ) := NNReal.coe_le_coe.mpr amount
    have hexp : -((count.loss : ℝ) * τ) ≤ -(cover.loss : ℝ) := neg_le_neg loss
    have hpow : h ^ (-(cover.loss : ℝ)) ≤ h ^ (-((count.loss : ℝ) * τ)) :=
      Real.rpow_le_rpow_of_exponent_ge hp hu1 hexp
    exact hc1.trans (mul_le_mul hc2 hpow (Real.rpow_nonneg hp.le _) count.coefficient.property)
  have hsumLe : (∑ j, wordPrice b z j) ≤ totalCoeff * h ^ (-((count.loss : ℝ) * τ + par.η)) := by
    rw [hsumEq]
    calc
      (active.card : ℝ) * (slotCoeff * h ^ (-par.η))
          ≤ ((count.coefficient : ℝ) * h ^ (-((count.loss : ℝ) * τ))) * (slotCoeff * h ^ (-par.η)) :=
            mul_le_mul_of_nonneg_right hcount (mul_nonneg hslot0 (Real.rpow_nonneg hp.le _))
      _ = totalCoeff * (h ^ (-((count.loss : ℝ) * τ)) * h ^ (-par.η)) := by dsimp only [totalCoeff]; ring
      _ = totalCoeff * h ^ (-((count.loss : ℝ) * τ + par.η)) := by
            rw [← Real.rpow_add hp, neg_add]
  exact (mul_le_mul_of_nonneg_left hsumLe (pow_nonneg (abs_nonneg _) _)).trans
    (payMove h site.δ hp hMove)

/-- Construct the complete `SameSitePrimaryPackage` on one installed site `live` from:
- the exact `history_observed_primary` hypotheses (`SlowPair`, `cover`, `family`),
- the pre-state loss margin `(count.loss) * (par.β + par.η) + par.η < 1 / 40`, and
- the per-slot owner-chart homogeneous linear strain estimate at rate `strainCoeff t * h^γ`
  with `13 / 8 + (count.loss) * (par.β + par.η) < γ`.

The single entry threshold `limit : Pos` is chosen before the site, state, family, or cover. -/
theorem exists_same_site_primary_package
    (atlas : BufferedScalarAtlas L n M) (win : MixedPriceGeometry atlas)
    (par : PhysicalFeedbackParameters n stage) (pos : 0 < levels)
    (m : ℕ) (freq : ℝ) (base atom strainCoeff : Fin levels → ℝ)
    (an : ∀ t, 0 ≤ atom t) (snn : ∀ t, 0 ≤ strainCoeff t)
    (count : ForcingSeedRate) (γ : ℝ)
    (countMargin : (count.loss : ℝ) * (par.β + par.η) + par.η < 1 / 40)
    (strainMargin : 13 / 8 + (count.loss : ℝ) * (par.β + par.η) < γ) :
    let depth := nativeGridFeedbackDepth n stage
    let J := quarticFeedbackOrder m depth
    let τ := par.β + par.η
    let e := blockExponent stage
    ∃ limit : Pos, (limit : ℝ) < 1 ∧
      ∀ site : MixedPhysicalSite Reg L n M,
        site.atlas = atlas → site.window = win.window →
        e + 2 * par.β ≤ site.exponent → site.amplitude ≤ (limit : ℝ) →
      ∀ (collar : MaterialPhaseCollar site.atlas site.window)
        (family : Fin levels → PhysicalBand n M),
      let h := site.amplitude
      let u := 33 * h ^ (e / 2 - e / 640) / 128
      let s := fun t : Fin levels => (h ^ (e / 4096)) ^ t.val
      let width := fun t : Fin levels => (⟨bandWidth par levels h t.succ.val,
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
      let U := total family s
      (∀ t p, (family t).wavelength p = (width t : ℝ) ^ 2) →
      ∀ (cover : MixedPrimaryCover site U)
        (center point : Fin (Fintype.card (Label family)) → X)
        (ξ : Fin (Fintype.card (Label family)) → StrongDual ℝ X),
      let owner := cover.source
      let offset := fun j => -(ξ j (point j))
      let φ := historyPad (fun j =>
        (collar.affine site.center site.scale (owner j) (ξ j) (offset j)).phase) 0
      let tune := historyPad (wave family) 1
      let live := site.withMaterialPhases φ tune
      ∀ (mass intensity shape frequency : ℝ≥0),
      1 ≤ mass → 1 ≤ intensity → 1 ≤ shape →
      cover.countRate ≤ count.coefficient → (cover.loss : ℝ) ≤ (count.loss : ℝ) * τ →
      (∀ j : Fin (Fintype.card (Label family)),
        let t := (read family j).1
        let d := width t
        let ob := site.chart (owner j)
        let O := ball (center j) (8 * u)
        point j ∈ closedBall (center j) (4 * u) ∧
        (∀ x ∈ ob.symm '' cover.body j, x ∈ site.window (owner j) ∧
          ‖ob x - point j‖ ≤ (d : ℝ) * (2 / h ^ par.β)) ∧
        O ⊆ ob.target ∧ 0 ≤ base t ∧ ‖ξ j‖ ≤ freq ∧
        ∃ (weight : ℝ) (f g : M → Y),
          weight ≤ (((d : ℝ) * h ^ par.β) / (d : ℝ)) ^ n * atom t ∧
          U.weight.realField j = Real.sqrt (s t) • Real.sqrt weight • f ∧
          U.weight.imagField j = Real.sqrt (s t) • Real.sqrt weight • g ∧
          SlowPair J (registeredPrimaryWidth d) (point j) (ξ j) O
            (f ∘ (ob.symm : X → M)) (g ∘ (ob.symm : X → M)) (base t * h ^ (-par.η)) ∧
          (∀ y ∈ ob '' (ob.symm '' cover.body j), ∀ q ≤ m, ∀ a d' : X,
            site.δ ^ q * ‖iteratedFDeriv ℝ q (fun x => quarticPacketComponent ob a d'
              (linearStrain (I := IM) site.σ site.reference f) x) y‖ ≤
                (strainCoeff t * h ^ γ) * ‖a‖ * ‖d'‖)) →
      let v : Pos := ⟨Real.sqrt (h ^ (e + 2 * par.β)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let chart := returnedVelocityAtlasBudget atlas win.window win.closed win.inside m depth
      let price := sampledPrimarySeedRate count (mass * intensity) shape frequency chart J
      ∃ pkg : SameSitePrimaryPackage live m depth count price v τ,
        pkg.primary.selected = U ∧
        pkg.cover.countRate = cover.countRate ∧
        pkg.cover.loss = cover.loss ∧
        (∀ j : Fin pkg.primary.selected.weight.count, ∃ j' : Fin U.weight.count,
          j.val = j'.val ∧ pkg.cover.primary j = cover.primary j' ∧
          pkg.cover.source j = cover.source j' ∧ pkg.cover.body j = cover.body j') := by
  intro depth J τ e
  obtain ⟨limObs, runObs⟩ := history_observed_primary (M := M) (L := L) par pos m freq base atom an
  obtain ⟨limNat, limNatLt1, runNat⟩ := history_primary_native_and_movement atlas win par pos m freq
    base atom an count countMargin
  let A := gaussianProjectionFactor atlas win.window win.closed win.inside m
  have hA0 : 0 ≤ A := (gaussianProjectionFactor_spec atlas win.window win.closed win.inside m).2.1
  let M_strain : ℝ := ∑ t : Fin levels, Real.sqrt (atom t) * strainCoeff t
  have hMs0 : 0 ≤ M_strain := Finset.sum_nonneg fun t _ => mul_nonneg (Real.sqrt_nonneg _) (snn t)
  let strainSlot : ℝ := A * M_strain
  have hss0 : 0 ≤ strainSlot := mul_nonneg hA0 hMs0
  let strainTotal : ℝ := (count.coefficient : ℝ) * strainSlot
  have hst0 : 0 ≤ strainTotal := mul_nonneg count.coefficient.property hss0
  obtain ⟨limCmp, limCmpLt1, payCmp⟩ := primary_comparison_threshold hst0 strainMargin
  refine ⟨⟨min (min (limObs : ℝ) (limNat : ℝ)) (limCmp : ℝ),
    lt_min (lt_min limObs.property limNat.property) limCmp.property⟩,
    ((min_le_left _ _).trans (min_le_right _ _)).trans_lt limNatLt1, ?_⟩
  intro site sameAtlas sameWindow expGe entry collar family h u s width U scheduled cover center point ξ
    owner offset φ tune live mass intensity shape frequency large thick strong amount loss retained
    v chart price
  have hObs : h ≤ (limObs : ℝ) := entry.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hNat : h ≤ (limNat : ℝ) := entry.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hCmp : h ≤ (limCmp : ℝ) := entry.trans (min_le_right _ _)
  have hp : 0 < h := site.positive
  have hu1 : h ≤ 1 := site.small
  have retainedObs : ∀ j : Fin (Fintype.card (Label family)),
      let t := (read family j).1
      let d := width t
      let ob := site.chart (owner j)
      let O := ball (center j) (8 * u)
      point j ∈ closedBall (center j) (4 * u) ∧
      (∀ x ∈ ob.symm '' cover.body j, x ∈ site.window (owner j) ∧
        ‖ob x - point j‖ ≤ (d : ℝ) * (2 / h ^ par.β)) ∧
      O ⊆ ob.target ∧ 0 ≤ base t ∧ ‖ξ j‖ ≤ freq ∧
      ∃ (weight : ℝ) (f g : M → Y),
        weight ≤ (((d : ℝ) * h ^ par.β) / (d : ℝ)) ^ n * atom t ∧
        U.weight.realField j = Real.sqrt (s t) • Real.sqrt weight • f ∧
        U.weight.imagField j = Real.sqrt (s t) • Real.sqrt weight • g ∧
        SlowPair J (registeredPrimaryWidth d) (point j) (ξ j) O
          (f ∘ (ob.symm : X → M)) (g ∘ (ob.symm : X → M)) (base t * h ^ (-par.η)) := by
    intro j
    obtain ⟨c1, c2, c3, c4, c5, weight, f, g, w1, w2, w3, w4, _⟩ := retained j
    exact ⟨c1, c2, c3, c4, c5, weight, f, g, w1, w2, w3, w4⟩
  have hvel := runObs site hObs collar family scheduled cover center point ξ
    count mass intensity shape frequency large thick strong amount loss retainedObs
  have hchartEq : returnedVelocityAtlasBudget site.atlas site.window site.closed site.inside m depth = chart :=
    velocityBudget_eq_of_atlas sameAtlas sameWindow m depth
  obtain ⟨nativeFull, meanZeroPrice, wordMove⟩ :=
    runNat site sameAtlas sameWindow expGe hNat family cover center point ξ amount loss retainedObs
  have hAEq : gaussianProjectionFactor site.atlas site.window site.closed site.inside m = A :=
    projectionFactor_eq_of_atlas sameAtlas sameWindow m
  let errFee : L → X → ℕ → Fin (Fintype.card (Label family)) → ℝ := fun b z _ j =>
    if (site.chart b).symm z ∈ (site.chart (owner j)).symm '' cover.body j then
      strainSlot * h ^ γ
    else 0
  have hHom : ∀ b z, z ∈ live.obs b → ∀ j k, k ≤ m → ∀ a d' : X,
      Nonempty (QuarticComponentJet (fun y => quarticPacketComponent (live.chart b) a d'
        (linearStrain (I := IM) live.σ live.reference (U.weight.realField j)) y)
        z k live.δ (errFee b z k j * (‖a‖ * ‖d'‖))) := by
    intro b z hz j k hk a d'
    let t := (read family j).1
    let d := width t
    let ob := site.chart (owner j)
    let body := ob.symm '' cover.body j
    obtain ⟨_, inBody, _, _, _, weight, f, _, wc, re, _, _, strainF⟩ := retained j
    have hs_le : s t ≤ 1 :=
      pow_le_one₀ (Real.rpow_nonneg hp.le _)
        (Real.rpow_le_one hp.le hu1 (div_nonneg (blockExponent_pos stage).le (by norm_num)))
    have hweight_le : weight ≤ atom t := by
      have hfac : ((d : ℝ) * h ^ par.β) / (d : ℝ) = h ^ par.β := by field_simp [d.property.ne']
      rw [hfac] at wc
      exact wc.trans (mul_le_of_le_one_left (an t)
        (pow_le_one₀ (Real.rpow_nonneg hp.le _) (Real.rpow_le_one hp.le hu1 par.beta_pos.le)))
    let gain := Real.sqrt (s t) * Real.sqrt weight
    have hgain0 : 0 ≤ gain := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hgain_le : gain ≤ Real.sqrt (atom t) :=
      (mul_le_of_le_one_left (Real.sqrt_nonneg _) ((Real.sqrt_le_sqrt hs_le).trans_eq Real.sqrt_one)).trans
        (Real.sqrt_le_sqrt hweight_le)
    have hreEq : U.weight.realField j = gain • f := by
      rw [re, smul_smul]
    have howner := owner_scaled_strain_bound site (owner j) body (U.weight.realField j) f
      (U.weight.realSmooth j) hgain0 hreEq m (mul_nonneg (snn t) (Real.rpow_nonneg hp.le _))
      (fun x hx => (inBody x hx).1) strainF
    have hcoeff_le : gain * (strainCoeff t * h ^ γ) ≤ M_strain * h ^ γ := by
      have hsing := Finset.single_le_sum (f := fun l : Fin levels => Real.sqrt (atom l) * strainCoeff l)
        (fun l _ => mul_nonneg (Real.sqrt_nonneg _) (snn l)) (Finset.mem_univ t)
      calc
        gain * (strainCoeff t * h ^ γ)
            = (gain * strainCoeff t) * h ^ γ := by ring
        _ ≤ (Real.sqrt (atom t) * strainCoeff t) * h ^ γ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hgain_le (snn t)) (Real.rpow_nonneg hp.le _)
        _ ≤ M_strain * h ^ γ := mul_le_mul_of_nonneg_right hsing (Real.rpow_nonneg hp.le _)
    have hownerM : ∀ y ∈ ob '' body, ∀ q ≤ m, ∀ a₀ d₀ : X,
        site.δ ^ q * ‖iteratedFDeriv ℝ q (fun x => quarticPacketComponent ob a₀ d₀
          (linearStrain (I := IM) site.σ site.reference (U.weight.realField j)) x) y‖ ≤
            (M_strain * h ^ γ) * ‖a₀‖ * ‖d₀‖ := fun y hy q hq a₀ d₀ =>
      (howner y hy q hq a₀ d₀).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff_le (norm_nonneg _)) (norm_nonneg _))
    have hjet := observed_homogeneous_strain_jet site (owner j) b body (U.weight.realField j)
      (U.weight.realSmooth j) (cover.closed j) (fun x hx => (inBody x hx).1) (cover.realBody j)
      m (mul_nonneg hMs0 (Real.rpow_nonneg hp.le _)) hownerM z hz k hk a d'
    have heq : (if (site.chart b).symm z ∈ body then
          gaussianProjectionFactor site.atlas site.window site.closed site.inside m * (M_strain * h ^ γ)
        else 0) = errFee b z k j := by
      rw [hAEq]
      dsimp only [errFee, strainSlot, body]
      split_ifs <;> ring
    change Nonempty (QuarticComponentJet (fun t => quarticPacketComponent (site.chart b) a d'
      (linearStrain (I := IM) site.σ site.reference (U.weight.realField j)) t)
      z k site.δ (errFee b z k j * (‖a‖ * ‖d'‖)))
    rw [← heq]
    exact hjet
  have hCmpSum : ∀ b z, z ∈ live.obs b → ∀ k ≤ m,
      |Real.sqrt live.amplitude| ^ (1 : ℕ) * ∑ j, errFee b z k j ≤ 1 * live.amplitude ^ (2 + 1 / 8 : ℝ) := by
    intro b z hz k _
    let active := activeIntegerPacketModes site.chart cover.source cover.body b z
    have hsumEq : (∑ j : Fin (Fintype.card (Label family)), errFee b z k j) =
        (active.card : ℝ) * (strainSlot * h ^ γ) := by
      have hf : (∑ j : Fin (Fintype.card (Label family)), errFee b z k j) =
          ∑ _j ∈ active, (strainSlot * h ^ γ) := by
        simp only [errFee, active, activeIntegerPacketModes, Finset.sum_filter, owner]
        rfl
      rw [hf, Finset.sum_const, nsmul_eq_mul]
    have hcount : (active.card : ℝ) ≤ (count.coefficient : ℝ) * h ^ (-((count.loss : ℝ) * τ)) := by
      have hc1 := cover.count b z hz
      have hc2 : (cover.countRate : ℝ) ≤ (count.coefficient : ℝ) := NNReal.coe_le_coe.mpr amount
      have hpow : h ^ (-(cover.loss : ℝ)) ≤ h ^ (-((count.loss : ℝ) * τ)) :=
        Real.rpow_le_rpow_of_exponent_ge hp hu1 (neg_le_neg loss)
      exact hc1.trans (mul_le_mul hc2 hpow (Real.rpow_nonneg hp.le _) count.coefficient.property)
    have hsumLe : (∑ j, errFee b z k j) ≤ strainTotal * h ^ (γ - (count.loss : ℝ) * τ) := by
      rw [hsumEq]
      calc
        (active.card : ℝ) * (strainSlot * h ^ γ)
            ≤ ((count.coefficient : ℝ) * h ^ (-((count.loss : ℝ) * τ))) * (strainSlot * h ^ γ) :=
              mul_le_mul_of_nonneg_right hcount (mul_nonneg hss0 (Real.rpow_nonneg hp.le _))
        _ = strainTotal * (h ^ (-((count.loss : ℝ) * τ)) * h ^ γ) := by dsimp only [strainTotal]; ring
        _ = strainTotal * h ^ (γ - (count.loss : ℝ) * τ) := by
              rw [← Real.rpow_add hp, show -((count.loss : ℝ) * τ) + γ = γ - (count.loss : ℝ) * τ by ring]
    exact (mul_le_mul_of_nonneg_left hsumLe (pow_nonneg (abs_nonneg _) _)).trans (payCmp h hp hCmp)
  have hWaveNe : ∀ a : Fin U.weight.count, U.weight.wavelength a ≠ 0 := by
    intro a
    change wave family a ≠ 0
    unfold wave
    rw [scheduled]
    exact pow_ne_zero 2 (width (read family a).1).property.ne'
  have hGrades : m + 2 ≤ J := by unfold J quarticFeedbackOrder; omega
  let primary := primaryComponents_of_homogeneous_bounds live U m 1 1
    nativeFull.wordPrice errFee rfl hWaveNe
    (fun b z hz a => (nativeFull.both b z hz a).1.lower_order hGrades)
    hHom wordMove hCmpSum
  let liveCover := historyInstalledCover φ tune cover
  refine ⟨⟨primary, liveCover, nativeFull, amount, loss, meanZeroPrice, wordMove, ?_⟩,
    rfl, rfl, rfl, fun j => ⟨j, rfl, rfl, rfl, rfl⟩⟩
  intro i b z hz
  have hvi := hvel i b z hz
  rw [hchartEq] at hvi
  exact hvi

private theorem primary_package_of_draw_with_budget
    {Test : Type uTest} [Fintype Test]
    (atlas : BufferedScalarAtlas L n M) (win : MixedPriceGeometry atlas)
    (par : PhysicalFeedbackParameters n stage) (dv : Test → ℕ) (power : Test → Pos)
    (pos : 0 < levels) (maxSheet maxSlot overlap : ℕ)
    (m : ℕ) (freq : ℝ) (base atom strainCoeff : Fin levels → ℝ)
    (an : ∀ t, 0 ≤ atom t) (snn : ∀ t, 0 ≤ strainCoeff t)
    (count : ForcingSeedRate) (γ : ℝ) :
    let depth := nativeGridFeedbackDepth n stage
    let J := quarticFeedbackOrder m depth
    let τ := par.β + par.η
    let e := blockExponent stage
    let roomCap := normalRegionCount n (Fintype.card L) overlap
    let drawCount := samplingGridCountRate n ((levels * roomCap) * maxSheet * maxSlot) 2 dv power
    drawCount.coefficient ≤ count.coefficient →
    drawCount.loss = count.loss →
    (count.loss : ℝ) * τ + par.η < 1 / 40 →
    13 / 8 + (count.loss : ℝ) * τ < γ →
    ∃ limit : Pos, (limit : ℝ) < 1 ∧
      ∀ (site : MixedPhysicalSite Reg L n M),
        site.atlas = atlas → site.window = win.window →
        e + 2 * par.β ≤ site.exponent → site.amplitude ≤ (limit : ℝ) →
      MaterialPhaseCollar site.atlas site.window →
      let h := site.amplitude
      let u : Pos := ⟨33 * h ^ (e / 2 - e / 640) / 128,
        div_pos (mul_pos pos33 (Real.rpow_pos_of_pos site.positive _)) pos128⟩
      let s := fun t : Fin levels => (h ^ (e / 4096)) ^ t.val
      let d := fun t : Fin levels => (⟨bandWidth par levels h t.succ.val,
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
      let step := fun t => (⟨(d t : ℝ) * h ^ par.β,
        mul_pos (d t).property (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
      ∀ {cnt : ℕ} {Room : Type uRoom} [Fintype Room], (Fin cnt ≃ Room) →
        ∀ (owner : Room → L) (center : Room → X),
      (∀ i, closedBall (center i) (4 * (u : ℝ)) ⊆ (site.chart (owner i)).target) →
      (∀ x, (Finset.univ.filter (fun i => x ∈ tsupport
        (materialPhysicalBump (site.chart (owner i)) (center i) u))).card ≤ overlap) →
      ∀ (K : Room → Set X) (compact : ∀ i, IsCompact (K i)) (sheets slots : Room → ℕ),
      (∀ i, sheets i ≤ maxSheet) → (∀ i, slots i ≤ maxSlot) →
      ∀ (family : Fin levels → PhysicalBand n M),
      let label := fun t => HistoryLayerLabels K compact sheets slots (step t)
      let U := total family s
      (∀ t, ∃ (locate : Fin (family t).count ↪ label t)
          (body : Fin (family t).count → Set M), ∀ p,
        let y := locate p
        let z := physicalLatticeSite (step t : ℝ) y.2.2.1.val
        let ob := site.chart (owner y.1)
        let O := ball (center y.1) (8 * (u : ℝ))
        (IsClosed (body p) ∧ body p ⊆ site.window (owner y.1) ∧
          tsupport ((family t).primary.realPosition p) ⊆ body p ∧
          tsupport ((family t).primary.imagPosition p) ⊆ body p ∧
          z ∈ closedBall (center y.1) (4 * (u : ℝ)) ∧
          ∀ x ∈ body p, ‖ob x - z‖ ≤ (d t : ℝ) * (2 / h ^ par.β)) ∧
        (family t).wavelength p = (d t : ℝ) ^ 2 ∧
        ∃ (wt : ℝ) (f g : M → Y),
          wt ∈ Ioc (0 : ℝ) (((step t : ℝ) / d t) ^ n * atom t) ∧
          (family t).primary.realPosition p = Real.sqrt wt • f ∧
          (family t).primary.imagPosition p = Real.sqrt wt • g ∧
          tsupport f ⊆ body p ∧ tsupport g ⊆ body p ∧
          O ⊆ ob.target ∧ 0 ≤ base t ∧
          ∃ ξ : StrongDual ℝ X, ‖ξ‖ ≤ freq ∧
            SlowPair J (registeredPrimaryWidth (d t)) z ξ O
              (f ∘ (ob.symm : X → M)) (g ∘ (ob.symm : X → M)) (base t * h ^ (-par.η)) ∧
            ∀ x ∈ ob '' body p, ∀ q ≤ m, ∀ a d' : X,
              site.δ ^ q * ‖iteratedFDeriv ℝ q (fun w => quarticPacketComponent ob a d'
                (linearStrain (I := IM) site.σ site.reference f) w) x‖ ≤
                  (strainCoeff t * h ^ γ) * ‖a‖ * ‖d'‖) →
      ∀ (mass intensity shape frequency : ℝ≥0),
      1 ≤ mass → 1 ≤ intensity → 1 ≤ shape →
      let v : Pos := ⟨Real.sqrt (h ^ (e + 2 * par.β)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let chart := returnedVelocityAtlasBudget atlas win.window win.closed win.inside m depth
      let price := sampledPrimarySeedRate count (mass * intensity) shape frequency chart J
      ∃ (φ : Reg → M → ℝ) (tune : Reg → ℝ),
        let live := site.withMaterialPhases φ tune
        ∃ pkg : SameSitePrimaryPackage live m depth count price v τ,
          pkg.primary.selected = U ∧
          pkg.cover.countRate = drawCount.coefficient ∧
          (pkg.cover.loss : ℝ) = (drawCount.loss : ℝ) * τ ∧
          (∀ j, pkg.cover.primary j = Sum.inl j.val) := by
  intro depth J τ e roomCap drawCount hcoeffLe hlossEq countMargin strainMargin
  obtain ⟨limDraw, runDraw⟩ := primary_draw_cover.{uRoom} (n := n) (stage := stage) (levels := levels)
    (M := M) (L := L) (Test := Test) par dv power pos maxSheet maxSlot overlap
  obtain ⟨limPkg, limPkgLt1, runPkg⟩ := exists_same_site_primary_package atlas win par pos m freq
    base atom strainCoeff an snn count γ countMargin strainMargin
  refine ⟨⟨min (limDraw : ℝ) (limPkg : ℝ), lt_min limDraw.property limPkg.property⟩,
    (min_le_right _ _).trans_lt limPkgLt1, ?_⟩
  intro site sameAtlas sameWindow expGe entry collar h u s d step cnt Room _ index owner center
    inside many K compact sheets slots hs ha family label U retained mass intensity shape frequency
    large thick strong v chart price
  have hDraw : h ≤ (limDraw : ℝ) := entry.trans (min_le_left _ _)
  have hPkg : h ≤ (limPkg : ℝ) := entry.trans (min_le_right _ _)
  have sn : ∀ t : Fin levels, 0 ≤ s t := fun t => pow_nonneg (Real.rpow_nonneg site.positive.le _) _
  let keep : ∀ t, label t → ℝ → (M → Y) → (M → Y) → Prop := fun t y _ f g =>
    let z := physicalLatticeSite (step t : ℝ) y.2.2.1.val
    let ob := site.chart (owner y.1)
    let O := ball (center y.1) (8 * (u : ℝ))
    O ⊆ ob.target ∧ 0 ≤ base t ∧
    ∃ ξ : StrongDual ℝ X, ‖ξ‖ ≤ freq ∧
      SlowPair J (registeredPrimaryWidth (d t)) z ξ O
        (f ∘ (ob.symm : X → M)) (g ∘ (ob.symm : X → M)) (base t * h ^ (-par.η)) ∧
      ∀ x ∈ ob '' (tsupport f), ∀ q ≤ m, ∀ a d' : X,
        site.δ ^ q * ‖iteratedFDeriv ℝ q (fun w => quarticPacketComponent ob a d'
          (linearStrain (I := IM) site.σ site.reference f) w) x‖ ≤
            (strainCoeff t * h ^ γ) * ‖a‖ * ‖d'‖
  have drawIn : ∀ t, ∃ (locate : Fin (family t).count ↪ label t)
      (body : Fin (family t).count → Set M), ∀ p,
      let y := locate p
      let z := physicalLatticeSite (step t : ℝ) y.2.2.1.val
      (IsClosed (body p) ∧ body p ⊆ site.window (owner y.1) ∧
        tsupport ((family t).primary.realPosition p) ⊆ body p ∧
        tsupport ((family t).primary.imagPosition p) ⊆ body p ∧
        z ∈ closedBall (center y.1) (4 * (u : ℝ)) ∧
        ∀ x ∈ body p, ‖site.chart (owner y.1) x - z‖ ≤ (d t : ℝ) * (2 / h ^ par.β)) ∧
      (family t).wavelength p = (d t : ℝ) ^ 2 ∧
      ∃ (wt : ℝ) (f g : M → Y),
        wt ∈ Ioc (0 : ℝ) (((step t : ℝ) / d t) ^ n * atom t) ∧
        (family t).primary.realPosition p = Real.sqrt wt • f ∧
        (family t).primary.imagPosition p = Real.sqrt wt • g ∧
        tsupport f ⊆ body p ∧ tsupport g ⊆ body p ∧ keep t y wt f g := by
    intro t
    obtain ⟨locate, body, hp⟩ := retained t
    refine ⟨locate, body, fun p => ?_⟩
    obtain ⟨h1, h2, wt, f, g, w1, w2, w3, w4, w5, hO, hb, ξ, hξ, hsp, hstr⟩ := hp p
    exact ⟨h1, h2, wt, f, g, w1, w2, w3, w4, w5, hO, hb, ξ, hξ, hsp,
      fun x hx => hstr x (Set.image_mono w4 hx)⟩
  obtain ⟨slot, scheduled, cover, srcEq, primEq, rateEq, lossEq, slotsInfo⟩ :=
    runDraw site hDraw index owner center u rfl inside many K compact sheets slots hs ha
      family s atom sn keep drawIn
  let ix := historyRetainedIndex family slot
  let room := fun i => index (ix i).2.1
  let point := fun i => physicalLatticeSite (step (ix i).1 : ℝ) (ix i).2.2.2.1.val
  have exXi : ∀ j : Fin (Fintype.card (Label family)),
      ∃ ξ : StrongDual ℝ X,
        let t := (read family j).1
        let ob := site.chart (cover.source j)
        let O := ball (center (room j)) (8 * (u : ℝ))
        O ⊆ ob.target ∧ 0 ≤ base t ∧ ‖ξ‖ ≤ freq ∧
        ∃ (wt : ℝ) (f g : M → Y),
          wt ≤ (((d t : ℝ) * h ^ par.β) / (d t : ℝ)) ^ n * atom t ∧
          U.weight.realField j = Real.sqrt (s t) • Real.sqrt wt • f ∧
          U.weight.imagField j = Real.sqrt (s t) • Real.sqrt wt • g ∧
          SlowPair J (registeredPrimaryWidth (d t)) (point j) ξ O
            (f ∘ (ob.symm : X → M)) (g ∘ (ob.symm : X → M)) (base t * h ^ (-par.η)) ∧
          ∀ x ∈ ob '' (ob.symm '' cover.body j), ∀ q ≤ m, ∀ a d' : X,
            site.δ ^ q * ‖iteratedFDeriv ℝ q (fun w => quarticPacketComponent ob a d'
              (linearStrain (I := IM) site.σ site.reference f) w) x‖ ≤
                (strainCoeff t * h ^ γ) * ‖a‖ * ‖d'‖ := by
    intro j
    obtain ⟨_, inBody, _, _, wt, f, g, hwt, hre, him, htf, _, hO, hb, ξ, hξ, hsp, hstr⟩ := slotsInfo j
    have hsrcJ : cover.source j = owner (room j) := congrFun srcEq j
    refine ⟨ξ, ?_⟩
    rw [hsrcJ]
    refine ⟨hO, hb, hξ, wt, f, g, hwt.2, hre, him, hsp, ?_⟩
    have hInSrc : (site.chart (owner (room j))).symm '' cover.body j ⊆ (site.chart (owner (room j))).source := by
      intro p hp
      have hp' : p ∈ (site.chart (cover.source j)).symm '' cover.body j := by rwa [hsrcJ]
      exact site.inside _ (inBody p hp').1
    exact owner_strain_of_tsupport site (owner (room j))
      ((site.chart (owner (room j))).symm '' cover.body j) f m
      (mul_nonneg (snn _) (Real.rpow_nonneg site.positive.le _)) hInSrc hstr
  choose ξ hξSpec using exXi
  let offset := fun j => -(ξ j (point j))
  let φ := historyPad (fun j =>
    (collar.affine site.center site.scale (cover.source j) (ξ j) (offset j)).phase) 0
  let tune := historyPad (wave family) 1
  have hrateLe : cover.countRate ≤ count.coefficient := by rw [rateEq]; exact hcoeffLe
  have hlossLe : (cover.loss : ℝ) ≤ (count.loss : ℝ) * τ := by rw [lossEq, hlossEq]
  obtain ⟨pkg, hsel, hrate, hloss, hslots⟩ := runPkg site sameAtlas sameWindow expGe hPkg collar family scheduled
    cover (fun j => center (room j)) point ξ mass intensity shape frequency large thick strong
    hrateLe hlossLe (fun j => by
      obtain ⟨hpt, hbd, _, _, _⟩ := slotsInfo j
      have hsrcJ : cover.source j = owner (room j) := congrFun srcEq j
      obtain ⟨hO, hb, hξ, wt, f, g, hwt, hre, him, hsp, hstr⟩ := hξSpec j
      refine ⟨hpt, ?_, hO, hb, hξ, wt, f, g, hwt, hre, him, hsp, hstr⟩
      intro x hx
      have hbdx := hbd x hx
      rw [hsrcJ]
      exact hbdx)
  refine ⟨φ, tune, pkg, hsel, ?_, ?_, ?_⟩
  · rw [hrate]; exact rateEq
  · rw [hloss]; exact lossEq
  · intro j
    obtain ⟨j', hjv, hpr, _, _⟩ := hslots j
    rw [hpr, primEq j', ← hjv]

/-- End-to-end primary installation from a finite room partition and layer family
(combining `primary_draw_cover`, `historyInstalledCover`, `history_observed_primary`,
and `exists_same_site_primary_package`) at the single installed site `live`. -/
theorem exists_same_site_primary_package_of_draw
    {Test : Type uTest} [Fintype Test]
    (atlas : BufferedScalarAtlas L n M) (win : MixedPriceGeometry atlas)
    (par : PhysicalFeedbackParameters n stage) (dv : Test → ℕ) (power : Test → Pos)
    (pos : 0 < levels) (maxSheet maxSlot overlap : ℕ)
    (m : ℕ) (freq : ℝ) (base atom strainCoeff : Fin levels → ℝ)
    (an : ∀ t, 0 ≤ atom t) (snn : ∀ t, 0 ≤ strainCoeff t) (γ : ℝ) :
    let depth := nativeGridFeedbackDepth n stage
    let J := quarticFeedbackOrder m depth
    let τ := par.β + par.η
    let e := blockExponent stage
    let roomCap := normalRegionCount n (Fintype.card L) overlap
    let count := samplingGridCountRate n ((levels * roomCap) * maxSheet * maxSlot) 2 dv power
    (count.loss : ℝ) * τ + par.η < 1 / 40 →
    13 / 8 + (count.loss : ℝ) * τ < γ →
    ∃ limit : Pos, (limit : ℝ) < 1 ∧
      ∀ (site : MixedPhysicalSite Reg L n M),
        site.atlas = atlas → site.window = win.window →
        e + 2 * par.β ≤ site.exponent → site.amplitude ≤ (limit : ℝ) →
      MaterialPhaseCollar site.atlas site.window →
      let h := site.amplitude
      let u : Pos := ⟨33 * h ^ (e / 2 - e / 640) / 128,
        div_pos (mul_pos pos33 (Real.rpow_pos_of_pos site.positive _)) pos128⟩
      let s := fun t : Fin levels => (h ^ (e / 4096)) ^ t.val
      let d := fun t : Fin levels => (⟨bandWidth par levels h t.succ.val,
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
      let step := fun t => (⟨(d t : ℝ) * h ^ par.β,
        mul_pos (d t).property (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
      ∀ {cnt : ℕ} {Room : Type uRoom} [Fintype Room], (Fin cnt ≃ Room) →
        ∀ (owner : Room → L) (center : Room → X),
      (∀ i, closedBall (center i) (4 * (u : ℝ)) ⊆ (site.chart (owner i)).target) →
      (∀ x, (Finset.univ.filter (fun i => x ∈ tsupport
        (materialPhysicalBump (site.chart (owner i)) (center i) u))).card ≤ overlap) →
      ∀ (K : Room → Set X) (compact : ∀ i, IsCompact (K i)) (sheets slots : Room → ℕ),
      (∀ i, sheets i ≤ maxSheet) → (∀ i, slots i ≤ maxSlot) →
      ∀ (family : Fin levels → PhysicalBand n M),
      let label := fun t => HistoryLayerLabels K compact sheets slots (step t)
      let U := total family s
      (∀ t, ∃ (locate : Fin (family t).count ↪ label t)
          (body : Fin (family t).count → Set M), ∀ p,
        let y := locate p
        let z := physicalLatticeSite (step t : ℝ) y.2.2.1.val
        let ob := site.chart (owner y.1)
        let O := ball (center y.1) (8 * (u : ℝ))
        (IsClosed (body p) ∧ body p ⊆ site.window (owner y.1) ∧
          tsupport ((family t).primary.realPosition p) ⊆ body p ∧
          tsupport ((family t).primary.imagPosition p) ⊆ body p ∧
          z ∈ closedBall (center y.1) (4 * (u : ℝ)) ∧
          ∀ x ∈ body p, ‖ob x - z‖ ≤ (d t : ℝ) * (2 / h ^ par.β)) ∧
        (family t).wavelength p = (d t : ℝ) ^ 2 ∧
        ∃ (wt : ℝ) (f g : M → Y),
          wt ∈ Ioc (0 : ℝ) (((step t : ℝ) / d t) ^ n * atom t) ∧
          (family t).primary.realPosition p = Real.sqrt wt • f ∧
          (family t).primary.imagPosition p = Real.sqrt wt • g ∧
          tsupport f ⊆ body p ∧ tsupport g ⊆ body p ∧
          O ⊆ ob.target ∧ 0 ≤ base t ∧
          ∃ ξ : StrongDual ℝ X, ‖ξ‖ ≤ freq ∧
            SlowPair J (registeredPrimaryWidth (d t)) z ξ O
              (f ∘ (ob.symm : X → M)) (g ∘ (ob.symm : X → M)) (base t * h ^ (-par.η)) ∧
            ∀ x ∈ ob '' body p, ∀ q ≤ m, ∀ a d' : X,
              site.δ ^ q * ‖iteratedFDeriv ℝ q (fun w => quarticPacketComponent ob a d'
                (linearStrain (I := IM) site.σ site.reference f) w) x‖ ≤
                  (strainCoeff t * h ^ γ) * ‖a‖ * ‖d'‖) →
      ∀ (mass intensity shape frequency : ℝ≥0),
      1 ≤ mass → 1 ≤ intensity → 1 ≤ shape →
      let v : Pos := ⟨Real.sqrt (h ^ (e + 2 * par.β)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let chart := returnedVelocityAtlasBudget atlas win.window win.closed win.inside m depth
      let price := sampledPrimarySeedRate count (mass * intensity) shape frequency chart J
      ∃ (φ : Reg → M → ℝ) (tune : Reg → ℝ),
        let live := site.withMaterialPhases φ tune
        ∃ pkg : SameSitePrimaryPackage live m depth count price v τ,
          pkg.primary.selected = U ∧
          pkg.cover.countRate = count.coefficient ∧
          (pkg.cover.loss : ℝ) = (count.loss : ℝ) * τ ∧
          (∀ j, pkg.cover.primary j = Sum.inl j.val) :=
  primary_package_of_draw_with_budget atlas win par dv power pos maxSheet maxSlot overlap
    m freq base atom strainCoeff an snn
    (samplingGridCountRate n ((levels * normalRegionCount n (Fintype.card L) overlap) * maxSheet * maxSlot) 2 dv power)
    γ le_rfl rfl

end PublicPackage

section MenuAndFailureCompatibility

private abbrev primaryBridgeMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev primaryBridgeMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev primaryBridgeMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

private abbrev primaryBridgeMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

attribute [local instance 2300] primaryBridgeMapNorm primaryBridgeMapSeminorm
  primaryBridgeMapSpace primaryBridgeMapOpNorm

variable {n q : ℕ} {M idx S F J : Type*}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [Fintype idx] [DecidableEq idx] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ, CriticalEmbedding.E (criticalDim n))
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-- For any `pricedGridParameters`, the primary loss margin
`(cost.primaryCount.loss) * (par.β + par.η) + par.η < 1 / 40` holds unconditionally. -/
theorem pricedGridParameters_primary_loss_margin
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F)
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (r m : ℕ) (rates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts) :
    let par := pricedGridParameters (κ := Reg) (q := q) j dual basis atlas win r m rates cost
    (cost.primaryCount.loss : ℝ) * (par.β + par.η) + par.η < 1 / 40 := by
  intro par
  have hres := nativeGridFeedbackParameters_reserve (κ := Reg) («ι» := idx) (q := q) (M := M)
    j dual basis r m (fun i => (rates i).buffered)
    (cost.physicalAtlasPrices atlas win.window win.closed win.inside r m)
    (nativeGridCountRate idx n) 0 ((cost.primaryCount.loss : ℝ) * (par.β + par.η)) le_rfl
  change 0 + (((0 : Fin 3).val + 2 : ℕ) : ℝ) * ((cost.primaryCount.loss : ℝ) * (par.β + par.η)) +
      (((prepaidGridBook (κ := Reg) («ι» := idx) (q := q) (M := M)
        j dual basis m (nativeGridFeedbackDepth n r) (fun i => (rates i).buffered)
        (cost.physicalAtlasPrices atlas win.window win.closed win.inside r m)
        (nativeGridCountRate idx n)).1 0).loss : ℝ) * (par.β + par.η) ≤ 1 / 40 at hres
  have hseed : 0 ≤ (((prepaidGridBook (κ := Reg) («ι» := idx) (q := q) (M := M)
      j dual basis m (nativeGridFeedbackDepth n r) (fun i => (rates i).buffered)
      (cost.physicalAtlasPrices atlas win.window win.closed win.inside r m)
      (nativeGridCountRate idx n)).1 0).loss : ℝ) * (par.β + par.η) :=
    mul_nonneg (NNReal.coe_nonneg _) (add_nonneg par.beta_pos.le par.eta_pos.le)
  have h2loss : 2 * ((cost.primaryCount.loss : ℝ) * (par.β + par.η)) ≤ 1 / 40 := by
    have hcoeff : (((0 : Fin 3).val + 2 : ℕ) : ℝ) = 2 := by norm_num
    rw [zero_add, hcoeff] at hres
    linarith only [hres, hseed]
  have heta : par.η < blockExponent r / 400000 :=
    (history_priced_reserve (κ := Reg) (q := q) j dual basis atlas win r m rates cost).1
  have hblk : blockExponent r ≤ 1 / 32768 := blockExponent_le r
  linarith only [h2loss, heta, hblk]

/-- Installing the purchase block exponent and integer clocks preserves the atlas, windows,
charts, observations, reference map, demand tensor, normalized map, slope, amplitude, and
all three `ForcingJet` Hessian estimates from `MeasuredRadialExecution`. -/
theorem measured_radial_hessian_jets_on_installed_site
    (site : MixedPhysicalSite Reg idx n M) (r : ℕ)
    (par : PhysicalFeedbackParameters n r)
    (φ : Reg → M → ℝ) (tune : Reg → ℝ) :
    let base := site.withBlockExponent r par.β par.beta_pos.le par.fine_width
    let live := base.withMaterialPhases φ tune
    live.atlas = site.atlas ∧ live.window = site.window ∧
    live.chart = site.chart ∧ live.obs = site.obs ∧
    live.reference = site.reference ∧ live.demand = site.demand ∧
    live.G = site.G ∧ live.σ = site.σ ∧ live.amplitude = site.amplitude ∧
    live.exponent = blockExponent r + 2 * par.β ∧
    live.δ = site.amplitude ^ (blockExponent r + 2 * par.β) ∧
    ∀ (order : ℕ) (b early late : ℝ),
      (∀ i : idx, ∀ ell : Pos, (ell : ℝ) ≤ b →
        let current := (site.scale : ℝ)⁻¹ •
          (site.reference ∘ ((site.chart i).symm : X → M))
        let Hessian := site.slope⁻¹ • ShapeResponse.rawHessian current
        ForcingJet order ell (site.chart i).target (site.obs i) Hessian
          (early + 2 + 1 + max 0 late) ∧
        ∀ k, k + 1 ≤ order →
          ForcingJet k ell (site.chart i).target (site.obs i)
            (fderiv ℝ Hessian) (early + 2 + 1) ∧
          ∀ (center : X) (body : Set X) (radius : ℝ), (ell : ℝ) ≤ radius →
            (∀ y ∈ body, segment ℝ center y ⊆ site.obs i) →
            (∀ y ∈ body, ‖y - center‖ ≤ radius) →
            ForcingJet (k + 1) ell (site.chart i).target body
              (Hessian - fun _ => Hessian center) ((early + 2 + 1) * radius)) →
      ∀ i : idx, ∀ ell : Pos, (ell : ℝ) ≤ b →
        let current := (live.scale : ℝ)⁻¹ •
          (live.reference ∘ ((live.chart i).symm : X → M))
        let Hessian := live.slope⁻¹ • ShapeResponse.rawHessian current
        ForcingJet order ell (live.chart i).target (live.obs i) Hessian
          (early + 2 + 1 + max 0 late) ∧
        ∀ k, k + 1 ≤ order →
          ForcingJet k ell (live.chart i).target (live.obs i)
            (fderiv ℝ Hessian) (early + 2 + 1) ∧
          ∀ (center : X) (body : Set X) (radius : ℝ), (ell : ℝ) ≤ radius →
            (∀ y ∈ body, segment ℝ center y ⊆ live.obs i) →
            (∀ y ∈ body, ‖y - center‖ ≤ radius) →
            ForcingJet (k + 1) ell (live.chart i).target body
              (Hessian - fun _ => Hessian center) ((early + 2 + 1) * radius) := by
  intro base live
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ _ h => h⟩

private theorem menu_receipt_primary_budget
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F)
    (ag : BufferedScalarAtlas idx n M)
    (geometry : MixedPriceGeometry ag)
    (collar : MaterialPhaseCollar ag geometry.window)
    {Tag : Type uTag} {Test : Type uTest} [Fintype Tag] [Fintype Test]
    {orders : ℕ → SamplingOrders} {loss : ℕ → SamplingLosses Test} {minimum : ℕ → ℝ}
    {raw : ℕ → Pos} {metric : Pos} {menu : HistoryMenu Tag Test} {required : HistoryFloor}
    {r k : ℕ} {plan : SpatialGridPriceBook}
    (receipt : MenuReceipt (q := q) j dual basis ag geometry collar orders loss minimum raw metric
      (HistoryMenu.withPrimaryUnit menu) required r k plan)
    {levels : ℕ} (maxSheet maxSlot overlap : ℕ)
    (roomCapFit : (levels * normalRegionCount n (Fintype.card idx) overlap) * maxSheet * maxSlot ≤
      (HistoryMenu.tariff (HistoryMenu.withPrimaryUnit menu) r (plan.quoteHistory r) k).multiplicity *
      (HistoryMenu.tariff (HistoryMenu.withPrimaryUnit menu) r (plan.quoteHistory r) k).nodes) :
    let m := samplingGrade r
    let depth := nativeGridFeedbackDepth n r
    let J₀ := quarticFeedbackOrder m depth
    let common := HistoryMenu.tariff (HistoryMenu.withPrimaryUnit menu) r (plan.quoteHistory r) k
    let rawRates := fun i => MaterialGridKernelCosts.rates basis (plan.inverse r i)
    let par := pricedGridParameters (κ := Reg) (q := q) j dual basis ag geometry r m rawRates (plan.seed r)
    let τ := par.β + par.η
    let R := fun i => (rawRates i).buffered
    let cost := (plan.seed r).physicalAtlasPrices ag geometry.window geometry.closed geometry.inside r m
    let book := prepaidGridBook (κ := Reg) («ι» := idx) (q := q) (M := M)
      j dual basis m depth R cost (nativeGridCountRate idx n)
    let chart := returnedVelocityAtlasBudget ag geometry.window geometry.closed geometry.inside m depth
    let roomCap := normalRegionCount n (Fintype.card idx) overlap
    let drawCount := samplingGridCountRate n ((levels * roomCap) * maxSheet * maxSlot) 2
      (loss r).dimension (loss r).exponent
    1 ≤ common.mass ∧ 1 ≤ common.intensity ∧ 1 ≤ common.shape ∧
    drawCount.coefficient ≤ (plan.seed r).primaryCount.coefficient ∧
    drawCount.loss = (plan.seed r).primaryCount.loss ∧
    book.2 0 = sampledPrimarySeedRate (plan.seed r).primaryCount
      (common.mass * common.intensity) common.shape common.frequency chart J₀ ∧
    ((plan.seed r).primaryCount.loss : ℝ) * τ + par.η < 1 / 40 := by
  intro m depth J₀ common rawRates par τ R cost book chart roomCap drawCount
  obtain ⟨hmass, hint, hshape, hcountEq, hbook0, _, _⟩ :=
    MenuReceipt.primary_grid (q := q) j dual basis ag geometry collar receipt
  refine ⟨hmass, hint, hshape, ?_, ?_, hbook0,
    pricedGridParameters_primary_loss_margin (q := q) j dual basis ag geometry r m rawRates (plan.seed r)⟩
  · rw [hcountEq]
    simp only [drawCount, samplingGridCountRate_coefficient]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr roomCapFit) bot_le
  · rw [hcountEq]
    simp only [drawCount, samplingGridCountRate_loss]

/-- Same-site primary installation conclusion on the block-exponent site
`baseSite := site.withBlockExponent r par.β ...`, given fixed early feedback parameters `par`,
count budget `count`, velocity seed rate `price`, and owner-chart linear strain exponent `γ`.
Produces a pre-state threshold `limit < 1` and, for every room partition and layer family
satisfying `primary_draw_cover` + `SlowPair` + owner-chart homogeneous linear strain bounds,
a complete `SameSitePrimaryPackage` on `live := baseSite.withMaterialPhases φ tune` preserving
`demand`, `reference`, `chart`, and `obs`. -/
def SameSiteBlockDrawInstallable
    (ag : BufferedScalarAtlas idx n M) (geometry : MixedPriceGeometry ag)
    {r levels : ℕ} (m : ℕ) (par : PhysicalFeedbackParameters n r)
    (maxSheet maxSlot overlap : ℕ)
    (freq : ℝ) (base atom strainCoeff : Fin levels → ℝ)
    (count price : ForcingSeedRate) (γ : ℝ) : Prop :=
  let depth := nativeGridFeedbackDepth n r
  let J₀ := quarticFeedbackOrder m depth
  let τ := par.β + par.η
  let e := blockExponent r
  ∃ limit : Pos, (limit : ℝ) < 1 ∧
    ∀ (site : MixedPhysicalSite Reg idx n M),
      site.atlas = ag → site.window = geometry.window →
      site.amplitude ≤ (limit : ℝ) →
    let baseSite := site.withBlockExponent r par.β par.beta_pos.le par.fine_width
    let h := site.amplitude
    let u : Pos := ⟨33 * h ^ (e / 2 - e / 640) / 128,
      div_pos (mul_pos pos33 (Real.rpow_pos_of_pos site.positive _)) pos128⟩
    let s := fun t : Fin levels => (h ^ (e / 4096)) ^ t.val
    let d := fun t : Fin levels => (⟨bandWidth par levels h t.succ.val,
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
    let step := fun t => (⟨(d t : ℝ) * h ^ par.β,
      mul_pos (d t).property (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
    ∀ {cnt : ℕ} {Room : Type uRoom} [Fintype Room], (Fin cnt ≃ Room) →
      ∀ (owner : Room → idx) (center : Room → X),
    (∀ i, closedBall (center i) (4 * (u : ℝ)) ⊆ (site.chart (owner i)).target) →
    (∀ x, (Finset.univ.filter (fun i => x ∈ tsupport
      (materialPhysicalBump (site.chart (owner i)) (center i) u))).card ≤ overlap) →
    ∀ (K : Room → Set X) (compact : ∀ i, IsCompact (K i)) (sheets slots : Room → ℕ),
    (∀ i, sheets i ≤ maxSheet) → (∀ i, slots i ≤ maxSlot) →
    ∀ (family : Fin levels → PhysicalBand n M),
    let label := fun t => HistoryLayerLabels K compact sheets slots (step t)
    let U := total family s
    (∀ t, ∃ (locate : Fin (family t).count ↪ label t)
        (body : Fin (family t).count → Set M), ∀ p,
      let y := locate p
      let z := physicalLatticeSite (step t : ℝ) y.2.2.1.val
      let ob := site.chart (owner y.1)
      let O := ball (center y.1) (8 * (u : ℝ))
      (IsClosed (body p) ∧ body p ⊆ site.window (owner y.1) ∧
        tsupport ((family t).primary.realPosition p) ⊆ body p ∧
        tsupport ((family t).primary.imagPosition p) ⊆ body p ∧
        z ∈ closedBall (center y.1) (4 * (u : ℝ)) ∧
        ∀ x ∈ body p, ‖ob x - z‖ ≤ (d t : ℝ) * (2 / h ^ par.β)) ∧
      (family t).wavelength p = (d t : ℝ) ^ 2 ∧
      ∃ (wt : ℝ) (f g : M → Y),
        wt ∈ Ioc (0 : ℝ) (((step t : ℝ) / d t) ^ n * atom t) ∧
        (family t).primary.realPosition p = Real.sqrt wt • f ∧
        (family t).primary.imagPosition p = Real.sqrt wt • g ∧
        tsupport f ⊆ body p ∧ tsupport g ⊆ body p ∧
        O ⊆ ob.target ∧ 0 ≤ base t ∧
        ∃ ξ : StrongDual ℝ X, ‖ξ‖ ≤ freq ∧
          SlowPair J₀ (registeredPrimaryWidth (d t)) z ξ O
            (f ∘ (ob.symm : X → M)) (g ∘ (ob.symm : X → M)) (base t * h ^ (-par.η)) ∧
          ∀ x ∈ ob '' body p, ∀ q' ≤ m, ∀ a d' : X,
            baseSite.δ ^ q' * ‖iteratedFDeriv ℝ q' (fun w => quarticPacketComponent ob a d'
              (linearStrain (I := IM) site.σ site.reference f) w) x‖ ≤
                (strainCoeff t * h ^ γ) * ‖a‖ * ‖d'‖) →
    let v : Pos := ⟨Real.sqrt (h ^ (e + 2 * par.β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    ∃ (φ : Reg → M → ℝ) (tune : Reg → ℝ),
      let live := baseSite.withMaterialPhases φ tune
      ∃ pkg : SameSitePrimaryPackage live m depth count price v τ,
        pkg.primary.selected = U ∧
        live.demand = site.demand ∧ live.reference = site.reference ∧
        live.chart = site.chart ∧ live.obs = site.obs ∧
        (∀ j', pkg.cover.primary j' = Sum.inl j'.val)

private theorem primary_package_of_block_draw
    {Test : Type uTest} [Fintype Test]
    (ag : BufferedScalarAtlas idx n M) (geometry : MixedPriceGeometry ag)
    (collar : MaterialPhaseCollar ag geometry.window)
    {r levels : ℕ} (m : ℕ) (par : PhysicalFeedbackParameters n r)
    (dv : Test → ℕ) (power : Test → Pos)
    (pos : 0 < levels) (maxSheet maxSlot overlap : ℕ)
    (freq : ℝ) (base atom strainCoeff : Fin levels → ℝ)
    (an : ∀ t, 0 ≤ atom t) (snn : ∀ t, 0 ≤ strainCoeff t)
    (count price : ForcingSeedRate) (mass intensity shape frequency : ℝ≥0) (γ : ℝ) :
    let depth := nativeGridFeedbackDepth n r
    let J₀ := quarticFeedbackOrder m depth
    let τ := par.β + par.η
    let chart := returnedVelocityAtlasBudget ag geometry.window geometry.closed geometry.inside m depth
    let roomCap := normalRegionCount n (Fintype.card idx) overlap
    let drawCount := samplingGridCountRate n ((levels * roomCap) * maxSheet * maxSlot) 2 dv power
    1 ≤ mass → 1 ≤ intensity → 1 ≤ shape →
    drawCount.coefficient ≤ count.coefficient →
    drawCount.loss = count.loss →
    price = sampledPrimarySeedRate count (mass * intensity) shape frequency chart J₀ →
    (count.loss : ℝ) * τ + par.η < 1 / 40 →
    13 / 8 + (count.loss : ℝ) * τ < γ →
    SameSiteBlockDrawInstallable ag geometry m par maxSheet maxSlot overlap
      freq base atom strainCoeff count price γ := by
  intro depth J₀ τ chart roomCap drawCount hmass hint hshape hcoeffLe hlossEq hprice
    countMargin strainMargin
  obtain ⟨lim, limLt1, run⟩ := primary_package_of_draw_with_budget
    ag geometry par dv power pos maxSheet maxSlot overlap
    m freq base atom strainCoeff an snn count γ hcoeffLe hlossEq countMargin strainMargin
  dsimp only [SameSiteBlockDrawInstallable]
  refine ⟨lim, limLt1, ?_⟩
  intro site sameAtlas sameWindow entry cnt Room _ index owner center
    inside many K compact sheets slots hs ha family retained
  let baseSite := site.withBlockExponent r par.β par.beta_pos.le par.fine_width
  let collarBase : MaterialPhaseCollar baseSite.atlas baseSite.window :=
    transportCollar sameAtlas sameWindow collar
  obtain ⟨φ, tune, pkg, hsel, _, _, hprim⟩ := run baseSite sameAtlas sameWindow le_rfl entry
    collarBase index owner center inside many K compact sheets slots hs ha family retained
    mass intensity shape frequency hmass hint hshape
  exact ⟨φ, tune, pkg.withPrice hprice.symm, hsel, rfl, rfl, rfl, rfl, hprim⟩

/-- Unified same-site primary installation connecting:
1. a prepaid `MenuReceipt` from `GridSecondPrimaryMenu` (fixing `par`, `count = (plan.seed r).primaryCount`,
   and `book.2 0` before the failure state),
2. a failed/reached site `site` with `MeasuredRadialFailure` forcing Hessian jets, and
3. a finite room partition + layer family (`primary_draw_cover` + `SlowPair` + owner-chart
   homogeneous linear strain bound),

into a single `SameSitePrimaryPackage` on `live` with:
- `primary : PrimaryFeedbackComponents live m 1 1` and `QuarticComponentSolve ... 0 0 ... 1 1 {U.weight}`,
- `cover : MixedPrimaryCover live U` bounded by `(plan.seed r).primaryCount`,
- `nativeFull : U.Native live.chart live.obs (quarticFeedbackOrder m depth) live.δ` (and `m + 2`),
- `observedVelocityWindow` matching `book.2 0` for all `i : Fin 3`,
- exact preservation of `live.demand = site.demand` and all `MeasuredRadialFailure` Hessian jets. -/
theorem exists_same_site_primary_package_at_menu_and_failure
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F)
    (ag : BufferedScalarAtlas idx n M)
    (geometry : MixedPriceGeometry ag)
    (collar : MaterialPhaseCollar ag geometry.window)
    {Tag : Type uTag} {Test : Type uTest} [Fintype Tag] [Fintype Test]
    {orders : ℕ → SamplingOrders} {loss : ℕ → SamplingLosses Test} {minimum : ℕ → ℝ}
    {raw : ℕ → Pos} {metric : Pos} {menu : HistoryMenu Tag Test} {required : HistoryFloor}
    {r k : ℕ} {plan : SpatialGridPriceBook}
    (receipt : MenuReceipt (q := q) j dual basis ag geometry collar orders loss minimum raw metric
      (HistoryMenu.withPrimaryUnit menu) required r k plan)
    {levels : ℕ} (pos : 0 < levels) (maxSheet maxSlot overlap : ℕ)
    (roomCapFit : (levels * normalRegionCount n (Fintype.card idx) overlap) * maxSheet * maxSlot ≤
      (HistoryMenu.tariff (HistoryMenu.withPrimaryUnit menu) r (plan.quoteHistory r) k).multiplicity *
      (HistoryMenu.tariff (HistoryMenu.withPrimaryUnit menu) r (plan.quoteHistory r) k).nodes)
    (freq : ℝ) (base atom strainCoeff : Fin levels → ℝ)
    (an : ∀ t, 0 ≤ atom t) (snn : ∀ t, 0 ≤ strainCoeff t) (γ : ℝ) :
    let m := samplingGrade r
    let depth := nativeGridFeedbackDepth n r
    let rawRates := fun i => MaterialGridKernelCosts.rates basis (plan.inverse r i)
    let par := pricedGridParameters (κ := Reg) (q := q) j dual basis ag geometry r m rawRates (plan.seed r)
    let τ := par.β + par.η
    let R := fun i => (rawRates i).buffered
    let cost := (plan.seed r).physicalAtlasPrices ag geometry.window geometry.closed geometry.inside r m
    let book := prepaidGridBook (κ := Reg) («ι» := idx) (q := q) (M := M)
      j dual basis m depth R cost (nativeGridCountRate idx n)
    13 / 8 + ((plan.seed r).primaryCount.loss : ℝ) * τ < γ →
    SameSiteBlockDrawInstallable ag geometry m par maxSheet maxSlot overlap
      freq base atom strainCoeff (plan.seed r).primaryCount (book.2 0) γ := by
  intro m depth rawRates par τ R cost book strainMargin
  let common := HistoryMenu.tariff (HistoryMenu.withPrimaryUnit menu) r (plan.quoteHistory r) k
  obtain ⟨hmass, hint, hshape, hcoeffLe, hlossEq, hbook0, hcountMargin⟩ :=
    menu_receipt_primary_budget (q := q) j dual basis ag geometry collar receipt
      maxSheet maxSlot overlap roomCapFit
  exact primary_package_of_block_draw ag geometry collar m par
    (loss r).dimension (loss r).exponent pos maxSheet maxSlot overlap
    freq base atom strainCoeff an snn (plan.seed r).primaryCount (book.2 0)
    common.mass common.intensity common.shape common.frequency γ
    hmass hint hshape hcoeffLe hlossEq hbook0 hcountMargin strainMargin

end MenuAndFailureCompatibility

end CriticalEmbedding.Feedback.PhysicalBand
