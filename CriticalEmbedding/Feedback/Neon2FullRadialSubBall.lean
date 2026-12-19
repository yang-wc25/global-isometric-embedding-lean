import CriticalEmbedding.Feedback.Neon2TransportSubBallKernels

/-!
# Full-Coordinate Convex Sub-Ball Affine Shrink, Open-Strata Pushforward & Resonance Gap

Generalizes the sub-ball affine shrink from angular coordinates alone to the **full** radial-angular
compact convex body `K ⊆ A` (such as `radialMomentBody arity = Set.univ.pi (fun j =>
nativeRadialBody (nativeSamplingUnitBall (arity j)))`, where BOTH angular and radial coordinates
enter `MaterialHaarRoom.fieldRatio` at scale `a = (radius / 2) * h ^ par.β`!).

## Main Results
1. `addHaar_convex_diff_interior_eq_zero`: For any compact convex `K ⊆ A` with `0 ∈ interior K`
   and any add-Haar measure `μ`, `μ (K \ interior K) = 0`.
2. `convex_half_subBall_mapsTo`: For `t₀ ∈ (1 / 2 : ℝ) • K` and `0 < ρ ≤ 1 / 2`, the full
   affine shrink `φ(x) = t₀ + ρ • x` maps `K → K` and `interior K → interior K`.
3. `convex_subBall_open_and_measure`: For `ν = compactMaterialHaar K μ` and any open `U ⊆ K`,
   `U_sub = φ_sub '' (U ∩ interior)` is open in `K` with exact Haar mass
   `ν U_sub = ENNReal.ofReal (ρ ^ Module.finrank ℝ A) * ν U`, and every `y ∈ U_sub` pulls back to
   `x ∈ U` with `y = φ_sub x`.
4. `convex_subBall_integral_eq`: Exact change of variables
   `(ν.real (Set.range φ_sub))⁻¹ • ∫ y in Set.range φ_sub, f y ∂ν = (ν.real univ)⁻¹ • ∫ x, f (φ_sub x) ∂ν`,
   linking sub-ball quadrature directly to `subBall_average_perturbation_le` and
   `subBall_cone_margin_of_perturbation`!
5. `exists_fullRadial_resonanceFree_subBall`: Consumes `ordinary_ratio_sheet_failure` verbatim on
   `compactMaterialHaar (K j) (μ j)` and produces pure Stage-A constants `(c_sep, c_sub, c_gap)`
   and per-room centers `t₀ j ∈ (1 / 2 : ℝ) • K j` giving uniform resonance gap `c_gap * a` over
   ALL `z ∈ ball z₀ t_room` and ALL `u ∈ K j` (both angular and radial coordinates simultaneously!).
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1200000

open Set Function Filter Metric MeasureTheory Pointwise
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2FullRadialSubBall

open CriticalEmbedding CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint
open CriticalEmbedding.Feedback.Neon2SubBallQuadrature
open CriticalEmbedding.Feedback.Neon2TransportSubBallKernels

/-! ## Section 1: Compact Convex Sub-Ball Affine Shrink & Measure/Integral Scaling -/

section ConvexSubBall

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A]

/-- For any compact convex `K ⊆ A` with `0 ∈ interior K` and any add-Haar measure `μ`, the
boundary `K \ interior K` has measure zero. -/
theorem addHaar_convex_diff_interior_eq_zero (μ : Measure A) [μ.IsAddHaarMeasure]
    {K : Set A} (hK : IsCompact K) (hConv : Convex ℝ K) (hZero : (0 : A) ∈ interior K) :
    μ (K \ interior K) = 0 := by
  have hFin : μ K ≠ (⊤ : ℝ≥0∞) := hK.measure_lt_top.ne
  have hEq : μ (interior K) = μ K := by
    apply le_antisymm (measure_mono interior_subset)
    have hSeq (k : ℕ) :
        ENNReal.ofReal ((1 - 1 / ((k : ℝ) + 2)) ^ Module.finrank ℝ A) * μ K ≤ μ (interior K) := by
      set c : ℝ := 1 - 1 / ((k : ℝ) + 2)
      have hcpos : 0 < c := by
        dsimp only [c]
        have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hlt : 1 / ((k : ℝ) + 2) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        linarith
      have hclt : c < 1 := by
        dsimp only [c]
        have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
        linarith
      have hSub : (c⁻¹ • ·) ⁻¹' K ⊆ interior K := by
        intro x hx
        have hcx : c⁻¹ • x ∈ K := hx
        let U : Set A := (fun y : A => x + (1 - c) • y) '' interior K
        have hOpenU : IsOpen U := by
          have hHomeo : IsOpenMap (fun y : A => x + (1 - c) • y) :=
            (Homeomorph.addLeft x).isOpenMap.comp (Homeomorph.smulOfNeZero (1 - c) (by linarith)).isOpenMap
          exact hHomeo _ isOpen_interior
        have hUsub : U ⊆ K := by
          rintro _ ⟨y, hy, rfl⟩
          have hyK : y ∈ K := interior_subset hy
          have hEqComb : x + (1 - c) • y = c • (c⁻¹ • x) + (1 - c) • y := by
            rw [smul_inv_smul₀ hcpos.ne']
          change x + (1 - c) • y ∈ K
          rw [hEqComb]
          exact hConv hcx hyK hcpos.le (by linarith) (by ring)
        have hxU : x ∈ U := ⟨0, hZero, by simp⟩
        exact (IsOpen.subset_interior_iff hOpenU).mpr hUsub hxU
      have hMap : μ ((c⁻¹ • ·) ⁻¹' K) = ENNReal.ofReal (c ^ Module.finrank ℝ A) * μ K := by
        have hM := Measure.map_apply (μ := μ) (measurable_const_smul c⁻¹) hK.measurableSet
        rw [Measure.map_addHaar_smul μ (inv_ne_zero hcpos.ne')] at hM
        have hNorm : |((c⁻¹) ^ Module.finrank ℝ A)⁻¹| = c ^ Module.finrank ℝ A := by
          rw [inv_pow, inv_inv, abs_of_pos (pow_pos hcpos _)]
        rw [hNorm] at hM
        simpa only [Measure.smul_apply, smul_eq_mul] using hM.symm
      exact hMap ▸ measure_mono hSub
    have hTend : Tendsto (fun k : ℕ =>
        ENNReal.ofReal ((1 - 1 / ((k : ℝ) + 2)) ^ Module.finrank ℝ A) * μ K)
        atTop (𝓝 (1 * μ K)) := by
      refine ENNReal.Tendsto.mul_const ?_ (Or.inr hFin)
      have hBase : Tendsto (fun k : ℕ => (1 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (𝓝 (1 - 0)) := by
        refine tendsto_const_nhds.sub ?_
        have hInf : Tendsto (fun k : ℕ => (k : ℝ) + 2) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        exact tendsto_const_nhds.div_atTop hInf
      have hPow : Tendsto (fun k : ℕ => (1 - 1 / ((k : ℝ) + 2)) ^ Module.finrank ℝ A) atTop (𝓝 1) := by
        simpa only [sub_zero, one_pow] using hBase.pow (Module.finrank ℝ A)
      have hComp := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hPow
      simpa only [Function.comp_def, ENNReal.ofReal_one] using hComp
    rw [one_mul] at hTend
    exact le_of_tendsto hTend (Eventually.of_forall hSeq)
  rw [measure_sdiff interior_subset isOpen_interior.measurableSet.nullMeasurableSet
    ((measure_mono interior_subset).trans_lt hFin.lt_top).ne, hEq, tsub_self]

/-- Full-coordinate affine shrink `x ↦ t₀ + ρ • x` maps any convex `K` with `0 ∈ K` into `K`
(and `interior K` into `interior K`) whenever `t₀ ∈ (1 / 2 : ℝ) • K` and `0 < ρ ≤ 1 / 2`. -/
theorem convex_half_subBall_mapsTo {K : Set A} (hConv : Convex ℝ K) (hZero : (0 : A) ∈ K)
    {t₀ : A} (ht₀ : t₀ ∈ (1 / 2 : ℝ) • K) {ρ : ℝ} (hρpos : 0 < ρ) (hρle : ρ ≤ 1 / 2) :
    MapsTo (fun x : A => t₀ + ρ • x) K K ∧
    MapsTo (fun x : A => t₀ + ρ • x) (interior K) (interior K) := by
  obtain ⟨u, huK, rfl⟩ := ht₀
  have hMapsK : MapsTo (fun x : A => (1 / 2 : ℝ) • u + ρ • x) K K := by
    intro x hx
    have h2ρ : (2 * ρ) • x ∈ K := by
      have hEq : (2 * ρ) • x = (2 * ρ) • x + (1 - 2 * ρ) • (0 : A) := by simp
      rw [hEq]
      exact hConv hx hZero (by linarith) (by linarith) (by ring)
    have hComb : (1 / 2 : ℝ) • u + ρ • x = (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • ((2 * ρ) • x) := by
      rw [smul_smul]; ring_nf
    change (1 / 2 : ℝ) • u + ρ • x ∈ K
    rw [hComb]
    exact hConv huK h2ρ (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hMapsK, ?_⟩
  have hOpenMap : IsOpenMap (fun x : A => (1 / 2 : ℝ) • u + ρ • x) :=
    (Homeomorph.addLeft ((1 / 2 : ℝ) • u)).isOpenMap.comp (Homeomorph.smulOfNeZero ρ hρpos.ne').isOpenMap
  have hOpenImg : IsOpen ((fun x : A => (1 / 2 : ℝ) • u + ρ • x) '' interior K) :=
    hOpenMap _ isOpen_interior
  have hSubK : (fun x : A => (1 / 2 : ℝ) • u + ρ • x) '' interior K ⊆ K := by
    rintro _ ⟨x, hx, rfl⟩
    exact hMapsK (interior_subset hx)
  intro x hx
  exact (IsOpen.subset_interior_iff hOpenImg).mpr hSubK ⟨x, hx, rfl⟩

/-- **Full-Coordinate Open-Strata Pushforward & Pullback on Compact Convex `K`**:
Pushes any open `U ⊆ K` into an open sub-ball stratum `U_sub ⊆ K` with exact Haar measure
`ν U_sub = ENNReal.ofReal (ρ ^ Module.finrank ℝ A) * ν U`, and pulls back every `y ∈ U_sub`
to `x ∈ U` with `y.val = t₀ + ρ • x.val`! -/
theorem convex_subBall_open_and_measure (μ : Measure A) [μ.IsAddHaarMeasure]
    {K : Set A} (hK : IsCompact K) (hConv : Convex ℝ K) (hZero : (0 : A) ∈ interior K)
    {t₀ : A} (ht₀ : t₀ ∈ (1 / 2 : ℝ) • K) {ρ : ℝ} (hρpos : 0 < ρ) (hρle : ρ ≤ 1 / 2)
    (U : Set K) (hUopen : IsOpen U) :
    let ν := compactMaterialHaar K μ
    let hMaps := (convex_half_subBall_mapsTo hConv (interior_subset hZero) ht₀ hρpos hρle).1
    let φ : K → K := fun x => ⟨t₀ + ρ • x.val, hMaps x.property⟩
    let U_sub : Set K := φ '' (U ∩ {x : K | x.val ∈ interior K})
    IsOpen U_sub ∧
    ν U_sub = ENNReal.ofReal (ρ ^ Module.finrank ℝ A) * ν U ∧
    (∀ y ∈ U_sub, ∃ x ∈ U, y = φ x) := by
  intro ν hMaps φ U_sub
  let H : A ≃ₜ A := (Homeomorph.smulOfNeZero ρ hρpos.ne').trans (Homeomorph.addLeft t₀)
  obtain ⟨W, hWopen, hWpre⟩ := isOpen_induced_iff.mp hUopen
  have hIntOpen : IsOpen (W ∩ interior K) := hWopen.inter isOpen_interior
  have hImgOpen : IsOpen (H '' (W ∩ interior K)) := H.isOpenMap _ hIntOpen
  have hPreEq : (Subtype.val : K → A) ⁻¹' (H '' (W ∩ interior K)) = U_sub := by
    ext y
    constructor
    · rintro ⟨x, ⟨hxW, hxInt⟩, hxEq⟩
      refine ⟨⟨x, interior_subset hxInt⟩, ⟨?_, hxInt⟩, ?_⟩
      · rw [← hWpre]; exact hxW
      · exact Subtype.ext hxEq
    · rintro ⟨x, ⟨hxU, hxInt⟩, rfl⟩
      refine ⟨x.val, ⟨?_, hxInt⟩, rfl⟩
      rw [← hWpre] at hxU; exact hxU
  have hOpenSub : IsOpen U_sub := by
    rw [← hPreEq]
    exact hImgOpen.preimage continuous_subtype_val
  -- Exact add-Haar measure scaling
  have hMapInv : Measure.map H.symm μ = ENNReal.ofReal (ρ ^ Module.finrank ℝ A) • μ := by
    have hComp : (H.symm : A → A) = (fun x : A => ρ⁻¹ • x) ∘ (fun x : A => x + (-t₀)) := by
      funext x
      exact H.symm_apply_eq.mpr (by
        change x = t₀ + ρ • (ρ⁻¹ • (x + -t₀))
        rw [smul_inv_smul₀ hρpos.ne']
        abel)
    rw [hComp, ← Measure.map_map (measurable_const_smul ρ⁻¹) (measurable_add_const (-t₀)),
      map_add_right_eq_self μ (-t₀), Measure.map_addHaar_smul μ (inv_ne_zero hρpos.ne')]
    have hNorm : |((ρ⁻¹) ^ Module.finrank ℝ A)⁻¹| = ρ ^ Module.finrank ℝ A := by
      rw [inv_pow, inv_inv, abs_of_pos (pow_pos hρpos _)]
    rw [hNorm]
  have hPush := (compactMaterialHaar_spec K μ hK).2
  have hEmbed : MeasurableEmbedding (Subtype.val : K → A) := MeasurableEmbedding.subtype_coe hK.measurableSet
  have hNuVal (S : Set K) (hSmeas : MeasurableSet S) : ν S = μ ((Subtype.val : K → A) '' S) := by
    have h1 := congrArg (fun m : Measure A => m ((Subtype.val : K → A) '' S)) hPush
    rw [Measure.map_apply hEmbed.measurable (hEmbed.measurableSet_image.mpr hSmeas),
      Set.preimage_image_eq S Subtype.val_injective,
      Measure.restrict_apply (hEmbed.measurableSet_image.mpr hSmeas)] at h1
    have hSubK : (Subtype.val : K → A) '' S ⊆ K := by rintro _ ⟨x, _, rfl⟩; exact x.property
    rw [Set.inter_eq_left.mpr hSubK] at h1
    exact h1
  have hValUsub : (Subtype.val : K → A) '' U_sub = H '' (W ∩ interior K) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [← hPreEq] at hz; exact hz
    · intro hy
      obtain ⟨x, ⟨hxW, hxInt⟩, rfl⟩ := hy
      refine ⟨⟨H x, hMaps (interior_subset hxInt)⟩, ?_, rfl⟩
      rw [← hPreEq]; exact ⟨x, ⟨hxW, hxInt⟩, rfl⟩
  have hValU : (Subtype.val : K → A) '' U = W ∩ K := by
    ext y
    constructor
    · rintro ⟨x, hxU, rfl⟩
      rw [← hWpre] at hxU; exact ⟨hxU, x.property⟩
    · rintro ⟨hyW, hyK⟩
      exact ⟨⟨y, hyK⟩, by rw [← hWpre]; exact hyW, rfl⟩
  have hBoundaryZero : μ ((W ∩ K) \ (W ∩ interior K)) = 0 := by
    have hSub : (W ∩ K) \ (W ∩ interior K) ⊆ K \ interior K := fun y hy =>
      ⟨hy.1.2, fun h => hy.2 ⟨hy.1.1, h⟩⟩
    exact measure_mono_null hSub (addHaar_convex_diff_interior_eq_zero μ hK hConv hZero)
  have hEqInt : μ (W ∩ interior K) = μ (W ∩ K) := by
    have hSub : W ∩ interior K ⊆ W ∩ K := fun y hy => ⟨hy.1, interior_subset hy.2⟩
    have hUnion : (W ∩ interior K) ∪ ((W ∩ K) \ (W ∩ interior K)) = W ∩ K := union_sdiff_cancel hSub
    rw [← hUnion, measure_union disjoint_sdiff_self_right
      ((hWopen.measurableSet.inter hK.measurableSet).diff hIntOpen.measurableSet),
      hBoundaryZero, add_zero]
  have hMeasUsub : ν U_sub = ENNReal.ofReal (ρ ^ Module.finrank ℝ A) * ν U := by
    rw [hNuVal U_sub hOpenSub.measurableSet, hNuVal U hUopen.measurableSet, hValUsub, hValU]
    have hImgEq : H '' (W ∩ interior K) = H.symm ⁻¹' (W ∩ interior K) := H.image_eq_preimage_symm _
    rw [hImgEq, ← Measure.map_apply H.symm.continuous.measurable hIntOpen.measurableSet,
      hMapInv, Measure.smul_apply, smul_eq_mul, hEqInt]
  refine ⟨hOpenSub, hMeasUsub, ?_⟩
  rintro y ⟨x, ⟨hxU, _⟩, rfl⟩
  exact ⟨x, hxU, rfl⟩

/-- Exact pushforward of `ν = compactMaterialHaar K μ` under `φ(x) = t₀ + ρ • x` equals
`ENNReal.ofReal (ρ ^ Module.finrank ℝ A)⁻¹ • ν.restrict (Set.range φ)`, yielding the exact
normalized average identity for `subBall_average_perturbation_le`! -/
theorem convex_subBall_integral_eq {E_out : Type*}
    [NormedAddCommGroup E_out] [NormedSpace ℝ E_out] [CompleteSpace E_out]
    (μ : Measure A) [μ.IsAddHaarMeasure]
    {K : Set A} (hK : IsCompact K) (hConv : Convex ℝ K) (hZero : (0 : A) ∈ interior K)
    {t₀ : A} (ht₀ : t₀ ∈ (1 / 2 : ℝ) • K) {ρ : ℝ} (hρpos : 0 < ρ) (hρle : ρ ≤ 1 / 2)
    (f : K → E_out) :
    let ν := compactMaterialHaar K μ
    let hMaps := (convex_half_subBall_mapsTo hConv (interior_subset hZero) ht₀ hρpos hρle).1
    let φ : K → K := fun x => ⟨t₀ + ρ • x.val, hMaps x.property⟩
    let K_sub : Set K := Set.range φ
    0 < ν K_sub ∧ ν K_sub ≠ ⊤ ∧ MeasurableSet K_sub ∧
    0 < ν univ ∧ ν univ ≠ ⊤ ∧
    (ν.real K_sub)⁻¹ • (∫ y in K_sub, f y ∂ν) = (ν.real univ)⁻¹ • (∫ x : K, f (φ x) ∂ν) := by
  intro ν hMaps φ K_sub
  let H : A ≃ₜ A := (Homeomorph.smulOfNeZero ρ hρpos.ne').trans (Homeomorph.addLeft t₀)
  let c : ℝ≥0∞ := ENNReal.ofReal (ρ ^ Module.finrank ℝ A)
  have hcPos : 0 < c := ENNReal.ofReal_pos.mpr (pow_pos hρpos _)
  have hcFin : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hEmbed : MeasurableEmbedding (Subtype.val : K → A) := MeasurableEmbedding.subtype_coe hK.measurableSet
  have hPush := (compactMaterialHaar_spec K μ hK).2
  have hNuVal (S : Set K) (hSmeas : MeasurableSet S) : ν S = μ ((Subtype.val : K → A) '' S) := by
    have h1 := congrArg (fun m : Measure A => m ((Subtype.val : K → A) '' S)) hPush
    rw [Measure.map_apply hEmbed.measurable (hEmbed.measurableSet_image.mpr hSmeas),
      Set.preimage_image_eq S Subtype.val_injective,
      Measure.restrict_apply (hEmbed.measurableSet_image.mpr hSmeas)] at h1
    have hSubK : (Subtype.val : K → A) '' S ⊆ K := by rintro _ ⟨x, _, rfl⟩; exact x.property
    rw [Set.inter_eq_left.mpr hSubK] at h1
    exact h1
  have hφCont : Continuous φ :=
    (continuous_const.add (continuous_const.smul continuous_subtype_val)).subtype_mk _
  have hφInj : Function.Injective φ := fun x₁ x₂ h =>
    Subtype.ext (H.injective (congrArg Subtype.val h))
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hKsubComp : IsCompact K_sub := isCompact_range hφCont
  have hKsubMeas : MeasurableSet K_sub := hKsubComp.isClosed.measurableSet
  have hMapInv : Measure.map H.symm μ = c • μ := by
    have hComp : (H.symm : A → A) = (fun x : A => ρ⁻¹ • x) ∘ (fun x : A => x + (-t₀)) := by
      funext x
      exact H.symm_apply_eq.mpr (by
        change x = t₀ + ρ • (ρ⁻¹ • (x + -t₀))
        rw [smul_inv_smul₀ hρpos.ne']
        abel)
    rw [hComp, ← Measure.map_map (measurable_const_smul ρ⁻¹) (measurable_add_const (-t₀)),
      map_add_right_eq_self μ (-t₀), Measure.map_addHaar_smul μ (inv_ne_zero hρpos.ne')]
    have hNorm : |((ρ⁻¹) ^ Module.finrank ℝ A)⁻¹| = ρ ^ Module.finrank ℝ A := by
      rw [inv_pow, inv_inv, abs_of_pos (pow_pos hρpos _)]
    rw [hNorm]
  have hMapφ : c • Measure.map φ ν = ν.restrict K_sub := by
    ext S hSmeas
    rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hφCont.measurable hSmeas,
      Measure.restrict_apply hSmeas, hNuVal (φ ⁻¹' S) (hφCont.measurable hSmeas),
      hNuVal (S ∩ K_sub) (hSmeas.inter hKsubMeas)]
    have hValEq : (Subtype.val : K → A) '' (S ∩ K_sub) = H '' ((Subtype.val : K → A) '' (φ ⁻¹' S)) := by
      ext y
      constructor
      · rintro ⟨z, ⟨hzS, ⟨x, rfl⟩⟩, rfl⟩
        exact ⟨x.val, ⟨x, hzS, rfl⟩, rfl⟩
      · rintro ⟨a, ⟨x, hxS, rfl⟩, rfl⟩
        exact ⟨φ x, ⟨hxS, ⟨x, rfl⟩⟩, rfl⟩
    rw [hValEq, H.image_eq_preimage_symm,
      ← Measure.map_apply H.symm.continuous.measurable (hEmbed.measurableSet_image.mpr (hφCont.measurable hSmeas)),
      hMapInv, Measure.smul_apply, smul_eq_mul]
  have hUnivPos : 0 < ν univ := by
    rw [hNuVal univ MeasurableSet.univ]
    have hValUniv : (Subtype.val : K → A) '' (univ : Set K) = K := by
      ext y; simp
    rw [hValUniv]
    exact (isOpen_interior.measure_pos μ ⟨0, hZero⟩).trans_le (measure_mono interior_subset)
  have hUnivFin : ν univ ≠ ⊤ := by
    rw [hNuVal univ MeasurableSet.univ]
    have hValUniv : (Subtype.val : K → A) '' (univ : Set K) = K := by ext y; simp
    rw [hValUniv]
    exact hK.measure_lt_top.ne
  have hKsubMass : ν K_sub = c * ν univ := by
    have h1 := congrArg (fun m : Measure K => m univ) hMapφ
    rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hφCont.measurable MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at h1
    exact h1.symm
  have hKsubPos : 0 < ν K_sub := by rw [hKsubMass]; exact ENNReal.mul_pos hcPos.ne' hUnivPos.ne'
  have hKsubFin : ν K_sub ≠ ⊤ := by rw [hKsubMass]; exact ENNReal.mul_ne_top hcFin hUnivFin
  refine ⟨hKsubPos, hKsubFin, hKsubMeas, hUnivPos, hUnivFin, ?_⟩
  have hIntEq : ∫ y in K_sub, f y ∂ν = c.toReal • ∫ x : K, f (φ x) ∂ν := by
    have hEmbφ : MeasurableEmbedding φ := (hφCont.isClosedEmbedding hφInj).measurableEmbedding
    rw [← hMapφ, integral_smul_measure, hEmbφ.integral_map f]
  have hRealMass : ν.real K_sub = c.toReal * ν.real univ := by
    change (ν K_sub).toReal = c.toReal * (ν univ).toReal
    rw [hKsubMass, ENNReal.toReal_mul]
  have hcRealPos : 0 < c.toReal := ENNReal.toReal_pos hcPos.ne' hcFin
  rw [hIntEq, hRealMass, mul_inv, smul_smul]
  congr 1
  field_simp [hcRealPos.ne']

end ConvexSubBall

/-! ## Section 2: Full-Coordinate Multi-Sheet Resonance-Free Sub-Ball -/

section FullRadialResonance

/-- **Full-Coordinate Multi-Sheet Resonance-Free Sub-Ball Selection**:
Consumes `ordinary_ratio_sheet_failure` **verbatim** on `compactMaterialHaar (K j) (μ j)`
(where each `K j ⊆ W j` is compact, convex, with `0 ∈ interior (K j)` and bounded by `M_K`),
and produces pure Stage-A constants `(c_sep, c_sub, c_gap)` and per-room centers
`t₀ j ∈ (1 / 2 : ℝ) • K j` giving uniform resonance separation `c_gap * a` across ALL
`z ∈ ball z₀ t_room` and ALL `u ∈ K j` (shrinking BOTH angular and radial coordinates simultaneously!). -/
theorem exists_fullRadial_resonanceFree_subBall {k : ℕ} {X : Type*} [PseudoMetricSpace X]
    {W : Fin k → Type*}
    [∀ j, NormedAddCommGroup (W j)] [∀ j, NormedSpace ℝ (W j)]
    [∀ j, FiniteDimensional ℝ (W j)] [∀ j, MeasurableSpace (W j)] [∀ j, BorelSpace (W j)]
    (μ : ∀ j : Fin k, Measure (W j)) [∀ j, (μ j).IsAddHaarMeasure]
    (K : ∀ j : Fin k, Set (W j))
    (hKcomp : ∀ j, IsCompact (K j)) (hKconv : ∀ j, Convex ℝ (K j))
    (hKzero : ∀ j, (0 : W j) ∈ interior (K j))
    (M_K B_ord M_minus L_t : ℝ) (B_res : ℕ)
    (hMK : 0 < M_K) (hKrad : ∀ j, ∀ u ∈ K j, ‖u‖ ≤ M_K)
    (hBord : 0 < B_ord) (hMpos : 0 < M_minus) (hLt : 0 ≤ L_t) :
    ∃ c_sep c_sub c_gap : ℝ,
      0 < c_sep ∧ 0 < c_sub ∧ c_sub ≤ 1 / 2 ∧ 0 < c_gap ∧
      ∀ (z₀ : X) (t_room a : ℝ), 0 < t_room → 0 < a →
      ∀ (ratio plus minus : ∀ j : Fin k, X × W j → ℝ) (L_z : ℝ),
        (∀ j, compactMaterialHaar (K j) (μ j)
            (spectralFailure (fun θ : K j => ratio j (z₀, θ.val)) (c_sep * a)) ≤
              ENNReal.ofReal (B_ord * c_sep)) →
        (∀ j, ∀ p ∈ ball z₀ t_room ×ˢ K j,
          minus j p < 0 ∧ M_minus ≤ |minus j p| ∧ ratio j p = plus j p / |minus j p|) →
        (∀ j, ∀ z ∈ ball z₀ t_room, ∀ θ₀ ∈ (1 / 2 : ℝ) • K j, ∀ θ ∈ K j,
          |ratio j (z, θ) - ratio j (z₀, θ₀)| ≤ L_z * t_room + L_t * a * dist θ θ₀) →
        L_z * t_room ≤ (c_sep * a) / (4 * ((B_res : ℝ) + 1) ^ 3) →
        ∃ t₀ : ∀ j : Fin k, W j,
          (∀ j, t₀ j ∈ (1 / 2 : ℝ) • K j) ∧
          ∀ ρ_sub : ℝ, 0 < ρ_sub → ρ_sub ≤ c_sub →
            (∀ j, MapsTo (fun u : W j => t₀ j + ρ_sub • u) (K j) (K j)) ∧
            ∀ j, ∀ z ∈ ball z₀ t_room, ∀ u ∈ K j, ∀ u₁ ≤ B_res, ∀ v₁ ≤ B_res,
              let p : X × W j := (z, t₀ j + ρ_sub • u)
              c_gap * a ≤ |((u₁ : ℝ) + 1) * plus j p + ((v₁ : ℝ) + 1) * minus j p| ∧
              ((u₁ : ℝ) + 1) * plus j p + ((v₁ : ℝ) + 1) * minus j p ≠ 0 := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hkPos
  · refine ⟨1, 1 / 2, 1, zero_lt_one, by norm_num, le_rfl, zero_lt_one,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨fun j => j.elim0, fun j => j.elim0,
        fun _ _ _ => ⟨fun j => j.elim0, fun j => j.elim0⟩⟩⟩
  let ν := fun j : Fin k => compactMaterialHaar (K j) (μ j)
  let Hsub := fun j : Fin k => {θ : K j | θ.val ∈ (1 / 2 : ℝ) • K j}
  have hHalfPos (j : Fin k) : 0 < (ν j).real (Hsub j) := by
    have hHalfSub : (1 / 2 : ℝ) • K j ⊆ K j := by
      rintro _ ⟨u, hu, rfl⟩
      have hEq : (1 / 2 : ℝ) • u = (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • (0 : W j) := by simp
      change (1 / 2 : ℝ) • u ∈ K j
      rw [hEq]
      exact hKconv j hu (interior_subset (hKzero j)) (by norm_num) (by norm_num) (by norm_num)
    have hCompHalf : IsCompact ((1 / 2 : ℝ) • K j) :=
      (hKcomp j).image (continuous_const_smul (1 / 2 : ℝ))
    have hPush := (compactMaterialHaar_spec (K j) (μ j) (hKcomp j)).2
    have hEmb : MeasurableEmbedding (Subtype.val : K j → W j) := MeasurableEmbedding.subtype_coe (hKcomp j).measurableSet
    have hVal : ν j (Hsub j) = μ j ((1 / 2 : ℝ) • K j) := by
      have h1 := congrArg (fun m : Measure (W j) => m ((1 / 2 : ℝ) • K j)) hPush
      rw [Measure.map_apply hEmb.measurable hCompHalf.measurableSet,
        Measure.restrict_apply hCompHalf.measurableSet, Set.inter_eq_left.mpr hHalfSub] at h1
      exact h1
    have hOpenHalf : IsOpen ((1 / 2 : ℝ) • interior (K j)) :=
      (Homeomorph.smulOfNeZero (1 / 2 : ℝ) (by norm_num)).isOpenMap _ isOpen_interior
    have hZeroHalf : (0 : W j) ∈ (1 / 2 : ℝ) • interior (K j) := ⟨0, hKzero j, by simp⟩
    have hPosM : 0 < μ j ((1 / 2 : ℝ) • K j) :=
      (hOpenHalf.measure_pos (μ j) ⟨0, hZeroHalf⟩).trans_le
        (measure_mono (Set.image_mono interior_subset))
    have hFinM : μ j ((1 / 2 : ℝ) • K j) ≠ ⊤ := hCompHalf.measure_lt_top.ne
    exact ENNReal.toReal_pos (hVal ▸ hPosM.ne') (hVal ▸ hFinM)
  have hNonempty : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hkPos⟩, Finset.mem_univ _⟩
  let m_min : ℝ := Finset.univ.inf' hNonempty (fun j : Fin k => (ν j).real (Hsub j))
  have hmMinPos : 0 < m_min := (Finset.lt_inf'_iff hNonempty).mpr fun j _ => hHalfPos j
  have hmMinLe (j : Fin k) : m_min ≤ (ν j).real (Hsub j) := Finset.inf'_le _ (Finset.mem_univ j)
  let c_sep : ℝ := m_min / (2 * B_ord)
  have hcSepPos : 0 < c_sep := by dsimp only [c_sep]; positivity
  let c_sub : ℝ := min (1 / 2 : ℝ) (c_sep / (4 * (L_t * M_K + 1) * ((B_res : ℝ) + 1) ^ 3))
  have hcSubPos : 0 < c_sub := lt_min (by norm_num) (by positivity)
  have hcSubHalf : c_sub ≤ 1 / 2 := min_le_left _ _
  let c_gap : ℝ := M_minus * (c_sep / (2 * ((B_res : ℝ) + 1) ^ 3))
  have hcGapPos : 0 < c_gap := by dsimp only [c_gap]; positivity
  refine ⟨c_sep, c_sub, c_gap, hcSepPos, hcSubPos, hcSubHalf, hcGapPos, ?_⟩
  intro z₀ t_room a _ht ha ratio plus minus L_z hFail hModel hLip hLz
  have hPick (j : Fin k) : ∃ θ₀ ∈ (1 / 2 : ℝ) • K j,
      SpectralSeparated (ratio j (z₀, θ₀)) (c_sep * a) := by
    have hLt : ν j (spectralFailure (fun θ : K j => ratio j (z₀, θ.val)) (c_sep * a)) < ν j (Hsub j) := by
      have hHalf : B_ord * c_sep = m_min / 2 := by dsimp only [c_sep]; field_simp [hBord.ne']
      have hFinH : ν j (Hsub j) ≠ ⊤ := by
        have : IsFiniteMeasure (ν j) := (compactMaterialHaar_spec (K j) (μ j) (hKcomp j)).1
        exact measure_ne_top _ _
      have hLtReal : B_ord * c_sep < (ν j).real (Hsub j) := by linarith only [hHalf, hmMinPos, hmMinLe j]
      have hOfReal : ENNReal.ofReal (B_ord * c_sep) < ν j (Hsub j) := by
        rw [← ENNReal.ofReal_toReal hFinH]
        exact ENNReal.ofReal_lt_ofReal_iff (hHalfPos j) |>.mpr hLtReal
      exact (hFail j).trans_lt hOfReal
    have hNotSub : ¬ Hsub j ⊆ spectralFailure (fun θ : K j => ratio j (z₀, θ.val)) (c_sep * a) :=
      fun hSub => (measure_mono hSub).not_gt hLt
    obtain ⟨θ₀, hθ₀H, hθ₀Not⟩ := Set.not_subset.mp hNotSub
    refine ⟨θ₀.val, hθ₀H, ?_⟩
    intro q hq p
    by_contra hlt
    exact hθ₀Not ⟨q, hq, p, not_le.mp hlt⟩
  choose t₀ ht₀Mem ht₀Sep using hPick
  refine ⟨t₀, ht₀Mem, fun ρ_sub hρpos hρle => ?_⟩
  have hMaps (j : Fin k) : MapsTo (fun u : W j => t₀ j + ρ_sub • u) (K j) (K j) :=
    (convex_half_subBall_mapsTo (hKconv j) (interior_subset (hKzero j)) (ht₀Mem j) hρpos
      (hρle.trans hcSubHalf)).1
  refine ⟨hMaps, fun j z hz u hu u₁ hu₁ v₁ hv₁ => ?_⟩
  let θ : W j := t₀ j + ρ_sub • u
  have hθK : θ ∈ K j := hMaps j hu
  have hDist : dist θ (t₀ j) ≤ ρ_sub * M_K := by
    rw [dist_eq_norm]
    have hSub : θ - t₀ j = ρ_sub • u := by dsimp only [θ]; abel
    rw [hSub, norm_smul, Real.norm_of_nonneg hρpos.le]
    exact mul_le_mul_of_nonneg_left (hKrad j u hu) hρpos.le
  have hAngSmall : L_t * a * (ρ_sub * M_K) ≤ (c_sep * a) / (4 * ((B_res : ℝ) + 1) ^ 3) := by
    have hSub2 : ρ_sub ≤ c_sep / (4 * (L_t * M_K + 1) * ((B_res : ℝ) + 1) ^ 3) :=
      hρle.trans (min_le_right _ _)
    have hDiv : (L_t * M_K) / (L_t * M_K + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    calc
      L_t * a * (ρ_sub * M_K)
          = (L_t * M_K) * a * ρ_sub := by ring
      _ ≤ (L_t * M_K) * a * (c_sep / (4 * (L_t * M_K + 1) * ((B_res : ℝ) + 1) ^ 3)) :=
            mul_le_mul_of_nonneg_left hSub2 (by positivity)
      _ = ((L_t * M_K) / (L_t * M_K + 1)) * ((c_sep * a) / (4 * ((B_res : ℝ) + 1) ^ 3)) := by
            field_simp [(by positivity : (0 : ℝ) < L_t * M_K + 1).ne',
              (by positivity : (0 : ℝ) < ((B_res : ℝ) + 1) ^ 3).ne']
      _ ≤ 1 * ((c_sep * a) / (4 * ((B_res : ℝ) + 1) ^ 3)) :=
            mul_le_mul_of_nonneg_right hDiv (by positivity)
      _ = (c_sep * a) / (4 * ((B_res : ℝ) + 1) ^ 3) := one_mul _
  have hOsc : |ratio j (z, θ) - ratio j (z₀, t₀ j)| ≤ (c_sep * a) / (2 * ((B_res : ℝ) + 1) ^ 3) := by
    have h1 := hLip j z hz (t₀ j) (ht₀Mem j) θ hθK
    have h2 : L_t * a * dist θ (t₀ j) ≤ L_t * a * (ρ_sub * M_K) :=
      mul_le_mul_of_nonneg_left hDist (by positivity)
    have hHalfSum : (c_sep * a) / (4 * ((B_res : ℝ) + 1) ^ 3) + (c_sep * a) / (4 * ((B_res : ℝ) + 1) ^ 3) =
        (c_sep * a) / (2 * ((B_res : ℝ) + 1) ^ 3) := by
      field_simp [(by positivity : (0 : ℝ) < ((B_res : ℝ) + 1) ^ 3).ne']; ring
    linarith only [h1, h2, hLz, hAngSmall, hHalfSum]
  have hMod := hModel j (z, θ) ⟨hz, hθK⟩
  have hDenPos : 0 < (u₁ : ℝ) + 1 := by positivity
  have hqPos : 0 < u₁ + 1 := Nat.succ_pos u₁
  have hOrig := ht₀Sep j (u₁ + 1) hqPos ((v₁ + 1 : ℕ) : ℤ)
  have hDivQ : (c_sep * a) / (((u₁ + 1 : ℕ) : ℝ) ^ 3) ≤
      |ratio j (z₀, t₀ j) - ((v₁ : ℝ) + 1) / ((u₁ : ℝ) + 1)| := by
    have hMul : ((u₁ + 1 : ℕ) : ℝ) * |ratio j (z₀, t₀ j) - ((v₁ : ℝ) + 1) / ((u₁ : ℝ) + 1)| =
        |((u₁ + 1 : ℕ) : ℝ) * ratio j (z₀, t₀ j) - (((v₁ + 1 : ℕ) : ℤ) : ℝ)| := by
      rw [← abs_of_pos (show (0 : ℝ) < ((u₁ + 1 : ℕ) : ℝ) by positivity), ← abs_mul]
      congr 1
      push_cast
      field_simp [hDenPos.ne']
      ring
    rw [div_le_iff₀ (pow_pos (show (0 : ℝ) < ((u₁ + 1 : ℕ) : ℝ) by positivity) 3)]
    calc
      c_sep * a
          ≤ |((u₁ + 1 : ℕ) : ℝ) * ratio j (z₀, t₀ j) - (((v₁ + 1 : ℕ) : ℤ) : ℝ)| * ((u₁ + 1 : ℕ) : ℝ) ^ 2 :=
            (div_le_iff₀ (pow_pos (show (0 : ℝ) < ((u₁ + 1 : ℕ) : ℝ) by positivity) 2)).mp hOrig
      _ = |ratio j (z₀, t₀ j) - ((v₁ : ℝ) + 1) / ((u₁ : ℝ) + 1)| * ((u₁ + 1 : ℕ) : ℝ) ^ 3 := by
            rw [← hMul]; ring
  have hPowLe : ((u₁ + 1 : ℕ) : ℝ) ^ 3 ≤ ((B_res : ℝ) + 1) ^ 3 := by
    have hle : ((u₁ + 1 : ℕ) : ℝ) ≤ (B_res : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hu₁
    exact pow_le_pow_left₀ (by positivity) hle 3
  have hPowGe : (c_sep * a) / ((B_res : ℝ) + 1) ^ 3 ≤ (c_sep * a) / ((u₁ + 1 : ℕ) : ℝ) ^ 3 :=
    div_le_div_of_nonneg_left (mul_nonneg hcSepPos.le ha.le) (by positivity) hPowLe
  have hHalfB : (c_sep * a) / (2 * ((B_res : ℝ) + 1) ^ 3) ≤
      |ratio j (z, θ) - ((v₁ : ℝ) + 1) / ((u₁ : ℝ) + 1)| := by
    have hTri : |ratio j (z₀, t₀ j) - ((v₁ : ℝ) + 1) / ((u₁ : ℝ) + 1)| ≤
        |ratio j (z, θ) - ratio j (z₀, t₀ j)| + |ratio j (z, θ) - ((v₁ : ℝ) + 1) / ((u₁ : ℝ) + 1)| := by
      have hEq : ratio j (z₀, t₀ j) - ((v₁ : ℝ) + 1) / ((u₁ : ℝ) + 1) =
          -(ratio j (z, θ) - ratio j (z₀, t₀ j)) + (ratio j (z, θ) - ((v₁ : ℝ) + 1) / ((u₁ : ℝ) + 1)) := by ring
      rw [hEq]
      exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
    have hHalfEq : (c_sep * a) / ((B_res : ℝ) + 1) ^ 3 - (c_sep * a) / (2 * ((B_res : ℝ) + 1) ^ 3) =
        (c_sep * a) / (2 * ((B_res : ℝ) + 1) ^ 3) := by
      field_simp [(by positivity : (0 : ℝ) < ((B_res : ℝ) + 1) ^ 3).ne']; ring
    linarith only [hDivQ, hPowGe, hTri, hOsc, hHalfEq]
  have hMinusNeg : minus j (z, θ) < 0 := hMod.1
  have hAbsMin : |minus j (z, θ)| = -minus j (z, θ) := abs_of_neg hMinusNeg
  have hAbsMinPos : 0 < |minus j (z, θ)| := abs_pos.mpr hMinusNeg.ne
  have hPlusEq : plus j (z, θ) = ratio j (z, θ) * |minus j (z, θ)| := by
    rw [hMod.2.2, div_mul_cancel₀ _ hAbsMinPos.ne']
  have hLinEq : ((u₁ : ℝ) + 1) * plus j (z, θ) + ((v₁ : ℝ) + 1) * minus j (z, θ) =
      ((u₁ : ℝ) + 1) * |minus j (z, θ)| * (ratio j (z, θ) - ((v₁ : ℝ) + 1) / ((u₁ : ℝ) + 1)) := by
    have hSubM : minus j (z, θ) = -|minus j (z, θ)| := by linarith only [hAbsMin]
    conv_lhs => rw [hPlusEq, hSubM]
    field_simp [hDenPos.ne']
    ring
  have hBound : c_gap * a ≤ |((u₁ : ℝ) + 1) * plus j (z, θ) + ((v₁ : ℝ) + 1) * minus j (z, θ)| := by
    rw [hLinEq, abs_mul, abs_mul, abs_of_pos hDenPos, abs_of_pos hAbsMinPos]
    have hGe1 : (1 : ℝ) ≤ (u₁ : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) u₁]
    have hCoeff : M_minus ≤ ((u₁ : ℝ) + 1) * |minus j (z, θ)| := by
      calc
        M_minus = 1 * M_minus := (one_mul _).symm
        _ ≤ ((u₁ : ℝ) + 1) * |minus j (z, θ)| :=
              mul_le_mul hGe1 hMod.2.1 hMpos.le (by positivity)
    calc
      c_gap * a = M_minus * ((c_sep * a) / (2 * ((B_res : ℝ) + 1) ^ 3)) := by dsimp only [c_gap]; ring
      _ ≤ ((u₁ : ℝ) + 1) * |minus j (z, θ)| * |ratio j (z, θ) - ((v₁ : ℝ) + 1) / ((u₁ : ℝ) + 1)| :=
            mul_le_mul hCoeff hHalfB (by positivity) (by positivity)
  refine ⟨hBound, ?_⟩
  intro hZero
  rw [hZero, abs_zero] at hBound
  linarith only [hBound, mul_pos hcGapPos ha]

end FullRadialResonance

#print axioms addHaar_convex_diff_interior_eq_zero
#print axioms convex_half_subBall_mapsTo
#print axioms convex_subBall_open_and_measure
#print axioms convex_subBall_integral_eq
#print axioms exists_fullRadial_resonanceFree_subBall

end CriticalEmbedding.Feedback.Neon2FullRadialSubBall
