import CriticalEmbedding.Feedback.Neon2MainPrimaryAttenuation
import CriticalEmbedding.Feedback.Neon2Band0Stage0Closure

/-!
# Charged-Primary Arbitrary-`(N, P)` Attenuated Velocity Bridge (`Neon2MainPrimaryAttenBridge`)

Thin connector bridging `ReachedGaussianPartition.charged_site_sampled_material_with_buffer` /
`charged_offset_mask_price` and `Neon2MainPrimaryAttenuation`
(`attenuated_native_velocity_of_growing_profile`, `letterAttenuatedVelocityWindow_of_cover_and_nativeSlow`)
into ONE deterministic pre-state constant `growingPrimaryAttenConstant` and ONE unified theorem
`charged_primary_letterAttenuatedVelocityWindow` delivering:

```lean
∀ key : Reg, ∀ o : L, ∀ z ∈ site.obs o,
  LetterAttenuatedVelocityWindow (site.withMaterialPhases phase wave) W o N P d rate_target τ 0
    keyOwner keyCenter keyScale key C_att z
```

at **ARBITRARY** derivative order `N` and **ARBITRARY** attenuation moment `P` with **ZERO** `N`-growth
in any `h`-exponent, working identically for:
- **Band 0 `U`** (`d = coarse`, `keyOf a = .inl a.val`, `N ∈ {order₀, N_U}`, `P = P_U`), AND
- **Band 1 `P₀`** (`d = meshFine`, `keyOf a = .inr a.val`, `N ∈ {order₁, N_P}`, `P = P_Z`)!
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option profiler true
set_option profiler.threshold 500

open Set Function Metric Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal

namespace CriticalEmbedding.Feedback.Neon2MainPrimaryAttenBridge

open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Coefficients
open CriticalEmbedding.Feedback.Neon2LetterAttenuation
open CriticalEmbedding.Feedback.Neon2MainPrimaryAttenuation
open CriticalEmbedding.Feedback.Neon2Band0Stage0Closure

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

section ChargedPrimaryAttenuation

universe uM uL

/-- Pure pre-state `GrowingPrimaryMenu` attenuation constant at order `N` and moment `P`
(depends ONLY on `(n, N, P, rate, value)` — completely independent of `par`, `stage`, `state`, `atoms`!). -/
def growingPrimaryAttenConstant (n N P : ℕ) (rate value : ℝ) (positive : 0 < rate) : ℝ :=
  (growingPrimaryMenu_attenuated_forcingJet (groundParameterMenu n rate value positive) (N + 1) P).choose

theorem growingPrimaryAttenConstant_pos (n N P : ℕ) (rate value : ℝ) (positive : 0 < rate) :
    0 < growingPrimaryAttenConstant n N P rate value positive :=
  (growingPrimaryMenu_attenuated_forcingJet (groundParameterMenu n rate value positive) (N + 1) P).choose_spec.1

/-- Deterministic per-mode attenuated native velocity fee at `(N, P)` given a uniform mode-amplitude
bound `M_mag` (`∀ a, magnitude a ≤ M_mag`). Depends ONLY on pre-state quantities (`n, N, P, atlas,
win, rate, value, M_mag`) with ZERO `N`-growth in any `h`-exponent! -/
def chargedPrimaryAttenModeFee {n : ℕ} {L M : Type*} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (atlas : BufferedScalarAtlas L n M) (win : MixedPriceGeometry atlas)
    (N P : ℕ) (rate value : ℝ) (positive : 0 < rate) (M_mag : ℝ) : ℝ :=
  M_mag * ((2 : ℝ) ^ (N + 1) * materialNativeAmplitudePrice atlas win (N + 1) *
    growingPrimaryAttenConstant n N P rate value positive) * (1 + (2 : ℝ) ^ N * value)

theorem chargedPrimaryAttenModeFee_nonneg {n : ℕ} {L M : Type*} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (atlas : BufferedScalarAtlas L n M) (win : MixedPriceGeometry atlas)
    (N P : ℕ) (rate value : ℝ) (positive : 0 < rate) (hval : 0 ≤ value)
    {M_mag : ℝ} (hM : 0 ≤ M_mag) :
    0 ≤ chargedPrimaryAttenModeFee atlas win N P rate value positive M_mag := by
  unfold chargedPrimaryAttenModeFee
  have hbase : 0 ≤ materialNativeAmplitudePrice atlas win (N + 1) :=
    (materialNativeAmplitudePrice_pos atlas win (N + 1)).le
  have hC : 0 < growingPrimaryAttenConstant n N P rate value positive :=
    growingPrimaryAttenConstant_pos n N P rate value positive
  positivity

/-- **Unified Arbitrary-`(N, P)` Attenuated Velocity Window for Band-0 `U` and Band-1 `P₀`**:
Given ANY `E₀ : ReachedGaussianPartition R`, charged lattice primary `W = ⟨originalSiteLatticeWeight ...,
fun a => Finsupp.single (keyOf a) 1⟩`, its `MixedPrimaryCover`, local phase agreement on each mode's
`chargedGridBody`, and a uniform mode magnitude bound `M_mag`, delivers
`LetterAttenuatedVelocityWindow (site.withMaterialPhases phase wave) W o N P d rate_target τ 0 ...`
for EVERY `key : Reg`, `o : L`, and `z ∈ site.obs o`! -/
theorem charged_primary_letterAttenuatedVelocityWindow
    {n h_dim : ℕ} {M : Type uM} {L : Type uL}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) ∞ M]
    [Fintype L] [DecidableEq L]
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {Hh : L → Type*}
    {laws : ∀ i, Hh i → ∀ k, MeasureTheory.Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : ∀ i, Hh i → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {r : ℝ}
    {site : MixedPhysicalSite Reg L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {R : ∀ xm : M, OriginalSpatialSiteRoom (h := h_dim) site (owner xm) tensor metric
      (laws (owner xm)) (bodies (owner xm)) r xm}
    (E₀ : ReachedGaussianPartition R)
    (order p N P : ℕ) (C_str : ℝ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    {x : ℝ} (band : x = blockExponent stage ∨ x = blockExponent stage + 2 * par.β)
    (step : Pos) (w : Pos) (within : Real.sqrt (site.amplitude ^ x) ≤ (w : ℝ))
    (bumps : E₀.PhysicalBumps R w)
    (cut : ∀ i : ↥E₀.labels, (R i.val).ground.cut = physicalGroundCutoff n)
    (rate value : ℝ) (positive : 0 < rate) (hval : 0 ≤ value)
    (early : ∀ i : ↥E₀.labels, (R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted : ∀ i a, E₀.admitsBand R order par x site.amplitude i a)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (keyOwner : Reg → L) (keyCenter : Reg → E n) (keyScale : Reg → Pos)
    (d : Pos) (hdEq : (d : ℝ) = Real.sqrt (site.amplitude ^ x))
    (keyOf : Fin (originalSiteLatticeWeight atoms
      (fun i => E₀.chargedGridPrimary R order p C_str par band i d step)
      (fun _ => (d : ℝ) ^ 2)).count → Reg)
    (hInj : Injective keyOf)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave)
      ⟨originalSiteLatticeWeight atoms
        (fun i => E₀.chargedGridPrimary R order p C_str par band i d step)
        (fun _ => (d : ℝ) ^ 2),
       fun a => Finsupp.single (keyOf a) 1⟩)
    (hObsWin : ∀ o : L, ∀ z ∈ site.obs o, (site.chart o).symm z ∈ site.window o)
    (hCoverMeta :
      let prim := fun i => E₀.chargedGridPrimary R order p C_str par band i d step
      let Ww := originalSiteLatticeWeight atoms prim (fun _ => (d : ℝ) ^ 2)
      let layout := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))),
        Fin 1 × Fin (atoms j.1 j.2).count
      let enum : Fin Ww.count ≃ layout := (Fintype.equivFin layout).symm
      ∀ a : Fin Ww.count,
        let room := (enum a).1.1
        let pick := (Fintype.equivFin (E₀.chargedGridIndex R room step)).symm (enum a).1.2
        let center := physicalLatticeSite (step : ℝ) pick.2.val
        let θ := (atoms room (enum a).1.2).point (enum a).2.2
        let ξ := ((E₀.gaussian R order room).menu pick.1).mark θ ((d : ℝ), center) |>.frequency
        let K := E₀.chargedGridBody R order par (x := x) site.positive room pick.1 center
        cover.source a = owner room.val ∧
        keyOwner (keyOf a) = owner room.val ∧
        keyCenter (keyOf a) = center ∧
        keyScale (keyOf a) = d ∧
        wave (keyOf a) = (d : ℝ) ^ 2 ∧
        cover.body a ⊆ K ∧
        (site.chart (owner room.val)).symm '' K ⊆ site.window (owner room.val) ∧
        ∃ O_a : Set (E n), IsOpen O_a ∧ K ⊆ O_a ∧ O_a ⊆ (site.chart (owner room.val)).target ∧
          Set.EqOn (phase (keyOf a) ∘ ((site.chart (owner room.val)).symm : E n → M))
            (GaussianPrimary.phase ξ center) O_a)
    (M_mag : ℝ) (hM0 : 0 ≤ M_mag)
    (hMagBd :
      let prim := fun i => E₀.chargedGridPrimary R order p C_str par band i d step
      let Ww := originalSiteLatticeWeight atoms prim (fun _ => (d : ℝ) ^ 2)
      let layout := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))),
        Fin 1 × Fin (atoms j.1 j.2).count
      let enum : Fin Ww.count ≃ layout := (Fintype.equivFin layout).symm
      let jac := ((step : ℝ) / (d : ℝ)) ^ n
      ∀ a : Fin Ww.count,
        let room := (enum a).1.1
        let pick := (Fintype.equivFin (E₀.chargedGridIndex R room step)).symm (enum a).1.2
        let center := physicalLatticeSite (step : ℝ) pick.2.val
        Real.sqrt ((atoms room (enum a).1.2).weight (enum a).2.2) *
          Real.sqrt (jac * ((R room.val).packet.density pick.1 : ℝ) *
            max 0 (E₀.actualStrength R order p C_str room pick.1 d center)) ≤ M_mag)
    (rate_target : ForcingSeedRate) (τ : ℝ) (hτ : 0 ≤ τ)
    (C_att : ℝ) (hCatt : 0 ≤ C_att)
    (hRateCoeff :
      let M_mode := chargedPrimaryAttenModeFee site.atlas ⟨site.window, site.closed, site.inside⟩
        N P rate value positive M_mag
      (cover.countRate : ℝ) * ((returnedVelocityChartPrice
        (site.atlas.returnedVelocityTransition site.window site.closed site.inside N) N : ℝ) * M_mode) ≤
        (rate_target.coefficient : ℝ))
    (hRateLoss : (cover.loss : ℝ) ≤ (rate_target.loss : ℝ) * τ)
    (hModeLeAtt :
      let M_mode := chargedPrimaryAttenModeFee site.atlas ⟨site.window, site.closed, site.inside⟩
        N P rate value positive M_mag
      ((returnedVelocityChartPrice
        (site.atlas.returnedVelocityTransition site.window site.closed site.inside N) N : ℝ) * M_mode) ≤
        C_att * (rate_target.coefficient : ℝ)) :
    let prim := fun i => E₀.chargedGridPrimary R order p C_str par band i d step
    let W : MixedPhysicalWeight Reg n M :=
      ⟨originalSiteLatticeWeight atoms prim (fun _ => (d : ℝ) ^ 2), fun a => Finsupp.single (keyOf a) 1⟩
    ∀ key : Reg, ∀ o : L, ∀ z ∈ site.obs o,
      LetterAttenuatedVelocityWindow (site.withMaterialPhases phase wave) W o N P d rate_target τ 0
        keyOwner keyCenter keyScale key C_att z := by
  classical
  intro prim W key o z hzObs
  let d_canon : Pos := ⟨Real.sqrt (site.amplitude ^ x),
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
  have hd_canon : d = d_canon := Subtype.ext hdEq
  let layout := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))),
    Fin 1 × Fin (atoms j.1 j.2).count
  let enum : Fin W.weight.count ≃ layout := (Fintype.equivFin layout).symm
  let A_menu := groundParameterMenu n rate value positive
  let C_menu := growingPrimaryAttenConstant n N P rate value positive
  have hMenuSpec := (growingPrimaryMenu_attenuated_forcingJet A_menu (N + 1) P).choose_spec.2
  have hCmenuPos : 0 < C_menu := growingPrimaryAttenConstant_pos n N P rate value positive
  let base := materialNativeAmplitudePrice site.atlas ⟨site.window, site.closed, site.inside⟩ (N + 1)
  have hbaseNN : 0 ≤ base := (materialNativeAmplitudePrice_pos site.atlas ⟨site.window, site.closed, site.inside⟩ (N + 1)).le
  let M_mode := chargedPrimaryAttenModeFee site.atlas ⟨site.window, site.closed, site.inside⟩
    N P rate value positive M_mag
  have hMmodeNN : 0 ≤ M_mode :=
    chargedPrimaryAttenModeFee_nonneg site.atlas ⟨site.window, site.closed, site.inside⟩
      N P rate value positive hval hM0
  have hd1 : (d : ℝ) ≤ 1 := by
    rw [hdEq]
    have hpow : site.amplitude ^ x ≤ 1 := by
      apply Real.rpow_le_one site.positive.le site.small
      rcases band with rfl | rfl
      · exact (blockExponent_pos stage).le
      · linarith only [blockExponent_pos stage, par.beta_pos]
    exact (Real.sqrt_le_sqrt hpow).trans_eq Real.sqrt_one
  have hMean0 : W.weight.mean = 0 := rfl
  have hzTgt : z ∈ (site.chart o).target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) (site.center o) site.scale hzObs
  have hzWin : (site.chart o).symm z ∈ site.window o := hObsWin o z hzObs
  have hSuppWin : ∀ a : Fin W.weight.count,
      tsupport (W.weight.realField a) ∪ tsupport (W.weight.imagField a) ⊆
        site.window (keyOwner (keyOf a)) := by
    intro a
    obtain ⟨hsrcEq, hkeyOwn, _, _, _, hbodySub, hKwin, _⟩ := hCoverMeta a
    rw [hkeyOwn, ← hsrcEq]
    have hU : tsupport (W.weight.realField a) ∪ tsupport (W.weight.imagField a) ⊆
        (site.chart (cover.source a)).symm '' cover.body a :=
      Set.union_subset (cover.realBody a) (cover.imagBody a)
    exact hU.trans ((Set.image_mono hbodySub).trans (by rw [hsrcEq]; exact hKwin))
  refine letterAttenuatedVelocityWindow_of_cover_and_nativeSlow site phase wave W hMean0 cover
    o N P d hd1 rate_target τ hτ keyOwner keyCenter keyScale M_mode hMmodeNN z hzObs hzTgt hzWin
    keyOf hInj (fun _ => rfl) hSuppWin ?_ C_att hCatt hRateCoeff hRateLoss hModeLeAtt key
  intro a hIn
  let room := (enum a).1.1
  let pick := (Fintype.equivFin (E₀.chargedGridIndex R room step)).symm (enum a).1.2
  let center := physicalLatticeSite (step : ℝ) pick.2.val
  let θ := (atoms room (enum a).1.2).point (enum a).2.2
  let s := keyOwner (keyOf a)
  let x_pt := site.chart s ((site.chart o).symm z)
  obtain ⟨hsrcEq, hkeyOwn, hkeyCtr, hkeySc, hwaveEq, hbodySub, hKwin, O_a, hOaOpen, hKsubOa, hOaTgt, hPhaseOa⟩ :=
    hCoverMeta a
  let e := site.chart (owner room.val)
  have hchartEq : site.chart s = e := by rw [hkeyOwn]
  -- Locate `x_pt ∈ K` from `hIn` + `cover.realBody / imagBody`
  have hxInBody : (site.chart o).symm z ∈ e.symm '' cover.body a := by
    have h1 : (site.chart o).symm z ∈ (site.chart (cover.source a)).symm '' cover.body a :=
      (Set.union_subset (cover.realBody a) (cover.imagBody a)) hIn
    simpa only [hsrcEq] using h1
  obtain ⟨x', hx'Body, hx'Eq⟩ := hxInBody
  have hx'K : x' ∈ E₀.chargedGridBody R order par (x := x) site.positive room pick.1 center :=
    hbodySub hx'Body
  have hx'Tgt : x' ∈ e.target := hOaTgt (hKsubOa hx'K)
  have hxEqX' : x_pt = x' := by
    change site.chart s ((site.chart o).symm z) = x'
    rw [hchartEq, ← hx'Eq, e.right_inv hx'Tgt]
  have hxK : x_pt ∈ E₀.chargedGridBody R order par (x := x) site.positive room pick.1 center :=
    hxEqX' ▸ hx'K
  -- Unpack the exact native `GaussianPrimary` representation on `B := orig.extension.buffer`
  have hhc : center ∈ (E₀.equation R room).domain := by
    apply ((E₀.buffer room.val).2.trans Set.inter_subset_left)
    exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp pick.2.property
  let G := E₀.gaussian R order room
  let Q := powerGaussianFamily G (2 * par.β / x) (physical_band_radius par band).1
    (physical_band_radius par band).2.1
  let plan := Q.plan pick.1
  have hgood : (d : ℝ) ∈ Set.Ioc (0 : ℝ) plan.cap :=
    ⟨d.property, by rw [hdEq]; exact ((E₀.admitsBand_iff R order par band site.positive room pick.1).mp (admitted room pick.1)).2⟩
  have hactive : center ∈ plan.tube.centerWindow := plan.tube.centers (subset_closure hhc)
  let orig := plan.selected (d : ℝ) hgood center hactive θ
  have hrad : Q.radius pick.1 d = site.amplitude ^ par.β := by
    rw [hd_canon]; exact ((physical_band_radius par band).2.2 site.amplitude site.positive).1
  have hKsubOrig : E₀.chargedGridBody R order par (x := x) site.positive room pick.1 center ⊆ orig.body := by
    change _ ⊆ primaryCutoffBody (fun y => (G.menu pick.1).cutoff (Q.radius pick.1 d • y)) center d
    rw [hrad, hd_canon]
    exact Set.inter_subset_left
  let mask := materialChartPart e (E₀.amplitude R room)
  let frozen : E n → ℝ := fun y => mask (center + (d : ℝ) • y)
  let jac : ℝ := ((step : ℝ) / (d : ℝ)) ^ n
  let mag : ℝ := Real.sqrt ((atoms room (enum a).1.2).weight (enum a).2.2) *
    Real.sqrt (jac * ((R room.val).packet.density pick.1 : ℝ) *
      max 0 (E₀.actualStrength R order p C_str room pick.1 d center))
  have hmagNN : 0 ≤ mag := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hScale : site.amplitude ^ par.β ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.rpow_nonneg site.positive.le _, Real.rpow_le_one site.positive.le site.small par.beta_pos.le⟩
  let mk : PolynomialMark (Fin 1) n (criticalDim n) := (G.menu pick.1).mark θ ((d : ℝ), center)
  have hmark := (R room.val).gaussian_mark_bounds (materialChartPart e (E₀.part room))
    (E₀.charts room).1 (E₀.charts room).2.1 (E₀.charts room).2.2.1 order rate value (early room)
    pick.1 θ ⟨center, hhc⟩ (d : ℝ)
  have hfreqLe : ‖mk.frequency‖ ≤ value := (le_max_left ‖mk.frequency‖ _).trans hmark.2
  let noWeight := { mk with weight := 0 }
  let b_param := normalizedGroundParameter 1 noWeight
  have hbMem : b_param ∈ A_menu.parameters := normalizedGroundParameter_mem 1 rate value noWeight one_pos
    (by change |(d : ℝ)| ≤ 1; simpa only [abs_of_pos d.property] using hd1)
    (by change |(0 : ℝ)| ≤ 1; norm_num) hmark.2 hmark.1
  have hbMark : A_menu.mark b_param = noWeight := by
    change parameterMark (normalizedGroundParameter 1 noWeight) = _
    simpa only [div_one] using normalizedGroundParameter_mark 1 noWeight
  have hShapeEq (im : Bool) :
      (fun y => frozen y • (A_menu.mark b_param).chartAmplitude A_menu.cutoff A_menu.coordinate
        A_menu.grade A_menu.powers true im (site.amplitude ^ par.β) y) =
      (fun y => frozen y • ((G.menu pick.1).cutoff (Q.radius pick.1 d • y) •
        (G.menu pick.1).amplitude θ ((d : ℝ), center) im y)) := by
    funext y
    rw [hbMark, hrad, show A_menu.cutoff = (G.menu pick.1).cutoff from (cut room).symm]
    have hca := congrFun ((G.menu pick.1).cut_amplitude θ ((d : ℝ), center) im (site.amplitude ^ par.β)) y
    dsimp only at hca
    rw [← hca]
    rfl
  let B_buf := orig.extension.buffer
  let U_open := B_buf ∩ O_a
  have hUopen : IsOpen U_open := orig.extension.openBuffer.inter hOaOpen
  have hxInU : x_pt ∈ U_open := ⟨orig.extension.bodyIn (hKsubOrig hxK), hKsubOa hxK⟩
  have hUtgt : U_open ⊆ e.target := Set.inter_subset_right.trans hOaTgt
  have hplaced := plan.family_at (d : ℝ) hgood center hactive
  let field := materialAmplitudePrimary ((Q.plan pick.1).family d center)
    (E₀.amplitude R room) ((E₀.amplitude_data R).1 room).1
  have hRealOnU : Set.EqOn ((W.weight.realField a) ∘ (e.symm : E n → M))
      (mag • GaussianPrimary.realPosition orig.frequency
        (fun y => frozen y • (A_menu.mark b_param).chartAmplitude A_menu.cutoff A_menu.coordinate
          A_menu.grade A_menu.powers true false (site.amplitude ^ par.β) y)
        (fun y => frozen y • (A_menu.mark b_param).chartAmplitude A_menu.cutoff A_menu.coordinate
          A_menu.grade A_menu.powers true true (site.amplitude ^ par.β) y)
        center d) U_open := by
    intro y hy
    have ht : y ∈ e.target := hUtgt hy
    rw [hShapeEq false, hShapeEq true]
    change mag • (E₀.amplitude R room (e.symm y) • (plan.family (d : ℝ) center).realPosition θ (e.symm y)) = _
    rw [hplaced]
    change mag • (E₀.amplitude R room (e.symm y) • (orig.onManifold orig.nativeReal ∘ (e.symm : E n → M)) y) = _
    rw [(orig.real_spec.2.2 y ht).eq_of_nhds, ← materialChartPart_on_target e (E₀.amplitude R room) ht]
    exact congrArg (fun v => mag • v)
      (gaussian_mask_positions orig.frequency orig.realShape orig.imagShape center d mask y).1.symm
  have hImagOnU : Set.EqOn ((W.weight.imagField a) ∘ (e.symm : E n → M))
      (mag • GaussianPrimary.imagPosition orig.frequency
        (fun y => frozen y • (A_menu.mark b_param).chartAmplitude A_menu.cutoff A_menu.coordinate
          A_menu.grade A_menu.powers true false (site.amplitude ^ par.β) y)
        (fun y => frozen y • (A_menu.mark b_param).chartAmplitude A_menu.cutoff A_menu.coordinate
          A_menu.grade A_menu.powers true true (site.amplitude ^ par.β) y)
        center d) U_open := by
    intro y hy
    have ht : y ∈ e.target := hUtgt hy
    rw [hShapeEq false, hShapeEq true]
    change mag • (E₀.amplitude R room (e.symm y) • (plan.family (d : ℝ) center).imagPosition θ (e.symm y)) = _
    rw [hplaced]
    change mag • (E₀.amplitude R room (e.symm y) • (orig.onManifold orig.nativeImag ∘ (e.symm : E n → M)) y) = _
    rw [(orig.imag_spec.2.2 y ht).eq_of_nhds, ← materialChartPart_on_target e (E₀.amplitude R room) ht]
    exact congrArg (fun v => mag • v)
      (gaussian_mask_positions orig.frequency orig.realShape orig.imagShape center d mask y).2.symm
  have hMaskJet : ForcingJet (N + 1) oneWidth Set.univ
      {GaussianPrimary.offset center (d : ℝ) x_pt} frozen base :=
    E₀.charged_offset_mask_price R room (N + 1) w d (hdEq.symm ▸ within) bumps site.smallScale center
      {GaussianPrimary.offset center (d : ℝ) x_pt}
  have hImagSm : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ (W.weight.imagField a) :=
    ((atoms room (enum a).1.2).positions (prim room (enum a).1.2)).imagSmooth (enum a).2.2
  have hPhaseOnU : Set.EqOn (phase (keyOf a) ∘ (e.symm : E n → M))
      (GaussianPrimary.phase orig.frequency center) U_open :=
    hPhaseOa.mono Set.inter_subset_right
  -- Invoke `sampled_gaussian_native_velocity` with `hMenuSpec` + `hMaskJet` via the same product step
  let y_off : E n := GaussianPrimary.offset center (d : ℝ) x_pt
  have hNormY : ‖y_off‖ = dist x_pt center / (d : ℝ) := by
    dsimp only [y_off]
    rw [GaussianPrimary.offset, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr d.property.le),
      ← dist_eq_norm, div_eq_inv_mul]
  have hDenPos : 0 < (1 + dist x_pt center / (d : ℝ)) ^ P := pow_pos (by positivity) P
  have hProf (im : Bool) :
      ForcingJet (N + 1) oneWidth Set.univ {y_off}
        (fun u => GaussianPrimary.envelope u •
          (frozen u • (A_menu.mark b_param).chartAmplitude A_menu.cutoff A_menu.coordinate
            A_menu.grade A_menu.powers true im (site.amplitude ^ par.β) u))
        (((2 : ℝ) ^ (N + 1) * base * C_menu) / (1 + dist x_pt center / (d : ℝ)) ^ P) := by
    have hM := hMenuSpec (site.amplitude ^ par.β) hScale b_param hbMem true im y_off
    have hProd := ForcingJet.product isOpen_univ (Set.subset_univ {y_off}) hMaskJet hM
    have hEqFun : (fun u => frozen u •
        growingPrimaryProfile (A_menu.mark b_param) A_menu.cutoff A_menu.coordinate
          A_menu.grade A_menu.powers true im (site.amplitude ^ par.β) u) =
        (fun u => GaussianPrimary.envelope u •
          (frozen u • (A_menu.mark b_param).chartAmplitude A_menu.cutoff A_menu.coordinate
            A_menu.grade A_menu.powers true im (site.amplitude ^ par.β) u)) := by
      funext u
      change frozen u • (GaussianPrimary.envelope u • _) = _
      exact smul_comm _ _ _
    have hBd : (2 : ℝ) ^ (N + 1) * base * (C_menu / (1 + ‖y_off‖) ^ P) =
        ((2 : ℝ) ^ (N + 1) * base * C_menu) / (1 + dist x_pt center / (d : ℝ)) ^ P := by
      rw [hNormY]; ring
    rw [hBd] at hProd
    exact ForcingJet.congr isOpen_univ (Set.subset_univ {y_off}) hProd (fun u _ => (congrFun hEqFun u).symm)
  let L_site := site.withMaterialPhases phase wave
  let tabS := WeightCarrierTable.integer W.weight W.label (L_site.phase s) (L_site.wavelength s)
  have hTabPhase : tabS.phase a = materialIntegerPhase (Finsupp.single (keyOf a) 1) (L_site.phase s) wave := rfl
  have hImg : GaussianPrimary.offset center (d : ℝ) '' {x_pt} = {y_off} := Set.image_singleton
  have hJetPair := sampled_gaussian_native_velocity a (keyOf a) tabS (L_site.phase s) wave hTabPhase
    (site.chart s) (original_mixed_chart_maximal (site := site) s) hImagSm N d hd1 hwaveEq
    U_open Set.univ {x_pt} hUopen isOpen_univ (Set.singleton_subset_iff.mpr hxInU) (hchartEq ▸ hUtgt)
    center orig.frequency
    (fun y => frozen y • (A_menu.mark b_param).chartAmplitude A_menu.cutoff A_menu.coordinate
      A_menu.grade A_menu.powers true false (site.amplitude ^ par.β) y)
    (fun y => frozen y • (A_menu.mark b_param).chartAmplitude A_menu.cutoff A_menu.coordinate
      A_menu.grade A_menu.powers true true (site.amplitude ^ par.β) y)
    mag (((2 : ℝ) ^ (N + 1) * base * C_menu) / (1 + dist x_pt center / (d : ℝ)) ^ P)
    (fun _ _ => Set.mem_univ _)
    (by
      intro y hy
      change phase (keyOf a) ((site.chart s).symm y) = _
      rw [hchartEq]; exact hPhaseOnU hy)
    (by
      intro y hy
      change W.weight.realField a ((site.chart s).symm y) = _
      rw [hchartEq]; exact hRealOnU hy)
    (by
      intro y hy
      change W.weight.imagField a ((site.chart s).symm y) = _
      rw [hchartEq]; exact hImagOnU hy)
    (by rw [hImg]; exact hProf false) (by rw [hImg]; exact hProf true)
  let f_a : ℝ := |mag| * (((2 : ℝ) ^ (N + 1) * base * C_menu) / (1 + dist x_pt center / (d : ℝ)) ^ P) *
    (1 + (2 : ℝ) ^ N * ‖orig.frequency‖)
  refine ⟨U_open, f_a, hUopen, hxInU, hJetPair.1.budget.2.1, hJetPair.1, hJetPair.2, ?_⟩
  rw [hkeyCtr, hkeySc]
  have hCancel : (1 + dist x_pt center / (d : ℝ)) ^ P * f_a =
      mag * ((2 : ℝ) ^ (N + 1) * base * C_menu) * (1 + (2 : ℝ) ^ N * ‖orig.frequency‖) := by
    dsimp only [f_a]
    rw [abs_of_nonneg hmagNN]
    field_simp [hDenPos.ne']
  rw [hCancel]
  have hmagLe : mag ≤ M_mag := hMagBd a
  have hfreqNormLe : 1 + (2 : ℝ) ^ N * ‖orig.frequency‖ ≤ 1 + (2 : ℝ) ^ N * value := by
    have hfe : orig.frequency = mk.frequency := rfl
    rw [hfe]
    gcongr
  have hmidNN : 0 ≤ (2 : ℝ) ^ (N + 1) * base * C_menu := by positivity
  calc
    mag * ((2 : ℝ) ^ (N + 1) * base * C_menu) * (1 + (2 : ℝ) ^ N * ‖orig.frequency‖)
        ≤ M_mag * ((2 : ℝ) ^ (N + 1) * base * C_menu) * (1 + (2 : ℝ) ^ N * value) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_right hmagLe hmidNN
          · exact hfreqNormLe
          · positivity
          · exact mul_nonneg hM0 hmidNN
    _ = M_mode := rfl

end ChargedPrimaryAttenuation

#print axioms growingPrimaryAttenConstant_pos
#print axioms chargedPrimaryAttenModeFee_nonneg
#print axioms charged_primary_letterAttenuatedVelocityWindow

end CriticalEmbedding.Feedback.Neon2MainPrimaryAttenBridge
