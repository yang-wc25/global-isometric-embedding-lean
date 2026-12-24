import CriticalEmbedding.Coefficients.NativeAngularMomentLayouts
import CriticalEmbedding.Feedback.Neon2MainRadialHaarSpec
import CriticalEmbedding.Feedback.Neon2MainTransportSubBallCore

/-!
# Uniform Sheet Sub-Ball Constants & Open-Strata Pushforward (`Neon2MainTransportSubBallStrata`)

Zero-blocker split of the two trace-independent sub-ball selection theorems from
`Neon2MainTransportSubBall.lean`, preserving the exact namespace
`CriticalEmbedding.Feedback.Neon2MainTransportSubBall` and exact public signatures:
1. `exists_uniform_sheet_subBall_constants`
2. `subBall_pushforward_radialMomentStrata`
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option profiler true
set_option profiler.threshold 500

open Set Function Filter Module MeasureTheory Metric Pointwise
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2MainTransportSubBall

open CriticalEmbedding
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.Coefficients
open CriticalEmbedding.Coefficients.FlagStarRows
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback.Neon2FullRadialSubBall
open CriticalEmbedding.Feedback.Neon2MainTransportSubBallCore

private local instance nativeMark_borel (k : ℕ) : BorelSpace (NativeMarkSource 96 k) := by
  unfold NativeMarkSource CriticalEmbedding.Coefficients.Continuation.RectPivotData
  infer_instance

private local instance nativeMark_haar (k : ℕ) :
    (volume : Measure (NativeMarkSource 96 k)).IsAddHaarMeasure :=
  nativeMark_volume_haar k

private local instance nativeRadialLaw_volume_haar (k : ℕ) :
    (nativeRadialLaw (volume : Measure (NativeMarkSource 96 k))).IsAddHaarMeasure :=
  nativeRadialLaw_haar _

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
    letI := nativeMark_volume_haar d.val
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
      have hEq : B_ord * (c_sep d * a) / a = B_ord * c_sep d := by
        rw [← mul_assoc, mul_div_cancel_right₀ _ ha.ne']
      rwa [hEq] at h1
    have hDenPos : 0 ≤ 4 * ((B_res : ℝ) + 1) ^ 3 :=
      mul_nonneg (by norm_num) (pow_nonneg (add_nonneg (Nat.cast_nonneg B_res) zero_le_one) 3)
    have hLz1 : L_z * t_room ≤ (c_sep d * a) / (4 * ((B_res : ℝ) + 1) ^ 3) :=
      hLz.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcs_ge ha.le) hDenPos)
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
    {reserve : ℝ} (_hres : 0 < reserve)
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
  letI (j : Fin k) : BorelSpace (NativeMarkSource 96 (arity j + 1)) := nativeMark_borel _
  letI (j : Fin k) : (law j).IsAddHaarMeasure := nativeRadialLaw_haar _
  let μ : Measure (radialMomentAmbient arity) := Measure.pi law
  haveI : (Measure.pi law).IsAddHaarMeasure := inferInstance
  let U_sub : Fin slots → Set (radialMomentBody arity) :=
    fun s => φ '' (U s ∩ {x : radialMomentBody arity | x.val ∈ interior (radialMomentBody arity)})
  have hPush (s : Fin slots) :=
    convex_subBall_open_and_measure μ hComp hConv hZero ht₀ hρpos hρle (U s) (hU s).1
  refine ⟨U_sub, fun s => ⟨(hPush s).1, ?_⟩, fun node hNode => ?_⟩
  · have hEq : radialMomentHaar arity (U_sub s) =
        ENNReal.ofReal (ρ_sub ^ Module.finrank ℝ (radialMomentAmbient arity)) * radialMomentHaar arity (U s) :=
      (hPush s).2.1
    rw [hEq, ENNReal.ofReal_mul (pow_nonneg hρpos.le _)]
    gcongr
    exact (hU s).2
  · have hPull (s : Fin slots) : ∃ x ∈ U s, node s = φ x := (hPush s).2.2 (node s) (hNode s)
    choose x hxU hxEq using hPull
    obtain ⟨pack, hNodeEq⟩ := hPack x hxU
    exact ⟨pack, fun s => (hxEq s).trans (congrArg φ (congrFun hNodeEq.symm s))⟩

end CriticalEmbedding.Feedback.Neon2MainTransportSubBall
