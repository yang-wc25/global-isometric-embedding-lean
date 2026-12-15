import CriticalEmbedding.Convergence.PhysicalFixedMomentPrimary
import CriticalEmbedding.Endpoint.FixedGaussianPlacement
import CriticalEmbedding.Feedback.FreshRadialBoundary

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped Classical ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M]
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 180000

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) L n M

set_option maxHeartbeats 2600000 in
/-- Demodulate in the normalized offset variable, keeping the prescribed
positive carrier, the original chart and the same cutoff. -/
theorem registered_inverse_material {site : Site} (B : FixedGaussianMaterial site)
    (U V : X → Y) (su : ContDiff ℝ ∞ U) (sv : ContDiff ℝ ∞ V) :
    let d := (B.width:ℝ)
    let x := fun y : X => B.center + d • y
    let t := fun y : X => B.frequency y / d
    ∃ T : FixedGaussianMaterial site,
      T.source = B.source ∧ T.center = B.center ∧ T.width = B.width ∧
      T.frequency = B.frequency ∧ T.cutoff = B.cutoff ∧
      (∀ y : X,
        GaussianPrimary.envelope y • T.realShape y =
          ((d^2)⁻¹ * B.cutoff y) • (Real.cos (t y) • U (x y) + Real.sin (t y) • V (x y)) ∧
        GaussianPrimary.envelope y • T.imagShape y =
          ((d^2)⁻¹ * B.cutoff y) • (Real.cos (t y) • V (x y) - Real.sin (t y) • U (x y))) ∧
      T.nativeReal = (fun w => B.cutoff (GaussianPrimary.offset B.center d w) • U w) ∧
      T.nativeImag = (fun w => B.cutoff (GaussianPrimary.offset B.center d w) • V w) := by
  intro d x t
  let f := fun y : X => Real.cos (t y) • U (x y) + Real.sin (t y) • V (x y)
  let g := fun y : X => Real.cos (t y) • V (x y) - Real.sin (t y) • U (x y)
  let a := fun y : X => (GaussianPrimary.envelope y)⁻¹ * (d^2)⁻¹
  have sx : ContDiff ℝ ∞ x := contDiff_const.add (contDiff_id.const_smul d)
  have st : ContDiff ℝ ∞ t := B.frequency.contDiff.div_const d
  have sf : ContDiff ℝ ∞ f := (st.cos.smul (su.comp sx)).add (st.sin.smul (sv.comp sx))
  have sg : ContDiff ℝ ∞ g := (st.cos.smul (sv.comp sx)).sub (st.sin.smul (su.comp sx))
  have nz (y : X) : GaussianPrimary.envelope y ≠ 0 := (Real.exp_pos _).ne'
  have sa : ContDiff ℝ ∞ a := contDiffOn_univ.mp
    ((GaussianPrimary.envelope_smooth.contDiffOn.inv (fun y _ => nz y)).mul contDiffOn_const)
  let T : FixedGaussianMaterial site := {B with
    cosine := fun y => a y • f y
    sine := fun y => a y • g y
    cosine_regular := sa.smul sf
    sine_regular := sa.smul sg}
  have scale (y : X) (v : Y) :
      GaussianPrimary.envelope y • (B.cutoff y • (a y • v)) =
        ((d^2)⁻¹ * B.cutoff y) • v := by
    simp only [a,smul_smul]
    congr 1
    field_simp [nz y,show d ≠ 0 from B.width.property.ne'] <;> ring
  have re (y : X) : GaussianPrimary.envelope y • T.realShape y =
      ((d^2)⁻¹ * B.cutoff y) • f y := scale y _
  have im (y : X) : GaussianPrimary.envelope y • T.imagShape y =
      ((d^2)⁻¹ * B.cutoff y) • g y := scale y _
  refine ⟨T,rfl,rfl,rfl,rfl,rfl,fun y => ⟨re y,im y⟩,?_⟩
  have both (w : X) :
      let y := GaussianPrimary.offset B.center d w
      T.nativeReal w = B.cutoff y • U w ∧ T.nativeImag w = B.cutoff y • V w := by
    intro y
    have dn : d ≠ 0 := B.width.property.ne'
    have back : x y = w := by
      dsimp only [x,y,GaussianPrimary.offset]
      rw [smul_smul,mul_inv_cancel₀ dn,one_smul]
      abel
    have angle : GaussianPrimary.phase B.frequency B.center w / d^2 = t y := by
      dsimp only [t,y,GaussianPrimary.phase,GaussianPrimary.offset]
      rw [map_smul,smul_eq_mul]
      field_simp [dn] <;> ring
    have cancel (v : Y) : d^2 • (((d^2)⁻¹ * B.cutoff y) • v) = B.cutoff y • v := by
      rw [smul_smul,←mul_assoc,mul_inv_cancel₀ (pow_ne_zero 2 dn),one_mul]
    have ra : GaussianPrimary.positionAmplitude T.realShape B.center d w = B.cutoff y • f y := by
      change d^2 • (GaussianPrimary.envelope y • T.realShape y) = _
      rw [re,cancel]
    have ia : GaussianPrimary.positionAmplitude T.imagShape B.center d w = B.cutoff y • g y := by
      change d^2 • (GaussianPrimary.envelope y • T.imagShape y) = _
      rw [im,cancel]
    have rot := GaussianPrimary.position_rotation B.frequency T.realShape T.imagShape B.center d w
    constructor
    · apply rot.1.trans
      rw [ra,ia,angle]
      change _ = B.cutoff y • U w
      simp only [f,g,back]
      calc
        _ = (Real.sin (t y)^2 + Real.cos (t y)^2) • (B.cutoff y • U w) := by module
        _ = _ := by rw [Real.sin_sq_add_cos_sq,one_smul]
    · apply rot.2.trans
      rw [ra,ia,angle]
      simp only [f,g,back]
      calc
        _ = (Real.sin (t y)^2 + Real.cos (t y)^2) • (B.cutoff y • V w) := by module
        _ = _ := by rw [Real.sin_sq_add_cos_sq,one_smul]
  exact ⟨funext fun w => (both w).1,funext fun w => (both w).2⟩

section FreshRealization

variable {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}

/-- Demodulate on the old installed chart, then restrict by a narrow aperture.
Only the old cutoff, not the moving partition amplitude, is retained.
A dead centre carries an empty body. -/
theorem freshRadialNarrow (B : FixedGaussianMaterial site)
    (U V : X → Y) (su : ContDiff ℝ ∞ U) (sv : ContDiff ℝ ∞ V)
    (χ : X → ℝ) (smooth : ContDiff ℝ ∞ χ)
    (support : tsupport χ ⊆ Metric.closedBall (0:X) 2)
    (α rad ρ : ℝ) (rp : 0 < rad) (tight : rad ≤ ρ) (allowed : Set M) :
    let d := (B.width:ℝ)
    let off := GaussianPrimary.offset B.center d
    let narrow := fun z => χ (ρ • off z)
    let gate := if α = 0 then (fun _ : X => (0:ℝ)) else narrow
    (α ≠ 0 → B.chart.symm '' (B.body ∩ tsupport narrow) ⊆ allowed) →
    ∃ T : FixedGaussianMaterial site,
      T.source = B.source ∧ T.center = B.center ∧ T.width = B.width ∧
      T.frequency = B.frequency ∧ T.body ⊆ B.body ∩ tsupport narrow ∧
      T.chart.symm '' T.body ⊆ allowed ∧
      (α = 0 → T.body = ∅) ∧
      (∀ y ∈ T.body, ∀ j, |(y-B.center) j| ≤ d*(3/rad)) ∧
      T.nativeReal = (fun x => gate x • (B.cutoff (off x) • U x)) ∧
      T.nativeImag = (fun x => gate x • (B.cutoff (off x) • V x)) ∧
      ∀ y : X, let z := B.center + d • y
        let t := B.frequency y / d
        let a := (d^2)⁻¹ * (gate z * B.cutoff y)
        GaussianPrimary.envelope y • T.realShape y =
          a • (Real.cos t • U z + Real.sin t • V z) ∧
        GaussianPrimary.envelope y • T.imagShape y =
          a • (Real.cos t • V z - Real.sin t • U z) := by
  intro d off narrow gate fits
  let warp := fun x : X => ρ • off x
  have regular : ContDiff ℝ ∞ warp :=
    ((contDiff_id.sub contDiff_const).const_smul d⁻¹).const_smul ρ
  have sg : ContDiff ℝ ∞ gate := by
    by_cases h : α = 0
    · simp only [gate,if_pos h]
      exact contDiff_const
    · simp only [gate,if_neg h]
      exact smooth.comp regular
  obtain ⟨A,src,ctr,wd,fq,cut,profiles,re,im⟩ := registered_inverse_material B U V su sv
  let T := A.masked gate sg
  have same : A.body = B.body := by
    change primaryCutoffBody A.cutoff A.center A.width =
      primaryCutoffBody B.cutoff B.center B.width
    rw [cut,ctr,wd]
  have chart : T.chart = B.chart := congrArg site.chart src
  have inside : T.body ⊆ B.body ∩ tsupport gate := by
    rw [← same]
    exact A.masked_body_subset gate sg
  have dead (h : α = 0) : T.body = ∅ := by
    have hempty : tsupport gate = ∅ := by
      simp [gate,h,tsupport,Function.support]
    exact Set.eq_empty_of_subset_empty ((inside.trans inter_subset_right).trans hempty.le)
  have live : T.body ⊆ B.body ∩ tsupport narrow := by
    by_cases h : α = 0
    · rw [dead h]
      exact empty_subset _
    · simpa only [gate,if_neg h] using inside
  refine ⟨T,src,ctr,wd,fq,live,?_,dead,?_,?_,?_,?_⟩
  · rw [chart]
    by_cases h : α = 0
    · rw [dead h,Set.image_empty]; exact empty_subset _
    · exact (Set.image_mono live).trans (fits h)
  · intro x hx j
    have mem : warp x ∈ Metric.closedBall (0:X) 2 :=
      support (tsupport_comp_subset_preimage χ regular.continuous (live hx).2)
    have bound : ‖warp x‖ ≤ 2 := by
      simpa only [Metric.mem_closedBall,dist_zero_right] using mem
    have coord : |(warp x) j| ≤ 2 := by
      simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le (warp x) j).trans bound
    have hp := rp.trans_le tight
    have dp : 0 < d := B.width.property
    change |ρ * (d⁻¹ * (x-B.center) j)| ≤ 2 at coord
    rw [abs_mul,abs_of_pos hp,abs_mul,abs_inv,abs_of_pos dp] at coord
    have small : rad * (d⁻¹ * |(x-B.center) j|) ≤ 2 :=
      (mul_le_mul_of_nonneg_right tight (by positivity)).trans coord
    field_simp [dp,rp] at small ⊢
    linarith only [small,dp]
  · funext x
    exact (A.masked_positions gate sg x).1.trans (congrArg (fun v : Y => gate x • v) (congrFun re x))
  · funext x
    exact (A.masked_positions gate sg x).2.trans (congrArg (fun v : Y => gate x • v) (congrFun im x))
  · intro y z t a
    have scale (G : X → Y) (v : Y)
        (e : GaussianPrimary.envelope y • G y = ((d^2)⁻¹ * B.cutoff y) • v) :
        GaussianPrimary.envelope y • (gate z • G y) = a • v := by
      rw [smul_comm (GaussianPrimary.envelope y) (gate z),e,smul_smul]
      dsimp only [a]
      rw [mul_left_comm]
    constructor
    · rw [show T.realShape = _ from (A.masked_shapes gate sg).1]
      simp only [ctr,wd]
      exact scale _ _ (profiles y).1
    · rw [show T.imagShape = _ from (A.masked_shapes gate sg).2]
      simp only [ctr,wd]
      exact scale _ _ (profiles y).2

end FreshRealization

/-- A fixed gap between the two apertures removes the old cutoff exactly.
No radial monotonicity, or sign of the cutoff, is required. -/
theorem freshRadial_inner_gate (χ : X → ℝ)
    (unit : ∀ y : X, ‖y‖ < 1 → χ y = 1)
    (supp : tsupport χ ⊆ Metric.closedBall (0:X) 2)
    {rad ρ : ℝ} (rp : 0 < rad) (gap : 2*rad < ρ) (y : X) :
    χ (ρ • y) * χ (rad • y) = χ (ρ • y) := by
  by_cases hy : χ (ρ • y) = 0
  · rw [hy,zero_mul]
  have hp : 0 < ρ := (mul_pos (by norm_num) rp).trans gap
  have large : ‖ρ • y‖ ≤ 2 := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using supp (subset_tsupport _ hy)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp] at large
  have tiny : ‖rad • y‖ < 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos rp]
    have limit : ‖y‖ ≤ 2 / ρ := (le_div_iff₀ hp).mpr ((mul_comm _ _).trans_le large)
    refine (mul_le_mul_of_nonneg_left limit rp.le).trans_lt ?_
    rw [← mul_div_assoc,div_lt_iff₀ hp]
    linarith only [gap]
  rw [unit _ tiny,mul_one]

/-- Support control in the physical chart. The old aperture is locally
constant, including at the boundary of the new support. -/
theorem freshRadial_aperture_support {site : Site} (B : FixedGaussianMaterial site)
    (χ : X → ℝ) (unit : ∀ y : X, ‖y‖ < 1 → χ y = 1)
    (supp : tsupport χ ⊆ Metric.closedBall (0:X) 2)
    {rad ρ : ℝ} (rp : 0 < rad) (gap : 2*rad < ρ)
    (cut : B.cutoff = (fun y => χ (rad • y))) :
    let d := (B.width:ℝ)
    let off := GaussianPrimary.offset B.center d
    let narrow := fun z => χ (ρ • off z)
    tsupport narrow ⊆ B.body ∩ Metric.closedBall B.center (d*(2/ρ)) ∧
    ∀ z ∈ tsupport narrow, (B.cutoff ∘ off) =ᶠ[𝓝 z] (fun _ => 1) := by
  intro d off narrow
  have dp : 0 < d := B.width.property
  have hp : 0 < ρ := (mul_pos (by norm_num) rp).trans gap
  have co : Continuous off := (continuous_id.sub continuous_const).const_smul d⁻¹
  have limit (z) (hz : z ∈ tsupport narrow) : ‖off z‖ ≤ 2/ρ := by
    have hit := supp (tsupport_comp_subset_preimage χ (co.const_smul ρ) hz)
    change ρ • off z ∈ Metric.closedBall (0:X) 2 at hit
    have large : ‖ρ • off z‖ ≤ 2 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hit
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp] at large
    exact (le_div_iff₀ hp).mpr ((mul_comm _ _).trans_le large)
  have flat (z) (hz : z ∈ tsupport narrow) : (B.cutoff ∘ off) =ᶠ[𝓝 z] (fun _ => 1) := by
    have lt : ‖rad • off z‖ < 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos rp]
      refine (mul_le_mul_of_nonneg_left (limit z hz) rp.le).trans_lt ?_
      rw [← mul_div_assoc,div_lt_iff₀ hp]
      linarith only [gap]
    have nearGate : {w : X | ‖rad • off w‖ < 1} ∈ 𝓝 z :=
      (isOpen_lt (co.const_smul rad).norm continuous_const).mem_nhds lt
    filter_upwards [nearGate] with w hw
    rw [Function.comp_apply,cut]
    exact unit _ hw
  refine ⟨?_,flat⟩
  intro z hz
  constructor
  · apply (primaryCutoffBody_offset B.cutoff B.center B.width z).mpr
    apply subset_tsupport
    have eq : B.cutoff (off z) = 1 := (flat z hz).eq_of_nhds
    exact fun bad => one_ne_zero (eq.symm.trans bad)
  · rw [Metric.mem_closedBall,dist_eq_norm]
    have back : d • off z = z - B.center := smul_inv_smul₀ dp.ne' _
    calc
      _ = d*‖off z‖ := by rw [← back, norm_smul, Real.norm_eq_abs, abs_of_pos dp]
      _ ≤ _ := mul_le_mul_of_nonneg_left (limit z hz) dp.le

/-- Reuse both genuine fields of the same angular mark. The old aperture
vanishes from the formula, not just from the bound. At a boundary-discarded
centre there is no support and both fields are identically zero. -/
theorem freshRadial_mounted {site : Site} (B : FixedGaussianMaterial site)
    (U V : X → Y) (su : ContDiff ℝ ∞ U) (sv : ContDiff ℝ ∞ V)
    (χ : X → ℝ) (smooth : ContDiff ℝ ∞ χ)
    (unit : ∀ y : X, ‖y‖ < 1 → χ y = 1)
    (supp : tsupport χ ⊆ Metric.closedBall (0:X) 2)
    {rad ρ : ℝ} (rp : 0 < rad) (gap : 2*rad < ρ)
    (cut : B.cutoff = (fun y => χ (rad • y))) (mask : X → ℝ) :
    let d := (B.width:ℝ)
    let off := GaussianPrimary.offset B.center d
    let α := freshRadialCenter mask B.center (d*(2/ρ))
    let narrow := fun z => χ (ρ • off z)
    let gate := if α = 0 then (fun _ : X => (0:ℝ)) else narrow
    ∃ T : FixedGaussianMaterial site,
      T.source = B.source ∧ T.center = B.center ∧ T.width = B.width ∧
      T.frequency = B.frequency ∧ T.body ⊆ B.body ∩ tsupport narrow ∧
      T.body ⊆ tsupport mask ∧ (α = 0 → T.body = ∅) ∧
      (∀ y ∈ T.body, ∀ j, |(y-B.center) j| ≤ d*(3/rad)) ∧
      T.nativeReal = gate • U ∧ T.nativeImag = gate • V ∧
      ∀ y : X, let z := B.center + d • y
        let t := B.frequency y / d
        let a := (d^2)⁻¹ * gate z
        GaussianPrimary.envelope y • T.realShape y =
          a • (Real.cos t • U z + Real.sin t • V z) ∧
        GaussianPrimary.envelope y • T.imagShape y =
          a • (Real.cos t • V z - Real.sin t • U z) := by
  intro d off α narrow gate
  have collar := freshRadial_aperture_support B χ unit supp rp gap cut
  have good (ha : α ≠ 0) : tsupport narrow ⊆ tsupport mask := by
    have safe : Metric.closedBall B.center (d*(2/ρ)) ⊆ tsupport mask := by
      by_contra bad
      apply ha
      simp only [α,freshRadialCenter,if_neg bad]
    exact (collar.1.trans inter_subset_right).trans safe
  obtain ⟨T,home,c,h,f,nesting,_,dead,box,re,im,profiles⟩ :=
    freshRadialNarrow B U V su sv χ smooth supp α rad ρ rp
      (by linarith only [rp,gap]) (B.chart.symm '' tsupport mask)
      (fun ha => Set.image_mono (inter_subset_right.trans (good ha)))
  have absorb (z : X) : gate z * B.cutoff (off z) = gate z := by
    by_cases zero : α = 0
    · simp only [gate,if_pos zero,zero_mul]
    · simpa only [gate,if_neg zero,cut,narrow] using freshRadial_inner_gate χ unit supp rp gap (off z)
  refine ⟨T,home,c,h,f,nesting,?_,dead,box,?_,?_,?_⟩
  · by_cases zero : α = 0
    · rw [dead zero]
      exact empty_subset _
    · exact (nesting.trans inter_subset_right).trans (good zero)
  · funext z
    rw [re]
    change gate z • (B.cutoff (off z) • U z) = gate z • U z
    rw [smul_smul,absorb]
  · funext z
    rw [im]
    change gate z • (B.cutoff (off z) • V z) = gate z • V z
    rw [smul_smul,absorb]
  · intro y z t a
    have back : off z = y := GaussianPrimary.offset_centered B.width.property.ne' B.center y
    have keep : gate z * B.cutoff y = gate z := by simpa only [back] using absorb z
    have pair := profiles y
    change GaussianPrimary.envelope y • T.realShape y =
          ((d^2)⁻¹ * (gate z * B.cutoff y)) • (Real.cos t • U z + Real.sin t • V z) ∧
        GaussianPrimary.envelope y • T.imagShape y =
          ((d^2)⁻¹ * (gate z * B.cutoff y)) • (Real.cos t • V z - Real.sin t • U z) at pair
    rw [keep] at pair
    exact pair

#print axioms registered_inverse_material
#print axioms freshRadialNarrow
#print axioms freshRadial_aperture_support
#print axioms freshRadial_mounted

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
