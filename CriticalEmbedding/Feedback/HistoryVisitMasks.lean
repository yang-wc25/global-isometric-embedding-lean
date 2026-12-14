import CriticalEmbedding.Feedback.PhysicalColumnSum
import CriticalEmbedding.Feedback.GroundParameterMenu
import CriticalEmbedding.Feedback.GroundCarrier

/-! # Nested visit windows inside one original Gaussian footprint

The centre and the Hermite clock are fixed throughout the visits. A
margin between successive windows gives an open plateau for the next
one. All finite-order prices are bought on the original unit scale. -/

noncomputable section
open Set Function Filter Metric Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Topology ContDiff BigOperators NNReal Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Endpoint Endpoint.GaussianPrimary Convergence Convergence.Smoothing Installation
open CriticalEmbedding.Feedback
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 4096

variable {n : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

def historyVisitRadius : ℕ → ℝ
  | 0 => 1/4
  | j+1 => (1+historyVisitRadius j)/2

theorem history_visit_radius (j : ℕ) :
    0 < historyVisitRadius j ∧ historyVisitRadius j < 1 ∧
      historyVisitRadius j < historyVisitRadius (j+1) := by
  induction j with
  | zero => norm_num [historyVisitRadius]
  | succ j ih =>
    simp only [historyVisitRadius]
    exact ⟨by linarith only [ih.1],by linarith only [ih.2.1],by linarith only [ih.2.1]⟩

def historyVisitProfile (n j : ℕ) : ContDiffBump (0 : CriticalEmbedding.E n) :=
  ⟨historyVisitRadius (2*j),historyVisitRadius (2*j+1),
    (history_visit_radius _).1,(history_visit_radius _).2.2⟩

def historyVisitMask (z : X) (w : Pos) (ρ : ℝ) (j : ℕ) (x : X) : ℝ :=
  historyVisitProfile n j (ρ • siteOffset (registeredPrimaryWidth w) x z)

theorem history_visit_smooth (z : X) (w : Pos) (ρ : ℝ) (j : ℕ) :
    ContDiff ℝ ∞ (historyVisitMask z w ρ j) :=
  (historyVisitProfile n j).contDiff.comp
    (((contDiff_id.sub contDiff_const).const_smul _).const_smul ρ)

theorem history_visit_norm (z : X) (w : Pos) (ρ : ℝ) (j : ℕ)
    {x : X} (hx : x ∈ tsupport (historyVisitMask z w ρ j)) :
    ‖ρ • siteOffset (registeredPrimaryWidth w) x z‖ ≤ historyVisitRadius (2*j+1) := by
  let φ := historyVisitProfile n j
  let f := fun x : X => ρ • siteOffset (registeredPrimaryWidth w) x z
  have cont : Continuous f := by
    change Continuous (fun x : X => ρ • (((registeredPrimaryWidth w):ℝ)⁻¹ • (x-z)))
    fun_prop
  have mem : f x ∈ tsupport (φ : X → ℝ) := tsupport_comp_subset_preimage _ cont hx
  rw [φ.tsupport_eq,mem_closedBall,dist_zero_right] at mem
  exact mem

theorem history_visit_plateau (z : X) (w : Pos) (ρ : ℝ) (j : ℕ)
    {x : X} (hx : ‖ρ • siteOffset (registeredPrimaryWidth w) x z‖ < historyVisitRadius (2*j)) :
    historyVisitMask z w ρ j =ᶠ[𝓝 x] (fun _ => 1) := by
  let f := fun x : X => ρ • siteOffset (registeredPrimaryWidth w) x z
  have cont : Continuous f := by
    change Continuous (fun x : X => ρ • (((registeredPrimaryWidth w):ℝ)⁻¹ • (x-z)))
    fun_prop
  have small : ∀ᶠ y in 𝓝 x, ‖f y‖ < historyVisitRadius (2*j) :=
    cont.norm.continuousAt.eventually (gt_mem_nhds hx)
  filter_upwards [small] with y hy
  apply (historyVisitProfile n j).one_of_mem_closedBall
  rw [mem_closedBall,dist_zero_right]
  exact (show ‖f y‖ < historyVisitRadius (2*j) from hy).le

theorem history_visit_nested (z : X) (w : Pos) (ρ : ℝ) (j : ℕ)
    {x : X} (hx : x ∈ tsupport (historyVisitMask z w ρ j)) :
    historyVisitMask z w ρ (j+1) =ᶠ[𝓝 x] (fun _ => 1) := by
  apply history_visit_plateau
  rw [show 2*(j+1) = 2*j+1+1 by omega]
  exact (history_visit_norm z w ρ j hx).trans_lt (history_visit_radius _).2.2

#print axioms historyVisitRadius
#print axioms history_visit_radius
#print axioms historyVisitProfile
#print axioms historyVisitMask
#print axioms history_visit_smooth
#print axioms history_visit_norm
#print axioms history_visit_plateau
#print axioms history_visit_nested

theorem history_visit_body (z : X) (w : Pos) (ρ : ℝ) (j : ℕ) :
    tsupport (historyVisitMask z w ρ j) ⊆
      primaryCutoffBody (fun y => physicalGroundCutoff n (ρ • y)) z w := by
  intro x hx
  let d := registeredPrimaryWidth w
  have size : (d:ℝ) ≤ 2*(w:ℝ) := by
    nlinarith only [show (d:ℝ)^2 = 2*(w:ℝ)^2 from registeredPrimaryWidth_sq w,
      w.property,sq_nonneg (w:ℝ)]
  have unit : ‖ρ • siteOffset d x z‖ < 1 :=
    (history_visit_norm z w ρ j hx).trans_lt (history_visit_radius _).2.1
  have eq : ρ • GaussianPrimary.offset z w x = ((d:ℝ)/w) • (ρ • siteOffset d x z) := by
    rw [smul_comm ((d:ℝ)/w) ρ,siteOffset,smul_smul ((d:ℝ)/w),GaussianPrimary.offset,
      div_eq_mul_inv,mul_comm (d:ℝ),mul_assoc,mul_inv_cancel₀ d.property.ne',mul_one]
  rw [primaryCutoffBody_offset]
  apply subset_tsupport
  let φ : ContDiffBump (0:X) := ⟨1,2,one_pos,by norm_num⟩
  change ρ • GaussianPrimary.offset z w x ∈ Function.support (φ : X → ℝ)
  rw [φ.support_eq,mem_ball,dist_zero_right,eq,norm_smul,Real.norm_of_nonneg
    (div_nonneg d.property.le w.property.le)]
  exact (mul_lt_of_lt_one_right (div_pos d.property w.property) unit).trans_le
    ((div_le_iff₀ w.property).mpr size)

theorem history_visit_core (z : X) (w : Pos) {ρ : ℝ} (pos : 0 < ρ)
    {y : X} (hy : ‖y‖ < (1/4:ℝ)*ρ⁻¹) :
    historyVisitMask z w ρ 0 =ᶠ[𝓝 (z+(w:ℝ) • y)] (fun _ => 1) := by
  let d := registeredPrimaryWidth w
  have size : (w:ℝ) ≤ d := by
    nlinarith only [show (d:ℝ)^2 = 2*(w:ℝ)^2 from registeredPrimaryWidth_sq w,
      w.property,d.property,sq_nonneg (w:ℝ)]
  have small : ρ*‖y‖ < 1/4 := by
    rw [← div_eq_mul_inv,lt_div_iff₀ pos,mul_comm] at hy
    exact hy
  apply history_visit_plateau
  change ‖ρ • siteOffset d (z+(w:ℝ) • y) z‖ < 1/4
  rw [siteOffset,add_sub_cancel_left,smul_smul (d:ℝ)⁻¹ (w:ℝ),← div_eq_inv_mul,norm_smul,norm_smul,
    Real.norm_of_nonneg pos.le,Real.norm_of_nonneg (div_nonneg w.property.le d.property.le)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (norm_nonneg y) ((div_le_one d.property).mpr size)) pos.le) small

#print axioms history_visit_body
#print axioms history_visit_core

/-- A simultaneous price for every required derivative at every visit.
All masks are obtained by translating and dilating fixed profiles. -/
theorem history_visit_price (n ℓ : ℕ) (grade : ℕ → ℕ) :
    ∃ C ≥ (1:ℝ), ∀ (z : CriticalEmbedding.E n) (w : Pos) (ρ : ℝ), ρ ∈ Icc (0:ℝ) 1 →
      ∀ (O : Set (CriticalEmbedding.E n)) (p : Fin (ℓ+1)),
        ForcingJet (grade p.val+1) (registeredPrimaryWidth w) O O
          (historyVisitMask z w ρ p.val) C := by
  have raw (p : Fin (ℓ+1)) :=
    growingPrimary_cutoff_price (historyVisitProfile n p.val)
      (historyVisitProfile n p.val).hasCompactSupport (historyVisitProfile n p.val).contDiff
      (grade p.val+1)
  choose C paid using raw
  let B := max 1 (∑ p, (C p:ℝ))
  refine ⟨B,le_max_left ..,?_⟩
  intro z w ρ good O p
  let d := registeredPrimaryWidth w
  let f := fun y : CriticalEmbedding.E n => historyVisitProfile n p.val (ρ • y)
  have sf : ContDiff ℝ ∞ f := (historyVisitProfile n p.val).contDiff.comp
    (contDiff_id.const_smul ρ)
  have bound (y : CriticalEmbedding.E n) (k : ℕ) (hk : k ≤ grade p.val+1) :
      ‖iteratedFDeriv ℝ k f y‖ ≤ C p := by
    have h := (paid p ρ good univ).budget.2.2 k hk y (mem_univ _)
    change (1:ℝ)^k * ‖iteratedFDeriv ℝ k f y‖ ≤ C p at h
    simpa only [one_pow,one_mul] using h
  have le : (C p:ℝ) ≤ B :=
    (Finset.single_le_sum (s:=Finset.univ) (f:=fun q => (C q:ℝ))
      (fun q _ => (C q).2) (Finset.mem_univ p)).trans (le_max_right ..)
  have smooth := (history_visit_smooth z w ρ p.val).contDiffOn (s:=O)
  refine ⟨smooth,smooth.of_le (by simp),(C p).2.trans le,?_⟩
  intro k hk x _
  exact ((offset_profile_bound (J:=grade p.val+1) f sf d z x (C p).2 (bound _)).2.2
    k hk x rfl).trans le

#print axioms history_visit_price

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
