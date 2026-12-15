import CriticalEmbedding.Feedback.FreshCenterIntegral
import CriticalEmbedding.Convergence.PhysicalNormalMeanJets

noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint CriticalEmbedding.Endpoint.GaussianPrimary
open CriticalEmbedding.NewBatch09 CriticalEmbedding.Installation.NativeAccelerationJets
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n m : ℕ}
local notation "X₀" => CriticalEmbedding.E n
local notation "Pos₀" => {v : ℝ // 0 < v}

/-- Shift a globally zero-extended coefficient (including the true
coarse partition) through the fine Gaussian translation. Only a single
derivative of this coefficient is spent, evaluated at its own scale. -/
theorem fresh_center_mask {w : Pos₀} {A d : ℝ} (dn : 0 ≤ d) (f : X₀ → ℝ)
    (price : ForcingJet (m+1) w univ univ f A) (Y : X₀) :
    ForcingJet m w univ univ (fun x => f (x-d • Y) - f x)
      (A*(d/(w:ℝ))*‖Y‖) := by
  let u := -(d • Y)
  have smooth := contDiffOn_univ.mp price.smooth
  have lift : ContDiff ℝ ∞ (fun x => f (u+x)) :=
    smooth.comp (contDiff_const.add contDiff_id)
  have reg : ContDiff ℝ ∞ (fun x => f (x-d • Y) - f x) := by
    have a : ContDiff ℝ ∞ (fun x => f (u+x) - f x) := lift.sub smooth
    simpa only [u,sub_eq_add_neg,add_comm] using a
  have an := price.budget.2.1
  have wp := w.property
  refine ⟨reg.contDiffOn,reg.contDiffOn.of_le (by simp),by positivity,?_⟩
  intro k hk x _
  have aux (z : X₀) (_ : z ∈ (univ : Set X₀)) :
      ‖fderiv ℝ (iteratedFDeriv ℝ k f) z‖ ≤ A / (w:ℝ)^(k+1) := by
    rw [norm_fderiv_iteratedFDeriv, le_div_iff₀ (pow_pos wp _), mul_comm]
    exact price.budget.2.2 (k+1) (Nat.succ_le_succ hk) z (mem_univ _)
  have differentiable (z : X₀) (_ : z ∈ (univ : Set X₀)) :
      DifferentiableAt ℝ (iteratedFDeriv ℝ k f) z := by
    have H : ContDiffAt ℝ ∞ f z := smooth.contDiffAt
    exact (H.of_le (show ((k+1 : ℕ) : ℕ∞ω) ≤ ∞ by simp)).differentiableAt_iteratedFDeriv
      (by exact_mod_cast Nat.lt_succ_self k)
  have inc := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    differentiable aux (mem_univ x) (mem_univ (u+x))
  have eq : (fun x => f (x-d • Y) - f x) = (fun x => f (u+x)) - f := by
    funext z
    simp only [u,Pi.sub_apply,sub_eq_add_neg,add_comm]
  rw [eq,iteratedFDeriv_sub_apply (lift.contDiffAt.of_le (by simp))
    (smooth.contDiffAt.of_le (by simp)),iteratedFDeriv_comp_add_left]
  have e : ‖u + x - x‖ = d * ‖Y‖ := by
    rw [add_sub_cancel_right]
    unfold u
    rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg dn]
  rw [e] at inc
  apply (mul_le_mul_of_nonneg_left inc (pow_nonneg wp.le k)).trans_eq
  rw [pow_succ]
  field_simp <;> ring

/-- Pay the actual coefficient translation jointly with the energy
variation. The two constants below multiply the fees for the same
pair of rows, never a re-elected mark at a shifted centre. -/
theorem fresh_center_relative {w : Pos₀} {A C d : ℝ} (dn : 0 ≤ d) (Y : X₀)
    (O D₀ : Set X₀) (op : IsOpen O) (inside : D₀ ⊆ O)
    (f L P : X₀ → ℝ)
    (price : ForcingJet (m+1) w univ univ f A)
    (live : ForcingJet m w O D₀ P C)
    (change₀ : ForcingJet m w O D₀ (P-L) (C*(d/(w:ℝ)))) :
    ForcingJet m w O D₀ (fun x => f (x-d • Y)*P x - f x*L x)
      ((2:ℝ)^m*A*C*(d/(w:ℝ))*(‖Y‖+1)) := by
  have dp := fresh_center_mask dn f price Y
  have diff : ForcingJet m w O D₀ (fun x => f (x-d • Y)-f x) (A*(d/(w:ℝ))*‖Y‖) := by
    have sm := dp.smooth.mono (subset_univ O)
    exact ⟨sm,sm.of_le (by simp),dp.budget.2.1,fun k hk x _ =>
      dp.budget.2.2 k hk x (mem_univ _)⟩
  have direct : ForcingJet m w O D₀ f A := by
    have sm := price.smooth.mono (subset_univ O)
    exact ⟨sm,sm.of_le (by simp),price.budget.2.1,fun k hk x _ =>
      price.budget.2.2 k (hk.trans (Nat.le_succ m)) x (mem_univ _)⟩
  have paid := ForcingJet.add op inside (ForcingJet.product op inside diff live)
    (ForcingJet.product op inside direct change₀)
  have bill : (2:ℝ)^m*A*C*(d/(w:ℝ))*(‖Y‖+1) =
      (2:ℝ)^m*(A*(d/(w:ℝ))*‖Y‖)*C + (2:ℝ)^m*A*(C*(d/(w:ℝ))) := by ring
  rw [bill]
  apply paid.congr op inside
  intro x _
  change f (x-d • Y)*P x - f x*L x =
    (f (x-d • Y)-f x)*P x + f x * (P x - L x)
  ring
section Packed
variable {Θ Z : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
  [SecondCountableTopology Θ] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
local notation "Jₜ" => (((ℝ × Z) × X₀) × X₀)

/-- Incorporate the solved density just once. On the actual material
addresses this reads f at the same centre as H, ξ and the columns. -/
def freshCenterDressed (E : Jₜ → ℝ) (b : ℝ) (f : X₀ → ℝ) (q : Jₜ) : ℝ :=
  f (q.1.2-(q.1.1.1*b) • q.2)*E q

/-- Pay a whole signed density, after both integrations. The coefficient
fee is linear in its own m+1 jet price, not chosen anew for each later
coefficient. Thus the same estimate applies to the difference between
successive solutions of the original zero-width equation. -/
theorem fresh_center_dressed {w : Pos₀} {c C A b d : ℝ} (cp : 0 < c) (cn : 0 ≤ C)
    (bp : 0 < b) (dn : 0 ≤ d) (O : Set X₀) (op : IsOpen O)
    (ν : Measure Θ) [IsFiniteMeasure ν] (point : Θ → Z) (pt : Continuous point)
    (U : X₀ →L[ℝ] Z) (E : Jₜ → ℝ) (f : X₀ → ℝ)
    (price : ForcingJet (m+1) w univ univ f A) :
    let P := freshCenterRow E U point (d/b) d
    let L := freshCenterRow E U point 0 0
    let T := freshCenterDressed E b f
    let pair := fun p => freshCenterRow T U point (d/b) d p - freshCenterRow T U point 0 0 p
    let law := (volume : Measure X₀).prod ν
    let C' := (2:ℝ)^m * C * Real.exp (1+1/(2*c)) * (∫ Y : X₀, Real.exp (-(c/2)*‖Y‖^2)) * ν.real univ
    (∀ x ∈ O, ∀ z y, ContDiffAt ℝ ∞ E (((d/b,z),x),y) ∧ ContDiffAt ℝ ∞ E (((0,z),x),y)) →
    (∀ p : X₀ × Θ, let fee := C * Real.exp (-c*‖p.1‖^2)
      ForcingJet m w O O (P p) fee ∧ ForcingJet m w O O (P p - L p) (fee*(d/(w:ℝ)))) →
    (∀ x ∈ O, Integrable (fun p => pair p x) law) ∧
    ∀ x ∈ O, ∀ k ≤ m,
      (w:ℝ)^k*‖iteratedFDeriv ℝ k (fun z => ∫ p, pair p z ∂law) x‖ ≤ C'*(d/(w:ℝ))*A := by
  intro P L T pair law C' smooth native
  have an := price.budget.2.1
  have wp := w.property
  have sf := contDiffOn_univ.mp price.smooth
  have theta (q : Jₜ) : ContDiffAt ℝ ∞ (fun v : Jₜ => f (v.1.2-(v.1.1.1*b) • v.2)) q :=
    sf.comp_contDiffAt (f := fun v : Jₜ => v.1.2-(v.1.1.1*b) • v.2) q (by fun_prop)
  have measurable (k : ℕ) (x) (hx : x ∈ O) :
      Continuous (fun p => iteratedFDeriv ℝ k (pair p) x) := by
    obtain ⟨R₁,M₁,_⟩ := fresh_center_row T U point pt (d/b) d x k
      (fun z y => (theta _).mul (smooth x hx z y).1)
    obtain ⟨R₀,M₀,_⟩ := fresh_center_row T U point pt 0 0 x k
      (fun z y => (theta _).mul (smooth x hx z y).2)
    have eq (p) : iteratedFDeriv ℝ k (pair p) x =
        iteratedFDeriv ℝ k (freshCenterRow T U point (d/b) d p) x -
        iteratedFDeriv ℝ k (freshCenterRow T U point 0 0 p) x :=
      iteratedFDeriv_sub_apply ((R₁ p).of_le (by simp)) ((R₀ p).of_le (by simp))
    simp_rw [eq]
    exact M₁.sub M₀
  have paired (p : X₀ × Θ) : ForcingJet m w O O (pair p)
      ((2:ℝ)^m*A*(C * Real.exp (-c*‖p.1‖^2))*(d/(w:ℝ))*(‖p.1‖+1)) := by
    obtain ⟨live,delta⟩ := native p
    apply (fresh_center_relative dn p.1 O O op Subset.rfl f (L p) (P p) price live delta).congr op Subset.rfl
    intro x _
    simp only [pair,T,freshCenterDressed,P,L,freshCenterRow,Pi.sub_apply,
      div_mul_cancel₀ d bp.ne',zero_mul,zero_smul,sub_zero]
  let γ := Real.exp (1+1/(2*c))
  let decay : X₀ → ℝ := fun Y => Real.exp (-(c/2)*‖Y‖^2)
  let price₀ := (2:ℝ)^m*A*C*(d/(w:ℝ))
  have pn : 0 ≤ price₀ := by unfold price₀; positivity
  have bound (p : X₀ × Θ) (x) (hx : x∈O) (k) (hk : k≤m) :
      (w:ℝ)^k*‖iteratedFDeriv ℝ k (pair p) x‖ ≤ (price₀*γ)*decay p.1 := by
    apply ((paired p).budget.2.2 k hk x hx).trans
    have pay : (1+‖p.1‖)*Real.exp (-c*‖p.1‖^2) ≤ γ * decay p.1 := by
      simpa only [pow_one,Nat.factorial_one,Nat.cast_one,one_mul,γ,decay] using
        (absorb_gaussian_power 1 cp ‖p.1‖ (norm_nonneg _))
    calc
      _ = price₀*((1+‖p.1‖)*Real.exp (-c*‖p.1‖^2)) := by unfold price₀; ring
      _ ≤ price₀*(γ*decay p.1) := mul_le_mul_of_nonneg_left pay pn
      _ = _ := (mul_assoc _ _ _).symm
  have envelope : Integrable (fun p : X₀ × Θ => (price₀*γ)*decay p.1) law :=
    ((integrable_floor_gaussian n (half_pos cp)).const_mul _).comp_fst ν
  have rows : MaterialIntegralRows m w O law pair := {
    openDomain := op
    regular := ae_of_all _ fun p => (paired p).smooth
    measurable := fun k _ x hx => (measurable k x hx).aestronglyMeasurable
    envelope := fun _ p => (price₀*γ)*decay p.1
    integrable := fun _ _ => envelope
    nonnegative := fun _ _ => ae_of_all _ fun p => by unfold γ decay; positivity
    bound := fun k hk => ae_of_all _ fun p x hx => bound p x hx k hk }
  refine ⟨fun _ hx => rows.value_integrable hx,?_⟩
  intro x hx k hk
  rw [rows.integral_jet hk hx]
  have eq (v : X₀ [×k]→L[ℝ] ℝ) : ‖(w:ℝ)^k • v‖ = (w:ℝ)^k*‖v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg wp.le k)]
  rw [← eq,← integral_smul]
  apply (norm_integral_le_of_norm_le envelope (ae_of_all _ fun p => by rw [eq]; exact bound p x hx k hk)).trans_eq
  change (∫ p : X₀ × Θ, (fun Y => (price₀*γ)*decay Y) p.1 ∂(volume : Measure X₀).prod ν) = _
  rw [integral_fun_fst (μ := volume) (ν := ν) (fun Y : X₀ => (price₀*γ)*decay Y),
    smul_eq_mul,integral_const_mul]
  unfold C' price₀ γ decay
  ring

end Packed
#print axioms fresh_center_mask
#print axioms fresh_center_relative
#print axioms fresh_center_dressed
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
