import CriticalEmbedding.Convergence.PhysicalSpatialQuarticAssembly
import CriticalEmbedding.NewBatch09.GramOperators

/-! A value comparison of two carriers at their original squared width. -/

noncomputable section
open Set Function Metric Filter IsManifold MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open Correction.IntegerCarriers CriticalEmbedding.NewBatch09

variable {n : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096

local notation "IM" => 𝓘(ℝ,X)

/-- Differentiate the exact double carrier, keeping the clock separate
from the Gaussian width. -/
theorem registered_fine_slow_clock (c : X) (d₀ : Pos) (ξ : StrongDual ℝ X) (x : X) :
    let φ := fun _ : Unit => fun y => ξ (y-c)
    let wave := fun _ : Unit => (d₀:ℝ)^2
    let carrier := materialIntegerPhase (Finsupp.single () (2 : ℤ)) φ wave
    let α := (2/(d₀:ℝ)^2) • ξ
    let r := fun y => (carrier y).re
    let s := fun y => (carrier y).im
    HasFDerivAt r ((-s x) • α) x ∧ HasFDerivAt s (r x • α) x := by
  intro φ wave carrier α r s
  have clock (y : X) : carrier y = Complex.exp (((α y-α c:ℝ):ℂ)*Complex.I) := by
    have value := congrFun (Correction.IntegerCarriers.integer_carrier_product_eq_exp
      (Finsupp.single () (2:ℤ)) φ wave) y
    have eq : carrier y = Complex.exp (Complex.I*(((2:ℝ)*ξ (y-c)/(d₀:ℝ)^2:ℝ):ℂ)) := by
      simpa [carrier,materialIntegerPhase,Finsupp.prod,φ,wave] using value
    have angle : α y-α c = (2:ℝ)*ξ (y-c)/(d₀:ℝ)^2 := by
      simp only [α,ContinuousLinearMap.smul_apply,smul_eq_mul,map_sub]
      ring
    rw [eq,angle,mul_comm Complex.I]
  have re : r = fun y => Real.cos (α y-α c) := by
    funext y
    exact (congrArg Complex.re (clock y)).trans (Complex.exp_ofReal_mul_I_re _)
  have im : s = fun y => Real.sin (α y-α c) := by
    funext y
    exact (congrArg Complex.im (clock y)).trans (Complex.exp_ofReal_mul_I_im _)
  rw [re,im]
  exact ⟨(α.hasFDerivAt.sub_const (α c)).cos,(α.hasFDerivAt.sub_const (α c)).sin⟩

#print axioms registered_fine_slow_clock

section SlowComparison

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Keep the opposite position inside the fast derivative. The
coefficient of the unknown position error is the single frequency
norm, even if the slow part is bounded only at a larger scale. -/
theorem rotating_differential_price {x : X} (r s : X → ℝ)
    (α : StrongDual ℝ X)
    (dr : HasFDerivAt r ((-s x) • α) x)
    (ds : HasFDerivAt s ((r x) • α) x)
    (hr : |r x| ≤ 1) (hs : |s x| ≤ 1)
    (A B : X → V) (da : DifferentiableAt ℝ A x) (db : DifferentiableAt ℝ B x)
    (F H : X → V)
    (eq : F =ᶠ[𝓝 x] fun z => r z • A z + (-s z) • B z)
    (companion : H x = s x • A x + r x • B x) :
    ‖fderiv ℝ F x‖ ≤ ‖fderiv ℝ A x‖ + ‖fderiv ℝ B x‖ + ‖α‖*‖H x‖ := by
  have dneg := ds.neg
  have dF := ((dr.smul da.hasFDerivAt).add (dneg.smul db.hasFDerivAt))
  have formula : fderiv ℝ F x =
      r x • fderiv ℝ A x + (-s x) • fderiv ℝ B x - α.smulRight (H x) := by
    rw [eq.fderiv_eq]
    refine dF.fderiv.trans ?_
    apply ContinuousLinearMap.ext
    intro u
    simp only [ContinuousLinearMap.smulRight_apply,add_apply,sub_apply,smul_apply,
      Pi.neg_apply,neg_apply,smul_eq_mul,companion]
    module
  have small (t : ℝ) (ht : |t| ≤ 1) (D₁ : X →L[ℝ] V) : ‖t • D₁‖ ≤ ‖D₁‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) ht
  rw [formula]
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (small _ hr _) (small _ (by rwa [abs_neg]) _)))
    (ContinuousLinearMap.norm_smulRight_apply α (H x)).le)

#print axioms rotating_differential_price

theorem pair_velocity_difference
    {x : X} (r s : X → ℝ) (α : StrongDual ℝ X)
    (dr : HasFDerivAt r ((-s x) • α) x) (ds : HasFDerivAt s ((r x) • α) x)
    (hr : |r x| ≤ 1) (hs : |s x| ≤ 1)
    (A B C D₁ F G P Q : X → V)
    (da : DifferentiableAt ℝ A x) (db : DifferentiableAt ℝ B x)
    (dc : DifferentiableAt ℝ C x) (dd : DifferentiableAt ℝ D₁ x)
    (f : F =ᶠ[𝓝 x] fun z => r z • A z + (-s z) • B z)
    (g : G =ᶠ[𝓝 x] fun z => s z • A z + r z • B z)
    (p : P =ᶠ[𝓝 x] fun z => r z • C z + (-s z) • D₁ z)
    (q : Q =ᶠ[𝓝 x] fun z => s z • C z + r z • D₁ z)
    {δ fee ε : ℝ} (sa : ‖fderiv ℝ A x‖ ≤ fee) (sb : ‖fderiv ℝ B x‖ ≤ fee)
    (sc : ‖fderiv ℝ C x‖ ≤ fee) (sd : ‖fderiv ℝ D₁ x‖ ≤ fee)
    (diff₁ : ‖F x - P x‖ ≤ δ) (diff₂ : ‖G x - Q x‖ ≤ δ)
    (small : 4*fee + ‖α‖*δ ≤ ε) :
    ‖fderiv ℝ (F-P) x‖ ≤ ε ∧ ‖fderiv ℝ (G-Q) x‖ ≤ ε := by
  have real : F-P =ᶠ[𝓝 x] fun z => r z • (A-C) z + (-s z) • (B-D₁) z := by
    filter_upwards [f,p] with z hz hp
    simp only [Pi.sub_apply,hz,hp]
    module
  have imag : G-Q =ᶠ[𝓝 x] fun z => s z • (A-C) z + r z • (B-D₁) z := by
    filter_upwards [g,q] with z hz hq
    simp only [Pi.sub_apply,hz,hq]
    module
  have left : ‖fderiv ℝ (A-C) x‖ ≤ fee+fee := by
    rw [fderiv_sub da dc]
    exact (norm_sub_le _ _).trans (add_le_add sa sc)
  have right : ‖fderiv ℝ (B-D₁) x‖ ≤ fee+fee := by
    rw [fderiv_sub db dd]
    exact (norm_sub_le _ _).trans (add_le_add sb sd)
  have budget : fee+fee+(fee+fee)+‖α‖*δ ≤ ε := by linarith only [small]
  constructor
  · have eq := rotating_differential_price r s α dr ds hr hs (A-C) (B-D₁)
      (da.sub dc) (db.sub dd) (F-P) (G-Q) real imag.eq_of_nhds
    exact eq.trans ((add_le_add (add_le_add left right)
      (mul_le_mul_of_nonneg_left diff₂ (norm_nonneg _))).trans budget)
  · have dneg : HasFDerivAt (fun z => -r z) ((s x) • α) x := by
      have identity : -((-s x) • α) = (s x) • α := by
        apply ContinuousLinearMap.ext
        intro u
        change -((-s x)*α u) = s x*α u
        ring
      have nn := dr.neg
      rw [identity] at nn
      exact nn
    have rot : G-Q =ᶠ[𝓝 x] fun z => s z • (A-C) z + (-(-r z)) • (B-D₁) z := by
      simpa only [neg_neg] using imag
    have comp : (-(F-P)) x = (-r x) • (A-C) x + s x • (B-D₁) x := by
      rw [Pi.neg_apply,real.eq_of_nhds]
      module
    have eq := rotating_differential_price s (fun z => -r z) α (by simpa using ds)
      dneg hs (by simpa) (A-C) (B-D₁) (da.sub dc) (db.sub dd) (G-Q) (-(F-P)) rot comp
    rw [Pi.neg_apply,norm_neg] at eq
    exact eq.trans ((add_le_add (add_le_add left right)
      (mul_le_mul_of_nonneg_left diff₁ (norm_nonneg _))).trans budget)

#print axioms pair_velocity_difference

theorem carrier_jet_at {O : Set X} (op : IsOpen O) {x : X} (hx : x ∈ O)
    {J : ℕ} (d : Pos) {L : ℝ}
    {A : X → V} (price : ForcingJet (J+1) d O O A ((d:ℝ)^2*L)) :
    DifferentiableAt ℝ A x ∧ ‖fderiv ℝ A x‖ ≤ (d:ℝ)*L := by
  refine ⟨(price.smooth.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp),?_⟩
  have bound := price.budget.2.2 1 (by omega) x hx
  rw [pow_one,norm_iteratedFDeriv_one,sq,mul_assoc] at bound
  exact le_of_mul_le_mul_left bound d.property

/-- No small derivative of the difference of the envelopes is required.
Their separate slow bounds and one small position discrepancy suffice. -/
theorem carrier_value_to_velocity
    {J : ℕ} (d : Pos) (c : X) (ξ : StrongDual ℝ X) {freq : ℝ} (hf : ‖ξ‖ ≤ freq)
    (O : Set X) (op : IsOpen O) (x : X) (hx : x ∈ O)
    (F G P Q A B C D₁ : X → V)
    {K E₀ : ℝ} (nn : 0 ≤ E₀)
    (ca : ForcingJet (J+1) d O O A ((d:ℝ)^2*K))
    (cb : ForcingJet (J+1) d O O B ((d:ℝ)^2*K))
    (cc : ForcingJet (J+1) d O O C ((d:ℝ)^2*K))
    (cd : ForcingJet (J+1) d O O D₁ ((d:ℝ)^2*K)) :
    let phase := materialIntegerPhase (Finsupp.single () (2:ℤ))
      (fun _ : Unit => fun y => ξ (y-c)) (fun _ => (d:ℝ)^2)
    let r := fun y => (phase y).re
    let s := fun y => (phase y).im
    ‖phase x‖ = 1 →
    (∀ y ∈ O,
      F y = r y • A y + (-s y) • B y ∧ G y = s y • A y + r y • B y ∧
      P y = r y • C y + (-s y) • D₁ y ∧ Q y = s y • C y + r y • D₁ y) →
    ‖F x - P x‖ ≤ (d:ℝ)^2*E₀ → ‖G x - Q x‖ ≤ (d:ℝ)^2*E₀ →
    let price := 4*((d:ℝ)*K) + 2*freq*E₀
    ‖fderiv ℝ (F-P) x‖ ≤ price ∧ ‖fderiv ℝ (G-Q) x‖ ≤ price := by
  intro phase r s one rep small₁ small₂ price
  obtain ⟨dra,drb⟩ := registered_fine_slow_clock c d ξ x
  have hr : |r x| ≤ 1 := (Complex.abs_re_le_norm (phase x)).trans_eq one
  have hs : |s x| ≤ 1 := (Complex.abs_im_le_norm (phase x)).trans_eq one
  obtain ⟨da,pa⟩ := carrier_jet_at op hx d ca
  obtain ⟨db,pb⟩ := carrier_jet_at op hx d cb
  obtain ⟨dc,pc⟩ := carrier_jet_at op hx d cc
  obtain ⟨dd,pd⟩ := carrier_jet_at op hx d cd
  refine pair_velocity_difference r s ((2/(d:ℝ)^2) • ξ) dra drb hr hs A B C D₁ F G P Q
    da db dc dd ?_ ?_ ?_ ?_ pa pb pc pd small₁ small₂ ?_
  · filter_upwards [op.mem_nhds hx] with y hy
    exact (rep y hy).1
  · filter_upwards [op.mem_nhds hx] with y hy
    exact (rep y hy).2.1
  · filter_upwards [op.mem_nhds hx] with y hy
    exact (rep y hy).2.2.1
  · filter_upwards [op.mem_nhds hx] with y hy
    exact (rep y hy).2.2.2
  · have dp := d.property
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 2/(d:ℝ)^2)]
    apply add_le_add le_rfl
    calc
      _ = 2*‖ξ‖*E₀ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf (by norm_num)) nn

#print axioms carrier_value_to_velocity

end SlowComparison

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
