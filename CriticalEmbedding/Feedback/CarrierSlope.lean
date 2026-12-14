import CriticalEmbedding.Feedback.SymbolBounds

/-! Price the two slow derivatives of the actual chirped Gaussian,
after cancelling the common carrier frequency exactly. -/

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


open Endpoint.PrimaryGaussianTransport GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open GlobalEmbedding.Upgrade


open Endpoint.GaussianPrimary

theorem half_quadratic_offset (B : X →L[ℝ] StrongDual ℝ X) (w : Pos) (c x : X) :
    let y := GaussianPrimary.offset c w
    let q := fun z => B (y z) (y z) / 2
    DifferentiableAt ℝ q x ∧
      (w:ℝ)^2 * ‖fderiv ℝ q x‖ ≤ ‖B‖ * ‖x-c‖ := by
  intro y q
  let A := ((w:ℝ)⁻¹) • ContinuousLinearMap.id ℝ X
  have dy : HasFDerivAt y A x := ((hasFDerivAt_id x).sub_const c).const_smul ((w:ℝ)⁻¹)
  have df := ((B.hasFDerivAt.comp x dy).clm_apply dy)
  have derivative := df.const_mul ((2:ℝ)⁻¹)
  have eq : q = fun z => (2:ℝ)⁻¹ * (B (y z) (y z)) := by
    funext z
    exact div_eq_inv_mul _ _
  rw [eq]
  refine ⟨derivative.differentiableAt,?_⟩
  have wp := w.property
  let t := (w:ℝ)⁻¹
  have tp : 0 < t := inv_pos.mpr wp
  have off : ‖y x‖ = t * ‖x-c‖ := by
    rw [show y x = t • (x-c) from rfl,norm_smul,Real.norm_of_nonneg tp.le]
  have row (u v : X) : ‖B u v‖ ≤ ‖B‖*‖u‖*‖v‖ :=
    ((B u).le_opNorm v).trans (mul_le_mul_of_nonneg_right (B.le_opNorm u) (norm_nonneg _))
  have bound : ‖fderiv ℝ (fun z => (2:ℝ)⁻¹ * (B (y z) (y z))) x‖ ≤ ‖B‖*‖x-c‖/(w:ℝ)^2 := by
    have eqD : fderiv ℝ (fun z => (2:ℝ)⁻¹ * (B (y z) (y z))) x = _ := derivative.fderiv
    rw [eqD]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    have sc : ‖A u‖ = t*‖u‖ := by
      change ‖t • u‖ = _
      rw [norm_smul,Real.norm_of_nonneg tp.le]
    change ‖(2:ℝ)⁻¹ * (B (y x) (A u) + B (A u) (y x))‖ ≤ _
    rw [norm_mul,Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ)⁻¹)]
    apply (mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (add_le_add (row (y x) (A u)) (row (A u) (y x))))
      (by norm_num : 0 ≤ (2:ℝ)⁻¹)).trans_eq
    rw [sc,off]
    unfold t
    field_simp
    <;> ring
  exact (mul_le_mul_of_nonneg_left bound (sq_nonneg (w:ℝ))).trans_eq (mul_div_cancel₀ _ (sq_pos_of_pos wp).ne')

#print axioms half_quadratic_offset

theorem oscillator_velocity_split (δ : ℝ) (nz : δ ≠ 0)
    (c x : X) (ξ : StrongDual ℝ X)
    (a b : X → ℝ) (da : DifferentiableAt ℝ a x) (db : DifferentiableAt ℝ b x) :
    let t := fun z => ξ (z-c)/δ + b z
    let R := fun z => δ*a z*Real.cos (t z)
    let I := fun z => δ*a z*Real.sin (t z)
    δ • fderiv ℝ I x - R x • ξ =
      δ • (Real.sin (t x) • (δ • fderiv ℝ a x) + (a x * Real.cos (t x)) • (δ • fderiv ℝ b x)) ∧
    δ • fderiv ℝ R x + I x • ξ =
      δ • (Real.cos (t x) • (δ • fderiv ℝ a x) - (a x * Real.sin (t x)) • (δ • fderiv ℝ b x)) := by
  intro t R I
  have affine : HasFDerivAt (fun v => ξ (v-c)/δ) (δ⁻¹ • ξ) x := by
    have p := (ξ.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const c)).const_mul δ⁻¹
    simp [div_eq_inv_mul, Function.comp_def] at p ⊢
    exact p
  have dt : HasFDerivAt t (δ⁻¹ • ξ + fderiv ℝ b x) x := affine.add db.hasFDerivAt
  have real : fderiv ℝ R x = _ := ((da.hasFDerivAt.const_mul δ).mul dt.cos).fderiv
  have imag : fderiv ℝ I x = _ := ((da.hasFDerivAt.const_mul δ).mul dt.sin).fderiv
  rw [real,imag]
  constructor
  · apply ContinuousLinearMap.ext
    intro u
    simp only [R, sub_apply, add_apply, smul_apply,smul_eq_mul]
    field_simp [nz]
    <;> ring
  · apply ContinuousLinearMap.ext
    intro u
    simp only [I, sub_apply, add_apply, smul_apply,smul_eq_mul,neg_apply]
    field_simp [nz]
    <;> ring

#print axioms oscillator_velocity_split

theorem oscillator_velocity_bound {δ A B : ℝ} (dp : 0 < δ)
    (c x : X) (ξ : StrongDual ℝ X)
    (a b : X → ℝ) (da : DifferentiableAt ℝ a x) (db : DifferentiableAt ℝ b x)
    (unit : |a x| ≤ 1)
    (grad : δ * ‖fderiv ℝ a x‖ ≤ A) (angular : δ * ‖fderiv ℝ b x‖ ≤ B) :
    let t := fun z => ξ (z-c)/δ + b z
    let R := fun z => δ*a z*Real.cos (t z)
    let I := fun z => δ*a z*Real.sin (t z)
    ‖δ • fderiv ℝ I x - R x • ξ‖ ≤ δ*(A+B) ∧
    ‖δ • fderiv ℝ R x + I x • ξ‖ ≤ δ*(A+B) := by
  intro t R I
  obtain ⟨left,right⟩ := oscillator_velocity_split δ dp.ne' c x ξ a b da db
  have price (L : StrongDual ℝ X) (s M : ℝ) (size : |s| ≤ 1) (bound : δ*‖L‖ ≤ M) :
      ‖s • (δ • L)‖ ≤ M := by
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_of_nonneg dp.le]
    exact (mul_le_of_le_one_left (mul_nonneg dp.le (norm_nonneg _)) size).trans bound
  have s := Real.abs_sin_le_one (t x)
  have v := Real.abs_cos_le_one (t x)
  have both {u : ℝ} (le : |u| ≤ 1) : |a x * u| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) unit).trans le
  rw [left,right,norm_smul,norm_smul,Real.norm_of_nonneg dp.le]
  exact ⟨mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
    (price _ _ _ s grad) (price _ _ _ (both v) angular))) dp.le,
    mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add
      (price _ _ _ v grad) (price _ _ _ (both s) angular))) dp.le⟩

#print axioms oscillator_velocity_bound

/-- The quadratic forms need not be symmetric. For a genuine positive
damping form the two charged derivatives grow at most linearly in the
distance from the original centre. -/
theorem gaussian_carrier_slopes (m : PolynomialMark (Fin 1) n (criticalDim n))
    (w : Pos) (c x : X)
    (positive : ∀ y, 0 ≤ m.damping y y) :
    let δ := (w:ℝ)^2
    let r := registeredGroundCarrier m (fun _ => 1) 0 w c false
    let s := registeredGroundCarrier m (fun _ => 1) 0 w c true
    let p := (‖m.damping‖ + ‖m.chirp‖)*‖x-c‖
    |r x| ≤ δ ∧ |s x| ≤ δ ∧
      ‖δ • fderiv ℝ s x - r x • m.frequency‖ ≤ δ*p ∧
      ‖δ • fderiv ℝ r x + s x • m.frequency‖ ≤ δ*p := by
  intro δ r s p
  let y := GaussianPrimary.offset c w
  let damp := fun z => m.damping (y z) (y z) / 2
  let b := fun z => m.chirp (y z) (y z) / 2
  let a := fun z => Real.exp (-damp z)
  let t := fun z => m.frequency (z-c)/δ + b z
  have eqr : r = fun z => δ*a z*Real.cos (t z) := by
    funext z
    simp only [r,registeredGroundCarrier,δ,a,damp,t,b,y,mul_one,Bool.false_eq_true,ite_false,neg_div]
  have eqs : s = fun z => δ*a z*Real.sin (t z) := by
    funext z
    simp only [s,registeredGroundCarrier,δ,a,damp,t,b,y,mul_one,ite_true,neg_div]
  have dp : 0 < δ := sq_pos_of_pos w.property
  have nn : 0 ≤ damp x := div_nonneg (positive _) (by norm_num)
  have ap : 0 < a x := Real.exp_pos _
  have unit : |a x| ≤ 1 := by
    rw [abs_of_pos ap]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr nn)
  have scale (q : ℝ) (small : |q| ≤ 1) : |δ*a x*q| ≤ δ := by
    rw [abs_mul,abs_mul,abs_of_pos dp,mul_assoc]
    exact mul_le_of_le_one_right dp.le ((mul_le_of_le_one_left (abs_nonneg _) unit).trans small)
  obtain ⟨dd,pay⟩ := half_quadratic_offset m.damping w c x
  obtain ⟨db,angular⟩ := half_quadratic_offset m.chirp w c x
  have derivative : HasFDerivAt a (a x • (-fderiv ℝ damp x)) x := dd.hasFDerivAt.neg.exp
  have grad : δ*‖fderiv ℝ a x‖ ≤ ‖m.damping‖*‖x-c‖ := by
    rw [derivative.fderiv,norm_smul,norm_neg,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) unit) dp.le).trans pay
  have final := oscillator_velocity_bound dp c x m.frequency a b derivative.differentiableAt db
      unit grad angular
  rw [eqr,eqs,show p = ‖m.damping‖*‖x-c‖ + ‖m.chirp‖*‖x-c‖ from add_mul _ _ _]
  exact ⟨scale _ (Real.abs_cos_le_one _),scale _ (Real.abs_sin_le_one _),final⟩

#print axioms gaussian_carrier_slopes

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
