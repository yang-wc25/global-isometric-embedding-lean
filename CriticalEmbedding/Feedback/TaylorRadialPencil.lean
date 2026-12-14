import CriticalEmbedding.Coefficients.NativeShapeStressCoordinates
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # The two fresh radii in a signed registered determinant

A degree-saturating coefficient does not see the fixed interference.
The same lower scale occurs in that coefficient and in the sublevel,
so it cancels before taking real powers. Each of the two original
unit intervals contributes one inverse radial width.
-/

noncomputable section
open Set Function MeasureTheory Measure GlobalEmbedding.Paper
open scoped BigOperators Classical ENNReal
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch07.Sublevel

/-- Restrict the original product law first, then dilate both coordinates
at once. The range of the dilation lies inside the tested rectangle. -/
private theorem radial_square_price {a r t : ℝ} (positive : 0 < a) (small : a ≤ r)
    (F : ℝ × ℝ → ℝ) (continuous : Continuous F) :
    let α := fun x : ℝ => 1+a*(x+1/2)
    let law : Measure ℝ := volume.restrict (Icc (-(1/2:ℝ)) (1/2))
    let R := 1+r
    (law.prod law) {z : ℝ × ℝ | |F (α z.1,α z.2)| ≤ t} ≤
      ENNReal.ofReal (a⁻¹^2) * (volume.prod volume)
        {z : ℝ × ℝ | z ∈ Icc (-R) R ×ˢ Icc (-R) R ∧ |F z| ≤ t} := by
  intro α law R
  let μ := (volume.prod volume : Measure (ℝ × ℝ))
  let I := Icc (-(1/2:ℝ)) (1/2)
  let box := I ×ˢ I
  let shift : ℝ × ℝ := (1+a/2,1+a/2)
  let move := fun z : ℝ × ℝ => shift + a • z
  let event := {z : ℝ × ℝ | z ∈ Icc (-R) R ×ˢ Icc (-R) R ∧ |F z| ≤ t}
  have eventMeas : MeasurableSet event :=
    (measurableSet_Icc.prod measurableSet_Icc).inter
      (measurableSet_le continuous.abs.measurable measurable_const)
  have addMeas : Measurable (fun z : ℝ × ℝ => shift + z) := by fun_prop
  have scaleMeas : Measurable (fun z : ℝ × ℝ => a • z) := by fun_prop
  have affine : μ.map move = ENNReal.ofReal (a⁻¹^2) • μ := by
    have dim : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
    change μ.map ((fun z : ℝ × ℝ => shift + z) ∘ (fun z : ℝ × ℝ => a • z)) = _
    rw [← Measure.map_map addMeas scaleMeas,Measure.map_addHaar_smul μ positive.ne',
      Measure.map_smul _ addMeas.aemeasurable,map_add_left_eq_self,
      dim,abs_of_pos (inv_pos.mpr (sq_pos_of_pos positive)),inv_pow]
  have within (x : ℝ) (hx : x ∈ I) : α x ∈ Icc (-R) R := by
    have lo : -(1/2:ℝ) ≤ x := hx.1
    have hi : x ≤ (1/2:ℝ) := hx.2
    change -(1+r) ≤ 1+a*(x+1/2) ∧ 1+a*(x+1/2) ≤ 1+r
    constructor <;> nlinarith only [positive,small,mul_le_mul_of_nonneg_left lo positive.le,
      mul_le_mul_of_nonneg_left hi positive.le]
  have same (z : ℝ × ℝ) : move z = (α z.1,α z.2) := by
    apply Prod.ext
    · change 1+a/2+a*z.1 = 1+a*(z.1+1/2)
      ring
    · change 1+a/2+a*z.2 = 1+a*(z.2+1/2)
      ring
  have incl : {z : ℝ × ℝ | |F (α z.1,α z.2)| ≤ t} ∩ box ⊆ move ⁻¹' event := by
    intro z hz
    change move z ∈ event
    rw [same]
    exact ⟨⟨within _ hz.2.1,within _ hz.2.2⟩,hz.1⟩
  have restrict : law.prod law = μ.restrict box := by
    unfold law
    rw [Measure.prod_restrict]
  rw [restrict,Measure.restrict_apply' (show MeasurableSet box from
    measurableSet_Icc.prod measurableSet_Icc)]
  refine (measure_mono incl).trans ?_
  have measurable : Measurable move := addMeas.comp scaleMeas
  rw [← Measure.map_apply measurable eventMeas,affine,Measure.smul_apply,smul_eq_mul]

private theorem radial_cancel {n : ℕ} (dim : 0 < n) {h η ρ κ C gain : ℝ}
    (hp : 0 < h) (scale : 0 < ρ) (floor : 0 < κ) (cp : 0 < C) (nn : 0 ≤ gain) :
    let u := (((2*n:ℕ):ℝ)⁻¹)
    (C/(κ*ρ^n*h^(η/2)))^u*(gain*ρ^n*h^η)^u =
      (C*gain/κ)^u*h^(η/(4*(n:ℝ))) := by
  intro u
  have split : h^η = h^(η/2)*h^(η/2) := by
    rw [← Real.rpow_add hp]
    congr 1
    ring
  have cancel : C/(κ*ρ^n*h^(η/2))*(gain*ρ^n*h^η) = (C*gain/κ)*h^(η/2) := by
    rw [split]
    field_simp [floor.ne',(pow_pos scale n).ne',(Real.rpow_pos_of_pos hp (η/2)).ne']
    <;> ring
  have power : (η/2)*u = η/(4*(n:ℝ)) := by
    unfold u
    push_cast
    field_simp [(by exact_mod_cast dim.ne' : (n:ℝ) ≠ 0)]
    <;> ring
  have high : 0 < κ*ρ^n*h^(η/2) :=
    mul_pos (mul_pos floor (pow_pos scale _)) (Real.rpow_pos_of_pos hp _)
  have low : 0 ≤ gain*ρ^n*h^η :=
    mul_nonneg (mul_nonneg nn (pow_nonneg scale.le _)) (Real.rpow_nonneg hp.le _)
  rw [← Real.mul_rpow (div_nonneg cp.le high.le) low,cancel,
    Real.mul_rpow (div_nonneg (mul_nonneg cp.le nn) floor.le) (Real.rpow_nonneg hp.le _),
    ← Real.rpow_mul hp.le,power]

/-- Fixing every other variable costs no extra power of the threshold. -/
theorem taylor_radial_pair_price {k n i j : ℕ} (Q : MvPolynomial (Fin (k+2)) ℝ)
    (degree : Q.totalDegree ≤ n) (top : j+i = n) (dim : 0 < n)
    {h η ρ a r κ gain : ℝ} (hp : 0 < h) (scale : 0 < ρ) (positive : 0 < a)
    (small : a ≤ r) (floor : 0 < κ) (nn : 0 ≤ gain)
    (coefficient : κ*ρ^n*h^(η/2) ≤
      |((partialEvalBivariate Q (RingHom.id ℝ) (0 : Fin k → ℝ)).coeff j).coeff i|)
    (tail : Fin k → ℝ) :
    let α := fun t : ℝ => 1+a*(t+1/2)
    let law : Measure ℝ := volume.restrict (Icc (-(1/2:ℝ)) (1/2))
    let C := bivariateCoefficientLengthConstant n (1+r) (1+r)
    (law.prod law) {z : ℝ × ℝ |
      |MvPolynomial.eval (Fin.cons (α z.2) (Fin.cons (α z.1) tail)) Q| ≤ gain*ρ^n*h^η} ≤
      ENNReal.ofReal (a⁻¹^2*(C*gain/κ)^(((2*n:ℕ):ℝ)⁻¹)*h^(η/(4*(n:ℝ)))) := by
  intro α law C
  let F := fun z : ℝ × ℝ => MvPolynomial.eval (Fin.cons z.2 (Fin.cons z.1 tail)) Q
  have cont : Continuous F :=
    (continuous_bivariatePolynomialEval (partialEvalBivariate Q (RingHom.id ℝ) tail)).congr
      (fun z => eval_partialEvalBivariate Q (RingHom.id ℝ) tail z.1 z.2)
  have room : 0 < 1+r := add_pos one_pos (positive.trans_le small)
  have cp : 0 < C := bivariateCoefficientLengthConstant_pos n room room
  have high := mul_pos (mul_pos floor (pow_pos scale n)) (Real.rpow_pos_of_pos hp (η/2))
  have low := mul_nonneg (mul_nonneg nn (pow_nonneg scale.le n)) (Real.rpow_nonneg hp.le η)
  have test := volume_partialEvalBivariate_sublevel_le_uniform Q degree top dim
    room room high coefficient tail _ low
  rw [radial_cancel dim hp scale floor cp nn] at test
  refine (radial_square_price (t:=gain*ρ^n*h^η) positive small F cont).trans ?_
  refine (mul_le_mul_right test _).trans ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _),mul_assoc]

#print axioms taylor_radial_pair_price

/-- Apply the estimate to the true signed coefficients. The second
direction is read twice in the Hessian of the registered determinant.
The interference is arbitrary and is held fixed on this section. -/
theorem taylor_radial_pencil_price {I V S : Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare V) (basis : I → StrongDual ℝ V) (rows : I → S)
    (two : 2 ≤ Fintype.card I) (u v shift : StrongDual ℝ V) (c₁ c₂ : ℝ)
    {h η ρ a r κ gain : ℝ} (hp : 0 < h) (scale : 0 < ρ)
    (positive : 0 < a) (small : a ≤ r) (floor : 0 < κ) (nn : 0 ≤ gain)
    (first : ρ ≤ |c₁|) (second : ρ ≤ |c₂|) :
    let n := Fintype.card I
    let p := fun ξ => (nativeRegisteredPencilMatrix tensor basis rows ξ).det
    2*κ*h^(η/2) ≤ |(fderiv ℝ (fderiv ℝ p) u v) v| →
    let α := fun t : ℝ => 1+a*(t+1/2)
    let law : Measure ℝ := volume.restrict (Icc (-(1/2:ℝ)) (1/2))
    let C := bivariateCoefficientLengthConstant n (1+r) (1+r)
    (law.prod law) {z : ℝ × ℝ | |p (shift+(α z.1*c₁) • u+(α z.2*c₂) • v)| ≤ gain*ρ^n*h^η} ≤
      ENNReal.ofReal (a⁻¹^2*(C*gain/κ)^(((2*n:ℕ):ℝ)⁻¹)*h^(η/(4*(n:ℝ)))) := by
  intro n p hessian α law C
  let mat := nativeRegisteredPencilMatrix tensor basis rows
  let Q := nativeRadialDetPolynomial (c₁ • mat u) (c₂ • mat v) (mat shift)
  have nz : c₁ ≠ 0 := abs_pos.mp (scale.trans_le first)
  obtain ⟨degree,read,top⟩ :=
    nativeRegisteredPencilMatrix_two_radii tensor basis rows two u v shift c₁ c₂ nz
  have total : ρ^n ≤ |c₁|^(n-2)*|c₂|^2 := by
    calc
      _ = ρ^(n-2)*ρ^2 := by rw [← pow_add,Nat.sub_add_cancel two]
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ scale.le first _)
        (pow_le_pow_left₀ scale.le second _) (sq_nonneg _) (pow_nonneg (abs_nonneg _) _)
  have half : κ*h^(η/2) ≤ |(fderiv ℝ (fderiv ℝ p) u v) v|/2 := by linarith only [hessian]
  have paid : κ*ρ^n*h^(η/2) ≤
      |((partialEvalBivariate Q (RingHom.id ℝ) (0 : Fin 1 → ℝ)).coeff 2).coeff (n-2)| := by
    rw [top (0 : Fin 1 → ℝ),abs_mul,abs_mul,abs_div,abs_pow,abs_pow,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    calc
      _ = ρ^n*(κ*h^(η/2)) := by ring
      _ ≤ _ := mul_le_mul total half (mul_nonneg floor.le (Real.rpow_nonneg hp.le _))
        (mul_nonneg (pow_nonneg (abs_nonneg _) _) (sq_nonneg _))
  have dim : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) two
  have eval (x y : ℝ) :
      MvPolynomial.eval (Fin.cons y (Fin.cons x (fun _ : Fin 1 => (1:ℝ)))) Q =
        p (shift+(x*c₁) • u+(y*c₂) • v) := by
    convert read x y using 2
    funext k
    fin_cases k <;> rfl
  have estimate := taylor_radial_pair_price (n:=n) (i:=n-2) (j:=2) Q degree
    (Nat.add_sub_of_le two) dim hp scale positive small floor nn paid (fun _ : Fin 1 => 1)
  simpa only [eval] using estimate

#print axioms taylor_radial_pencil_price
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
