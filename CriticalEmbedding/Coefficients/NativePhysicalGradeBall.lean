import CriticalEmbedding.NewBatch06.QuadraticDiophantine
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! An exact quadratic center protects its full ball of radius proportional
to the inverse square of the primary depth. The center may move within
the same physical chart while the three constants stay fixed. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Filter Polynomial CriticalEmbedding.NewBatch06
open scoped Topology ContDiff Polynomial

/-- Keep the factor of the denominator gained on passing from rational
approximation to the integer linear combination. -/
theorem original_quadratic_linear_floor (q : ℚ) :
    ∃ η : ℝ,0<η ∧ ∀ j : ℕ,0<j → ∀ i : ℤ,
      η/(j:ℝ) ≤ |(j:ℝ)*quadraticSurd q-(i:ℝ)| := by
  obtain ⟨A, B, D, hA, he⟩ := quadraticSurd_integral_equation q
  let f : ℤ[X] := C A * X ^ 2 + C B * X + C D
  have hdeg : f.natDegree = 2 := natDegree_quadratic hA.ne'
  have hne : f ≠ 0 := by
    intro hz
    simp [hz] at hdeg
  have hroot : eval (quadraticSurd q) (f.map (algebraMap ℤ ℝ)) = 0 := by
    simpa [f] using he
  obtain ⟨K, hK, hgap⟩ :=
    Liouville.exists_pos_real_of_irrational_root (quadraticSurd_irrational q) hne hroot
  refine ⟨1 / K, one_div_pos.mpr hK, ?_⟩
  intro j hj i
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  let x : ℝ := (k : ℝ) + 1
  have hx₁ : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg k)
  have hx : 0 < x := zero_lt_one.trans_le hx₁
  have hscaled := hgap i k
  rw [hdeg] at hscaled
  change 1 ≤ x ^ 2 * (|quadraticSurd q - (i : ℝ) / x| * K) at hscaled
  have hdiff : x * |quadraticSurd q - (i : ℝ) / x| = |x * quadraticSurd q - (i : ℝ)| := by
    calc
      _ = |x * (quadraticSurd q - (i : ℝ) / x)| := by rw [abs_mul, abs_of_pos hx]
      _ = _ := by rw [mul_sub, mul_div_cancel₀ _ hx.ne']
  have hstrong : 1 / K / x ≤ |x * quadraticSurd q - (i : ℝ)| := by
    rw [div_div, div_le_iff₀ (mul_pos hK hx), ← hdiff]
    calc
      1 ≤ x ^ 2 * (|quadraticSurd q - (i : ℝ) / x| * K) := hscaled
      _ = _ := by ring
  simpa only [Nat.cast_succ] using hstrong

/-- A finite-grade ball around every exact quadratic center in one
neighborhood, measured in the full norm of the chart. The integers
include the shifted oscillator indices as a special case. -/
def OriginalFiniteGradeWindow {X : Type*} [PseudoMetricSpace X]
    (pos neg : X → ℝ) (x : X) (q : ℚ) : Prop :=
  ∃ r width price : ℝ,0<r ∧ 0<width ∧ 0<price ∧
    ∀ center ∈ Metric.ball x r,pos center/|neg center|=quadraticSurd q →
      ∀ K : ℕ,0<K → ∀ y ∈ Metric.closedBall center (width/(K:ℝ)^2),
        neg y<0 ∧
        ∀ j : ℕ,0<j → j≤K → ∀ i : ℤ,
          price/(j:ℝ) ≤ |(j:ℝ)*pos y+(i:ℝ)*neg y|

private theorem perturb_real_ratio {t t₀ η : ℝ} {j : ℕ} (hj : 0<j) (i : ℤ)
    (center : η/(j:ℝ)≤|(j:ℝ)*t₀-(i:ℝ)|)
    (shift : (j:ℝ)^2* |t-t₀|≤η/2) : (η/2)/(j:ℝ)≤|(j:ℝ)*t-(i:ℝ)| := by
  have pos : 0<(j:ℝ) := by exact_mod_cast hj
  have tri : |(j:ℝ)*t₀-(i:ℝ)|≤|(j:ℝ)*t-(i:ℝ)|+(j:ℝ)* |t-t₀| := by
    calc
      _ = |((j:ℝ)*t-(i:ℝ))-(j:ℝ)*(t-t₀)| := by congr 1 <;> ring
      _ ≤ |(j:ℝ)*t-(i:ℝ)|+|(j:ℝ)*(t-t₀)| := by
        simpa only [Real.norm_eq_abs] using norm_sub_le ((j:ℝ)*t-(i:ℝ)) ((j:ℝ)*(t-t₀))
      _ = _ := by rw [abs_mul,abs_of_pos pos]
  have h₀ := (div_le_iff₀ pos).mp center
  have h₁ := mul_le_mul_of_nonneg_right tri pos.le
  apply (div_le_iff₀ pos).mpr
  nlinarith only [h₀,h₁,shift]

/-- Buy the width once from a Lipschitz neighborhood of the attained
ratio. The neighborhood and price are independent of the later depth. -/
theorem original_finite_grade_window {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (pos neg : X → ℝ) (x : X) (q : ℚ) {c : ℝ} (hc : 0<c)
    (negative : ∀ᶠ y in 𝓝 x,neg y < -c)
    (smooth : ContDiffAt ℝ ∞ (fun y => pos y/|neg y|) x) :
    OriginalFiniteGradeWindow pos neg x q := by
  let ratio := fun y => pos y/|neg y|
  obtain ⟨η,hη,dioph⟩ := original_quadratic_linear_floor q
  obtain ⟨D,O,hO,lip⟩ := (smooth.hasStrictFDerivAt (by simp)).exists_lipschitzOnWith
  obtain ⟨R,hR,ball⟩ := Metric.mem_nhds_iff.mp (inter_mem hO negative)
  let bound := (D:ℝ)+1
  have hD : 0≤(D:ℝ) := D.property
  have hB : 0<bound := add_pos_of_nonneg_of_pos hD zero_lt_one
  let width := min (R/2) ((η/2)/bound)
  have hw : 0<width := lt_min (half_pos hR) (div_pos (half_pos hη) hB)
  refine ⟨R/2,width,c*(η/2),half_pos hR,hw,mul_pos hc (half_pos hη),?_⟩
  intro center hcenter exactCenter K hK y hy
  have hK1 : 1≤(K:ℝ) := by exact_mod_cast hK
  have hKpos : 0<(K:ℝ) := zero_lt_one.trans_le hK1
  have hKsq : 1≤(K:ℝ)^2 := by nlinarith only [sq_nonneg ((K:ℝ)-1),hK1]
  have hdist : dist y center≤width/(K:ℝ)^2 := Metric.mem_closedBall.mp hy
  have small : dist y center≤R/2 :=
    (hdist.trans (div_le_self hw.le hKsq)).trans (min_le_left _ _)
  have yball : dist y x<R := by
    have hcenter' := Metric.mem_ball.mp hcenter
    linarith only [dist_triangle y center x,small,hcenter']
  have ymem := ball (Metric.mem_ball.mpr yball)
  have cmem := ball (Metric.mem_ball.mpr ((Metric.mem_ball.mp hcenter).trans (half_lt_self hR)))
  have negy : neg y<0 := ymem.2.trans (neg_lt_zero.mpr hc)
  refine ⟨negy,?_⟩
  intro j hj hjK i
  have hjpos : 0<(j:ℝ) := by exact_mod_cast hj
  have hle : (j:ℝ)≤(K:ℝ) := by exact_mod_cast hjK
  have horder : (j:ℝ)^2≤(K:ℝ)^2 := pow_le_pow_left₀ hjpos.le hle 2
  have diff : |ratio y-ratio center| ≤ bound*dist y center := by
    calc
      _ ≤ (D:ℝ)*dist y center := by simpa only [ratio,Real.dist_eq] using lip.dist_le_mul y ymem.1 center cmem.1
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg
  have budget : bound*width≤η/2 := by
    simpa only [mul_comm width bound] using
      (le_div_iff₀ hB).mp (show width≤(η/2)/bound from min_le_right _ _)
  have shifted : (j:ℝ)^2* |ratio y-ratio center|≤η/2 := calc
    _ ≤ (K:ℝ)^2*(bound*(width/(K:ℝ)^2)) :=
      mul_le_mul horder (diff.trans (mul_le_mul_of_nonneg_left hdist hB.le))
        (abs_nonneg _) (sq_nonneg _)
    _ = bound*width := by field_simp [hKpos.ne'] <;> ring
    _ ≤ _ := budget
  have arithmetic : η/(j:ℝ)≤|(j:ℝ)*ratio center-(i:ℝ)| := by
    simpa only [ratio,exactCenter] using dioph j hj i
  have safeRatio := perturb_real_ratio hj i arithmetic shifted
  have hnabs : 0 < |neg y| := abs_pos.mpr negy.ne
  have factor : pos y = ratio y* |neg y| := (div_mul_cancel₀ _ hnabs.ne').symm
  have signEq : neg y = -|neg y| := by rw [abs_of_neg negy,neg_neg]
  calc
    c*(η/2)/(j:ℝ) = c*((η/2)/(j:ℝ)) := by ring
    _ ≤ |neg y| * |(j:ℝ)*ratio y-(i:ℝ)| :=
      mul_le_mul (by
        have boundAt : neg y < -c := ymem.2
        rw [abs_of_neg negy]
        linarith only [boundAt] only [ymem.2]) safeRatio
        (div_nonneg (half_pos hη).le hjpos.le) (abs_nonneg _)
    _ = abs (((j:ℝ)*ratio y-(i:ℝ))* |neg y|) := by rw [abs_mul,abs_abs,mul_comm]
    _ = |(j:ℝ)*pos y+(i:ℝ)*neg y| := by
      congr 1
      calc
        _ = (j:ℝ)*(ratio y* |neg y|)+(i:ℝ)*(-|neg y|) := by ring
        _ = _ := by rw [←factor,←signEq]

/-- A continuously moving exact center uses a single open parameter
neighborhood for every later primary depth. The witness may live in a
higher-dimensional normed angular chart. -/
theorem OriginalFiniteGradeWindow.moving_centers {X Y : Type*}
    [PseudoMetricSpace X] [TopologicalSpace Y] {pos neg : X → ℝ} {x : X} {q : ℚ}
    (bought : OriginalFiniteGradeWindow pos neg x q) (center : Y → X) (y₀ : Y)
    (base : center y₀=x) (cont : ContinuousAt center y₀)
    (hit : ∀ᶠ y in 𝓝 y₀,pos (center y)/|neg (center y)|=quadraticSurd q) :
    ∃ O : Set Y,IsOpen O ∧ y₀∈O ∧ ∃ width price : ℝ,0<width ∧ 0<price ∧
      ∀ y∈O,∀ K : ℕ,0<K → ∀ z∈Metric.closedBall (center y) (width/(K:ℝ)^2),
        neg z<0 ∧ ∀ u v : ℕ,u+1≤K →
          price/((u:ℝ)+1)≤|((u:ℝ)+1)*pos z+((v:ℝ)+1)*neg z| ∧
            0 < |((u:ℝ)+1)*pos z+((v:ℝ)+1)*neg z| := by
  obtain ⟨r,width,price,hr,hw,hp,ball⟩ := bought
  have hx : center y₀∈Metric.ball x r := by rw [base]; exact Metric.mem_ball_self hr
  have data := (cont.eventually (Metric.isOpen_ball.mem_nhds hx)).and hit
  obtain ⟨O,hO,opened,mem⟩ := mem_nhds_iff.mp data
  refine ⟨O,opened,mem,width,price,hw,hp,?_⟩
  intro y hy K hK z hz
  obtain ⟨inBall,equal⟩ := hO hy
  obtain ⟨negative,all⟩ := ball (center y) inBall equal K hK z hz
  refine ⟨negative,?_⟩
  intro u v order
  have bound := all (u+1) (Nat.succ_pos u) order ((v:ℤ)+1)
  have priceBound : price/((u:ℝ)+1)≤|((u:ℝ)+1)*pos z+((v:ℝ)+1)*neg z| := by
    simpa only [Nat.cast_add,Nat.cast_one,Int.cast_add,Int.cast_natCast,Int.cast_one] using bound
  exact ⟨priceBound,lt_of_lt_of_le (div_pos hp (by positivity)) priceBound⟩

#print axioms original_finite_grade_window
#print axioms OriginalFiniteGradeWindow.moving_centers

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
