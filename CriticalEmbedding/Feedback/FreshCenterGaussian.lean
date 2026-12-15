import CriticalEmbedding.Feedback.FreshCenterWire
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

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

def freshGaussianCost (m r : ℕ) (A B c : ℝ) : ℝ :=
  (2:ℝ)^m * (A * ((m.factorial:ℝ)*B^m)) * (((r+2*m).factorial:ℝ) * Real.exp (1+1/(2*c)))

/-- No compactness argument here: the constants depend only on the finite
polynomial numerator budget and the damping-jet budget, not on the identity
of the selected installation, the charts, the point or the carrier offset. -/
private theorem fresh_gaussian_polynomial {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (V : Set U) (op : IsOpen V) (p : U) (hp : p ∈ V)
    (ampl power : U → ℝ) (sa : ContDiffOn ℝ ∞ ampl V) (sq : ContDiffOn ℝ ∞ power V)
    {R A B c : ℝ} (r : ℕ) (nn : 0 ≤ R) (an : 0 ≤ A) (bn : 1 ≤ B) (cp : 0 < c)
    (amp : ∀ j ≤ m, ‖iteratedFDeriv ℝ j ampl p‖ ≤ A*(1+R)^r)
    (pow : ∀ j ≤ m, ‖iteratedFDeriv ℝ j power p‖ ≤ B*(1+R)^2)
    (damp : power p ≤ -c*R^2) (k : ℕ) (hk : k ≤ m) :
    ‖iteratedFDeriv ℝ k (fun q => ampl q * Real.exp (power q)) p‖ ≤
      freshGaussianCost m r A B c * Real.exp (-(c/2)*R^2) := by
  let T := B*(1+R)^2
  have tp : 1 ≤ T := one_le_mul_of_one_le_of_one_le bn (one_le_pow₀ (le_add_of_nonneg_right nn))
  have fee (j) (hj : j ≤ m) : ‖iteratedFDerivWithin ℝ j (Real.exp ∘ power) V p‖ ≤
      (m.factorial:ℝ)*Real.exp (-c*R^2)*T^m := by
    have outer (i) (_ : i ≤ j) :
        ‖iteratedFDerivWithin ℝ i Real.exp univ (power p)‖ ≤ Real.exp (-c*R^2) := by
      rw [iteratedFDerivWithin_univ,norm_iteratedFDeriv_eq_norm_iteratedDeriv,
        iteratedDeriv_eq_iterate,Real.iter_deriv_exp,Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr damp
    have inner (i) (hi : 1 ≤ i) (ij : i ≤ j) :
        ‖iteratedFDerivWithin ℝ i power V p‖ ≤ T^i := by
      rw [iteratedFDerivWithin_of_isOpen _ op hp]
      exact (pow i (ij.trans hj)).trans (le_self_pow₀ tp (Nat.ne_of_gt hi))
    have bound := norm_iteratedFDerivWithin_comp_le Real.contDiff_exp.contDiffOn sq
      (by simp : (j:ℕ∞ω) ≤ ∞) isOpen_univ.uniqueDiffOn op.uniqueDiffOn
      (fun _ _ => mem_univ _) hp outer inner
    apply bound.trans
    exact mul_le_mul (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.factorial_le hj)) (Real.exp_pos _).le)
      (pow_le_pow_right₀ tp hj) (pow_nonneg (zero_le_one.trans tp) _) (by positivity)
  let u := A*(1+R)^r
  let v := (m.factorial:ℝ)*Real.exp (-c*R^2)*T^m
  have bp := zero_le_one.trans bn
  have un : 0 ≤ u := by unfold u; positivity
  have vn : 0 ≤ v := by unfold v T; positivity
  rw [←iteratedFDerivWithin_of_isOpen k op hp]
  apply (norm_iteratedFDerivWithin_mul_le sa sq.exp op.uniqueDiffOn hp
    (n:=k) (by simp)).trans
  calc
    _ ≤ ∑ j ∈ Finset.range (k+1), (k.choose j:ℝ)*(u*v) := by
      apply Finset.sum_le_sum
      intro j hj
      have bound : ‖iteratedFDerivWithin ℝ j ampl V p‖ ≤ u := by
        rw [iteratedFDerivWithin_of_isOpen _ op hp]
        exact amp _ ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hk)
      rw [← mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _))
        (fee _ ((Nat.sub_le _ _).trans hk)) (norm_nonneg _) (by positivity)
    _ = ((∑ j ∈ Finset.range (k+1), k.choose j : ℕ) : ℝ)*(u*v) := by
      push_cast
      rw [Finset.sum_mul]
    _ ≤ (2:ℝ)^m*(u*v) := by
      rw [Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (mul_nonneg un vn)
    _ = (2:ℝ)^m * (A*((m.factorial:ℝ)*B^m)) * ((1+R)^(r+2*m)*Real.exp (-c*R^2)) := by
      unfold u v T
      rw [mul_pow,pow_add,pow_mul]
      ring
    _ ≤ _ := by
      unfold freshGaussianCost
      rw [mul_assoc ((2:ℝ)^m * (A*((m.factorial:ℝ)*B^m))) (((r+2*m).factorial:ℝ) * _)]
      exact mul_le_mul_of_nonneg_left (absorb_gaussian_power (r+2*m) cp R nn) (by positivity)

section Native
open Module (Basis)
open GlobalEmbedding.Paper GlobalEmbedding.Offline CriticalEmbedding.NewBatch06
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.SignedPencils.P04
variable {Z S τ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [Fintype τ] {k : ℕ}
local notation "Y₀" => CriticalEmbedding.E (criticalDim n)
local notation "I₀" => Fin n
local notation "A₀" => Fin (criticalDim n)
local notation "Mat₀" => Matrix I₀ I₀ ℂ
local notation "Pol₀" => MvPolynomial I₀ ℂ
local notation "Col₀" => Fin n → Pol₀
local notation "N₀" => CriticalEmbedding.E k
local notation:max "Terms" fs:arg => Fin (List.length fs) × Fin 3
local notation "P₀" => (ℝ × Z) × X₀

local notation "J₀" => P₀ × X₀
local notation "e₀" => EuclideanSpace.basisFun I₀ ℝ

def freshCenterShift (w : Pos₀) (x : X₀) (p : Z) (q : J₀) : J₀ :=
  (((q.1.1.1,p+(w:ℝ) • q.1.1.2),x+(w:ℝ) • q.1.2),q.2)

/-- The physical receiver is zoomed but the offset is not. Keeping the
actual width w·h and using the same fderiv pair costs width·h, not a
negative power of w. This identity includes the zero-clock limit. -/
theorem fresh_center_velocity (w : Pos₀) (x : X₀) (p : Z)
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (F : J₀ → ℂ)
    (q : J₀) (i : Fin n) (df : DifferentiableAt ℝ F (freshCenterShift w x p q)) :
    let z := freshCenterShift w x p q
    let h := (q.1.1.1 : ℂ)
    let d := h * ((w:ℝ):ℂ)
    let G := F ∘ freshCenterShift w x p
    mixedSlowVelocity receiverLift (fun v => H v.1.2) (fun v => ξ v.1.2)
      (fun v => v.1.1*(w:ℝ)) F z i =
      Complex.I*((ξ z.1.1.2 (e₀ i):ℂ)+d*MvPolynomial.eval (fun j => (q.2 j:ℂ))
        (linearPhaseRow (H z.1.1.2 i)))*G q +
        d*h*fderiv ℝ G q (receiverLift (e₀ i),0) + d*fderiv ℝ G q (0,e₀ i) := by
  intro z h d G
  let U := ContinuousLinearMap.fst ℝ (ℝ × Z) X₀
  let B := ContinuousLinearMap.fst ℝ P₀ X₀
  let A : J₀ →L[ℝ] J₀ :=
    ((((ContinuousLinearMap.fst ℝ ℝ Z).comp (U.comp B)).prod
      ((w:ℝ) • ((ContinuousLinearMap.snd ℝ ℝ Z).comp (U.comp B)))).prod
      ((w:ℝ) • ((ContinuousLinearMap.snd ℝ (ℝ × Z) X₀).comp B))).prod
      (ContinuousLinearMap.snd ℝ P₀ X₀)
  have affine : HasFDerivAt (freshCenterShift w x p) A q := by
    let c : J₀ := (((0,p),x),0)
    have e : freshCenterShift w x p = (fun u => c + A u) := by
      funext u
      apply Prod.ext
      · apply Prod.ext
        · apply Prod.ext
          · exact (zero_add _).symm
          · rfl
        · rfl
      · exact (zero_add _).symm
    rw [e]
    exact A.hasFDerivAt.const_add c
  have eq : fderiv ℝ G q = (fderiv ℝ F z).comp A := (df.hasFDerivAt.comp q affine).fderiv
  have first : A (receiverLift (e₀ i),0) = (w:ℝ) • ((receiverLift (e₀ i),0) : J₀) := by
    simp [A,U,B,receiverLift]
  have second : A (0,e₀ i) = (0,e₀ i) := by simp [A,U,B]
  unfold mixedSlowVelocity
  rw [eq,ContinuousLinearMap.comp_apply,first,map_smul,Complex.real_smul,
    ContinuousLinearMap.comp_apply,second]
  change Complex.I*((ξ z.1.1.2 (e₀ i):ℂ)+((q.1.1.1*(w:ℝ):ℝ):ℂ)*
    MvPolynomial.eval (fun j => (q.2 j:ℂ)) (linearPhaseRow (H z.1.1.2 i)))*G q +
    ((q.1.1.1*(w:ℝ):ℝ):ℂ)^2 * fderiv ℝ F z (receiverLift (e₀ i),0) +
    ((q.1.1.1*(w:ℝ):ℝ):ℂ) * fderiv ℝ F z (0,e₀ i) = _
  rw [Complex.ofReal_mul]
  unfold d h
  ring

/-- The precise dephased Hermitian numerator in the installed response:
both derivative directions and all finite history columns remain. -/
def freshReceiverNumerator (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (μ : ℝ)
    (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (fs : List (Z → Col₀))
    (b weight : Z → ℝ) («D» : ℕ) (i l : I₀) : P₀ × X₀ → ℝ :=
  let raw := fun (u : Terms fs) (a : A₀) (v : P₀) =>
    markedReceiverRow basis j μ G frame strength H ξ (fs.get u.1) «D» a u.2 (v.1.2,v.2)
  let width := fun v : P₀ => v.1.1*b v.1.2
  let f := mixedAmplitude (fun u : Terms fs => positiveGrade fs u.1) (fun u => u.2.val) width (fun v => v.1.1) raw
  fun q => weight q.1.1.2 * ((1/2:ℝ) * ∑ a,
    let v := mixedSlowVelocity receiverLift (fun p => H p.1.2) (fun p => ξ p.1.2) width (f a) q i
    let u := mixedSlowVelocity receiverLift (fun p => H p.1.2) (fun p => ξ p.1.2) width (f a) q l
    v.re * u.re + v.im * u.im)

def freshReceiverExponent (H : Z → Mat₀) (q : P₀ × X₀) : ℝ :=
  -(2*primaryDamping (H q.1.1.2) q.2)

/-- Joint Gaussian bill for the actual ratioReceiverEnergy. Uniform over
all installations with the stated finite, rescaled numerator and quadratic
damping prices. No bound on the full response is an input. -/
theorem fresh_center_gaussian (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (μ : ℝ)
    (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (fs : List (Z → Col₀))
    (b weight : Z → ℝ) («D» : ℕ) (i l : I₀)
    (w : Pos₀) (x : X₀) (p : Z) (h : ℝ) (v : Z) (Y : X₀)
    {A B c : ℝ} (r : ℕ) (an : 0 ≤ A) (bn : 1 ≤ B) (cp : 0 < c) :
    let E := ratioReceiverEnergy basis j μ G frame strength H ξ fs b weight «D» i l
    let ampl := freshCenterZoom
      (freshReceiverNumerator basis j μ G frame strength H ξ fs b weight «D» i l) w x p
    let power := freshCenterZoom (freshReceiverExponent H) w x p
    let t : P₀ × X₀ := (((h,v),0),Y)
    ∀ U, IsOpen U → t ∈ U → ContDiffOn ℝ ∞ ampl U → ContDiffOn ℝ ∞ power U →
      (∀ j ≤ m, ‖iteratedFDeriv ℝ j ampl t‖ ≤ A*(1+‖Y‖)^r) →
      (∀ j ≤ m, ‖iteratedFDeriv ℝ j power t‖ ≤ B*(1+‖Y‖)^2) →
      c*‖Y‖^2 ≤ 2*primaryDamping (H (p+(w:ℝ) • v)) Y →
      ∀ j ≤ m, ‖iteratedFDeriv ℝ j (freshCenterZoom E w x p) t‖ ≤
        freshGaussianCost m r A B c * Real.exp (-(c/2)*‖Y‖^2) := by
  intro E ampl power t U op ht sa sq amp quad damp j hj
  have core : freshCenterZoom E w x p = fun u => ampl u * Real.exp (power u) := rfl
  have bound : power t ≤ -c*‖Y‖^2 := by
    rw [neg_mul]
    exact neg_le_neg damp
  rw [core]
  exact fresh_gaussian_polynomial U op t ht ampl power sa sq r (norm_nonneg Y) an bn cp amp quad bound j hj

end Native
#print axioms fresh_center_velocity
#print axioms fresh_center_gaussian
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
