import CriticalEmbedding.Feedback.FreshTotalStencil

noncomputable section
open Set Metric Filter
open scoped BigOperators Topology ContDiff Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Endpoint
set_option maxHeartbeats 1100000

variable {n P Q : ℕ} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
local notation "X" => EuclideanSpace ℝ (Fin n)

/-- A signed relation including its possibly zero base coefficient.
Absorbing one factor in both coefficients preserves the reduced order. -/
def FreshMoment (P : ℕ) (S : Finset X) (y : X) (a : ℝ) (w : X → ℝ) : Prop :=
  ∀ k ≤ P, ∀ word : Fin k → Fin n, a * (∏ t, y (word t)) =
    ∑ u ∈ S, w u * (∏ t, u (word t))

def FreshScalar (P : ℕ) (F : X → ℝ) : Prop :=
  ∀ S y a w, FreshMoment P S y a w → a*F y = ∑ u ∈ S, w u*F u

namespace FreshScalar
variable {F G : EuclideanSpace ℝ (Fin n) → ℝ}

theorem mono (h : FreshScalar P F) (le : P ≤ Q) : FreshScalar Q F := by
  intro S y a w hw
  exact h S y a w (fun k hk => hw k (hk.trans le))

theorem const (b : ℝ) : FreshScalar P (fun _ : X => b) := by
  intro S y a w hw
  have rank := hw 0 (Nat.zero_le _) (fun i => Fin.elim0 i)
  simp only [Finset.univ_eq_empty,Finset.prod_empty,mul_one] at rank
  rw [rank,Finset.sum_mul]

theorem coord (l : Fin n) : FreshScalar 1 (fun y : X => y l) := by
  intro S y a w hw
  simpa using hw 1 le_rfl (fun _ => l)

theorem add (hf : FreshScalar P F) (hg : FreshScalar P G) :
    FreshScalar P (fun y => F y + G y) := by
  intro S y a w hw
  simp only [mul_add,Finset.sum_add_distrib,hf S y a w hw,hg S y a w hw]

theorem sub (hf : FreshScalar P F) (hg : FreshScalar P G) :
    FreshScalar P (fun y => F y - G y) := by
  intro S y a w hw
  simp only [mul_sub,Finset.sum_sub_distrib,hf S y a w hw,hg S y a w hw]

theorem sum {I : Type*} (S : Finset I) {f : I → X → ℝ}
    (h : ∀ i ∈ S, FreshScalar P (f i)) :
    FreshScalar P (fun y => ∑ i ∈ S, f i y) := by
  intro T y a w hw
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s:=T)]
  exact Finset.sum_congr rfl fun i hi => h i hi T y a w hw

theorem mul (hf : FreshScalar P F) (hg : FreshScalar Q G) :
    FreshScalar (P+Q) (fun y => F y * G y) := by
  intro S y a w hw
  have pull : FreshMoment Q S y (a*F y) (fun u => w u*F u) := by
    intro k hk v
    have lower : FreshMoment P S y (a*(∏ i, y (v i))) (fun u => w u*(∏ i, u (v i))) := by
      intro l hl t
      have read (x : X) : (∏ s, x (Fin.append v t s)) =
          (∏ i, x (v i))*(∏ i, x (t i)) := by
        rw [Fin.prod_univ_add]; simp
      have eq := hw (k+l) (by omega) (Fin.append v t)
      simp only [read,←mul_assoc] at eq
      exact eq
    have eq := hf _ _ _ _ lower
    rw [mul_right_comm a (F y),eq]
    exact Finset.sum_congr rfl (fun u _ => mul_right_comm _ _ _)
  simpa only [mul_assoc] using hg _ _ _ _ pull

theorem scalar (hf : FreshScalar P F) (b : ℝ) : FreshScalar P (fun y => b * F y) := by
  simpa only [zero_add] using (const (P:=0) b).mul hf

/-- Derivative with respect to an arbitrary parameter with the address
law untouched; only the finitely many actual nodes are differentiated. -/
theorem vary {f : U → X → ℝ} {x : U}
    (hit : ∀ᶠ z in 𝓝 x, FreshScalar P (f z))
    (reg : ∀ y, DifferentiableAt ℝ (fun z => f z y) x) (v : U) :
    FreshScalar P (fun y => fderiv ℝ (fun z => f z y) x v) := by
  intro S y a w hw
  have eq : (fun z => a*f z y) =ᶠ[𝓝 x] (fun z => ∑ u ∈ S, w u*f z u) :=
    hit.mono (fun z hz => hz S y a w hw)
  have left := (reg y).hasFDerivAt.const_smul a
  have right := HasFDerivAt.fun_sum (u:=S) (A:=fun u z => w u • f z u)
    (A':=fun u => w u • fderiv ℝ (fun z => f z u) x)
    (fun u _ => (reg u).hasFDerivAt.const_smul (w u))
  have h := left.unique (right.congr_of_eventuallyEq eq)
  simpa only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    using congrArg (fun L : U →L[ℝ] ℝ => L v) h

end FreshScalar


section Receiver

def freshExponentialRow (u v : U → X → ℝ) (x : U) (k : ℕ)
    (t : Fin k → U) (y : X) : ℝ :=
  Real.exp (-(v x y)) * iteratedFDeriv ℝ k
    (fun z => u z y * Real.exp (v z y)) x t

private theorem fresh_exponential_step {k : ℕ} (u v : U → X → ℝ) (x : U)
    (t : Fin (k+1) → U) (y : X)
    (hu : ContDiffAt ℝ ∞ (fun z => u z y) x) (hv : ContDiffAt ℝ ∞ (fun z => v z y) x) :
    DifferentiableAt ℝ (fun z => freshExponentialRow u v z k (Fin.tail t) y) x ∧
    freshExponentialRow u v x (k+1) t y =
      fderiv ℝ (fun z => freshExponentialRow u v z k (Fin.tail t) y) x (t 0) +
      freshExponentialRow u v x k (Fin.tail t) y * fderiv ℝ (fun z => v z y) x (t 0) := by
  let f := fun z => u z y * Real.exp (v z y)
  let g := fun z => iteratedFDeriv ℝ k f z (Fin.tail t)
  have sf : ContDiffAt ℝ ∞ f x := hu.mul hv.exp
  have di : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) x :=
    (sf.iteratedFDeriv_right (m:=∞) (by simp)).differentiableAt (by simp)
  have dg : DifferentiableAt ℝ g x := di.continuousMultilinear_apply_const _
  have dv := (hv.differentiableAt (by simp)).hasFDerivAt.neg.exp
  have dr := dv.mul dg.hasFDerivAt
  refine ⟨dr.differentiableAt,?_⟩
  change Real.exp (-(v x y)) * iteratedFDeriv ℝ (k+1) f x t =
    fderiv ℝ (fun z => Real.exp (-(v z y))*g z) x (t 0) +
      Real.exp (-(v x y)) * g x * fderiv ℝ (fun z => v z y) x (t 0)
  have unpack : fderiv ℝ (fun z => Real.exp (-(v z y))*g z) x =
      Real.exp (-(v x y)) • fderiv ℝ g x +
        g x • Real.exp (-(v x y)) • (-fderiv ℝ (fun z => v z y) x) :=
    dr.fderiv
  rw [di.iteratedFDeriv_succ_apply_left',unpack]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.neg_apply,smul_eq_mul]
  unfold g
  ring

/-- Remove the damping only in this algebraic identity. The velocity
label remains fixed. One derivative adds at most the degree of the
quadratic phase; no derivative of order above k enters. -/
theorem fresh_exponential_row (u v : U → X → ℝ) {O : Set U} (op : IsOpen O)
    (hu : ∀ y, ContDiffOn ℝ ∞ (fun z => u z y) O)
    (hv : ∀ y, ContDiffOn ℝ ∞ (fun z => v z y) O)
    (p : ∀ x ∈ O, FreshScalar P (u x))
    (q : ∀ x ∈ O, FreshScalar Q (v x))
    (k : ℕ) (t : Fin k → U) (x : U) (hx : x ∈ O) :
    FreshScalar (P+k*Q) (freshExponentialRow u v x k t) := by
  induction k generalizing x with
  | zero =>
    have eq : freshExponentialRow u v x 0 t = u x := by
      ext y
      unfold freshExponentialRow
      rw [iteratedFDeriv_zero_apply,mul_left_comm,←Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
    rw [eq,zero_mul,add_zero]
    exact p _ hx
  | succ k ih =>
    have step := fun y => fresh_exponential_step u v x t y
      ((hu y).contDiffAt (op.mem_nhds hx)) ((hv y).contDiffAt (op.mem_nhds hx))
    have left : FreshScalar (P+k*Q) (fun y => fderiv ℝ
        (fun z => freshExponentialRow u v z k (Fin.tail t) y) x (t 0)) :=
      FreshScalar.vary (f:=fun z => freshExponentialRow u v z k (Fin.tail t))
        ((Filter.eventually_mem_set.mpr (op.mem_nhds hx)).mono (fun z hz => ih (Fin.tail t) z hz))
        (fun y => (step y).1) _
    have right := (ih (Fin.tail t) x hx).mul (FreshScalar.vary (f:=v)
      ((Filter.eventually_mem_set.mpr (op.mem_nhds hx)).mono q) (fun y => ((hv y).contDiffAt
        (op.mem_nhds hx)).differentiableAt (by simp)) (t 0))
    rw [Nat.succ_mul,← Nat.add_assoc]
    have total := (left.mono (Nat.le_add_right _ Q)).add right
    rw [show freshExponentialRow u v x (k+1) t = _ from funext fun y => (step y).2]
    exact total
end Receiver


/-- A bounded degree condition, phrased solely in terms of exact finite
real tests. Complex arithmetic never changes the underlying real word law. -/
def FreshComplex (P : ℕ) (f : X → ℂ) : Prop :=
  FreshScalar P (fun y => (f y).re) ∧ FreshScalar P (fun y => (f y).im)

namespace FreshComplex
variable {f g : EuclideanSpace ℝ (Fin n) → ℂ}

theorem mono (hf : FreshComplex P f) (le : P ≤ Q) : FreshComplex Q f :=
  ⟨hf.1.mono le,hf.2.mono le⟩

theorem const (b : ℂ) : FreshComplex P (fun _ : X => b) :=
  ⟨FreshScalar.const _,FreshScalar.const _⟩

theorem ofReal {F : X → ℝ} (h : FreshScalar P F) :
    FreshComplex P (fun y => (F y:ℂ)) := ⟨h,FreshScalar.const _⟩

theorem add (hf : FreshComplex P f) (hg : FreshComplex P g) :
    FreshComplex P (fun y => f y + g y) :=
  ⟨hf.1.add hg.1,hf.2.add hg.2⟩

theorem mul (hf : FreshComplex P f) (hg : FreshComplex Q g) :
    FreshComplex (P+Q) (fun y => f y * g y) := by
  constructor
  · simp only [Complex.mul_re]
    exact (hf.1.mul hg.1).sub (hf.2.mul hg.2)
  · simp only [Complex.mul_im]
    exact (hf.1.mul hg.2).add (hf.2.mul hg.1)

theorem scalar (hf : FreshComplex P f) (b : ℂ) : FreshComplex P (fun y => b * f y) := by
  simpa only [zero_add] using (const (P:=0) b).mul hf

theorem pow (hf : FreshComplex P f) (r : ℕ) : FreshComplex (r*P) (fun y => f y^r) := by
  induction r with
  | zero => simpa only [pow_zero] using (const (n:=n) (P:=0*P) 1)
  | succ r ih => simp only [pow_succ,Nat.succ_mul]; exact ih.mul hf

theorem sum {I : Type*} (S : Finset I) {f : I → X → ℂ}
    (h : ∀ i ∈ S, FreshComplex P (f i)) :
    FreshComplex P (fun y => ∑ i ∈ S, f i y) := by
  constructor
  · simp only [Complex.re_sum]
    exact FreshScalar.sum S fun i hi => (h i hi).1
  · simp only [Complex.im_sum]
    exact FreshScalar.sum S fun i hi => (h i hi).2

theorem prod {I : Type*} (S : Finset I) {f : I → X → ℂ}
    (h : ∀ i, FreshComplex P (f i)) :
    FreshComplex (S.card*P) (fun y => ∏ i ∈ S, f i y) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact const _
  | @insert i S hi ih =>
    simp only [Finset.card_insert_of_notMem hi,Nat.succ_mul]
    rw [Nat.add_comm]
    simp only [Finset.prod_insert hi]
    exact (h i).mul ih

theorem vary {f : U → X → ℂ} {x : U}
    (hit : ∀ᶠ z in 𝓝 x, FreshComplex P (f z))
    (reg : ∀ y, DifferentiableAt ℝ (fun z => f z y) x) (v : U) :
    FreshComplex P (fun y => fderiv ℝ (fun z => f z y) x v) := by
  have proj (L : ℂ →L[ℝ] ℝ) (ok : ∀ᶠ z in 𝓝 x, FreshScalar P (fun y => L (f z y))) :
      FreshScalar P (fun y => L (fderiv ℝ (fun z => f z y) x v)) := by
    have e (y : X) : L (fderiv ℝ (fun z => f z y) x v) =
        fderiv ℝ (fun z => L (f z y)) x v := by
      have rr := L.hasFDerivAt.comp x (reg y).hasFDerivAt
      exact congrArg (fun l : U →L[ℝ] ℝ => l v) rr.fderiv.symm
    simp_rw [e]
    exact FreshScalar.vary (f:=fun z y => L (f z y)) ok
      (fun y => L.differentiableAt.comp x (reg y)) v
  exact ⟨proj Complex.reCLM (hit.mono fun _ h => h.1),
    proj Complex.imCLM (hit.mono fun _ h => h.2)⟩
end FreshComplex

#print axioms FreshScalar.mul
#print axioms FreshComplex.vary
#print axioms fresh_exponential_row
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
