import CriticalEmbedding.Feedback.FreshCenterGaussian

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

section Projection
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {O : Set U} {t : U}
local notation "w₁" => (⟨1,one_pos⟩ : Pos₀)

theorem fresh_center_complex_slot {A : ℝ} {F : U → ℂ}
    (op : IsOpen O) (ht : t ∈ O) (L : ℂ →L[ℝ] ℝ) (bound : ∀ z, ‖L z‖ ≤ ‖z‖)
    (f : JetBudget m w₁ O {t} F A) :
    JetBudget m w₁ O {t} (L ∘ F) A := by
  have small : ‖L‖ ≤ 1 :=
    L.opNorm_le_bound zero_le_one (fun z => by simpa only [one_mul] using bound z)
  refine ⟨L.contDiff.comp_contDiffOn f.1,f.2.1,?_⟩
  intro k hk v hv
  have vt : v = t := hv
  subst v
  have h : (k:ℕ∞ω) ≤ m := by exact_mod_cast hk
  rw [L.iteratedFDeriv_comp_left (f.1.contDiffAt (op.mem_nhds ht)) h]
  simp only [one_pow,one_mul]
  exact (L.norm_compContinuousMultilinearMap_le (iteratedFDeriv ℝ k F t)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) small).trans
        (by simpa only [one_pow,one_mul] using f.2.2 k hk t (mem_singleton t)))

private theorem fresh_pair_slot {A : ℝ} {F G : U → ℂ} (op : IsOpen O) (ht : t ∈ O)
    (f : JetBudget m w₁ O {t} F A) (g : JetBudget m w₁ O {t} G A) :
    JetBudget m w₁ O {t} (fun x => (F x).re*(G x).re + (F x).im*(G x).im)
      (2^m*A*A + 2^m*A*A) := by
  have sub : ({t} : Set U) ⊆ O := singleton_subset_iff.mpr ht
  have lr (z) : ‖Complex.reCLM z‖ ≤ ‖z‖ := by
    simpa only [Complex.reCLM_apply, Real.norm_eq_abs] using Complex.abs_re_le_norm z
  have li (z) : ‖Complex.imCLM z‖ ≤ ‖z‖ := by
    simpa only [Complex.imCLM_apply, Real.norm_eq_abs] using Complex.abs_im_le_norm z
  exact JetBudget.add op sub
    (JetBudget.smul op sub (fresh_center_complex_slot op ht _ lr f) (fresh_center_complex_slot op ht _ lr g))
    (JetBudget.smul op sub (fresh_center_complex_slot op ht _ li f) (fresh_center_complex_slot op ht _ li g))

private theorem fresh_pair_total {ι₀ : Type*} [Fintype ι₀] {A B : ℝ}
    (F G : ι₀ → U → ℂ) (weight : U → ℝ) (op : IsOpen O) (ht : t ∈ O)
    (f : ∀ a, JetBudget m w₁ O {t} (F a) A) (g : ∀ a, JetBudget m w₁ O {t} (G a) A)
    (rate : JetBudget m w₁ O {t} weight B) :
    JetBudget m w₁ O {t} (fun x => weight x*((1/2:ℝ)*∑ a,
      ((F a x).re*(G a x).re + (F a x).im*(G a x).im)))
      (2^m * B * (Fintype.card ι₀ * (2^m * A * A))) := by
  classical
  have sub : ({t} : Set U) ⊆ O := singleton_subset_iff.mpr ht
  let pair := fun a x => (F a x).re*(G a x).re + (F a x).im*(G a x).im
  let cost := (2:ℝ)^m*A*A
  have sum (s : Finset ι₀) : JetBudget m w₁ O {t}
      (fun x => ∑ a ∈ s, pair a x) ((s.card:ℝ)*(cost+cost)) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty,Finset.card_empty,Nat.cast_zero,zero_mul]
      refine ⟨contDiffOn_const, le_rfl, ?_⟩
      intro k hk x hx
      cases k with
      | zero => simp [norm_iteratedFDeriv_zero]
      | succ k => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) (0:ℝ)]
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha, Finset.card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one]
      rw [add_mul,one_mul,add_comm ((s.card:ℝ)*(cost+cost))]
      exact JetBudget.add op sub (fresh_pair_slot op ht (f a) (g a)) ih
  have half := JetBudget.const_smul op sub (1/2:ℝ) (sum Finset.univ)
  rw [Finset.card_univ,abs_of_pos (by norm_num : (0:ℝ)<1/2),
    show (1/2:ℝ) * ((Fintype.card ι₀:ℝ)*(cost+cost)) = (Fintype.card ι₀:ℝ)*cost by ring] at half
  exact JetBudget.smul op sub rate half
end Projection

section Core
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {O : Set U} {t : U}
local notation "w₁" => (⟨1,one_pos⟩ : Pos₀)

private theorem fresh_homogeneous {A : ℝ} {f : U → ℂ}
    (op : IsOpen O) (ht : t ∈ O) (hf : JetBudget (m+1) w₁ O {t} f A)
    (v : U) (hv : ‖v‖ ≤ 1) :
    JetBudget m w₁ O {t} (fun z => fderiv ℝ f z v) A := by
  have hd : ContDiffOn ℝ m (fderiv ℝ f) O := hf.1.fderiv_of_isOpen op (by simp)
  refine ⟨hd.clm_apply contDiffOn_const,hf.2.1,?_⟩
  intro k hk x hx
  have xt : x = t := hx
  subst x
  have hk' : (k : ℕ∞ω) ≤ m := by exact_mod_cast hk
  have hb := norm_iteratedFDeriv_clm_apply_const (c:=v) (hd.contDiffAt (op.mem_nhds ht)) hk'
  rw [norm_iteratedFDeriv_fderiv] at hb
  simp only [one_pow,one_mul]
  apply hb.trans
  apply (mul_le_of_le_one_left (norm_nonneg _) hv).trans
  simpa only [one_pow,one_mul] using hf.2.2 (k+1) (Nat.succ_le_succ hk) t (mem_singleton t)

private theorem fresh_clock {L : U →L[ℝ] ℝ} (hL : ‖L‖ ≤ 1) (ht : ‖L t‖ ≤ 1) :
    JetBudget m w₁ O {t} L 1 := by
  refine ⟨L.contDiff.contDiffOn, zero_le_one, ?_⟩
  intro j hj y hy
  have yt : y = t := hy
  subst y
  simp only [one_pow,one_mul]
  rcases j with _|j
  · rw [norm_iteratedFDeriv_zero]; exact ht
  rcases j with _|j
  · rw [norm_iteratedFDeriv_one,L.fderiv]; exact hL
  · rw [←norm_iteratedFDeriv_fderiv,show fderiv ℝ (L:U → ℝ) = fun _=>L from funext (fun _ => L.fderiv),
      iteratedFDeriv_succ_const]
    simp

private theorem fresh_scalar_velocity {A B : ℝ} {F phase : U → ℂ} {d h : U → ℝ}
    (op : IsOpen O) (ht : t ∈ O) (v₁ v₂ : U) (h₁ : ‖v₁‖ ≤ 1) (h₂ : ‖v₂‖ ≤ 1)
    (amp : JetBudget (m+1) w₁ O {t} F A) (ph : JetBudget m w₁ O {t} phase B)
    (height : JetBudget m w₁ O {t} h 1) (width : JetBudget m w₁ O {t} d 1) :
    JetBudget m w₁ O {t} (fun z => phase z*F z +
      ((d z:ℂ)*(h z:ℂ))*fderiv ℝ F z v₁ + (d z:ℂ)*fderiv ℝ F z v₂)
      (2^m*B*A + 2^m*(2^m*A) + 2^m*A) := by
  have sub : ({t}:Set U) ⊆ O := singleton_subset_iff.mpr ht
  have f : JetBudget m w₁ O {t} F A := by
    refine ⟨amp.1.of_le (by exact_mod_cast Nat.le_succ m),amp.2.1,?_⟩
    intro k hk z hz
    exact amp.2.2 k (hk.trans (Nat.le_succ m)) z hz
  have main := JetBudget.bilinear op sub (ContinuousLinearMap.mul ℝ ℂ)
    (ContinuousLinearMap.opNorm_mul_le _ _) ph f
  have slow := JetBudget.smul op sub width
    (JetBudget.smul op sub height (fresh_homogeneous op ht amp v₁ h₁))
  have fast := JetBudget.smul op sub width (fresh_homogeneous op ht amp v₂ h₂)
  have total := JetBudget.add op sub (JetBudget.add op sub main slow) fast
  simp only [mul_one] at total
  have eq : (fun z => phase z*F z +
      ((d z:ℂ)*(h z:ℂ))*fderiv ℝ F z v₁ + (d z:ℂ)*fderiv ℝ F z v₂) =
      ((fun y => ContinuousLinearMap.mul ℝ ℂ (phase y) (F y)) +
      (fun y => d y • (h y • fderiv ℝ F y v₁))) +
      (fun y => d y • fderiv ℝ F y v₂) := by
    funext z
    simp only [ContinuousLinearMap.mul_apply',Pi.add_apply,Complex.real_smul,mul_assoc]
  rw [eq]
  exact total
end Core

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


local notation "w₁" => (⟨1,one_pos⟩ : Pos₀)

def freshPhase (w : Pos₀) (x : X₀) (p : Z)
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (i : I₀) (q : J₀) : ℂ :=
  let z := freshCenterShift w x p q
  Complex.I*((ξ z.1.1.2 (e₀ i):ℂ)+((q.1.1.1:ℂ)*((w:ℝ):ℂ))*
    MvPolynomial.eval (fun j => (q.2 j:ℂ)) (linearPhaseRow (H z.1.1.2 i)))

def freshSlowPrice (m : ℕ) (A B : ℝ) := (2:ℝ)^m*B*A + 2^m*(2^m*A) + 2^m*A

theorem fresh_center_slots (w : Pos₀) (x : X₀) (p : Z)
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (F : J₀ → ℂ)
    (i : I₀) (t : J₀) (U : Set J₀) (op : IsOpen U) (ht : t ∈ U)
    (w₀ : (w:ℝ) ≤ 1) (h₀ : ‖t.1.1.1‖ ≤ 1)
    (df : ∀ z ∈ U, DifferentiableAt ℝ F (freshCenterShift w x p z))
    {A B : ℝ}
    (amp : JetBudget (m+1) w₁ U {t} (F ∘ freshCenterShift w x p) A)
    (ph : JetBudget m w₁ U {t} (freshPhase w x p H ξ i) B) :
    JetBudget m w₁ U {t} (fun q => mixedSlowVelocity receiverLift
      (fun v => H v.1.2) (fun v => ξ v.1.2) (fun v => v.1.1*(w:ℝ)) F
      (freshCenterShift w x p q) i) (freshSlowPrice m A B) := by
  let V : J₀ →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ Z).comp
    ((ContinuousLinearMap.fst ℝ (ℝ × Z) X₀).comp (ContinuousLinearMap.fst ℝ P₀ X₀))
  have lv : ‖V‖ ≤ 1 := by
    apply V.opNorm_le_bound zero_le_one
    intro q
    rw [one_mul]
    exact (norm_fst_le q.1.1).trans ((norm_fst_le q.1).trans (norm_fst_le q))
  have paid : JetBudget m w₁ U {t} V 1 := fresh_clock lv h₀
  have wd : JetBudget m w₁ U {t} ((w:ℝ) • (V : J₀ → ℝ)) 1 :=
    (JetBudget.const_smul op (singleton_subset_iff.mpr ht) _ paid).le
      (by simpa only [abs_of_pos w.property,mul_one] using w₀)
  let e : J₀ := (receiverLift (e₀ i),0)
  let f : J₀ := (0,e₀ i)
  have un : ‖e₀ i‖ = 1 := (e₀).orthonormal.1 i
  have ne : ‖e‖ ≤ 1 := by
    change ‖(((0 : ℝ × Z),e₀ i),(0:X₀))‖ ≤ 1
    simp only [Prod.norm_mk,norm_zero,un,max_le_iff]
    exact ⟨⟨zero_le_one,le_rfl⟩,zero_le_one⟩
  have nf : ‖f‖ ≤ 1 := by
    change ‖((0 : P₀),e₀ i)‖ ≤ 1
    simp only [Prod.norm_mk,norm_zero,un,max_le_iff]
    exact ⟨zero_le_one,le_rfl⟩
  have price := fresh_scalar_velocity op ht e f ne nf amp ph paid wd
  let src := fun q => mixedSlowVelocity receiverLift
    (fun v => H v.1.2) (fun v => ξ v.1.2) (fun v => v.1.1*(w:ℝ)) F
    (freshCenterShift w x p q) i
  let G := F ∘ freshCenterShift w x p
  let d := (w:ℝ) • (V : J₀ → ℝ)
  let dst := fun z => freshPhase w x p H ξ i z*G z +
    ((d z:ℂ)*(V z:ℂ))*fderiv ℝ G z e + (d z:ℂ)*fderiv ℝ G z f
  have eq : EqOn src dst U := by
    intro z hz
    have ez : (d z:ℂ) = (z.1.1.1:ℂ)*((w:ℝ):ℂ) := by
      change (((w:ℝ)*z.1.1.1:ℝ):ℂ) = _
      rw [Complex.ofReal_mul,mul_comm]
    simp only [dst,ez]
    exact fresh_center_velocity w x p H ξ F z i (df z hz)
  refine ⟨price.1.congr eq,price.2.1,?_⟩
  intro a ha z hz
  have hzU : z ∈ U := (singleton_subset_iff.mpr ht) hz
  rw [((eq.eventuallyEq_of_mem (op.mem_nhds hzU)).iteratedFDeriv ℝ a).eq_of_nhds]
  exact price.2.2 a ha z hz

def freshNumeratorPrice (n m : ℕ) (A B M : ℝ) : ℝ :=
  (2:ℝ)^m * M * ((criticalDim n:ℝ) * ((2:ℝ)^m * freshSlowPrice m A B * freshSlowPrice m A B))

def freshActualAmplitude (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (μ : ℝ)
    (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (fs : List (Z → Col₀))
    («D» : ℕ) (w : Pos₀) : A₀ → J₀ → ℂ :=
  let raw := fun (u : Terms fs) (a : A₀) (v : P₀) =>
    markedReceiverRow basis j μ G frame strength H ξ (fs.get u.1) «D» a u.2 (v.1.2,v.2)
  let width := fun v : P₀ => v.1.1*(w:ℝ)
  mixedAmplitude (fun u : Terms fs => positiveGrade fs u.1) (fun u => u.2.val)
    width (fun v => v.1.1) raw

/-- The actual three-shift graded Hermite receiver. All unit phase clocks,
the observer derivative, the offset derivative, the real/imaginary pair,
the original half and the common weight enter the price only once.
No signed cancellation is used for this estimate. -/
theorem fresh_center_rows (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (μ : ℝ)
    (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (fs : List (Z → Col₀))
    (weight : Z → ℝ) («D» : ℕ) (i l : I₀) (w : Pos₀) (x : X₀) (p : Z)
    (t : J₀) (U : Set J₀) (op : IsOpen U) (ht : t ∈ U)
    (w₀ : (w:ℝ) ≤ 1) (h₀ : ‖t.1.1.1‖ ≤ 1)
    {A B M : ℝ} (a₀ : 0 ≤ A) (b₀ : 0 ≤ B) (m₀ : 0 ≤ M) (r : ℕ) :
    let F := freshActualAmplitude basis j μ G frame strength H ξ fs «D» w
    let v := freshCenterShift w x p
    let y := 1+‖t.2‖
    ∀ (_ : ∀ a z, z ∈ U → DifferentiableAt ℝ (F a) (v z))
      (_ : ∀ a, JetBudget (m+1) w₁ U {t} (F a ∘ v) (A*y^r))
      (_ : ∀ q, JetBudget m w₁ U {t} (freshPhase w x p H ξ q) (B*y))
      (_ : JetBudget m w₁ U {t} (fun z => weight (v z).1.1.2) M),
    JetBudget m w₁ U {t} (freshCenterZoom
      (freshReceiverNumerator basis j μ G frame strength H ξ fs (fun _ => (w:ℝ))
        weight «D» i l) w x p)
      (freshNumeratorPrice n m A B M*y^(2*(r+1))) := by
  intro F v y df amp ph rate
  have yy : 1 ≤ y := le_add_of_nonneg_right (norm_nonneg _)
  have yp := zero_le_one.trans yy
  have row : freshSlowPrice m (A*y^r) (B*y) ≤ freshSlowPrice m A B * y^(r+1) := by
    unfold freshSlowPrice
    rw [add_mul,add_mul]
    have pay : A*y^r ≤ A*y^(r+1) := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ yy (Nat.le_succ r)) a₀
    refine add_le_add (add_le_add (le_of_eq ?_) ?_) ?_
    · rw [pow_succ]; ring
    · rw [mul_assoc _ _ (y^(r+1)),mul_assoc _ A (y^(r+1))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left pay (by positivity)) (by positivity)
    · rw [mul_assoc _ A (y^(r+1))]
      exact mul_le_mul_of_nonneg_left pay (by positivity)
  let V := fun (a:A₀) (b:I₀) (z:J₀) =>
    mixedSlowVelocity receiverLift (fun u => H u.1.2) (fun u => ξ u.1.2)
      (fun u => u.1.1*(w:ℝ)) (F a) (v z) b
  have paid (a b) : JetBudget m w₁ U {t} (V a b) (freshSlowPrice m A B * y^(r+1)) :=
    (fresh_center_slots w x p H ξ (F a) b t U op ht w₀ h₀ (df a) (amp a) (ph b)).le row
  have all := fresh_pair_total (fun a => V a i) (fun a => V a l) _ op ht
    (fun a => paid a i) (fun a => paid a l) rate
  refine all.le ?_
  rw [Fintype.card_fin,show 2*(r+1)=r+1+(r+1) by omega, pow_add y (r+1) (r+1)]
  unfold freshNumeratorPrice
  exact le_of_eq (by ring)

end Native
#print axioms fresh_center_slots
#print axioms fresh_center_rows
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end