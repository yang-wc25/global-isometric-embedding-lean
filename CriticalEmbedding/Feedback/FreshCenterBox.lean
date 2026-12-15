import CriticalEmbedding.Feedback.FreshCenterRows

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

section PolynomialBudget
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {O : Set U} {t : U}
local notation "w₁" => (⟨1,one_pos⟩ : Pos₀)


private theorem fresh_box_mul {A B : ℝ} {f g : U → ℂ} (op : IsOpen O) (ht : t ∈ O)
    (sf : JetBudget m w₁ O {t} f A) (sg : JetBudget m w₁ O {t} g B) :
    JetBudget m w₁ O {t} (fun y => f y * g y) ((2:ℝ)^m*A*B) :=
  JetBudget.bilinear op (singleton_subset_iff.mpr ht) (ContinuousLinearMap.mul ℝ ℂ)
    (ContinuousLinearMap.opNorm_mul_le _ _) sf sg

private theorem fresh_box_one :
    JetBudget m w₁ O {t} (fun _ => (1:ℂ)) 1 := by
  refine ⟨contDiffOn_const,zero_le_one,?_⟩
  intro j hj z hz
  cases j with
  | zero => simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero, norm_one, le_rfl]
  | succ j => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j) (1:ℂ)]

private theorem fresh_box_pow {A : ℝ} {f : U → ℂ}
    (op : IsOpen O) (ht : t ∈ O) (sf : JetBudget m w₁ O {t} f A) (j : ℕ) :
    JetBudget m w₁ O {t} (fun y => f y ^ j) (((2:ℝ)^m*A)^j) := by
  induction j with
  | zero => simpa only [pow_zero] using (fresh_box_one (m:=m) (O:=O) (t:=t))
  | succ j ih => simp only [pow_succ']; exact fresh_box_mul op ht sf ih

private theorem fresh_box_prod {ι₀ : Type*} {A : ℝ}
    (op : IsOpen O) (ht : t ∈ O) (f : ι₀ → U → ℂ)
    (sf : ∀ i, JetBudget m w₁ O {t} (f i) A) (s : Finset ι₀) :
    JetBudget m w₁ O {t} (fun y => ∏ i ∈ s, f i y) (((2:ℝ)^m*A)^s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty,Finset.card_empty,pow_zero] using
      (fresh_box_one (m:=m) (O:=O) (t:=t))
  | insert i s off ih =>
    simp only [Finset.prod_insert off, Finset.card_insert_of_notMem off, pow_succ']
    exact fresh_box_mul op ht (sf i) ih

private theorem fresh_box_sum {ι₀ : Type*}
    (op : IsOpen O) (ht : t ∈ O) (f : ι₀ → U → ℂ) (A : ι₀ → ℝ)
    (sf : ∀ i, JetBudget m w₁ O {t} (f i) (A i)) (s : Finset ι₀) :
    JetBudget m w₁ O {t} (fun y => ∑ i ∈ s, f i y) (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨contDiffOn_const,le_rfl,?_⟩
    intro j hj z hz
    cases j with
    | zero => simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero, norm_zero, le_rfl]
    | succ j => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j) (0:ℂ)]
  | insert i s off ih =>
    simp only [Finset.sum_insert off]
    exact JetBudget.add op (singleton_subset_iff.mpr ht) (sf i) ih

private theorem fresh_box_linear (V : U →L[ℝ] ℂ) {A : ℝ}
    (lv : ‖V‖ ≤ 1) (a : 1 ≤ A) (hv : ‖V t‖ ≤ A) :
    JetBudget m w₁ O {t} V A := by
  refine ⟨V.contDiff.contDiffOn,zero_le_one.trans a,?_⟩
  intro j hj y hy
  have yt : y = t := hy
  subst y
  simp only [one_pow,one_mul]
  rcases j with _|j
  · rw [norm_iteratedFDeriv_zero]; exact hv
  rcases j with _|j
  · rw [norm_iteratedFDeriv_one,V.fderiv]; exact lv.trans a
  · rw [←norm_iteratedFDeriv_fderiv,show fderiv ℝ (V:U → ℂ) = fun _=>V from funext (fun _ => V.fderiv),
      iteratedFDeriv_succ_const]
    simpa using zero_le_one.trans a

end PolynomialBudget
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


def freshAmplitudeBill (m n cap : ℕ) {J : Type*} [Fintype J]
    (grade shift : J → ℕ) (A : ℝ) : ℝ :=
  ∑ u, ∑ _ : (Fin n → Fin (cap+1)),
    ((2:ℝ)^m*((2:ℝ)^m*((2:ℝ)^m)^(grade u+shift u)*A)*
      ((2:ℝ)^m * ((2:ℝ)^m)^cap)^n)

/-- Price a literal graded expansion by its finitely many *scaled* entries.
The coefficient carrying the shift σ is multiplied by w^σ before the norm
is taken. No inverse power of w or of the shift-clock is introduced. -/
theorem fresh_center_box {J : Type*} [Fintype J] (cap : ℕ) (grade shift : J → ℕ)
    (T : J → J₀ → Pol₀) (w : Pos₀) (q : J₀) (O : Set J₀) (op : IsOpen O) (hit : q ∈ O)
    (time : ‖q.1.1.1‖ ≤ 1) (degree : ∀ u z, (T u z).totalDegree ≤ cap)
    {A : ℝ}
    (raw : ∀ u (b : I₀ → Fin (cap+1)), JetBudget m w₁ O {q} (fun z =>
      ((w:ℝ):ℂ)^(shift u) * (T u z).coeff (boundedMomentExponent cap b)) A) :
    JetBudget m w₁ O {q} (fun z => ∑ u,
      (z.1.1.1:ℂ)^grade u*((z.1.1.1*(w:ℝ):ℝ):ℂ)^shift u *
      MvPolynomial.eval (fun i => (z.2 i:ℂ)) (T u z))
      (freshAmplitudeBill m n cap grade shift A * (1+‖q.2‖)^(cap*n)) := by
  classical
  let K := (2:ℝ)^m
  let R := 1+‖q.2‖
  have rk : 1 ≤ K := one_le_pow₀ (by norm_num)
  have rr : 1 ≤ R := le_add_of_nonneg_right (norm_nonneg _)
  let clock : J₀ →L[ℝ] ℂ := Complex.ofRealCLM.comp
    ((ContinuousLinearMap.fst ℝ ℝ Z).comp
    ((ContinuousLinearMap.fst ℝ (ℝ × Z) X₀).comp (ContinuousLinearMap.fst ℝ P₀ X₀)))
  have tick : JetBudget m w₁ O {q} clock 1 := by
    apply fresh_box_linear
    · apply clock.opNorm_le_bound zero_le_one
      intro z
      change ‖(z.1.1.1:ℂ)‖ ≤ _
      rw [Complex.norm_real,one_mul]
      exact (norm_fst_le z.1.1).trans ((norm_fst_le z.1).trans (norm_fst_le z))
    · exact le_rfl
    · change ‖(q.1.1.1:ℂ)‖ ≤ _
      rwa [Complex.norm_real]
  let yc := fun a : I₀ => Complex.ofRealCLM.comp ((PiLp.proj 2 (fun _ : I₀ => ℝ) a).comp
      (ContinuousLinearMap.snd ℝ P₀ X₀))
  have yprice (a : I₀) : JetBudget m w₁ O {q} (yc a) R := by
    refine fresh_box_linear _ ?_ rr ?_
    · apply (yc a).opNorm_le_bound zero_le_one
      intro z
      change ‖(z.2 a:ℂ)‖ ≤ _
      rw [Complex.norm_real,one_mul]
      exact (PiLp.norm_apply_le z.2 a).trans (norm_snd_le z)
    · change ‖(q.2 a:ℂ)‖ ≤ R
      rw [Complex.norm_real]
      exact (PiLp.norm_apply_le q.2 a).trans (le_add_of_nonneg_left zero_le_one)
  let mon := fun (b : I₀ → Fin (cap+1)) (z:J₀) => ∏ a, (z.2 a:ℂ)^(b a).val
  have monPrice (b : I₀ → Fin (cap+1)) :
      JetBudget m w₁ O {q} (mon b) ((K * (K*R)^cap)^n) := by
    have paid (a : I₀) : JetBudget m w₁ O {q}
        (fun z => (yc a z)^(b a).val) ((K*R)^cap) :=
      (fresh_box_pow op hit (yprice a) _).le
        (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le rk rr) (Nat.le_of_lt_succ (b a).isLt))
    have total := fresh_box_prod op hit (fun a z => (yc a z)^(b a).val) paid Finset.univ
    rw [Finset.card_univ,Fintype.card_fin] at total
    exact total
  let part := fun u (b : I₀ → Fin (cap+1)) (z:J₀) =>
    (clock z)^(grade u+shift u) * (((w:ℝ):ℂ)^(shift u) *
      (T u z).coeff (boundedMomentExponent cap b)) * mon b z
  let C := fun u => K*(K*K^(grade u+shift u)*A)*(K*K^cap)^n
  have cost (u) (b : I₀ → Fin (cap+1)) :
      JetBudget m w₁ O {q} (part u b) (C u * R^(cap*n)) := by
    have power := fresh_box_pow op hit tick (grade u + shift u)
    simp only [mul_one] at power
    have both := fresh_box_mul op hit (fresh_box_mul op hit power (raw u b)) (monPrice b)
    refine both.le (le_of_eq ?_)
    change K*(K*K^(grade u+shift u)*A) * (K*(K*R)^cap)^n = _
    unfold C
    rw [mul_pow K R,←mul_assoc K (K^cap), mul_pow (K*K^cap),←pow_mul R cap n]
    ring
  have eq : (fun z : J₀ => ∑ u, (z.1.1.1:ℂ)^grade u*((z.1.1.1*(w:ℝ):ℝ):ℂ)^shift u *
      MvPolynomial.eval (fun i => (z.2 i:ℂ)) (T u z)) =
      (fun z => ∑ u, ∑ b, part u b z) := by
    funext z
    apply Finset.sum_congr rfl
    intro u _
    rw [eval_physical_box cap _ (degree u z),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    have clocked : clock z = (z.1.1.1:ℂ) := rfl
    simp only [part,mon,clocked,pow_add,Complex.ofReal_mul,mul_pow]
    ring
  rw [eq]
  let cb := fun u => ∑ b : I₀ → Fin (cap+1), C u * R^(cap*n)
  have paid (u) : JetBudget m w₁ O {q} (fun z => ∑ b, part u b z) (cb u) :=
    fresh_box_sum op hit (part u) (fun _ => C u * R^(cap*n)) (cost u) Finset.univ
  refine (fresh_box_sum op hit (fun u z => ∑ b, part u b z) cb paid Finset.univ).le ?_
  unfold cb C K R freshAmplitudeBill
  simp only [Finset.sum_mul,le_refl]


/-- All three original shifts and every normalized history grade; the
polynomial degree is obtained from the actual material rebase. -/
theorem fresh_center_columns (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (μ : ℝ)
    (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (fs : List (Z → Col₀))

    («D» : ℕ) (w : Pos₀) (x : X₀) (p : Z) (q : J₀) (O : Set J₀)
    (op : IsOpen O) (hit : q ∈ O) (time : ‖q.1.1.1‖ ≤ 1) (a : A₀) (A : ℝ) :
    let cap := n*(«D»+1)
    let T := fun (u:Terms fs) (z:J₀) =>
      let v := freshCenterShift w x p z
      markedReceiverRow basis j μ G frame strength H ξ (fs.get u.1) «D» a u.2 (v.1.1.2,v.1.2)
    let grade := fun (u : Terms fs) => positiveGrade fs u.1
    let shift := fun (u : Terms fs) => u.2.val
    ∀ (_ : ∀ u (b : I₀ → Fin (cap+1)), JetBudget (m+1) w₁ O {q} (fun z =>
       ((w:ℝ):ℂ)^(shift u) * (T u z).coeff (boundedMomentExponent cap b)) A),
    JetBudget (m+1) w₁ O {q} (freshActualAmplitude basis j μ G frame strength H ξ fs «D» w a ∘
        freshCenterShift w x p)
      (freshAmplitudeBill (m+1) n cap grade shift A * (1+‖q.2‖)^(cap*n)) := by
  intro cap T grade shift raw
  exact fresh_center_box cap grade shift T w q O op hit time (fun _ _ => rebasePolynomial_degree ..) raw


/-- Both the oscillating linear phase and the decaying quadratic phase use
the same entries of the same marked Hessian at the actual material point. -/
theorem fresh_center_phase (w : Pos₀) (x : X₀) (p : Z) (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀)
    (q : J₀) (O : Set J₀) (op : IsOpen O) (hit : q ∈ O)
    (time : ‖q.1.1.1‖ ≤ 1) (w₀ : (w:ℝ) ≤ 1) {A B : ℝ} (a₀ : 0 ≤ A) (b₀ : 0 ≤ B)
    (mat : ∀ i j, JetBudget m w₁ O {q} (fun z => H (p+(w:ℝ) • z.1.1.2) i j) A)
    (xi : ∀ i, JetBudget m w₁ O {q} (fun z => (ξ (p+(w:ℝ) • z.1.1.2) (e₀ i):ℂ)) B) :
    let K := (2:ℝ)^m
    let R := 1+‖q.2‖
    let N := (n:ℝ)*K*A
    (∀ i, JetBudget m w₁ O {q} (freshPhase w x p H ξ i) (K*(B+K*N)*R)) ∧
      JetBudget m w₁ O {q} (freshCenterZoom (freshReceiverExponent H) w x p)
        ((n:ℝ)*K*N*R^2) := by
  intro K R N
  have sub : ({q}:Set J₀) ⊆ O := singleton_subset_iff.mpr hit
  have rr : 1 ≤ R := le_add_of_nonneg_right (norm_nonneg _)
  let clock : J₀ →L[ℝ] ℂ := Complex.ofRealCLM.comp
    ((ContinuousLinearMap.fst ℝ ℝ Z).comp
    ((ContinuousLinearMap.fst ℝ (ℝ × Z) X₀).comp (ContinuousLinearMap.fst ℝ P₀ X₀)))
  have tick : JetBudget m w₁ O {q} clock 1 := by
    apply fresh_box_linear
    · apply clock.opNorm_le_bound zero_le_one
      intro z
      change ‖(z.1.1.1:ℂ)‖ ≤ _
      rw [Complex.norm_real,one_mul]
      exact (norm_fst_le z.1.1).trans ((norm_fst_le z.1).trans (norm_fst_le z))
    · exact le_rfl
    · change ‖(q.1.1.1:ℂ)‖ ≤ _
      rwa [Complex.norm_real]
  let yc := fun a : I₀ => Complex.ofRealCLM.comp ((PiLp.proj 2 (fun _ : I₀ => ℝ) a).comp
      (ContinuousLinearMap.snd ℝ P₀ X₀))
  have yprice (a : I₀) : JetBudget m w₁ O {q} (yc a) R := by
    refine fresh_box_linear _ ?_ rr ?_
    · apply (yc a).opNorm_le_bound zero_le_one
      intro z
      change ‖(z.2 a:ℂ)‖ ≤ _
      rw [Complex.norm_real,one_mul]
      exact (PiLp.norm_apply_le z.2 a).trans (norm_snd_le z)
    · change ‖(q.2 a:ℂ)‖ ≤ R
      rw [Complex.norm_real]
      exact (PiLp.norm_apply_le q.2 a).trans (le_add_of_nonneg_left zero_le_one)

  let mat₀ := fun (i j : I₀) (z : J₀) => H (p+(w:ℝ) • z.1.1.2) i j
  let T := fun i j z => mat₀ i j z*yc j z
  let V := fun i z => ∑ j, T i j z
  have hv (i) : JetBudget m w₁ O {q} (V i) (N * R) := by
    have paid (j) := fresh_box_mul op hit (mat i j) (yprice j)
    refine (fresh_box_sum op hit (T i) (fun _ => K*A*R) paid Finset.univ).le ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold N
    exact le_of_eq (by ring)
  constructor
  · intro i
    let width := fun z => clock z * ((w:ℝ):ℂ)
    have dw : JetBudget m w₁ O {q} width 1 := by
      have price := JetBudget.const_smul op sub (w:ℝ) tick
      have eq : width = (w:ℝ) • (clock : J₀ → ℂ) := by
        ext z : 1
        simp only [width, Pi.smul_apply,Complex.real_smul,mul_comm]
      rw [eq]
      exact price.le (by simpa only [abs_of_pos w.property,mul_one] using w₀)
    have imag : JetBudget m w₁ O {q} (fun _ => Complex.I) 1 := by
      refine ⟨contDiffOn_const,zero_le_one,?_⟩
      intro k hk z hz
      cases k with
      | zero => simp [norm_iteratedFDeriv_zero]
      | succ k => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) Complex.I]
    let lin := fun z : J₀ => (ξ (p+(w:ℝ) • z.1.1.2) (e₀ i):ℂ)
    have eq : freshPhase w x p H ξ i =
        fun z => Complex.I * (lin z + width z * V i z) := by
      funext z
      have co (a:I₀) : yc a z = (z.2 a:ℂ) := rfl
      have cl : clock z = (z.1.1.1:ℂ) := rfl
      simp only [freshPhase, freshCenterShift,lin,width,cl,V,T,mat₀,co,linearPhaseRow,
        map_sum,map_mul,MvPolynomial.eval_X,MvPolynomial.eval_C]
    rw [eq]
    refine (fresh_box_mul op hit imag (JetBudget.add op sub (xi i) (fresh_box_mul op hit dw (hv i)))).le ?_
    change K*1*(B+K*1*(N*R)) ≤ _
    have kn : 0 ≤ K := by unfold K; positivity
    simp only [mul_one]
    rw [mul_assoc K (B+K*N),add_mul,mul_assoc K N]
    exact mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_right b₀ rr) le_rfl) kn
  · let Q := fun i z => V i z * yc i z
    have paid (i) := fresh_box_mul op hit (hv i) (yprice i)
    have price := fresh_box_sum op hit Q (fun _ => K*(N*R)*R) paid Finset.univ
    have proj (z) : ‖Complex.imCLM z‖ ≤ ‖z‖ := by
      simpa only [Complex.imCLM_apply, Real.norm_eq_abs] using Complex.abs_im_le_norm z
    have total := JetBudget.const_smul op sub (-1) (fresh_center_complex_slot op hit _ proj price)
    have eq : freshCenterZoom (freshReceiverExponent H) w x p =
        (-1:ℝ) • (Complex.imCLM ∘ fun z => ∑ i, Q i z) := by
      funext z
      have co (a:I₀) : yc a z = (z.2 a:ℂ) := rfl
      have qe : ∑ i, Q i z = ∑ i, ∑ j, H (p+(w:ℝ) • z.1.1.2) i j * (z.2 i:ℂ) * (z.2 j:ℂ) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [Q,V,T,mat₀,co,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        ring
      simp only [freshCenterZoom,freshReceiverExponent,primaryDamping,primaryHessian_apply,
        Pi.smul_apply,smul_eq_mul,Function.comp_apply,Complex.imCLM_apply,qe]
      ring
    rw [eq]
    refine total.le ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,abs_neg,abs_one,one_mul]
    exact le_of_eq (by ring)

end Native
#print axioms fresh_center_phase
#print axioms fresh_center_box
#print axioms fresh_center_columns
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
