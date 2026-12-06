import CriticalEmbedding.Installation.NativePhysicalCircleShape

/-! # Arbitrary finite grades of the slow radial acceleration

All differentiated factors are actual native fields. A positive derivative
of an old coefficient carries the previous-width ratio, and the angular
Hessian has this ratio independently of the size of its first derivative.
-/

noncomputable section
open Filter
open scoped Topology ContDiff
open CriticalEmbedding.Reference CriticalEmbedding.Installation.NativeCircleStage
open CriticalEmbedding.Installation.NativeCircleJets CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.Installation.NativeCircleAcceleration

namespace CriticalEmbedding.Installation.NativeAccelerationJets

variable {n N : ℕ}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)
variable {X G A B : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- Regularity on an open buffer and the weighted derivative bounds on the
specified observation window. -/
abbrev JetBudget (J : ℕ) (r : {t : ℝ // 0<t}) (O S : Set X) (f : X → G) (K : ℝ) : Prop :=
  ContDiffOn ℝ J f O ∧ WeightedJetBound J r S f K

theorem JetBudget.le {J : ℕ} {r : {t : ℝ // 0<t}} {O S : Set X} {f : X → G} {a b : ℝ}
    (hf : JetBudget J r O S f a) (h : a ≤ b) : JetBudget J r O S f b :=
  ⟨hf.1,hf.2.1.trans h,fun j hj x hx => (hf.2.2 j hj x hx).trans h⟩

/-- Weighted Leibniz at a genuine width, with the two factors receiving
their complementary powers of the very same width. -/
theorem JetBudget.bilinear {J : ℕ} {r : {t : ℝ // 0<t}} {O S : Set X} (hO : IsOpen O) (hSO : S ⊆ O)
    (L : A →L[ℝ] B →L[ℝ] G) (hL : ‖L‖ ≤ 1) {f : X → A} {g : X → B} {a b : ℝ}
    (hf : JetBudget J r O S f a) (hg : JetBudget J r O S g b) :
    JetBudget J r O S (fun y => L (f y) (g y)) (2^J*a*b) := by
  have ha := hf.2.1
  have hb := hg.2.1
  refine ⟨(L.contDiff.comp_contDiffOn hf.1).clm_apply hg.1, by positivity, ?_⟩
  intro j hj x hx
  have hj' : (j : ℕ∞ω) ≤ J := by exact_mod_cast hj
  have h := L.norm_iteratedFDerivWithin_le_of_bilinear_of_le_one hf.1 hg.1 hO.uniqueDiffOn (hSO hx) hj' hL
  simp_rw [iteratedFDerivWithin_of_isOpen _ hO (hSO hx)] at h
  apply (mul_le_mul_of_nonneg_left h (pow_nonneg r.property.le _)).trans
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ)*a*b := by
      apply Finset.sum_le_sum
      intro i hi
      have hij : i ≤ j := by simpa using hi
      rw [show (r:ℝ)^j = (r:ℝ)^i*(r:ℝ)^(j-i) by rw [← pow_add, Nat.add_sub_of_le hij]]
      calc
        _ = (j.choose i : ℝ)*((r:ℝ)^i*‖iteratedFDeriv ℝ i f x‖)*
            ((r:ℝ)^(j-i)*‖iteratedFDeriv ℝ (j-i) g x‖) := by ring
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (hf.2.2 i (hij.trans hj) x hx) (by positivity))
          (hg.2.2 _ ((Nat.sub_le _ _).trans hj) x hx) (mul_nonneg (pow_nonneg r.property.le _) (norm_nonneg _))
          (by positivity)
    _ = 2^j*a*b := by
      rw [← Finset.sum_mul,← Finset.sum_mul]
      congr 2
      exact_mod_cast Nat.sum_range_choose j
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) ha) hb

theorem JetBudget.smul {J : ℕ} {r : {t : ℝ // 0<t}} {O S : Set X}
    (hO : IsOpen O) (hSO : S ⊆ O) {f : X → ℝ} {g : X → G} {a b : ℝ}
    (hf : JetBudget J r O S f a) (hg : JetBudget J r O S g b) :
    JetBudget J r O S (fun y => f y • g y) (2^J*a*b) :=
  JetBudget.bilinear hO hSO (ContinuousLinearMap.lsmul ℝ ℝ) ContinuousLinearMap.opNorm_lsmul_le hf hg

theorem JetBudget.add {J : ℕ} {r : {t : ℝ // 0<t}} {O S : Set X}
    (hO : IsOpen O) (hSO : S ⊆ O) {f g : X → G} {a b : ℝ}
    (hf : JetBudget J r O S f a) (hg : JetBudget J r O S g b) : JetBudget J r O S (f+g) (a+b) := by
  refine ⟨hf.1.add hg.1,add_nonneg hf.2.1 hg.2.1,?_⟩
  intro j hj x hx
  have hj' : (j : ℕ∞ω) ≤ J := by exact_mod_cast hj
  have hxN := hO.mem_nhds (hSO hx)
  rw [iteratedFDeriv_add_apply ((hf.1.contDiffAt hxN).of_le hj') ((hg.1.contDiffAt hxN).of_le hj')]
  calc
    _ ≤ (r:ℝ)^j*(‖iteratedFDeriv ℝ j f x‖+‖iteratedFDeriv ℝ j g x‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg r.property.le _)
    _ ≤ _ := by rw [mul_add]; exact add_le_add (hf.2.2 j hj x hx) (hg.2.2 j hj x hx)

theorem JetBudget.const_smul {J : ℕ} {r : {t : ℝ // 0<t}} {O S : Set X}
    (hO : IsOpen O) (hSO : S ⊆ O) (c : ℝ) {f : X → G} {a : ℝ}
    (hf : JetBudget J r O S f a) : JetBudget J r O S (c • f) (|c| * a) := by
  refine ⟨hf.1.const_smul c,mul_nonneg (abs_nonneg _) hf.2.1,?_⟩
  intro j hj x hx
  have hj' : (j : ℕ∞ω) ≤ J := by exact_mod_cast hj
  rw [iteratedFDeriv_const_smul_apply ((hf.1.contDiffAt (hO.mem_nhds (hSO hx))).of_le hj'),
    norm_smul,Real.norm_eq_abs]
  calc
    _ = |c| *((r:ℝ)^j*‖iteratedFDeriv ℝ j f x‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hf.2.2 j hj x hx) (abs_nonneg _)

/-- The raw (j+2)-jets of the original function pay the full spatial
j-jet of its actual Hessian evaluated on two fixed unit slots. -/
theorem hessian_slot_jets (J : ℕ) (O S : Set D) (hO : IsOpen O) (hSO : S ⊆ O)
    (f : D → G) (v w : D) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) (K : ℝ) (hK : 0 ≤ K)
    (hf : ContDiffOn ℝ (J+2 : ℕ) f O) (h : ∀ j ≤ J, ∀ y ∈ S, ‖iteratedFDeriv ℝ (j+2) f y‖ ≤ K) :
    JetBudget J nativeScale O S (fun y => hessian f y v w) K := by
  have hd : ContDiffOn ℝ (J+1 : ℕ) (fderiv ℝ f) O := hf.fderiv_of_isOpen hO (by norm_num [Nat.cast_add,add_assoc])
  have hdd : ContDiffOn ℝ J (fderiv ℝ (fderiv ℝ f)) O := hd.fderiv_of_isOpen hO (by simp)
  have hvd := hdd.clm_apply (g:=fun _ => v) contDiffOn_const
  refine ⟨hvd.clm_apply contDiffOn_const,hK,?_⟩
  intro j hj y hy
  have hj' : (j : ℕ∞ω) ≤ J := by exact_mod_cast hj
  have hxN := hO.mem_nhds (hSO hy)
  have hwB := norm_iteratedFDeriv_clm_apply_const (c:=w) (hvd.contDiffAt hxN) hj'
  have hvB := norm_iteratedFDeriv_clm_apply_const (c:=v) (hdd.contDiffAt hxN) hj'
  rw [norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv] at hvB
  simp only [one_pow,one_mul]
  apply hwB.trans
  apply (mul_le_of_le_one_left (norm_nonneg _) hw).trans
  exact hvB.trans ((mul_le_of_le_one_left (norm_nonneg _) hv).trans (h j hj y hy))

theorem first_slot_jets (J : ℕ) (O S : Set D) (hO : IsOpen O) (hSO : S ⊆ O) (f : D → G)
    (v : D) (hv : ‖v‖ ≤ 1) (K : ℝ) (hf : ContDiffOn ℝ (J+1 : ℕ) f O) (h : positiveJets J S f K) :
    JetBudget J nativeScale O S (fun y => fderiv ℝ f y v) K := by
  have hd : ContDiffOn ℝ J (fderiv ℝ f) O := hf.fderiv_of_isOpen hO (by simp)
  refine ⟨hd.clm_apply contDiffOn_const,h.1,?_⟩
  intro j hj y hy
  have hj' : (j : ℕ∞ω) ≤ J := by exact_mod_cast hj
  have hb := norm_iteratedFDeriv_clm_apply_const (c:=v) (hd.contDiffAt (hO.mem_nhds (hSO hy))) hj'
  rw [norm_iteratedFDeriv_fderiv] at hb
  simp only [one_pow,one_mul]
  exact hb.trans ((mul_le_of_le_one_left (norm_nonneg _) hv).trans (h.2 j hj y hy))

/-- A single angular contribution, retaining every mixed Hessian. The
constant is fixed by independent raw profile budgets. -/
theorem angularSlow_jets (J : ℕ) (O S : Set D) (hO : IsOpen O) (hSO : S ⊆ O)
    (q dq : ℝ → ℝ) (θ : D → ℝ) (E : D → V) (v w : D) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (R T t : ℝ) (ht : 0 ≤ t)
    (hq : JetBudget J nativeScale O S (q ∘ θ) R) (hdq : JetBudget J nativeScale O S (dq ∘ θ) R)
    (hθ : ContDiffOn ℝ (J+2 : ℕ) θ O) (hθ₁ : positiveJets J S θ R)
    (hθ₂ : ∀ j ≤ J, ∀ y ∈ S, ‖iteratedFDeriv ℝ (j+2) θ y‖ ≤ t*R)
    (he : ContDiffOn ℝ (J+2 : ℕ) E O) (be : JetBudget J nativeScale O S E T)
    (de : positiveJets (J+1) S E (t*T)) :
    JetBudget J nativeScale O S (fun y => angularSlow q dq θ E y v w)
      (t*(3*((2:ℝ)^J)^2*R^2*T+2^J*R*T)) := by
  have hJ : ((J+1 : ℕ) : ℕ∞ω) ≤ (J+2 : ℕ) := by exact_mod_cast (show J+1 ≤ J+2 by omega)
  have k u hu := first_slot_jets J O S hO hSO θ u hu R (hθ.of_le hJ) hθ₁
  have kh := hessian_slot_jets J O S hO hSO θ v w hv hw (t*R) (mul_nonneg ht hq.2.1) hθ hθ₂
  have ev u hu := first_slot_jets J O S hO hSO E u hu (t*T) (he.of_le hJ)
    ⟨de.1,fun j hj => de.2 j (by omega)⟩
  have eh := hessian_slot_jets J O S hO hSO E v w hv hw (t*T) de.1 he
    (fun j hj => de.2 (j+1) (by omega))
  have term1 := JetBudget.smul hO hSO (JetBudget.smul hO hSO hdq kh) be
  have term2 := JetBudget.smul hO hSO (JetBudget.smul hO hSO hdq (k w hw)) (ev v hv)
  have term3 := JetBudget.smul hO hSO (JetBudget.smul hO hSO hdq (k v hv)) (ev w hw)
  have term4 := JetBudget.smul hO hSO hq eh
  exact JetBudget.le (JetBudget.add hO hSO (JetBudget.add hO hSO (JetBudget.add hO hSO term1 term2) term3) term4)
    (le_of_eq (by ring))

end CriticalEmbedding.Installation.NativeAccelerationJets
