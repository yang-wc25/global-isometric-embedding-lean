import CriticalEmbedding.Convergence.PhysicalForcingSourceJets
import CriticalEmbedding.NewBatch08.SchwartzPacketJets
import CriticalEmbedding.Convergence.PhysicalSpatialCollaredAssembly

/-! The simultaneous rectangle requested from both rows before choosing
the centre, kernel, angular draw, projection, or carrier. -/
noncomputable section
open Function Set LineDeriv
open scoped Classical LineDeriv Topology ContDiff
namespace CriticalEmbedding.Convergence.ReachedNormal
open CriticalEmbedding.NewBatch08
variable {n : ℕ}
local notation "X" => E n
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

abbrev rowRect {n : ℕ} (K J : ℕ) (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] :=
  (Finset.Iic (K,J)).sup (schwartzSeminormFamily ℝ (E n) Y)

theorem postcompose_row_rectangle (K J : ℕ) (L : Y →L[ℝ] Z) (f : SchwartzMap X Y) :
    rowRect (n:=n) K J Z (SchwartzMap.postcompCLM L f) ≤
      ‖L‖ * ((2:ℝ)^K * rowRect (n:=n) K J Y f) := by
  have nn : 0 ≤ ‖L‖ * ((2:ℝ)^K * rowRect (n:=n) K J Y f) :=
    mul_nonneg (norm_nonneg _) (mul_nonneg (by positivity) (apply_nonneg _ _))
  apply Seminorm.finset_sup_apply_le nn
  rintro ⟨k,l⟩ member
  obtain ⟨hk,hl⟩ := Finset.mem_Iic.mp member
  apply SchwartzMap.seminorm_le_bound ℝ k l _ nn
  intro y
  have t := L.norm_iteratedFDeriv_comp_left (f.smooth'.contDiffAt (x:=y)) (by simp : (l:ℕ∞ω)≤∞)
  have w : ‖y‖^k ≤ (1+‖y‖)^k :=
    pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) _
  calc
    _ ≤ (1+‖y‖)^k * (‖L‖ * ‖iteratedFDeriv ℝ l (f : X → Y) y‖) :=
      mul_le_mul w t (norm_nonneg _) (by positivity)
    _ = ‖L‖ * ((1+‖y‖)^k * ‖iteratedFDeriv ℝ l (f : X → Y) y‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜:=ℝ) (m:=(K,J)) hk hl f y) (norm_nonneg _)

/-- The same paid extension applies to both residuals. A real linear
projection of the complex first-order image is included in the cost. -/
theorem complementary_row_rectangle (K J : ℕ) (m : ℝ) (T : Y →L[ℝ] Z)
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] (read : U →L[ℝ] Y)
    (r : SchwartzMap X Y) (G : SchwartzMap X U)
    {C : ℝ} (paid : ‖T‖ ≤ C) :
    let q := m • SchwartzMap.postcompCLM T (r-SchwartzMap.postcompCLM read G)
    schwartzPacketPrice K J q ≤
      (2:ℝ)^K * (‖m‖ * (C * ((2:ℝ)^K * (rowRect (n:=n) K J Y r +
        ‖read‖ * ((2:ℝ)^K * rowRect (n:=n) K J U G))))) := by
  intro q
  change (2:ℝ)^K * rowRect (n:=n) K J Z (m • SchwartzMap.postcompCLM T _) ≤ _
  rw [map_smul_eq_mul]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((postcompose_row_rectangle K J T _).trans ?_) (norm_nonneg _)) (by positivity)
  have nonneg : 0 ≤ C := (norm_nonneg T).trans paid
  exact mul_le_mul paid (mul_le_mul_of_nonneg_left
    ((map_sub_le_add _ _ _).trans (add_le_add le_rfl (postcompose_row_rectangle K J read G)))
    (by positivity)) (mul_nonneg (by positivity) (apply_nonneg _ _)) nonneg

def firstStep (n : ℕ) (q : Bool) (i : Fin n) : SchwartzMap (E n) ℂ →L[ℂ] SchwartzMap (E n) ℂ :=
  if q then SchwartzMap.smulLeftCLM ℂ (fun y : E n ↦ (y i : ℂ))
  else lineDerivOpCLM ℂ (SchwartzMap (E n) ℂ) (EuclideanSpace.single i (1:ℝ))

/-- One physical coordinate uses one more weight and one physical
derivative uses one more derivative. Neither price depends on the centre. -/
theorem first_step_rectangle (n K J : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q i (f : SchwartzMap (E n) ℂ),
      rowRect (n:=n) K J ℂ (firstStep n q i f) ≤
        C * ((Finset.Iic (K+1,J+1)).sup (schwartzSeminormFamily ℂ (E n) ℂ)) f := by
  let ell : {a : ℝ // 0 < a} := ⟨1,one_pos⟩
  let V : Fin n → E n := fun i : Fin n ↦ EuclideanSpace.single i (1:ℝ)
  let L := fun i : Fin n ↦ ContinuousLinearMap.apply ℝ ℂ (V i)
  let R : Fin n → E n →L[ℝ] ℝ := fun i ↦ EuclideanSpace.proj i
  let C := ∑ i : Fin n, (‖L i‖ + ‖R i‖)
  have nn (i : Fin n) : 0 ≤ ‖L i‖ + ‖R i‖ := by positivity
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ nn i
  refine ⟨(2:ℝ)^J*C*2^(K+1),by positivity,?_⟩
  intro q i f
  let p := ((Finset.Iic (K+1,J+1)).sup (schwartzSeminormFamily ℂ (E n) ℂ)) f
  have hp : 0 ≤ p := apply_nonneg _ _
  have total : ‖L i‖ + ‖R i‖ ≤ C :=
    Finset.single_le_sum (fun j _ ↦ nn j) (Finset.mem_univ i)
  have left : ‖L i‖ ≤ C := (le_add_of_nonneg_right (norm_nonneg (R i))).trans total
  have right : ‖R i‖ ≤ C := (le_add_of_nonneg_left (norm_nonneg (L i))).trans total
  have price : 0 ≤ (2:ℝ)^J*C*2^(K+1)*p := by positivity
  apply Seminorm.finset_sup_apply_le price
  rintro ⟨k,l⟩ member
  have hk : k ≤ K := (Finset.mem_Iic.mp member).1
  have hl : l ≤ J := (Finset.mem_Iic.mp member).2
  apply SchwartzMap.seminorm_le_bound ℝ k l _ price
  intro y
  let T := 1 + ‖y‖
  have unit : 1 ≤ T := le_add_of_nonneg_right (norm_nonneg _)
  have hT : 0 < T := zero_lt_one.trans_le unit
  let P := (2:ℝ)^(K+1)*p/T^(k+1)
  have pos : 0 ≤ P := by unfold P; positivity
  have single (a : ℕ) (ha : a ≤ J+1) : ‖iteratedFDeriv ℝ a (f : E n → ℂ) y‖ ≤ P := by
    apply (le_div_iff₀ (pow_pos hT _)).mpr
    rw [mul_comm]
    exact SchwartzMap.one_add_le_sup_seminorm_apply (𝕜:=ℂ) (m:=(K+1,J+1))
      (Nat.succ_le_succ hk) ha f y
  have both : ForcingJet J ell univ {y} (firstStep n q i f : E n → ℂ)
      ((2:ℝ)^J * (C*T) * P) := by
    cases q with
    | false =>
      have d : ForcingJet J ell univ {y} (fderiv ℝ (f : E n → ℂ)) P := by
        refine ForcingJet.derivative (f := (f : E n → ℂ)) isOpen_univ f.smooth'.contDiffOn pos ?_
        intro a ha z hz
        rw [mem_singleton_iff.mp hz]
        simpa only [ell,one_pow,one_mul] using single (a+1) (Nat.succ_le_succ ha)
      have same : (firstStep n false i f : E n → ℂ) = L i ∘ fderiv ℝ (f : E n → ℂ) := by
        funext z
        change (∂_{V i} f) z = _
        rw [SchwartzMap.lineDerivOp_apply_eq_fderiv] <;> rfl
      rw [same]
      apply (ForcingJet.linear isOpen_univ (subset_univ _) (L i) d).increase
      exact mul_le_mul_of_nonneg_right (left.trans ((le_mul_of_one_le_right hC unit).trans
        (le_mul_of_one_le_left (mul_nonneg hC hT.le) (one_le_pow₀ (by norm_num))))) pos
    | true =>
      have a : ForcingJet J ell univ {y} (R i : E n → ℝ) (C*T) := by
        refine ⟨(R i).contDiff.contDiffOn,(R i).contDiff.contDiffOn,mul_nonneg hC hT.le,?_⟩
        intro m _ z hz
        rw [mem_singleton_iff.mp hz]
        simp only [ell,one_pow,one_mul]
        cases m with
        | zero =>
          rw [norm_iteratedFDeriv_zero]
          exact ((R i).le_opNorm y).trans (mul_le_mul right
            (le_add_of_nonneg_left zero_le_one) (norm_nonneg _) hC)
        | succ m =>
          cases m with
          | zero =>
            rw [norm_iteratedFDeriv_one,(R i).fderiv]
            exact right.trans (le_mul_of_one_le_right hC unit)
          | succ j =>
            have fixed : fderiv ℝ (R i : E n → ℝ) = fun _ ↦ R i := funext fun _ ↦ (R i).fderiv
            rw [←norm_iteratedFDeriv_fderiv,fixed,iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero]
            exact mul_nonneg hC hT.le
      have b : ForcingJet J ell univ {y} (f : E n → ℂ) P := by
        refine ⟨f.smooth'.contDiffOn,(f.smooth'.of_le (by simp)).contDiffOn,pos,?_⟩
        intro j hj z hz
        rw [mem_singleton_iff.mp hz]
        simpa only [ell,one_pow,one_mul] using single j (hj.trans (Nat.le_succ _))
      have temp : (fun z : E n ↦ (z i : ℂ)).HasTemperateGrowth :=
        (Complex.ofRealCLM.comp (EuclideanSpace.proj i)).hasTemperateGrowth
      have same : (firstStep n true i f : E n → ℂ) = fun z ↦ R i z • f z := by
        funext z
        change SchwartzMap.smulLeftCLM ℂ (fun x : E n ↦ (x i : ℂ)) f z = _
        rw [SchwartzMap.smulLeftCLM_apply_apply temp,smul_eq_mul,Complex.real_smul] <;> rfl
      rw [same]
      exact ForcingJet.product isOpen_univ (subset_univ _) a b
  have v := both.budget.2.2 l hl y (mem_singleton _)
  simp only [ell,one_pow,one_mul] at v
  calc
    _ ≤ T^k * ((2:ℝ)^J * (C*T) * P) := mul_le_mul
      (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) _) v
      (norm_nonneg _) (pow_nonneg hT.le _)
    _ = _ := by
      change T^k * ((2:ℝ)^J * (C*T) * P) = (2:ℝ)^J*C*2^(K+1)*p
      dsimp only [P]
      rw [pow_succ T]
      field_simp <;> ring

#print axioms postcompose_row_rectangle
#print axioms complementary_row_rectangle
#print axioms first_step_rectangle
end CriticalEmbedding.Convergence.ReachedNormal
end
