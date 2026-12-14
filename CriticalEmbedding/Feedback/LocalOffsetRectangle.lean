import CriticalEmbedding.Convergence.PhysicalForcingSourceJets
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
# A local finite Schwartz price for material transport

The three coefficients only need to be smooth on the offset chart.
All their derivatives are read at the actual offset point. Two extra
Schwartz weights absorb the quadratic coefficient growth, and one
extra derivative covers every coordinate direction.
-/

noncomputable section
open Set Function Filter GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators
namespace CriticalEmbedding.Convergence
variable {n : ℕ}
local notation "Model" => CriticalEmbedding.E n
local notation "Axis" => (fun i : Fin n ↦ EuclideanSpace.single i (1:ℝ))
private def offsetUnitWidth : {s : ℝ // 0 < s} := ⟨1,zero_lt_one⟩

private theorem local_offset_unit_jet {O : Set Model} {y : Model} {j : ℕ}
    {g : Model → ℂ} {B : ℝ} (smooth : ContDiffOn ℝ ∞ g O) (nn : 0 ≤ B)
    (price : ∀ i ≤ j, ‖iteratedFDeriv ℝ i g y‖ ≤ B) :
    ForcingJet j offsetUnitWidth O {y} g B := by
  refine ⟨smooth,smooth.of_le (by simp),nn,?_⟩
  intro i hi x hx
  obtain rfl := mem_singleton_iff.mp hx
  change (1:ℝ)^i*_ ≤ _
  rw [one_pow,one_mul]
  exact price i hi

private theorem local_offset_profile (J : ℕ) (f : SchwartzMap Model ℂ) (y : Model)
    {k s : ℕ} (hk : k ≤ J) (hs : s ≤ J) :
    let raw := 2^(J+2)*((Finset.Iic (J+2,J+1)).sup (schwartzSeminormFamily ℂ Model ℂ)) f
    (1+‖y‖)^(k+2)*‖iteratedFDeriv ℝ s (f : Model → ℂ) y‖ ≤ raw ∧
    ∀ i : Fin n, (1+‖y‖)^(k+2)*‖iteratedFDeriv ℝ s
      (fun w ↦ fderiv ℝ (f : Model → ℂ) w (Axis i)) y‖ ≤ raw := by
  intro raw
  have cost (a : ℕ) (ha : a ≤ J+1) :
      (1+‖y‖)^(k+2)*‖iteratedFDeriv ℝ a (f : Model → ℂ) y‖ ≤ raw :=
    SchwartzMap.one_add_le_sup_seminorm_apply (𝕜:=ℂ) (m:=(J+2,J+1)) (by omega) ha f y
  refine ⟨cost s (by omega),?_⟩
  intro i
  have unit : ‖Axis i‖ ≤ 1 := by
    simpa only [EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one i).le
  have smooth : ContDiffAt ℝ s (fderiv ℝ (f : Model → ℂ)) y :=
    ((f.smooth'.fderiv_right (m:=∞) (by simp)).contDiffAt).of_le (by simp)
  have estimate := norm_iteratedFDeriv_clm_apply_const (𝕜:=ℝ) (c:=Axis i) (n:=s)
    (x:=y) smooth le_rfl
  rw [norm_iteratedFDeriv_fderiv] at estimate
  exact (mul_le_mul_of_nonneg_left
    (estimate.trans (mul_le_of_le_one_left (norm_nonneg _) unit)) (by positivity)).trans
      (cost (s+1) (by omega))

private theorem local_offset_scalar (w : ℝ) (hw : 0 < w) (n j k : ℕ) (B F₀ : ℝ) :
    w^k*(((n+2:ℕ):ℝ)*((2:ℝ)^j*(B*w^2)*(F₀/w^(k+2)))) =
      ((n+2:ℕ):ℝ)*(2:ℝ)^j*B*F₀ := by
  rw [pow_add]
  field_simp [hw.ne']

/-- The sum consists of one phase term, all coordinate derivatives
of the same profile, and the lower-order connection term. -/
theorem local_offset_rectangle {O : Set Model} (op : IsOpen O) {y : Model} (hy : y ∈ O)
    (J : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (phase : Model → ℂ) (direction : Fin n → Model → ℂ) (connection : Model → ℂ)
    (f : SchwartzMap Model ℂ) :
    let affordable := fun g : Model → ℂ ↦ ContDiffOn ℝ ∞ g O ∧
      ∀ i ≤ J, ‖iteratedFDeriv ℝ i g y‖ ≤ B*(1+‖y‖)^2
    affordable phase → (∀ i, affordable (direction i)) → affordable connection →
    ∀ k ≤ J, ∀ j ≤ J,
    (1+‖y‖)^k*‖iteratedFDeriv ℝ j (fun w ↦ phase w*f w +
      (∑ i, direction i w*fderiv ℝ (f : Model → ℂ) w (Axis i)) + connection w*f w) y‖ ≤
      ((n+2:ℕ):ℝ)*(2:ℝ)^j*B*
        (2^(J+2)*((Finset.Iic (J+2,J+1)).sup (schwartzSeminormFamily ℂ Model ℂ)) f) := by
  classical
  intro affordable hp hd hc k hk j hj
  let Index := Unit ⊕ (Fin n ⊕ Unit)
  let g : Index → Model → ℂ := Sum.elim (fun _ ↦ phase) (Sum.elim direction (fun _ ↦ connection))
  let h : Index → Model → ℂ := Sum.elim (fun _ ↦ (f : Model → ℂ))
    (Sum.elim (fun i w ↦ fderiv ℝ (f : Model → ℂ) w (Axis i)) (fun _ ↦ (f : Model → ℂ)))
  let w := 1+‖y‖
  let raw := 2^(J+2)*((Finset.Iic (J+2,J+1)).sup (schwartzSeminormFamily ℂ Model ℂ)) f
  have wp : 0 < w := by dsimp [w]; positivity
  have rn : 0 ≤ raw := (mul_nonneg (pow_nonneg wp.le _) (norm_nonneg _)).trans
    (local_offset_profile J f y hk (Nat.zero_le J)).1
  have left (a : Index) : ForcingJet j offsetUnitWidth O {y} (g a) (B*w^2) := by
    have bought : affordable (g a) := by
      rcases a with u|(i|u)
      · exact hp
      · exact hd i
      · exact hc
    exact local_offset_unit_jet bought.1 (mul_nonneg hB (sq_nonneg w))
      (fun i hi ↦ bought.2 i (hi.trans hj))
  have right (a : Index) : ForcingJet j offsetUnitWidth O {y} (h a) (raw/w^(k+2)) := by
    refine local_offset_unit_jet ?_ (div_nonneg rn (pow_nonneg wp.le _)) ?_
    · rcases a with u|(i|u)
      · exact f.smooth'.contDiffOn
      · exact ((f.smooth'.fderiv_right (m:=∞) (by simp)).clm_apply
          (contDiff_const (c:=Axis i))).contDiffOn
      · exact f.smooth'.contDiffOn
    · intro s hs
      apply (le_div_iff₀ (pow_pos wp _)).mpr
      rw [mul_comm]
      have read := local_offset_profile J f y hk (hs.trans hj)
      rcases a with u|(i|u)
      · exact read.1
      · exact read.2 i
      · exact read.1
  have inside : ({y} : Set Model) ⊆ O := singleton_subset_iff.mpr hy
  let term := fun (a : Index) (u : Model) ↦ g a u*h a u
  let cost := (2:ℝ)^j*(B*w^2)*(raw/w^(k+2))
  have paid (a : Index) : ForcingJet j offsetUnitWidth O {y} (term a) cost :=
    ForcingJet.bilinear op inside (ContinuousLinearMap.mul ℝ ℂ)
      (ContinuousLinearMap.opNorm_mul_le ℝ ℂ) (left a) (right a)
  have total := ForcingJet.sum op inside Finset.univ term (fun _ ↦ cost) (fun a _ ↦ paid a)
  have bound := total.budget.2.2 j le_rfl y (mem_singleton _)
  have price : (∑ _ : Index, cost) = ((n+2:ℕ):ℝ)*cost := by
    have count : Fintype.card Index = n+2 := by
      simp [Index,Fintype.card_sum] <;> omega
    rw [Finset.sum_const,Finset.card_univ,count,nsmul_eq_mul]
  have same : (fun u ↦ ∑ a, term a u) = fun u ↦ phase u*f u +
      (∑ i, direction i u*fderiv ℝ (f : Model → ℂ) u (Axis i)) + connection u*f u := by
    funext u
    simp [term,g,h,Index,Fintype.sum_sum_type,add_assoc]
  rw [same,price] at bound
  change (1:ℝ)^j*_ ≤ _ at bound
  rw [one_pow,one_mul] at bound
  exact (mul_le_mul_of_nonneg_left bound (pow_nonneg wp.le k)).trans_eq
    (local_offset_scalar w wp n j k B raw)

#print axioms local_offset_rectangle
end CriticalEmbedding.Convergence
end
