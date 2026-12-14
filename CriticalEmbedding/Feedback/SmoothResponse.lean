import CriticalEmbedding.Feedback.ResponseReserve

/-! Smooth extension of the signed discrete feedback coefficients at the
original observation sites. All coefficients are formed from the same
weighted sum before applying the differential reader. -/

noncomputable section
open Set Filter Function GlobalEmbedding.Offline
open scoped Topology BigOperators ContDiff
namespace CriticalEmbedding.Feedback
open Convergence Installation Endpoint
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

variable {n J q : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "X" => E n
local notation "Ix" => Fin n → ℤ
local notation "Pos" => {s : ℝ // 0 < s}

/-- Differentiating the return at the finer physical width does not
increase the fee if all the required input derivatives were retained. -/
theorem return_jet (G : X → V) (k : ℕ) (d v : Pos) (thin : (d:ℝ) ≤ v)
    (amount : ℝ) (data : ForcingJet (J+k) v univ univ G amount) :
    ForcingJet J v univ univ ((d:ℝ)^k • iteratedFDeriv ℝ k G) amount := by
  have smooth := contDiffOn_univ.mp data.smooth
  have reg : ContDiff ℝ ∞ (iteratedFDeriv ℝ k G) := smooth.iteratedFDeriv_right (by simp)
  have s := reg.const_smul ((d:ℝ)^k)
  refine ⟨s.contDiffOn,s.contDiffOn.of_le (by simp),data.budget.2.1,?_⟩
  intro i hi x hx
  rw [iteratedFDeriv_const_smul_apply (reg.contDiffAt.of_le (by simp)),
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg d.property.le _),
    norm_iteratedFDeriv_iteratedFDeriv, ←mul_assoc]
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ d.property.le thin k)
      (pow_nonneg v.property.le i)) (norm_nonneg _)).trans
  rw [←pow_add]
  exact data.budget.2.2 _ (by omega) x hx

def appliedResponse (d : ℝ)
    (L : ∀ k : Fin (q+1), X → (X [×k.val]→L[ℝ] V) →L[ℝ] ℝ)
    (G : X → V) (x : X) : ℝ :=
  ∑ k : Fin (q+1), d^k.val * L k x (iteratedFDeriv ℝ k.val G x)

private theorem apply_response_slot {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (d : Pos) (L : X → Y →L[ℝ] ℝ) (f : X → Y) (s : ℝ)
    {C D₀ : ℝ} (left : ForcingJet J d univ univ L C)
    (right : ForcingJet J d univ univ (s • f) D₀) :
    ForcingJet J d univ univ (fun z => s * L z (f z)) ((2:ℝ)^J*C*D₀) := by
  have prod := ForcingJet.bilinear isOpen_univ (subset_univ _)
    (ContinuousLinearMap.id ℝ (Y →L[ℝ] ℝ))
    (ContinuousLinearMap.norm_id_le (𝕜:=ℝ) (E:=Y →L[ℝ] ℝ)) left right
  simpa only [ContinuousLinearMap.id_apply,Pi.smul_apply,map_smul,smul_eq_mul] using prod

theorem response_jet (d v : Pos) (thin : (d:ℝ) ≤ v)
    (L : ∀ k : Fin (q+1), X → (X [×k.val]→L[ℝ] V) →L[ℝ] ℝ)
    (fees : Fin (q+1) → ℝ) (rows : ∀ k, ForcingJet J v univ univ (L k) (fees k))
    (G : X → V) (amount : ℝ) (data : ForcingJet (J+q) v univ univ G amount) :
    ForcingJet J v univ univ (appliedResponse d L G)
      ((2:ℝ)^J * (∑ k, fees k) * amount) := by
  let term := fun (k : Fin (q+1)) (x : X) =>
    d.val^k.val * L k x (iteratedFDeriv ℝ k.val G x)
  have individual (k : Fin (q+1)) :
      ForcingJet J v univ univ (term k) ((2:ℝ)^J * fees k * amount) := by
    have reduced : ForcingJet (J+k.val) v univ univ G amount := by
      have grade : J+k.val ≤ J+q := by omega
      simpa only [div_self v.property.ne',max_self,one_pow,one_mul] using
        data.change_width (v:=v) grade Subset.rfl Subset.rfl
    have jet := return_jet (J:=J) G k.val d v thin amount reduced
    exact apply_response_slot (Y := X [×k.val]→L[ℝ] V) (J:=J) v (L k)
      (iteratedFDeriv ℝ k.val G) ((d:ℝ)^k.val) (rows k) jet
  have total := ForcingJet.sum isOpen_univ (subset_univ _) Finset.univ term
    (fun k => (2:ℝ)^J * fees k * amount) (fun k _ => individual k)
  rw [← Finset.sum_mul, ← Finset.mul_sum] at total
  exact total

#print axioms return_jet
#print axioms response_jet

/-- The measured field on which the next differential reading acts. -/
def responseSignal (W : X → ℝ) (r d : ℝ) (S : Finset Ix) (F : Ix → X → V)
    (u : ↥S → ℝ) (x : X) : V :=
  ∑ j : ↥S, u j • physicalColumn W r d j.val (F j.val) x

theorem responseSignal_jet (W : X → ℝ) (sw : ContDiff ℝ ∞ W) (r d : ℝ)
    (S : Finset Ix) (F : Ix → X → V) (sf : ∀ i ∈ S, ContDiff ℝ ∞ (F i))
    (u : ↥S → ℝ) (k : ℕ) (x : X) :
    iteratedFDeriv ℝ k (responseSignal W r d S F u) x =
      ∑ j : ↥S, u j • iteratedFDeriv ℝ k (physicalColumn W r d j.val (F j.val)) x := by
  have reg (j : ↥S) : ContDiff ℝ ∞ (physicalColumn W r d j.val (F j.val)) := by
    apply ContDiff.const_smul
    exact (sw.sub contDiff_const).smul ((sf _ j.property).comp
      ((contDiff_id.sub contDiff_const).const_smul _))
  have smooth (j : ↥S) (_ : j ∈ (Finset.univ : Finset (↥S))) :
      ContDiffAt ℝ k (fun y => u j • physicalColumn W r d j.val (F j.val) y) x :=
    ((reg j).contDiffAt.of_le (by simp)).const_smul _
  unfold responseSignal
  rw [iteratedFDeriv_fun_sum_apply smooth]
  apply Finset.sum_congr rfl
  intro j _
  exact iteratedFDeriv_const_smul_apply' ((reg j).contDiffAt.of_le (by simp))

/-- Reading the response of an aggregate agrees exactly with applying
the signed matrix to the actual coefficient vector. -/
theorem signed_response_extension (W : X → ℝ) (sw : ContDiff ℝ ∞ W)
    (r d : ℝ) (S : Finset Ix) (F : Ix → X → V)
    (sf : ∀ i ∈ S, ContDiff ℝ ∞ (F i)) (B : ↥S → ℝ) (pos : ∀ i, 0 < B i)
    (x : ↥S → X) (L : ∀ k : Fin (q+1), X → (X [×k.val]→L[ℝ] V) →L[ℝ] ℝ)
    (u : ↥S → ℝ) :
    let R := physicalResponse W r d S F x (fun i k => B i • L k (x i))
    ∀ i, (-signedResponse B R) u i =
      appliedResponse d L (responseSignal W r d S F u) (x i) := by
  intro R i
  let term := fun (j : ↥S) (k : Fin (q+1)) =>
    (d^k.val) * (u j * L k (x i) (iteratedFDeriv ℝ k.val
      (physicalColumn W r d j.val (F j.val)) (x i)))
  have combine : appliedResponse d L (responseSignal W r d S F u) (x i) = ∑ j, ∑ k, term j k := by
    unfold appliedResponse
    simp only [responseSignal_jet W sw r d S F sf, map_sum, map_smul, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
  have row (j : ↥S) : u j * R i j = -(B i * ∑ k, term j k) := by
    simp only [R,physicalResponse,smul_apply,smul_eq_mul,mul_neg,
      Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    unfold term
    ring
  change -((∑ j, u j * R i j)/B i) = _
  simp_rw [row]
  rw [Finset.sum_neg_distrib,←Finset.mul_sum,neg_div,neg_neg,mul_div_cancel_left₀ _ (pos i).ne',combine]

#print axioms responseSignal_jet
#print axioms signed_response_extension

end CriticalEmbedding.Feedback
