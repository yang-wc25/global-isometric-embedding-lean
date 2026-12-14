import CriticalEmbedding.Feedback.HistorySchwartzSource
import CriticalEmbedding.Feedback.HistoryFineTerminal

/-! # A translated return at one common series price

Recombine the real and imaginary kernel sources before the next
evaluation. The material and angle estimates can then use any test of
the same source. The cubic factor is retained even at the last order.
-/

noncomputable section
open Set Function Filter Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
variable {n J r ℓ : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

def historySectionCharge (rect : Finset (ℕ × ℕ)) (F : SchwartzMap X (V →L[ℝ] ℂ)) : ℝ :=
  let re := (ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.reCLM
  let im := (ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.imCLM
  let family := schwartzSeminormFamily ℝ X (StrongDual ℝ V)
  (rect.sup family) (SchwartzMap.postcompCLM re F) +
    (rect.sup family) (SchwartzMap.postcompCLM im F)

/-- Control the entire incoming weighted rectangle on the complex
dual by the two real sections. This holds for arbitrary rectangle
shapes, without normalizing or dividing by any of the chosen tests. -/
theorem history_recombined_source (rect : Finset (ℕ × ℕ))
    (F : SchwartzMap X (V →L[ℝ] ℂ)) :
    (rect.sup (schwartzSeminormFamily ℝ X (V →L[ℝ] ℂ))) F ≤ historySectionCharge rect F := by
  let re := (ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.reCLM
  let im := (ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.imCLM
  let part := rect.sup (schwartzSeminormFamily ℝ X (StrongDual ℝ V))
  let full := rect.sup (schwartzSeminormFamily ℝ X (V →L[ℝ] ℂ))
  let lift := fun f : ℝ →L[ℝ] ℂ => (ContinuousLinearMap.compL ℝ V ℝ ℂ) f
  have embed (f : ℝ →L[ℝ] ℂ) (iso : ∀ t, ‖f t‖ = ‖t‖) (P : SchwartzMap X (StrongDual ℝ V)) :
      full (SchwartzMap.postcompCLM (lift f) P) ≤ part P := by
    have op : ‖lift f‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro v
      rw [one_mul]
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro q
      change ‖f (v q)‖ ≤ ‖v‖*‖q‖
      rw [iso]
      exact v.le_opNorm q
    exact (history_section_rectangle rect P (le_refl _) (lift f)).trans
      (mul_le_of_le_one_left (apply_nonneg _ _) op)
  let R := SchwartzMap.postcompCLM re F
  let I₁ := SchwartzMap.postcompCLM im F
  let L₁ := lift Complex.ofRealCLM
  let L₂ := lift (Complex.I • Complex.ofRealCLM)
  have joint : F = SchwartzMap.postcompCLM L₁ R + SchwartzMap.postcompCLM L₂ I₁ := by
    apply DFunLike.ext
    intro y
    apply ContinuousLinearMap.ext
    intro q
    change F y q = ((F y q).re : ℂ) + Complex.I * ((F y q).im : ℂ)
    rw [mul_comm Complex.I,Complex.re_add_im]
  calc
    full F = full (SchwartzMap.postcompCLM L₁ R + SchwartzMap.postcompCLM L₂ I₁) :=
      congrArg full joint
    _ ≤ full (SchwartzMap.postcompCLM L₁ R) + full (SchwartzMap.postcompCLM L₂ I₁) :=
      map_add_le_add _ _ _
    _ ≤ part R + part I₁ := by
      apply add_le_add
      · exact embed Complex.ofRealCLM (fun t => Complex.norm_real t) R
      · exact embed (Complex.I • Complex.ofRealCLM) (fun t => by
          change ‖Complex.I*(t:ℂ)‖ = ‖t‖
          rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real]) I₁

#print axioms historySectionCharge
#print axioms history_recombined_source

/-- A one-step estimate only on the two actual projected remainders
gives all normalized scalar and section estimates at every visit,
the translated terminal jet, and the fourth-count terminal bound.
All finite fee factors and the entry cap precede the width and source. -/
theorem history_fine_path (par : PhysicalFeedbackParameters n r)
    (angle : par.η < blockExponent r/400000) {C : ℝ}
    (count : 4*C*(par.β+par.η) ≤ 1/160)
    (schedule : ℓ = 2*nativeGridFeedbackDepth n r+1)
    (rect : Fin (ℓ+1+1) → Finset (ℕ × ℕ))
    (orders : ∀ j ≤ J, (0,j) ∈ rect (Fin.last (ℓ+1)))
    (fee : Fin (ℓ+1) → ℝ) (nn : ∀ i, 0 ≤ fee i)
    (initial : ℝ) (start : 0 ≤ initial) (old err : Pos) :
    let gain := 7*(blockExponent r/5120)
    let Q := (∏ i, fee i)*initial
    let limit := min (old:ℝ) (((err:ℝ)/(1+|Q|))^2)
    0 < limit ∧ limit ≤ old ∧
    ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ limit →
    let vals := registeredFineValues fee h par.η gain initial
    ∀ (d : Pos) (src : ℕ → SchwartzMap X (V →L[ℝ] ℂ)),
    let family := schwartzSeminormFamily ℝ X (V →L[ℝ] ℂ)
    let charge := fun p => (d:ℝ)^3 * vals p
    src 0 = 0 →
    (∀ (i : Fin (ℓ+1)) (v : ℝ),
      ((rect i.castSucc).sup family) (src i.val) ≤ v →
      (i.val = 0 → (d:ℝ)^3 * initial ≤ v) →
      historySectionCharge (rect i.succ) (src (i.val+1)) ≤ fee i*h^(-par.η)*h^gain*v) →
    (∀ i : Fin (ℓ+1+1),
      ((rect i).sup family) (src i.val) ≤ charge i.val ∧
      (∀ T : (V →L[ℝ] ℂ) →L[ℝ] ℂ,
        ((rect i).sup (schwartzSeminormFamily ℂ X ℂ)) (SchwartzMap.postcompCLM T (src i.val)) ≤
          ‖T‖ * charge i.val) ∧
      ∀ T : (V →L[ℝ] ℂ) →L[ℝ] StrongDual ℝ V,
        ((rect i).sup (schwartzSeminormFamily ℝ X (StrongDual ℝ V)))
          (SchwartzMap.postcompCLM T (src i.val)) ≤ ‖T‖ * charge i.val) ∧
    (∀ (z : X) (U Z : Set X), ForcingJet J d U Z
      (fun x => src (ℓ+1) ((d:ℝ)⁻¹ • (x-z))) (charge (ℓ+1))) ∧
    vals (ℓ+1)*h^(-(4*C*(par.β+par.η))) ≤ h^(2:ℝ)*(err:ℝ) := by
  intro gain Q limit
  have terminal := history_fine_terminal par angle count schedule fee nn initial start old err
  refine ⟨terminal.1,terminal.2.1,?_⟩
  intro h hp small entered vals d src family charge first step
  have path (i : Fin (ℓ+1+1)) : ((rect i).sup family) (src i.val) ≤ charge i.val := by
    induction i using Fin.induction with
    | zero =>
      rw [Fin.val_zero,first,map_zero]
      exact mul_nonneg (pow_nonneg d.property.le _) start
    | succ i ih =>
      have advance : charge i.succ.val = fee i*h^(-par.η)*h^gain*charge i.castSucc.val := by
        unfold charge vals
        rw [registered_fine_values_succ fee h par.η gain initial i,mul_left_comm]
      rw [advance]
      refine (history_recombined_source (rect i.succ) (src (i.val+1))).trans
        (step i _ ih ?_)
      intro zero
      change (d:ℝ)^3 * initial ≤ charge i.val
      rw [zero]
      exact le_rfl
  refine ⟨?_,?_,terminal.2.2 h hp small entered⟩
  · intro i
    exact ⟨path i,history_test_rectangle (rect i) (src i.val) (path i),
      history_section_rectangle (rect i) (src i.val) (path i)⟩
  · intro z U Z
    exact history_terminal_offset _ (src (ℓ+1)) (path (Fin.last (ℓ+1))) orders z d U Z

#print axioms history_fine_path

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
