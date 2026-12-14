import CriticalEmbedding.Feedback.HistoryFinePath
import CriticalEmbedding.Feedback.HistoryHermiteDemand

/-! # The installed order and price of the genuine profile recursion

Use the very rectangles requested by the registered solve. The two
real projection bounds pay for the next complex source. The resulting
chain uses no condition relating a spatial moment count to the
angular exponent.
-/

noncomputable section
open Set Function Filter Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08 CriticalEmbedding.Feedback.PhysicalBand
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {n J r ℓ : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

def HistoryFineReading (rect : Finset (ℕ × ℕ)) (tests : Fin 2 → V)
    (F : SchwartzMap X (V →L[ℝ] ℂ)) (value : ℝ) : Prop :=
    let evaluate := fun j => ContinuousLinearMap.apply ℝ ℂ (tests j)
    let re := (ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.reCLM
    let im := (ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.imCLM
    0 ≤ value ∧
    (∀ j, (rect.sup (schwartzSeminormFamily ℂ X ℂ)) (SchwartzMap.postcompCLM (evaluate j) F) ≤
      ‖evaluate j‖ * value) ∧
    (rect.sup (schwartzSeminormFamily ℝ X (StrongDual ℝ V)))
      (SchwartzMap.postcompCLM re F) ≤ ‖re‖ * value ∧
    (rect.sup (schwartzSeminormFamily ℝ X (StrongDual ℝ V)))
      (SchwartzMap.postcompCLM im F) ≤ ‖im‖ * value
#print axioms HistoryFineReading

def HistoryFineRaw (rect : Finset (ℕ × ℕ)) (tests : Fin 2 → V)
    (F : SchwartzMap X (V →L[ℝ] ℂ)) (value : ℝ) : Prop :=
    let evaluate := fun j => ContinuousLinearMap.apply ℝ ℂ (tests j)
    let re := (ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.reCLM
    let im := (ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.imCLM
    (∀ j, (rect.sup (schwartzSeminormFamily ℂ X ℂ)) (SchwartzMap.postcompCLM (evaluate j) F) ≤ value) ∧
    (rect.sup (schwartzSeminormFamily ℝ X (StrongDual ℝ V)))
      (SchwartzMap.postcompCLM re F) ≤ value ∧
    (rect.sup (schwartzSeminormFamily ℝ X (StrongDual ℝ V)))
      (SchwartzMap.postcompCLM im F) ≤ value
#print axioms HistoryFineRaw

theorem history_hermite_path (ids : ℕ → ℕ → Finset (ℕ × ℕ))
    (par : PhysicalFeedbackParameters n r)
    (angle : par.η < blockExponent r/400000) {C : ℝ}
    (count : 4*C*(par.β+par.η) ≤ 1/160)
    (schedule : ℓ = 2*nativeGridFeedbackDepth n r+1)
    (row : Fin (ℓ+1) → ℝ) (nn : ∀ i, 0 ≤ row i)
    (initial : ℝ) (start : 0 ≤ initial) (old err : Pos) (J : ℕ) :
    let gain := 7*(blockExponent r/5120)
    let fee := fun i => 2*row i
    let Q := (∏ i, fee i)*initial
    let limit := min (old:ℝ) (((err:ℝ)/(1+|Q|))^2)
    let request := historyOnsiteRequest ids
    let moments := historyProfileMoments par
    let grade := fun p => historyProfileOrder request moments J (ℓ+1-p)
    let rect := fun i : Fin (ℓ+1+1) => historyProfileRectangle request (grade i.val)
    0 < limit ∧ limit ≤ old ∧
    ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ limit →
    let vals := registeredFineValues fee h par.η gain initial
    ∀ (d : Pos) (tests : Fin 2 → V) (src : ℕ → SchwartzMap X (V →L[ℝ] ℂ))
      (A B : ℕ → SchwartzMap X ℂ),
    let charge := fun p => (d:ℝ)^3*vals p
    src 0 = 0 → B 0 = 0 →
    ((rect 0).sup (schwartzSeminormFamily ℂ X ℂ)) (A 0) ≤ (d:ℝ)^3*initial →
    (∀ (i : Fin (ℓ+1)) (v : ℝ),
      HistoryFineReading (rect i.castSucc) tests (src i.val) v →
      (i.val = 0 → B i.val = 0 ∧
        ((rect i.castSucc).sup (schwartzSeminormFamily ℂ X ℂ)) (A i.val) ≤ v) →
      (rect i.succ).sup Prod.fst+moments ≤ grade i.val →
      (rect i.succ).sup Prod.snd ≤ grade i.val →
      HistoryFineRaw (rect i.succ) tests (src (i.val+1)) (row i*h^(-par.η)*h^gain*v)) →
    (∀ i : Fin (ℓ+1+1), HistoryFineReading (rect i) tests (src i.val) (charge i.val)) ∧
    (∀ (z : X) (U Z : Set X), ForcingJet J d U Z
      (fun x => src (ℓ+1) ((d:ℝ)⁻¹ • (x-z))) (charge (ℓ+1))) ∧
    vals (ℓ+1)*h^(-(4*C*(par.β+par.η))) ≤ h^(2:ℝ)*(err:ℝ) := by
  intro gain fee Q limit request moments grade rect
  have charges : ∀ i, 0 ≤ fee i := fun i => mul_nonneg (by norm_num) (nn i)
  have profile := history_profile_chain request moments J (ℓ+1)
  have order (j) (hj : j ≤ J) : (0,j) ∈ rect (Fin.last (ℓ+1)) :=
    profile.2.2.2.2.2 j hj
  obtain ⟨pos,le,run⟩ := history_fine_path (V:=V) par angle count schedule rect
    order fee charges initial start old err
  refine ⟨pos,le,?_⟩
  intro h hp small entered vals d tests src A B charge first zero seed step
  have input (i : Fin (ℓ+1+1)) (v : ℝ)
      (bound : ((rect i).sup (schwartzSeminormFamily ℝ X (V →L[ℝ] ℂ))) (src i.val) ≤ v) :
      HistoryFineReading (rect i) tests (src i.val) v :=
    ⟨(apply_nonneg _ _).trans bound,fun j =>
      history_test_rectangle _ _ bound (ContinuousLinearMap.apply ℝ ℂ (tests j)),
      history_section_rectangle _ _ bound ((ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.reCLM),
      history_section_rectangle _ _ bound ((ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.imCLM)⟩
  have paid := run h hp small entered d src first
  obtain ⟨rows,terminal,final⟩ := paid (by
    intro i v bound ground
    have initialAt (hi : i.val = 0) : B i.val = 0 ∧
        ((rect i.castSucc).sup (schwartzSeminormFamily ℂ X ℂ)) (A i.val) ≤ v := by
      have iz : i = 0 := Fin.ext hi
      have enough := ground hi
      subst i
      exact ⟨zero,seed.trans enough⟩
    have fit := profile.2.2.1 i.val i.isLt
    have both := step i v (input i.castSucc v bound) initialAt fit.1 fit.2
    apply (add_le_add both.2.1 both.2.2).trans_eq
    unfold fee
    ring)
  exact ⟨fun i => input i _ (rows i).1,terminal,final⟩

#print axioms history_hermite_path

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
