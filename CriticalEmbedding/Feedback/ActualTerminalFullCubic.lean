import CriticalEmbedding.Feedback.ActualTerminalFullRead
import CriticalEmbedding.Feedback.PurchasedCubicOrders

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Convergence
open scoped Classical BigOperators NNReal
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n k L : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {t : ℝ // 0 < t}

/-- The full odd solve starts with its actual input loss. The spatial
reserve is exposed in the exit inequality, so any additional losses are
subtracted before comparing with the cubic target. The estimates also
fund the inverse of each individual profile at its original order. -/
theorem RegisteredHermiteBudget.terminal_full_cubic
    {ids : ℕ → ℕ → Finset (ℕ × ℕ)} {J dim a material degree : ℕ}
    {par : PhysicalFeedbackParameters n k} {power : Pos}
    (paid : RegisteredHermiteBudget ids 7 J (2*nativeGridFeedbackDepth n k+1)
      par dim power a material degree)
    (grid : ℕ → ℕ → Finset (ℕ × ℕ)) (N m : ℕ) (initial loss : ℝ) (nn : 0 ≤ initial) :
    let depth := nativeGridFeedbackDepth n k
    let t := depth/2+1
    let g := quarticFeedbackBase m depth 1
    let gain := 7*(blockExponent k/5120)
    let rate := registeredTerminalFullExponent par loss
    let rect := registeredPrimaryRectangles grid N (g+3) (t+1)
    let last := Fin.last (t+1)
    let spectral := (↑((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => dim)
      (fun _ => power)) : ℝ)
    let charge := 4*spectral*(par.β+par.η)
    5/6+charge-loss < rate (t+1) ∧
    (loss ≤ charge+1/12 → 3/4 < rate (t+1)) ∧
    ∀ cost : Fin (t+1) → ℝ, (∀ i, 0 ≤ cost i) →
    let unit := registeredFineValues cost 1 par.η gain initial
    let A := 2*unit (t+1)
    0 ≤ A ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
    ∀ (tests : Fin 2 → V) (balance : Fin (t+1+1) → SchwartzMap X (V →L[ℝ] ℂ)),
      RegisteredFineReading (rect 0) tests (balance 0) (initial*h^(-loss)) →
      (∀ i : Fin (t+1), ∀ value : ℝ,
        RegisteredFineReading (rect i.castSucc) tests (balance i.castSucc) value →
        RegisteredFineReading (rect i.succ) tests (balance i.succ)
          (cost i*h^(-par.η)*h^gain*value)) →
      (∀ i : Fin (t+1), ∃ value : ℝ,
        RegisteredFineReading (rect i.castSucc) tests (balance i.castSucc) value ∧
        h^(-par.η)*value ≤ unit i.val*h^(-loss-par.η)) ∧
      ∀ (c : X) (u : Pos), ForcingJet g u univ univ
        (fun z => balance last ((u:ℝ)⁻¹ • (z-c))) (A*h^(rate (t+1))) := by
  intro depth t g gain rate rect last spectral charge
  have margin : 5/6 < registeredTerminalLateExponent par t - charge :=
    paid.purchased_cubic_margins.2.1
  have net : 0 ≤ -par.η+gain := by
    have θ : par.η ≤ physicalFeedbackMargin k/4 :=
      (le_add_of_nonneg_right (mul_nonneg
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg n)) par.beta_pos.le)).trans
          par.determinant_loss
    unfold physicalFeedbackMargin at θ
    unfold gain
    linarith only [θ,blockExponent_pos k]
  have enough : 5/6+charge-loss < rate (t+1) := by
    have longer : ((t-1:ℕ):ℝ)*gain ≤ ((t+1:ℕ):ℝ)*gain :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by
        unfold gain
        have := blockExponent_pos k
        positivity)
    unfold registeredTerminalLateExponent at margin
    unfold rate registeredTerminalFullExponent
    unfold gain at longer
    linarith only [margin,longer]
  refine ⟨enough,fun cap => by linarith only [enough,cap],?_⟩
  intro cost nc unit A
  have read := registered_terminal_full_read (V:=V) par cost nc grid N (g+3) g
    (Nat.le_add_right _ _) initial loss nn
  refine ⟨mul_nonneg (by norm_num) (read.1 last),?_⟩
  intro h hp small tests balance start step
  have path := read.2 h hp tests balance start step
  refine ⟨?_,path.2⟩
  intro i
  refine ⟨unit i.val*h^(rate i.val),path.1 i.castSucc,?_⟩
  rw [mul_left_comm,← Real.rpow_add hp]
  apply mul_le_mul_of_nonneg_left _ (read.1 i.castSucc)
  apply Real.rpow_le_rpow_of_exponent_ge hp small
  have gained := mul_nonneg net (Nat.cast_nonneg (α:=ℝ) i.val)
  unfold rate registeredTerminalFullExponent
  unfold gain at gained
  linarith only [gained]

#print axioms RegisteredHermiteBudget.terminal_full_cubic

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
