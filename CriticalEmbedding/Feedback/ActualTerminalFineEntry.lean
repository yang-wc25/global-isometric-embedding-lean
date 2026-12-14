import CriticalEmbedding.Feedback.ActualTerminalExit
import CriticalEmbedding.Feedback.ActualTerminalDrive
import CriticalEmbedding.Feedback.ActualTerminalLatePower

/-! A single positive choice for the terminal part of the fine entry.
It depends on the early tables, the atlas and the original exponents.
It is defined even at a quote for which the flight is disabled. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Endpoint Installation SignedPencils.P04
open scoped Classical BigOperators NNReal
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n stage depth : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Stress₀" => StressCoordinateModel n
local notation "Pos" => {s : ℝ // 0 < s}

/-- Both atlas pullbacks, the paid spectral count, and the two original
projection thresholds are included before a site or mesh is supplied. -/
def registeredTerminalFineEntry (par : PhysicalFeedbackParameters n stage)
    (j : Stress₀ ≃ₗ[ℝ] SymmetricSquare X) (J : ℕ)
    (cost feed : Fin (depth+1) → ℝ) (A A₀ B I D₀ T N spectral coeff : ℝ) : Pos :=
  let factor := 4*((n:ℝ)+1)*(1+A*(A*2+2))
  let H := 1+(4*A₀+2*A*factor)*((n:ℝ)+1)+2*Real.sqrt (n:ℝ)
  let C := registeredActualProjectionPrice n (J+1) B I
  let test := registeredTerminalTestPrice n Stress₀ J C
  let price := registeredTerminalStrainPrice J D₀ test
  let reader := forcingTransitionPrice T J*registeredTerminalReaderPrice j price
  let first := 2*registeredTerminalDrive cost feed (depth+1)
  let γ := registeredTerminalLateExponent par depth
  let loss := 4*spectral*(par.β+par.η)
  let harmonic := registeredTerminalEntry J T reader 1 0 first coeff γ γ (5/4)
  let counted := registeredTerminalEntry J T reader N loss first coeff γ γ (9/8)
  let clock := fixedSourceThreshold (1*1*(128/33)) (blockExponent stage/640-par.β) (1/2)
  let mobile := fixedSourceThreshold (C * |H| * (128/33)) (blockExponent stage/640-par.β) (1/2)
  ⟨min (min mobile clock) (min (harmonic:ℝ) (counted:ℝ)),by
    have cn : 0 ≤ C := registered_actual_projection_price_nonneg n (J+1) B I
    have cm : 0 < mobile := by
      unfold mobile fixedSourceThreshold
      exact lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
    have cc : 0 < clock := (registered_terminal_radius par (H:=1) (C:=1) le_rfl zero_le_one).1
    exact lt_min (lt_min cm cc) (lt_min harmonic.property counted.property)⟩

/-- The paid schedule itself supplies both strict margins. This
conclusion uses the same total as the delayed strain, including the
factor two on the scalar balance and the full charge of both tails. -/
theorem RegisteredHermiteBudget.terminal_fine_entry
    {ids : ℕ → ℕ → Finset (ℕ × ℕ)} {G dim a material degree : ℕ}
    {par : PhysicalFeedbackParameters n stage} {power : Pos}
    (paid : RegisteredHermiteBudget ids 7 G depth par dim power a material degree)
    (schedule : depth = 2*nativeGridFeedbackDepth n stage+1)
    (j : Stress₀ ≃ₗ[ℝ] SymmetricSquare X) (J : ℕ)
    (cost feed : Fin (depth+1) → ℝ) (A A₀ B I D₀ T N coeff : ℝ)
    (atlas : 1 ≤ A) (localAtlas : 1 ≤ A₀) (dn : 0 ≤ D₀) (tn : 0 ≤ T) :
    let spectral := (↑((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => dim)
      (fun _ => power)) : ℝ)
    let entry := registeredTerminalFineEntry par j J cost feed A A₀ B I D₀ T N spectral coeff
    let factor := 4*((n:ℝ)+1)*(1+A*(A*2+2))
    let H := 1+(4*A₀+2*A*factor)*((n:ℝ)+1)+2*Real.sqrt (n:ℝ)
    let C := registeredActualProjectionPrice n (J+1) B I
    let test := registeredTerminalTestPrice n Stress₀ J C
    let price := registeredTerminalStrainPrice J D₀ test
    let reader := forcingTransitionPrice T J*registeredTerminalReaderPrice j price
    let first := 2*registeredTerminalDrive cost feed (depth+1)
    let γ := registeredTerminalLateExponent par depth
    let loss := 4*spectral*(par.β+par.η)
    let harmonic := registeredTerminalEntry J T reader 1 0 first coeff γ γ (5/4)
    let clock := fixedSourceThreshold (1*1*(128/33)) (blockExponent stage/640-par.β) (1/2)
    let mobile := fixedSourceThreshold (C*H*(128/33)) (blockExponent stage/640-par.β) (1/2)
    0 ≤ price ∧ 5/4 < min γ γ ∧ 0 < min γ γ-loss-9/8 ∧
    ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ (entry:ℝ) →
      h ≤ min mobile clock ∧ h ≤ (harmonic:ℝ) ∧
      ∀ x e : ℝ, x ≤ e →
      let d := Real.sqrt (h^x)
      let δ := h^e
      let E := first*h^γ+coeff*h^γ
      0 ≤ E → ∀ k ≤ J, ∀ count : ℕ, (count:ℝ) ≤ N*h^(-loss) →
        let fee := packetTransportPrice T k * (max 1 ((δ/d^2)^k) * (reader*E))
        (count:ℝ)*fee ≤ h^(9/8:ℝ) ∧
        (Real.sqrt h)^2*((count:ℝ)*fee) ≤ h^(2+1/8:ℝ) := by
  intro spectral entry factor H C test price reader first γ loss harmonic clock mobile
  have an : 0 ≤ A := zero_le_one.trans atlas
  have ln : 0 ≤ A₀ := zero_le_one.trans localAtlas
  have hn : 0 ≤ H := by unfold H factor; positivity
  have testPaid : 0 ≤ test := registered_terminal_test_price_nonneg J
    (registered_actual_projection_price_nonneg n (J+1) B I)
  have pn : 0 ≤ price := by unfold price registeredTerminalStrainPrice; positivity
  have gap := paid.terminal_late_gap schedule
  have rates := registered_terminal_charged_packet J j price T N loss first coeff γ pn tn gap.1 gap.2
  refine ⟨pn,rates.2.1,rates.2.2.1,?_⟩
  intro h hp small entered
  let counted := registeredTerminalEntry J T reader N loss first coeff γ γ (9/8)
  change h ≤ min
    (min (fixedSourceThreshold (C * |H| * (128/33)) (blockExponent stage/640-par.β) (1/2)) clock)
    (min (harmonic:ℝ) (counted:ℝ)) at entered
  rw [abs_of_nonneg hn] at entered
  obtain ⟨geometry,packets⟩ := le_min_iff.mp entered
  refine ⟨geometry,packets.trans (min_le_left _ _),?_⟩
  intro x e width d δ E en
  exact (rates.2.2.2 h hp small packets x e width en).2

#print axioms registeredTerminalFineEntry
#print axioms RegisteredHermiteBudget.terminal_fine_entry

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
