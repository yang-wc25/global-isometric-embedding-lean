import CriticalEmbedding.Convergence.PhysicalPrepaidGridStages

/-! The positive cubic source uses the actual degree-one incoming rate.
Its wavelength factor costs three halves of the elected exponent. Two
copies of the primary count remain available to pay the profile. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Manifold IsManifold Convergence GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff NNReal

variable {n k : ℕ}

/-- In absolute powers the degree-one seed costs the inverse wavelength
to the power 3/2, in addition to the two early bands' three inverse losses. -/
def registeredTerminalCubicLoss (par : PhysicalFeedbackParameters n k)
    (rate : ForcingSeedRate) : ℝ :=
  (rate.loss:ℝ)*(par.β+par.η) + 3*(blockExponent k+2*par.β)/2 + 3*par.η

theorem registered_terminal_cubic_rate (par : PhysicalFeedbackParameters n k)
    (rate : ForcingSeedRate) (count : ℝ≥0) (dimension : 2 ≤ n)
    (enough : 2*(n:ℝ) ≤ (count:ℝ)) :
    let τ := par.β+par.η
    let x := blockExponent k+2*par.β
    let loss := registeredTerminalCubicLoss par rate
    let incoming := rate.positiveRate
    let growth := (2:ℝ≥0)*count
    ∀ h : ℝ, 0 < h → h ≤ 1 →
    let δ := h^x
    let seed := incoming.value h δ τ 1 * h^(-(growth:ℝ)*τ)
    let c := (incoming.coefficient:ℝ)
    rate.value h δ τ 1 * h^(-par.η+ -(2*par.η)) ≤ c*h^(-loss) ∧
    c*h^(-loss-par.η) ≤ seed ∧
    ∀ μ : ℝ, rate.value h δ τ 1 * h^μ ≤ c*h^(μ-loss+3*par.η) := by
  intro τ x loss incoming growth h hp small δ seed c
  have pn : 0 ≤ c := incoming.coefficient.property
  have dp : 0 < δ := Real.rpow_pos_of_pos hp _
  have up := (rate.positiveRate_spec hp dp (τ:=τ) 1).2
  change rate.value h δ τ 1 ≤ incoming.value h δ τ 1 at up
  have price : incoming.value h δ τ 1 = c * h^(-loss+3*par.η) := by
    change c*h^(-(rate.loss:ℝ)*τ)*(h^x)^(-3*((1:ℕ):ℝ)/2) = _
    rw [← Real.rpow_mul hp.le,mul_assoc,← Real.rpow_add hp]
    have eq : -(rate.loss:ℝ)*τ + x*(-3*((1:ℕ):ℝ)/2) = -loss+3*par.η := by
      unfold loss registeredTerminalCubicLoss x τ
      push_cast
      ring
    rw [eq]
  have single (μ : ℝ) : rate.value h δ τ 1 * h^μ ≤ c*h^(μ-loss+3*par.η) := by
    apply (mul_le_mul_of_nonneg_right up (Real.rpow_nonneg hp.le μ)).trans
    rw [price,mul_assoc,← Real.rpow_add hp]
    exact le_of_eq (congrArg (fun a : ℝ => c*h^a) (by ring))
  refine ⟨?_,?_,single⟩
  · have got := single (-par.η+ -(2*par.η))
    rwa [show -par.η+ -(2*par.η)-loss+3*par.η = -loss by ring] at got
  have dn : (2:ℝ) ≤ n := by exact_mod_cast dimension
  have four : (4:ℝ) ≤ (growth:ℝ) := by
    simp only [growth,NNReal.coe_mul,NNReal.coe_ofNat]
    linarith only [dn,enough]
  have cap : 4*par.η ≤ (growth:ℝ)*τ :=
    mul_le_mul four (le_add_of_nonneg_left par.beta_pos.le)
      par.eta_pos.le growth.property
  unfold seed
  rw [price,mul_assoc,← Real.rpow_add hp]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hp small (by linarith only [cap])) pn

#print axioms registeredTerminalCubicLoss
#print axioms registered_terminal_cubic_rate

variable {κ L S F M J : Type*} [DecidableEq κ] [Fintype L] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [T2Space M]
local notation "X" => CriticalEmbedding.E n

/-- The rate is on the prepaid cubic row. The sampling parameters and
the incoming rate are computed from the very same inventory. -/
theorem registered_terminal_cubic_loss {q : ℕ}
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F) (r m : ℕ) (rates : Fin 3 → MixedInverseRates)
    (Q : NativeGridSeedCosts) (count : ℝ≥0) :
    let P := nativeGridFeedbackParameters (κ:=κ) («ι»:=L) (q:=q) (M:=M)
      j β basis r m rates Q count
    let book := prepaidGridBook (κ:=κ) («ι»:=L) (q:=q) (M:=M)
      j β basis m (nativeGridFeedbackDepth n r) rates Q count
    registeredTerminalCubicLoss P (book.1 1) ≤ 1/40 := by
  intro P book
  let inventory := nativeGridParameterLoss (κ:=κ) («ι»:=L) (q:=q) (M:=M)
    j β basis r m rates Q count
  have row := physicalSamplingParameters_fee n r Finset.univ inventory (Finset.mem_univ (1:Fin 3))
  let a := ((((1:Fin 3).val+2:ℕ):ℝ))
  have an : 0 ≤ a := Nat.cast_nonneg _
  change (a*(Q.primaryCount.loss:ℝ)+((book.1 1).loss:ℝ))*(P.β+P.η) ≤ 1/160 at row
  have paid : ((book.1 1).loss:ℝ)*(P.β+P.η) ≤ 1/160 :=
    (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (mul_nonneg an Q.primaryCount.loss.property))
      (add_nonneg P.beta_pos.le P.eta_pos.le)).trans row
  have angular : P.η ≤ physicalFeedbackMargin r/4 :=
    (le_add_of_nonneg_right (mul_nonneg
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg n)) P.beta_pos.le)).trans
        P.determinant_loss
  unfold physicalFeedbackMargin at angular
  unfold registeredTerminalCubicLoss
  linarith only [paid,angular,P.fine_width,blockExponent_le r]

#print axioms registered_terminal_cubic_loss

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
