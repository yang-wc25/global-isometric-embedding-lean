import CriticalEmbedding.Convergence.PhysicalPrepaidGridStages
import CriticalEmbedding.Feedback.NativeHarmonicSampledTariff
import CriticalEmbedding.Feedback.NativeHarmonicSampledEnvelope

/-!
# Pay the sampled owner's extra normal row out of the primary rate

The first ordered Gram term already uses the very same primary
velocity twice. Its height loss therefore occurs twice in the
elected finite parameter inventory. Use that inventory at block
scale and remove the actual primary height from the head price.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Convergence Installation Endpoint Correction.Phase1 Convergence.Smoothing
open GlobalEmbedding.Paper GlobalEmbedding.Offline Manifold IsManifold
open scoped BigOperators ContDiff Topology NNReal Classical
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ}

section Book
variable {κ «ι» Idx S F M : Type*} {q : ℕ} [DecidableEq κ]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype Idx] [DecidableEq Idx] [Fintype «ι»] [T2Space M]

private theorem sampled_primary_loss
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)) (N : ℕ)
    (mask A B C : ForcingSeedRate) :
    A.loss+A.loss ≤ (foldedPhysicalSeedRate j N 1 mask A B C 0).loss := by
  change A.loss+A.loss ≤ (0+mask.loss)+max (0+A.loss+A.loss) (0+A.loss+A.loss)
  rw [max_self,zero_add,zero_add]
  exact le_add_of_nonneg_left bot_le

/-- Read the loss of the primary velocity itself. The separate loss
of the count of primary labels only enlarges the same inventory. -/
theorem native_sampled_primary_reserve
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (β : Module.Basis Idx ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis : Module.Basis Idx ℝ F)
    (stage m : ℕ) (R : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts) (count : ℝ≥0) :
    let par := nativeGridFeedbackParameters (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis
      stage m R cost count
    2*((cost.primary.loss:ℝ)*(par.β+par.η)) ≤ blockExponent stage/2 := by
  intro par
  let d := nativeGridFeedbackDepth n stage
  let book := prepaidGridBook (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis m d R cost count
  let inv := nativeGridParameterLoss (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis stage m R cost count
  let K := feedbackLossTotal Finset.univ inv
  have hn : 0 ≤ K := feedbackLossTotal_nonneg _ _
  have stage₀ : book.1 0 = foldedPhysicalSeedRate j (quarticFeedbackSourceOrder m d 0) 1
      (cost.mask 0) cost.primary (book.2 1) (book.2 2) 0 :=
    prepaidGridBook_stage (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis m d R cost count 0
  have fold : cost.primary.loss+cost.primary.loss ≤ (book.1 0).loss := by
    rw [stage₀]
    exact sampled_primary_loss _ _ _ _ _ _
  have before : (cost.primary.loss:ℝ)+(cost.primary.loss:ℝ) ≤ K := by
    apply le_trans _ (feedbackLossTotal_term Finset.univ inv (Finset.mem_univ (0 : Fin 3)))
    change _ ≤ 2*(cost.primaryCount.loss:ℝ)+((book.1 0).loss:ℝ)
    have first : (cost.primary.loss:ℝ)+(cost.primary.loss:ℝ) ≤ ((book.1 0).loss:ℝ) := by
      exact_mod_cast fold
    exact le_trans first
      (le_add_of_nonneg_left (mul_nonneg (by norm_num) cost.primaryCount.loss.property))
  have cap : K*(par.β+par.η) ≤ blockExponent stage/160 :=
    physicalSamplingParameters_stage_total_fee n stage K hn
  have price := (mul_le_mul_of_nonneg_right before (add_nonneg par.beta_pos.le par.eta_pos.le)).trans cap
  rw [← two_mul,mul_assoc] at price
  exact price.trans (by linarith only [blockExponent_pos stage])

end Book

/-- The mask, Gram reader and owner transition enter the first row
only. This is its value at unit height. -/
def nativeSampledRowPrice (J : ℕ) (mask reader velocity : ℝ) : ℝ :=
  (2:ℝ)^J*mask*(reader*((2:ℝ)^J*velocity*velocity))

private theorem sampled_row_height
    (J dim : ℕ) (mask reader chart B invoice : ℝ)
    (rate : ForcingSeedRate) (h δ τ : ℝ) (hp : 0 < h) :
    let cost := fun v => nativeSampledNormalPrice dim J B invoice (nativeSampledRowPrice J mask reader v)
    cost (chart*rate.value h δ τ 0) =
      cost (chart*(rate.coefficient:ℝ))*h^(-2*((rate.loss:ℝ)*τ)) := by
  intro cost
  let loss := (rate.loss:ℝ)*τ
  have one : rate.value h δ τ 0 = (rate.coefficient:ℝ)*h^(-loss) := by
    simp only [ForcingSeedRate.value,Nat.cast_zero,mul_zero,zero_div,Real.rpow_zero,mul_one,
      loss,neg_mul]
  have twice : h^(-2*((rate.loss:ℝ)*τ)) = h^(-loss)*h^(-loss) := by
    rw [← Real.rpow_add hp]
    unfold loss
    congr 1
    ring
  rw [one,twice]
  unfold cost nativeSampledNormalPrice nativeSampledRowPrice
  ring

variable {r : ℕ}

section Pay
variable {κ «ι» Idx S F M : Type*} {q : ℕ} [DecidableEq κ]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype Idx] [DecidableEq Idx] [Fintype «ι»] [T2Space M]

/-- Freeze the normal coefficient before the site enters. The mask
jet is stored on its own mesh. The receiver uses the same first
edge for both real and imaginary quadratures. -/
theorem native_sampled_row_payment
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (β : Module.Basis Idx ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis : Module.Basis Idx ℝ F)
    (stage m : ℕ) (R : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts) (count : ℝ≥0)
    (p : Fin (r+1+1) → ℕ) (price : Fin (r+1+1) → ℝ)
    (fee solve : ∀ i : Fin (r+1), Fin (r-i.val) → ℝ) (nn : ∀ i k, 0 ≤ fee i k)
    (dim : ℕ) (lift mask reader chart B invoice freq : ℝ) (hf : 0 ≤ freq) :
    let depth := nativeGridFeedbackDepth n stage
    let g := quarticFeedbackBase m depth 0
    let par := nativeGridFeedbackParameters (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis
      stage m R cost count
    let rate := cost.primary
    let gain := 7*(blockExponent stage/5120)
    let profile := nativeSampledProfilePrice par.η gain p price fee solve
    let J := g+2
    let normFee := nativeSampledNormalPrice dim (J+1) B invoice
    let fieldCost := nativeSampledRowPrice (J+1) mask reader
    let normal := normFee (fieldCost (chart*(rate.coefficient:ℝ)))
    let factor := 1+(2:ℝ)^J*(2*freq)
    let owner := factor*(|lift| * profile+|normal|)
    0 ≤ owner ∧
    ∀ h : ℝ, 0 < h → h ≤ 1 →
    let δ := h^(blockExponent stage+2*par.β)
    let d := Real.sqrt δ
    let power := fun j : ℕ => (j:ℝ)*gain-((j+1:ℕ):ℝ)*par.η
    let charge := fun j => (4:ℝ)^(p j)*(price j*h^((n:ℝ)*par.β+power j.val-par.η))
    let amount := fun i : Fin (r+1) => charge i.castSucc+
      (if i = Fin.last r then charge (Fin.last (r+1)) else 0)
    let vals := fun i => registeredFineValues (fee i) h par.η gain (amount i)
    let Edges := Σ i : Fin (r+1), Fin (r-i.val)
    ∀ first : Edges,
    let row := fun l : Edges =>
      if l = first then fieldCost (chart*rate.value h δ (par.β+par.η) 0) else 0
    let speed := fun l : Edges => lift*(solve l.1 l.2*h^(-par.η)*(vals l.1 l.2.val/d^3))+
      normFee (row l)/d^2
    factor*(∑ l, speed l) ≤ owner*h^(-((g+1:ℕ):ℝ)*par.η)*δ^(-3*(1:ℝ)/2) := by
  intro depth g par rate gain profile J normFee fieldCost normal factor owner
  have order : 2 ≤ g := by
    unfold g
    rw [(quarticFeedbackBase_values m depth).1]
    omega
  have reserve : 2*((rate.loss:ℝ)*(par.β+par.η)) ≤ blockExponent stage/2 :=
    native_sampled_primary_reserve (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis stage m R cost count
  have earlier := native_sampled_velocity_tariff par p price fee solve nn lift normal
    order reserve J hf
  refine ⟨earlier.1,?_⟩
  intro h hp small δ d power charge amount vals Edges first row speed
  have read (l : Edges) : normFee (row l) =
      if l = first then normal*h^(-2*((rate.loss:ℝ)*(par.β+par.η))) else 0 := by
    unfold row
    split
    · exact sampled_row_height (J+1) dim mask reader chart B invoice rate h δ (par.β+par.η) hp
    · simp only [normFee,nativeSampledNormalPrice,mul_zero,zero_mul]
  unfold speed
  simp only [read]
  exact earlier.2 h hp small first

end Pay

#print axioms native_sampled_primary_reserve
#print axioms nativeSampledRowPrice
#print axioms native_sampled_row_payment

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
