import CriticalEmbedding.Convergence.PhysicalPrepaidGridStages

/-!
# Quadratic packet prices from the registered source inventory

The quadratic inverse pays g+2 on its outgoing velocity. It occurs
in the next source, where both orders of the U,V pairing are charged.
Use that actual source and its primary count to pay the spatial growth
and leave a fixed positive slack on both sides of the packet bill.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Convergence Installation Endpoint Correction.Phase1 Convergence.Smoothing
open GlobalEmbedding.Paper GlobalEmbedding.Offline Manifold IsManifold
open scoped BigOperators ContDiff Topology NNReal Classical
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {κ «ι» Idx S F M : Type*} {q : ℕ} [DecidableEq κ]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype Idx] [DecidableEq Idx] [Fintype «ι»] [T2Space M]

private theorem outgoing_order
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (N : Fin 3 → ℕ) (cost : NativeGridSeedCosts) (count : ℝ≥0)
    (word : Fin 2 → ForcingSeedRate) :
    (word 0).loss ≤ ((quarticSuccessiveSeedRates j N (fun _ => 1) cost.mask
      cost.primary cost.primaryCount (fun _ => ForcingSeedRate.fixed count) word
      cost.mean cost.chart).2 1).loss := by
  let z := ForcingSeedRate.fixed 0
  let first := foldedPhysicalSeedRate j (N 0) 1 (cost.mask 0) cost.primary z z 0
  change (word 0).loss ≤ max (cost.mean 0).loss
    ((0+2*cost.primaryCount.loss)+(0+(first.loss+(word 0).loss)))
  calc
    _ ≤ first.loss+(word 0).loss := le_add_of_nonneg_left bot_le
    _ ≤ 0+(first.loss+(word 0).loss) := le_add_of_nonneg_left bot_le
    _ ≤ (0+2*cost.primaryCount.loss)+(0+(first.loss+(word 0).loss)) :=
      le_add_of_nonneg_left bot_le
    _ ≤ _ := le_max_right _ _

private theorem stage_one_order
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (N : ℕ) (mask U V Z : ForcingSeedRate) :
    V.loss ≤ (foldedPhysicalSeedRate j N 1 mask U V Z 1).loss := by
  let paired := max (0+U.loss+V.loss) (0+V.loss+U.loss)
  change V.loss ≤ (0+mask.loss)+max paired paired
  rw [max_self]
  calc
    _ ≤ 0+U.loss+V.loss := le_add_of_nonneg_left bot_le
    _ ≤ paired := le_max_left _ _
    _ ≤ _ := le_add_of_nonneg_left bot_le

variable (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (β : Module.Basis Idx ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis : Module.Basis Idx ℝ F)
  (stage m : ℕ) (R : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts) (count : ℝ≥0)

/-- The factor g+1 is charged against the same g+2 that was bought
by the quadratic inverse. No extra choice of either small exponent. -/
theorem native_sampled_packet_reserve :
    let par := nativeGridFeedbackParameters (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
      j β basis stage m R cost count
    let g := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) 0
    ((g+1:ℕ):ℝ)*par.η + (cost.primaryCount.loss:ℝ)*(par.β+par.η) ≤ 1/160 := by
  intro par g
  let d := nativeGridFeedbackDepth n stage
  let book := prepaidGridBook (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis m d R cost count
  let slot := fun i : Fin 2 => (prepaidGridReturn (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
    j β basis (R i.castSucc) (quarticFeedbackBase m d i.castSucc) d (cost.det i.castSucc)).2
  have order : (slot 0).loss = ((g+2:ℕ):ℝ≥0) :=
    (prepaidGridReturn_spec (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
      j β basis (R 0) g d (cost.det 0)).2
  have second : ((g+2:ℕ):ℝ≥0) ≤ (book.2 1).loss := by
    rw [← order]
    exact outgoing_order j (quarticFeedbackSourceOrder m d) cost count slot
  have paired : (book.2 1).loss ≤ (book.1 1).loss := by
    have src : book.1 1 = foldedPhysicalSeedRate j (quarticFeedbackSourceOrder m d 1) 1
        (cost.mask 1) (book.2 0) (book.2 1) (book.2 2) 1 :=
      prepaidGridBook_stage (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis m d R cost count 1
    rw [src]
    exact stage_one_order _ _ _ _ _ _
  have coeff : ((g+2:ℕ):ℝ) ≤ ((book.1 1).loss:ℝ) := by exact_mod_cast second.trans paired
  have step : ((g+1:ℕ):ℝ) ≤ ((g+2:ℕ):ℝ) := by exact_mod_cast Nat.le_succ (g+1)
  have bound := mul_le_mul (step.trans coeff)
    (le_add_of_nonneg_left par.beta_pos.le : par.η ≤ par.β+par.η)
    par.eta_pos.le (book.1 1).loss.property
  let inventory := nativeGridParameterLoss (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
    j β basis stage m R cost count
  have fee := physicalSamplingParameters_fee n stage Finset.univ inventory
    (Finset.mem_univ (1:Fin 3))
  change (3*(cost.primaryCount.loss:ℝ)+((book.1 1).loss:ℝ))*(par.β+par.η) ≤ 1/160 at fee
  have nn := mul_nonneg cost.primaryCount.loss.property (add_nonneg par.beta_pos.le par.eta_pos.le)
  rw [add_mul,mul_assoc,add_comm] at fee
  exact (add_le_add bound (le_mul_of_one_le_left nn (by norm_num : (1:ℝ) ≤ 3))).trans fee

private theorem pay_both {h δ x η tally loss charge : ℝ} (g n : ℕ) (b : ℝ)
    (packet owner strain err : ℝ≥0)
    (hh : 0 < h) (small : h ≤ 1) (width : δ = h^x)
    (ep : 0 ≤ η) (bp : 0 ≤ b) (lp : 0 ≤ loss) (nn : 0 ≤ charge)
    (reserve : ((g+1:ℕ):ℝ)*η + tally ≤ 1/160)
    (terminal : charge*h^(-loss) ≤ h^((n:ℝ)*b+2)*(err:ℝ)) :
    let total := max (packet*owner) (strain*err)
    let growth := x/2+1/40-tally-1/80
    let decay := 2+1/8-((1:ℝ)+1)/2+tally+1/80
    (packet:ℝ)*((owner:ℝ)*h^(-((g+1:ℕ):ℝ)*η)*δ^(-3*(1:ℝ)/2)) ≤
      (total:ℝ)*h^(-growth-x) ∧
    (strain:ℝ)*charge ≤ (total:ℝ)*h^decay := by
  intro total growth decay
  have move : (packet:ℝ)*(owner:ℝ) ≤ (total:ℝ) :=
    NNReal.coe_le_coe.mpr (le_max_left (packet*owner) (strain*err))
  have error : (strain:ℝ)*(err:ℝ) ≤ (total:ℝ) :=
    NNReal.coe_le_coe.mpr (le_max_right (packet*owner) (strain*err))
  constructor
  · rw [width,← Real.rpow_mul hh.le,mul_assoc (owner:ℝ),← Real.rpow_add hh,← mul_assoc]
    refine mul_le_mul move (Real.rpow_le_rpow_of_exponent_ge hh small ?_)
      (Real.rpow_nonneg hh.le _) total.property
    dsimp only [growth]
    linarith only [reserve]
  · have discount : charge ≤ h^((n:ℝ)*b+2)*(err:ℝ) := by
      apply le_trans _ terminal
      refine le_mul_of_one_le_right nn ?_
      simpa only [Real.rpow_zero] using
        Real.rpow_le_rpow_of_exponent_ge hh small (neg_nonpos.mpr lp)
    have slack : decay ≤ (n:ℝ)*b+2 := by
      have pos := mul_nonneg (Nat.cast_nonneg (g+1)) ep
      have extra := mul_nonneg (Nat.cast_nonneg n) bp
      dsimp only [decay]
      linarith only [reserve,pos,extra]
    refine (mul_le_mul_of_nonneg_left discount strain.property).trans ?_
    rw [mul_comm _ (err:ℝ),← mul_assoc]
    exact mul_le_mul error (Real.rpow_le_rpow_of_exponent_ge hh small slack)
      (Real.rpow_nonneg hh.le _) total.property

/-- Price the quadratic pair and its residual with the same bound and
gap 1/80. Both transition prices, the owner and the error allowance
are fixed before h. Here x is exactly the registered site exponent. -/
theorem native_sampled_packet_price (packet owner strain err : ℝ≥0) :
    let par := nativeGridFeedbackParameters (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
      j β basis stage m R cost count
    let g := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) 0
    let tally := (cost.primaryCount.loss:ℝ)*(par.β+par.η)
    let total := max (packet*owner) (strain*err)
    ∀ (h x δ : ℝ), 0 < h → h ≤ 1 → x = blockExponent stage+2*par.β → δ = h^x →
    ∀ (loss charge : ℝ), 0 ≤ loss → 0 ≤ charge →
    charge*h^(-loss) ≤ h^((n:ℝ)*par.β+2)*(err:ℝ) →
    let d₀ := Real.sqrt (h^(blockExponent stage+2*par.β))
    let growth := x/2+1/40-tally-1/80
    let decay := 2+1/8-((1:ℝ)+1)/2+tally+1/80
    d₀^2 = δ ∧
    (packet:ℝ)*((owner:ℝ)*h^(-((g+1:ℕ):ℝ)*par.η)*
      (h^(blockExponent stage+2*par.β))^(-3*(1:ℝ)/2)) ≤ (total:ℝ)*h^(-growth-x) ∧
    (strain:ℝ)*charge ≤ (total:ℝ)*h^decay := by
  intro par g tally total h x δ hh small band width loss charge lp nn terminal d₀ growth decay
  have exactWidth : h^(blockExponent stage+2*par.β) = δ := by rw [← band,width]
  have reserve := native_sampled_packet_reserve (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
    j β basis stage m R cost count
  refine ⟨(Real.sq_sqrt (Real.rpow_nonneg hh.le _)).trans exactWidth,?_⟩
  rw [exactWidth]
  exact pay_both g n par.β packet owner strain err hh small width par.eta_pos.le
    par.beta_pos.le lp nn reserve terminal

#print axioms native_sampled_packet_reserve
#print axioms native_sampled_packet_price

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
