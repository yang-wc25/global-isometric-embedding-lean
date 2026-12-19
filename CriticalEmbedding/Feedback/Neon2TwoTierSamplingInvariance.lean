import CriticalEmbedding.Feedback.Neon2TwoTierUnifiedBudget

/-!
# Stage-A Non-Circular Invariance of `twoTierSampling` (`Neon2TwoTierSamplingInvariance`)

Ultra-lightweight leaf module (ZERO `Coefficients/` imports) proving that the unified two-tier
sampling parameters `twoTierSampling j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P`
depend **exclusively** on `(n, r, m₀)` and the four loss slots
`(cost₁.primary.loss, cost₁.primaryCount.loss, (cost₁.mean 0).loss, (cost₁.mean 1).loss)` — with
**ZERO dependence** on `rawRates`, `extra₀`, `extra₁`, `C_P`, or any coefficient/determinant field
of `cost₁`!

This completely eliminates Stage-A/Stage-B circularity in `Neon2UnconditionalMain.lean`:
`parAt r` is computed deterministically at Stage A from `(n, r, m₀ r, L_cnt r)` alone, and equals
`twoTierSampling` for the actual Stage-B `(rawRates, twoTierBaseCost, extra₀, extra₁, C_P)` by an
exact equality!
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 800000

open Set Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal

namespace CriticalEmbedding.Feedback.Neon2TwoTierSamplingInvariance

open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.RegisteredGridSpectrum
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Feedback.Neon2TwoTierUnifiedBudget

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-- Trivial Stage-A dummy inverse rates (used solely to evaluate loss-only `twoTierSampling` at Stage A). -/
def stageADummyInverseRates : MixedInverseRates where
  phase := 1
  phaseJet := 1
  shapeJet := 1
  kernel := 1
  rightInverse := 1
  frame := 1
  strength := 1
  immersion := ⟨1, one_pos⟩
  position := 1

/-- Trivial Stage-A seed cost with exact loss slots `(primary = 0, primaryCount = L_cnt, mean = 0)`. -/
def stageATwoTierSeedCost (L_cnt : ℝ≥0) : NativeGridSeedCosts where
  mask := fun _ ↦ ⟨1, 0⟩
  primary := ⟨1, 0⟩
  primaryCount := ⟨1, L_cnt⟩
  mean := fun _ ↦ ⟨1, 0⟩
  chart := fun _ ↦ 1
  determinant := fun _ ↦ ⟨1, one_pos⟩
  meanMovement := fun _ ↦ 1
  meanError := fun _ ↦ 1

section SamplingInvariance

variable {«ι» M : Type*} {S : Type} {n q : ℕ}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]
  (j : S ≃ₗ[ℝ] SymmetricSquare (E n))
  (β : Module.Basis (Fin n) ℝ (StrongDual ℝ (E n)))
  (basis : Module.Basis (Fin n) ℝ (E n))
  (atlas : BufferedScalarAtlas «ι» n M) (win : MixedPriceGeometry atlas)
  (r m₀ : ℕ)

local notation "depthₛ" => nativeGridFeedbackDepth n r
local notation "cutsₛ" => nativeGridCountRate «ι» n

/-- Closed-form `ℝ≥0` slot-1/2 book loss formula depending ONLY on `(n, r, m₀)` and the four
`ℝ≥0` loss inputs `(p, C, m₀L, m₁L)`. -/
private def closedBookLosses (p C m₀L m₁L : ℝ≥0) : ℝ≥0 × ℝ≥0 × ℝ≥0 × ℝ≥0 × ℝ≥0 × ℝ≥0 :=
  let g₀ : ℝ≥0 := ((quarticFeedbackBase m₀ depthₛ 0 + 2 : ℕ) : ℝ≥0)
  let g₁ : ℝ≥0 := ((quarticFeedbackBase m₀ depthₛ 1 + 2 : ℕ) : ℝ≥0)
  let s10 := p + p
  let s21 := max m₀L (2 * C + (s10 + g₀))
  let s11 := p + s21
  let s22 := max m₁L (3 * C + (s11 + g₁))
  let s12 := max (p + s22) (s21 + s21)
  (p, s10, s21, s11, s22, s12)

omit [CompactSpace M] in
private lemma prepaid_book_losses_eq_closed (rawRates : Fin 3 → MixedInverseRates) (K : NativeGridSeedCosts) :
    let ratesₛ := fun t : Fin 3 ↦ (rawRates t).buffered
    let pricesₛ := K.physicalAtlasPrices atlas win.window win.closed win.inside r m₀
    let bk := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ ratesₛ pricesₛ cutsₛ
    let c := closedBookLosses (n := n) r m₀ K.primary.loss K.primaryCount.loss (K.mean 0).loss (K.mean 1).loss
    (bk.2 0).loss = c.1 ∧
    (bk.1 0).loss = c.2.1 ∧
    (bk.2 1).loss = c.2.2.1 ∧
    (bk.1 1).loss = c.2.2.2.1 ∧
    (bk.2 2).loss = c.2.2.2.2.1 ∧
    (bk.1 2).loss = c.2.2.2.2.2 := by
  intro ratesₛ pricesₛ bk c
  have hw0 : (prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M)
      j β basis (rawRates (Fin.castSucc 0)).buffered (quarticFeedbackBase m₀ depthₛ (Fin.castSucc 0)) depthₛ
      (pricesₛ.det (Fin.castSucc 0))).2.loss = ((quarticFeedbackBase m₀ depthₛ 0 + 2 : ℕ) : ℝ≥0) :=
    (prepaidGridReturn_spec (κ := Reg) («ι» := «ι») (q := q) (M := M)
      j β basis (rawRates (Fin.castSucc 0)).buffered (quarticFeedbackBase m₀ depthₛ (Fin.castSucc 0)) depthₛ
      (pricesₛ.det (Fin.castSucc 0))).2
  have hw1 : (prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M)
      j β basis (rawRates (Fin.castSucc 1)).buffered (quarticFeedbackBase m₀ depthₛ (Fin.castSucc 1)) depthₛ
      (pricesₛ.det (Fin.castSucc 1))).2.loss = ((quarticFeedbackBase m₀ depthₛ 1 + 2 : ℕ) : ℝ≥0) :=
    (prepaidGridReturn_spec (κ := Reg) («ι» := «ι») (q := q) (M := M)
      j β basis (rawRates (Fin.castSucc 1)).buffered (quarticFeedbackBase m₀ depthₛ (Fin.castSucc 1)) depthₛ
      (pricesₛ.det (Fin.castSucc 1))).2
  have h20 : (bk.2 0).loss = c.1 := rfl
  have h10 : (bk.1 0).loss = c.2.1 := by
    change (0 + 0) + max (0 + K.primary.loss + K.primary.loss) (0 + K.primary.loss + K.primary.loss) =
      K.primary.loss + K.primary.loss
    simp
  have h21 : (bk.2 1).loss = c.2.2.1 := by
    change max (K.mean 0).loss ((0 + ((2 : ℕ) : ℝ≥0) * K.primaryCount.loss) + (0 + ((bk.1 0).loss + _))) = _
    dsimp only [c, closedBookLosses]
    rw [h10, hw0]
    simp [closedBookLosses]
  have h11 : (bk.1 1).loss = c.2.2.2.1 := by
    change (0 + 0) + max (max (0 + K.primary.loss + (bk.2 1).loss) (0 + (bk.2 1).loss + K.primary.loss))
      (max (0 + K.primary.loss + (bk.2 1).loss) (0 + (bk.2 1).loss + K.primary.loss)) = _
    dsimp only [c, closedBookLosses]
    rw [h21]
    simp [closedBookLosses, add_comm _ K.primary.loss]
  have h22 : (bk.2 2).loss = c.2.2.2.2.1 := by
    change max (K.mean 1).loss ((0 + ((3 : ℕ) : ℝ≥0) * K.primaryCount.loss) + (0 + ((bk.1 1).loss + _))) = _
    dsimp only [c, closedBookLosses]
    rw [h11, hw1]
    simp [closedBookLosses]
  have h12 : (bk.1 2).loss = c.2.2.2.2.2 := by
    change (0 + 0) + max
      (max (max (0 + K.primary.loss + (bk.2 2).loss) (0 + (bk.2 2).loss + K.primary.loss))
        (0 + (bk.2 1).loss + (bk.2 1).loss))
      (max (max (0 + K.primary.loss + (bk.2 2).loss) (0 + (bk.2 2).loss + K.primary.loss))
        (0 + (bk.2 1).loss + (bk.2 1).loss)) = _
    dsimp only [c, closedBookLosses]
    rw [h22, h21]
    simp [closedBookLosses, add_comm _ K.primary.loss]
  exact ⟨h20, h10, h21, h11, h22, h12⟩

omit [CompactSpace M] in
private lemma feedbackLossTotal_eq_bookTotalLossNN
    (rawRates : Fin 3 → MixedInverseRates) (K : NativeGridSeedCosts) :
    let ratesₛ := fun t : Fin 3 ↦ (rawRates t).buffered
    let pricesₛ := K.physicalAtlasPrices atlas win.window win.closed win.inside r m₀
    feedbackLossTotal Finset.univ
      (nativeGridParameterLoss (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis r m₀ ratesₛ pricesₛ cutsₛ) =
    (bookTotalLossNN (q := q) j β basis atlas win r m₀ rawRates K : ℝ) := by
  intro ratesₛ pricesₛ
  unfold feedbackLossTotal nativeGridParameterLoss bookTotalLossNN
  rw [Fin.sum_univ_three]
  have h0 : 0 ≤ ((((0 : Fin 3).val + 2 : ℕ) : ℝ) * (pricesₛ.primaryCount.loss : ℝ) +
      (((prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ ratesₛ pricesₛ cutsₛ).1 0).loss : ℝ)) := by
    positivity
  have h1 : 0 ≤ ((((1 : Fin 3).val + 2 : ℕ) : ℝ) * (pricesₛ.primaryCount.loss : ℝ) +
      (((prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ ratesₛ pricesₛ cutsₛ).1 1).loss : ℝ)) := by
    positivity
  have h2 : 0 ≤ ((((2 : Fin 3).val + 2 : ℕ) : ℝ) * (pricesₛ.primaryCount.loss : ℝ) +
      (((prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ ratesₛ pricesₛ cutsₛ).1 2).loss : ℝ)) := by
    positivity
  rw [max_eq_right h0, max_eq_right h1, max_eq_right h2]
  change (2 * (K.primaryCount.loss : ℝ) + _) + (3 * (K.primaryCount.loss : ℝ) + _) +
    (4 * (K.primaryCount.loss : ℝ) + _) = _
  push_cast
  ring

omit [CompactSpace M] in
/-- **Full Loss-Only Invariance of `twoTierSampling`**:
Any two `(rawRates₁, cost₁, extra₀₁, extra₁₁, C_P₁)` and `(rawRates₂, cost₂, extra₀₂, extra₁₂, C_P₂)`
sharing the same four base loss numbers `(primary.loss, primaryCount.loss, (mean 0).loss, (mean 1).loss)`
yield the **EXACT SAME** `twoTierSampling : PhysicalFeedbackParameters n r`! -/
theorem twoTierSampling_eq_of_loss_eq
    (rawRates₁ rawRates₂ : Fin 3 → MixedInverseRates)
    (cost₁ cost₂ : NativeGridSeedCosts)
    (extra₀₁ extra₁₁ C_P₁ extra₀₂ extra₁₂ C_P₂ : ℝ≥0)
    (hp : cost₁.primary.loss = cost₂.primary.loss)
    (hc : cost₁.primaryCount.loss = cost₂.primaryCount.loss)
    (hm0 : (cost₁.mean 0).loss = (cost₂.mean 0).loss)
    (hm1 : (cost₁.mean 1).loss = (cost₂.mean 1).loss) :
    twoTierSampling (q := q) j β basis atlas win r m₀ rawRates₁ cost₁ extra₀₁ extra₁₁ C_P₁ =
    twoTierSampling (q := q) j β basis atlas win r m₀ rawRates₂ cost₂ extra₀₂ extra₁₂ C_P₂ := by
  let K₂₁ := twoTierCost₂ (q := q) j β basis atlas win r m₀ rawRates₁ cost₁ extra₀₁ extra₁₁ C_P₁
  let K₂₂ := twoTierCost₂ (q := q) j β basis atlas win r m₀ rawRates₂ cost₂ extra₀₂ extra₁₂ C_P₂
  have hmid₁_loss : (historyFineReturnBook cost₁ 0 extra₀₁).primary.loss = cost₁.primary.loss ∧
      (historyFineReturnBook cost₁ 0 extra₀₁).primaryCount.loss = cost₁.primaryCount.loss ∧
      ((historyFineReturnBook cost₁ 0 extra₀₁).mean 0).loss = (cost₁.mean 0).loss ∧
      ((historyFineReturnBook cost₁ 0 extra₀₁).mean 1).loss = (cost₁.mean 1).loss := by
    refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp [historyFineReturnBook]
  have hmid₂_loss : (historyFineReturnBook cost₂ 0 extra₀₂).primary.loss = cost₂.primary.loss ∧
      (historyFineReturnBook cost₂ 0 extra₀₂).primaryCount.loss = cost₂.primaryCount.loss ∧
      ((historyFineReturnBook cost₂ 0 extra₀₂).mean 0).loss = (cost₂.mean 0).loss ∧
      ((historyFineReturnBook cost₂ 0 extra₀₂).mean 1).loss = (cost₂.mean 1).loss := by
    refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp [historyFineReturnBook]
  have hlast₁_loss : (historyFineReturnBook (historyFineReturnBook cost₁ 0 extra₀₁) 1 extra₁₁).primary.loss = cost₁.primary.loss ∧
      (historyFineReturnBook (historyFineReturnBook cost₁ 0 extra₀₁) 1 extra₁₁).primaryCount.loss = cost₁.primaryCount.loss ∧
      ((historyFineReturnBook (historyFineReturnBook cost₁ 0 extra₀₁) 1 extra₁₁).mean 0).loss = (cost₁.mean 0).loss ∧
      ((historyFineReturnBook (historyFineReturnBook cost₁ 0 extra₀₁) 1 extra₁₁).mean 1).loss = (cost₁.mean 1).loss := by
    refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp [historyFineReturnBook]
  have hlast₂_loss : (historyFineReturnBook (historyFineReturnBook cost₂ 0 extra₀₂) 1 extra₁₂).primary.loss = cost₂.primary.loss ∧
      (historyFineReturnBook (historyFineReturnBook cost₂ 0 extra₀₂) 1 extra₁₂).primaryCount.loss = cost₂.primaryCount.loss ∧
      ((historyFineReturnBook (historyFineReturnBook cost₂ 0 extra₀₂) 1 extra₁₂).mean 0).loss = (cost₂.mean 0).loss ∧
      ((historyFineReturnBook (historyFineReturnBook cost₂ 0 extra₀₂) 1 extra₁₂).mean 1).loss = (cost₂.mean 1).loss := by
    refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp [historyFineReturnBook]
  have hK₂_p : K₂₁.primary.loss = K₂₂.primary.loss := hp
  have hK₂_c : K₂₁.primaryCount.loss = K₂₂.primaryCount.loss := hc
  have hK₂_m0 : (K₂₁.mean 0).loss = (K₂₂.mean 0).loss := by
    have hb₁ := prepaid_book_losses_eq_closed (q := q) j β basis atlas win r m₀ rawRates₁ cost₁
    have hb₂ := prepaid_book_losses_eq_closed (q := q) j β basis atlas win r m₀ rawRates₂ cost₂
    have hm₁ := prepaid_book_losses_eq_closed (q := q) j β basis atlas win r m₀ rawRates₁ (historyFineReturnBook cost₁ 0 extra₀₁)
    have hm₂ := prepaid_book_losses_eq_closed (q := q) j β basis atlas win r m₀ rawRates₂ (historyFineReturnBook cost₂ 0 extra₀₂)
    change max _ (cost₁.primary.loss + (_ / 2 + 1)) = max _ (cost₂.primary.loss + (_ / 2 + 1))
    rw [hm₁.2.2.1, hm₂.2.2.1, hb₁.2.2.2.2.2, hb₂.2.2.2.2.2,
      hmid₁_loss.1, hmid₁_loss.2.1, hmid₁_loss.2.2.1, hmid₁_loss.2.2.2,
      hmid₂_loss.1, hmid₂_loss.2.1, hmid₂_loss.2.2.1, hmid₂_loss.2.2.2, hp, hc, hm0, hm1]
  have hK₂_m1 : (K₂₁.mean 1).loss = (K₂₂.mean 1).loss := by
    have hl₁ := prepaid_book_losses_eq_closed (q := q) j β basis atlas win r m₀ rawRates₁
      (historyFineReturnBook (historyFineReturnBook cost₁ 0 extra₀₁) 1 extra₁₁)
    have hl₂ := prepaid_book_losses_eq_closed (q := q) j β basis atlas win r m₀ rawRates₂
      (historyFineReturnBook (historyFineReturnBook cost₂ 0 extra₀₂) 1 extra₁₂)
    change max _ (cost₁.mean 1).loss = max _ (cost₂.mean 1).loss
    rw [hl₁.2.2.2.2.1, hl₂.2.2.2.2.1,
      hlast₁_loss.1, hlast₁_loss.2.1, hlast₁_loss.2.2.1, hlast₁_loss.2.2.2,
      hlast₂_loss.1, hlast₂_loss.2.1, hlast₂_loss.2.2.1, hlast₂_loss.2.2.2, hp, hc, hm0, hm1]
  have htotEq :
      bookTotalLossNN (q := q) j β basis atlas win r m₀ rawRates₁ K₂₁ =
      bookTotalLossNN (q := q) j β basis atlas win r m₀ rawRates₂ K₂₂ := by
    have ha := prepaid_book_losses_eq_closed (q := q) j β basis atlas win r m₀ rawRates₁ K₂₁
    have hb := prepaid_book_losses_eq_closed (q := q) j β basis atlas win r m₀ rawRates₂ K₂₂
    unfold bookTotalLossNN
    dsimp only
    rw [ha.2.1, ha.2.2.2.1, ha.2.2.2.2.2, hb.2.1, hb.2.2.2.1, hb.2.2.2.2.2,
      hK₂_p, hK₂_c, hK₂_m0, hK₂_m1]
  have hR :
      feedbackLossTotal Finset.univ (nativeGridParameterLoss (κ := Reg) («ι» := «ι») (q := q) (M := M)
        j β basis r m₀ (fun t ↦ (rawRates₁ t).buffered)
        (K₂₁.physicalAtlasPrices atlas win.window win.closed win.inside r m₀) cutsₛ) =
      feedbackLossTotal Finset.univ (nativeGridParameterLoss (κ := Reg) («ι» := «ι») (q := q) (M := M)
        j β basis r m₀ (fun t ↦ (rawRates₂ t).buffered)
        (K₂₂.physicalAtlasPrices atlas win.window win.closed win.inside r m₀) cutsₛ) := by
    rw [feedbackLossTotal_eq_bookTotalLossNN, feedbackLossTotal_eq_bookTotalLossNN, htotEq]
  unfold twoTierSampling pricedGridParameters nativeGridFeedbackParameters
  have hfun : ∀ (L₁ L₂ : ℝ) (h₁ : 0 ≤ L₁) (h₂ : 0 ≤ L₂), L₁ = L₂ →
      physicalSamplingParameters n r L₁ h₁ = physicalSamplingParameters n r L₂ h₂ := by
    rintro L _ h₁ h₂ rfl
    rfl
  exact hfun _ _ _ _ hR

/-- Concrete Stage-A two-tier `PhysicalFeedbackParameters n r` computed BEFORE `rawRates`,
`chosen`, `quote`, `K_reader`, `extra₀`, `extra₁`, or `C_P`. -/
def stageATwoTierSampling (L_cnt : ℝ≥0) : PhysicalFeedbackParameters n r :=
  twoTierSampling (q := q) j β basis atlas win r m₀
    (fun _ ↦ stageADummyInverseRates) (stageATwoTierSeedCost L_cnt) 0 0 0

omit [CompactSpace M] in
/-- Exact identification between Stage-A `stageATwoTierSampling` and Stage-B `twoTierSampling` for
ANY `rawRates`, ANY `extra₀, extra₁, C_P`, and ANY base seed cost `cost₁` with zero primary/mean
losses and `cost₁.primaryCount.loss = L_cnt` (including `twoTierBaseCost`!). -/
theorem twoTierSampling_eq_stageA
    (L_cnt : ℝ≥0) (rawRates : Fin 3 → MixedInverseRates) (cost₁ : NativeGridSeedCosts)
    (extra₀ extra₁ C_P : ℝ≥0)
    (hp : cost₁.primary.loss = 0) (hc : cost₁.primaryCount.loss = L_cnt)
    (hm0 : (cost₁.mean 0).loss = 0) (hm1 : (cost₁.mean 1).loss = 0) :
    twoTierSampling (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P =
    stageATwoTierSampling (q := q) j β basis atlas win r m₀ L_cnt :=
  twoTierSampling_eq_of_loss_eq (q := q) j β basis atlas win r m₀ rawRates
    (fun _ ↦ stageADummyInverseRates) cost₁ (stageATwoTierSeedCost L_cnt) extra₀ extra₁ C_P 0 0 0
    hp hc hm0 hm1

end SamplingInvariance

#print axioms twoTierSampling_eq_of_loss_eq
#print axioms twoTierSampling_eq_stageA

end CriticalEmbedding.Feedback.Neon2TwoTierSamplingInvariance
