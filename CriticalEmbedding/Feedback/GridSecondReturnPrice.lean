import CriticalEmbedding.Feedback.GridSecondReturnOccupancy

/-!
# The original price of a live second return

All three nonlinear orders contribute to the loss used by the original
parameter selector. Their multiplicities pay for twice the primary loss
at a strict fraction of the observation exponent. This leaves a positive
power after summing the folded coefficients in the chosen physical cell.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Feedback.PhysicalBand

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M L : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Reg" => (ℕ ⊕ ℕ)

section Selector

private theorem triple_primary_loss (a : ℝ) (fees : Fin 3 → ℝ)
    (paid : ∀ i : Fin 3, ((i.val+2:ℕ):ℝ)*a ≤ fees i) :
    9*a ≤ feedbackLossTotal Finset.univ fees := by
  calc
    _ = ∑ i : Fin 3, ((i.val+2:ℕ):ℝ)*a := by
      rw [Fin.sum_univ_three]
      norm_num <;> ring
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ (paid i).trans (le_max_right _ _)

private theorem twice_primary_loss {a tau total t : ℝ}
    (paid : 9*a ≤ total) (sign : 0 ≤ tau) (stage : total*tau ≤ t/160) :
    2*(a*tau) ≤ t/720 := by
  linarith only [stage,mul_le_mul_of_nonneg_right paid sign]

variable {κ J S F : Type*} {q : ℕ} [DecidableEq κ] [Fintype L] [DecidableEq L]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  [T2Space M] [CompactSpace M]
  (stress : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis : Module.Basis J ℝ F)

/-- The deposited degrees are two, three and four. This estimate uses
the very same loss table as the grid parameter election. -/
theorem nativeGridParameterLoss_nine (r m : ℕ) (rates : Fin 3 → MixedInverseRates)
    (cost : NativeGridSeedCosts) (count : ℝ≥0) :
    let fees := nativeGridParameterLoss (κ:=κ) («ι»:=L) (q:=q) (M:=M)
      stress dual basis r m rates cost count
    9*(cost.primaryCount.loss:ℝ) ≤ feedbackLossTotal Finset.univ fees := by
  intro fees
  let book := prepaidGridBook (κ:=κ) («ι»:=L) (q:=q) (M:=M)
    stress dual basis m (nativeGridFeedbackDepth n r) rates cost count
  exact triple_primary_loss (cost.primaryCount.loss:ℝ) fees
    (fun i ↦ le_add_of_nonneg_right (book.1 i).loss.property)

/-- No amplitude or field occurs in this bound. The buffered inverse
prices and the original physical atlas costs enter the same selector. -/
theorem pricedGridParameters_second_loss
    (atlas : BufferedScalarAtlas L n M) (windows : MixedPriceGeometry atlas)
    (r m : ℕ) (rates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts) :
    let par := pricedGridParameters (κ:=κ) (q:=q) stress dual basis atlas windows r m rates cost
    2*((cost.primaryCount.loss:ℝ)*(par.β+par.η)) ≤ blockExponent r/720 := by
  intro par
  let buffered := fun i ↦ (rates i).buffered
  let early := cost.physicalAtlasPrices atlas windows.window windows.closed windows.inside r m
  let count := nativeGridCountRate L n
  let fees := nativeGridParameterLoss (κ:=κ) («ι»:=L) (q:=q) (M:=M)
    stress dual basis r m buffered early count
  let total := feedbackLossTotal Finset.univ fees
  have paid : 9*(cost.primaryCount.loss:ℝ) ≤ total :=
    nativeGridParameterLoss_nine (κ:=κ) (L:=L) (q:=q) (M:=M)
      stress dual basis r m buffered early count
  have stage : total*(par.β+par.η) ≤ blockExponent r/160 :=
    physicalSamplingParameters_stage_total_fee n r total (feedbackLossTotal_nonneg _ _)
  exact twice_primary_loss paid (add_nonneg par.beta_pos.le par.eta_pos.le) stage

end Selector

private theorem early_second_power {h t a b loss : ℝ} (hp : 0 < h) (small : h ≤ 1)
    (nn : 0 ≤ a) (le : a ≤ b) (exponent : 2*loss ≤ t/720) :
    (1+2*a)^2 * h^(-(2*loss)) ≤ (1+2*b)^2 * h^(-(t/720)) := by
  have base : (1+2*a)^2 ≤ (1+2*b)^2 :=
    pow_le_pow_left₀ (by linarith only [nn]) (by linarith only [le]) 2
  exact mul_le_mul base (Real.rpow_le_rpow_of_exponent_ge hp small (neg_le_neg exponent))
    (Real.rpow_nonneg hp.le _) (sq_nonneg _)

private theorem second_power_remainder {h t w K C p A : ℝ}
    (hp : 0 < h) (nn : 0 ≤ A) (cap : K ≤ C*h^(-(t/720))) :
    |w|*(K*(A*h^(p+t/640))) ≤ |w|*((C*A)*h^(p+t/5760)) := by
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg w)
  calc
    _ ≤ C*h^(-(t/720))*(A*h^(p+t/640)) := mul_le_mul_of_nonneg_right cap
      (mul_nonneg nn (Real.rpow_nonneg hp.le _))
    _ = C*A*(h^(-(t/720))*h^(p+t/640)) := by ring
    _ = _ := by rw [← Real.rpow_add hp,show -(t/720)+(p+t/640) = p+t/5760 by ring]

section Cell

variable {Cut : Type*} [Fintype Cut] {site : MixedPhysicalSite Reg L n M}
  {U : MixedPhysicalWeight Reg n M} (G : RegisteredGridSpectrum site U U U 0 Cut)

/-- The count tariff is fixed independently of the draw. The original
word, entry and simultaneous membership in the primary bodies are kept.
A coefficient estimate of order p plus the observation exponent leaves
a strictly positive extra power after the total signed sum is read. -/
def GridSecondPaidAt (cover : MixedPrimaryCover site U) (r : ℕ) (cost : NativeGridSeedCosts)
    (c : Cut) (y v : X) (B : ℝ) : Prop :=
  let j := G.origin c
  let x := (site.chart j).symm y
  let w := G.partition c x
  let row := site.forcing U U U 0 j v v y
  let term := fun l ↦
    (materialIntegerPhase l (site.phase j) (site.wavelength j) y * foldedIntegerSource row l).re
  let active := (G.labels c).filter fun l ↦ foldedIntegerSource row l ≠ 0
  let h := site.amplitude
  let t := blockExponent r
  let C := (1+2*(cost.primaryCount.coefficient:ℝ))^2
  B/4 < |w * row.1 0| ∨
    (B/4 < |w * ∑ l ∈ G.labels c, term l| ∧
      (active.card:ℝ) ≤ C*h^(-(t/720)) ∧
      (∀ p A : ℝ, 0 ≤ A → (∀ l ∈ active, ‖foldedIntegerSource row l‖ ≤ A*h^(p+t/640)) →
        B/4 < |w|*((C*A)*h^(p+t/5760))) ∧
      ∃ l ∈ G.labels c, l ≠ 0 ∧ foldedIntegerSource row l ≠ 0 ∧
        (∑ k ∈ l.support, |(l k:ℝ)|) ≤ 2 ∧
        (∀ k ∈ l.support, ∃ i, cover.primary i = k ∧
          x ∈ (site.chart (cover.source i)).symm '' cover.body i) ∧
        ∃ a : Fin G.count, mixedGridCell G.labels a = c ∧ mixedGridLabel G.labels a = l ∧
          G.entry a j y v v = w * term l ∧ G.entry a j y v v ≠ 0)

/-- Apply the early tariff to the observed set. This step uses the
given signed sum and the very same entry that witnesses its activity. -/
theorem RegisteredGridSpectrum.second_price_of_occupancy
    (cover : MixedPrimaryCover site U) (r : ℕ) (cost : NativeGridSeedCosts)
    (many : cover.countRate ≤ cost.primaryCount.coefficient)
    (small : 2*(cover.loss:ℝ) ≤ blockExponent r/720)
    (c : Cut) (y v : X) (B : ℝ)
    (source : GridSecondOccupancyAt G cover c y v B) :
    GridSecondPaidAt G cover r cost c y v B := by
  unfold GridSecondPaidAt
  intro j x w row term active h t C
  rcases source with mean | ⟨sum,count,words,force,l,selected,here,nz,live,entry⟩
  · exact Or.inl mean
  have coefficient : (cover.countRate:ℝ) ≤ (cost.primaryCount.coefficient:ℝ) := many
  have cap := early_second_power site.positive site.small cover.countRate.2 coefficient small
  obtain ⟨_,mass,body⟩ := words l here
  refine Or.inr ⟨sum,count.trans cap,?_,l,selected,nz,live,mass,body,entry⟩
  intro p A nn paid
  have heavy := force (A*h^(p+t/640)) (mul_nonneg nn (Real.rpow_nonneg site.positive.le _)) paid
  exact heavy.trans_le (second_power_remainder (p:=p) (w:=w) site.positive nn cap)

end Cell

section History

variable {J S F : Type*} {q : ℕ} [Fintype L] [DecidableEq L]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  [T2Space M] [CompactSpace M]

/-- Use the history grid of the given physical state. The selector
is fixed before the state. Its tariff is used only on covers carrying
the original count and loss comparisons, with no change of the beta
that generated the state. -/
theorem GridSecondForcingAt.history_second_price
    (stress : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F) (atlas : BufferedScalarAtlas L n M)
    (windows : FeedbackMaterialWindows atlas Reg)
    (r m : ℕ) (rates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts) :
    let par := pricedGridParameters (κ:=Reg) (q:=q) stress dual basis atlas windows.geometry r m rates cost
    ∀ (centers : L → X) (s : {a : ℝ // 0 < a}) (hs : (s:ℝ) ≤ 1)
      (b : TransferBlock) (g : Reference.Draft.Metric n M)
      (Fstar : M → CriticalEmbedding.E (criticalDim n))
      (smooth : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fstar)
      (μ : ℝ) (mp : 0 < μ) (unit : μ ≤ 1)
      (β : ℝ) (positive : 0 ≤ β) (fine : 2*β ≤ blockExponent r/4096)
      (state : PhysicalIterationState (n:=n) (M:=M)),
    let site := physicalMixedSite atlas windows.geometry centers s hs b g Fstar smooth μ mp unit
      r β positive fine state windows.phase windows.wavelength
    ∀ (i : L) (z : X) (B : ℝ), 0 ≤ B →
      GridSecondForcingAt atlas centers s site.demand i z B →
    ∀ (origin : L → X) (mesh : {a : ℝ // 0 < a}) (box : Finset (Fin n → ℤ))
      (enough : ∀ j x, x ∈ tsupport (atlas.part j) →
        gridCardinalStencil (nativeChart (site.chart j) (origin j) mesh x) ⊆ box),
    let x := (site.chart i).symm z
    let N := (Fintype.card L * 2^n : ℕ)
    let under := B / (atlas.activeTaylorPrice^2 * (N:ℝ))
    let P := physicalGridPartition atlas centers s origin mesh box enough
    ∃ c : (Finset.univ ×ˢ box : Finset (L × (Fin n → ℤ))),
      let j := c.val.1
      let e := site.chart j
      let y := e x
      let w := P c x
      0 < w ∧ (∀ d, P d x ≤ w) ∧ 1 ≤ (N:ℝ) * w ∧ e.symm y = x ∧
      y ∈ physicalGridSourceBody atlas centers s origin mesh j c.val.2 ∧
      Metric.ball y atlas.radius ⊆ site.obs j ∧
      ∃ v : X, v ≠ 0 ∧ under * ‖v‖^2 < |w * quarticPacketComponent e v v site.demand.val y| ∧
        ∀ (U : MixedPhysicalWeight Reg n M) (cover : MixedPrimaryCover site U),
          cover.countRate ≤ cost.primaryCount.coefficient →
          (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*(par.β+par.η) →
          let G := historyMixedSpectrum site origin mesh box enough U U U 0 cover (by simp) (by simp)
          (under * ‖v‖^2)/2 < |w *
            quarticPacketComponent e v v (quarticSecondForcing site.demand U.weight) y| ∨
            GridSecondPaidAt G cover r cost c y v (under * ‖v‖^2) := by
  intro par
  have early : 2*((cost.primaryCount.loss:ℝ)*(par.β+par.η)) ≤ blockExponent r/720 :=
    pricedGridParameters_second_loss (κ:=Reg) (q:=q) stress dual basis atlas windows.geometry r m rates cost
  intro centers s hs b g Fstar smooth μ mp unit β positive fine state site
    i z B nonneg failed origin mesh box enough x N under P
  obtain ⟨c,pos,mx,paid,same,body,ball,v,nz,loud,split⟩ :=
    GridSecondForcingAt.history_second_occupancy site i z nonneg failed origin mesh box enough
  refine ⟨c,?_⟩
  intro j e y w
  refine ⟨pos,mx,paid,same,body,ball,v,nz,loud,?_⟩
  intro U cover many loss G
  rcases split U cover with rest | source
  · exact Or.inl rest
  have small := (mul_le_mul_of_nonneg_left loss (by norm_num : (0:ℝ) ≤ 2)).trans early
  exact Or.inr (G.second_price_of_occupancy cover r cost many small c y v _ source)

end History

#print axioms nativeGridParameterLoss_nine
#print axioms pricedGridParameters_second_loss
#print axioms GridSecondPaidAt
#print axioms RegisteredGridSpectrum.second_price_of_occupancy
#print axioms GridSecondForcingAt.history_second_price

end CriticalEmbedding.Convergence
end
