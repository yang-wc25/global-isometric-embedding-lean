import CriticalEmbedding.Feedback.BlockModes

noncomputable section
open Set Filter Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

/-- All occupied nonzero modes of these exact three outputs are paid
from the late square sum. The fixed mean prices can be checked directly
on the source before it is converted into a mixed stage. -/
theorem registered_quartic_packet_of_history
    {«ι» J S F M : Type*} {n q : ℕ} [Fintype «ι»] [DecidableEq «ι»]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    [T2Space M] [CompactSpace M]
    (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (dual : Module.Basis J ℝ (StrongDual ℝ (E n)))
    (basis : Module.Basis J ℝ F) (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (r m : ℕ) (inverse : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (box : Finset (Fin n → ℤ)) (block : TransferBlock)
    (budget : 4*(4:ℝ) ≤ block.velocityPrice ∧ 4*4 + (2:ℝ)^m * (10*4^2) ≤ block.comparisonPrice)
    {K₀ E₀ : ℝ} (primary : PrimaryFeedbackComponents (site.withMaterialPhases phase wave) m K₀ E₀)
    (first : K₀ ≤ 4) (remainder : E₀ ≤ 4)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) primary.selected)
    (many : cover.countRate ≤ cost.primaryCount.coefficient)
    (history : SpatialQuarticHistory (q:=q) j dual basis site phase wave r m inverse cost box
      primary.selected cover)
    (move : ∀ i, (cost.meanMovement i:ℝ) ≤ 3) (error : ∀ i, (cost.meanError i:ℝ) ≤ 3)
    {«D» u : ℝ} (unit : u ≤ 1)
    (paid : ∀ a gain : ℝ, a ≤ «D» → 1/40 ≤ gain → a*site.amplitude^gain ≤ u) :
    let L := site.withMaterialPhases phase wave
    let win : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let raw := fun i : Fin 3 => MaterialGridKernelCosts.rates basis (inverse i)
    let P := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) j dual basis site.atlas win r m raw cost
    let book := spatialFeedbackPrices (q:=q) j dual basis site.atlas win r m inverse cost
    (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*(P.β+P.η) →
    registeredMixedSquares book ≤ «D» →
    ∃ Q : QuarticPacketFamily n M, ∀ b z, z ∈ L.obs b →
      Nonempty (QuarticPacketPrices Q L.demand L.reference (L.chart b) z block m
        (Real.sqrt L.amplitude) L.σ L.amplitude L.δ) := by
  intro L win raw P book loss fits
  let d := nativeGridFeedbackDepth n r
  let Q := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
  let R := fun i : Fin 3 => (raw i).buffered
  let rates := prepaidGridRates (κ:=ℕ ⊕ ℕ) («ι»:=«ι») (q:=q) (M:=M)
    j dual basis r m d R Q (nativeGridCountRate «ι» n) P
  have tight (i : Fin 3) :=
    registered_grid_loss (κ:=ℕ⊕ℕ) («ι»:=«ι») (q:=q) (M:=M)
      j dual basis r m R Q (nativeGridCountRate «ι» n) i cover.loss loss
  have discount (i : Fin 3) :
      let amount := mixedChainPrices (q:=q) j dual basis L (R i) (rates i)
        (quarticFeedbackBase m d i) d (i.val+2) cover.countRate
      amount.1*L.amplitude^(3/160:ℝ) ≤ 1 ∧ amount.2*L.amplitude^(3/160:ℝ) ≤ 1 := by
    intro amount
    have cap : amount.1 ≤ (book i).1 ∧ amount.2 ≤ (book i).2 := by
      dsimp only [amount,book,spatialFeedbackPrices,earlyMixedWeightPrices]
      rw [mixedChainPrices_eq_early j dual basis site.atlas win L rfl rfl]
      exact earlyMixedPrice_monotone (κ:=ℕ⊕ℕ) (q:=q) j dual basis site.atlas win
        (R i) (rates i) (quarticFeedbackBase m d i) d (i.val+2) many
    have rate := registered_mixed_discount site.positive unit paid book fits i
    have pos : 0 ≤ L.amplitude^(3/160:ℝ) := Real.rpow_nonneg L.positive.le _
    exact ⟨(mul_le_mul_of_nonneg_right cap.1 pos).trans rate.1,
      (mul_le_mul_of_nonneg_right cap.2 pos).trans rate.2⟩
  let second := history.second.registeredPaidStage j dual basis (tight 0) (discount 0)
    (history.second.registered_mean_of_prices j dual basis (move 0) (error 0))
  let third := history.third.registeredPaidStage j dual basis (tight 1) (discount 1)
    (history.third.registered_mean_of_prices j dual basis (move 1) (error 1))
  let fourth := history.fourth.registeredPaidStage j dual basis (tight 2) (discount 2)
    (history.fourth.registered_mean_of_prices j dual basis (move 2) (error 2))
  obtain ⟨W,selected,firstPrice⟩ := QuarticComponentSolve.exists_weight primary.componentSolve
  have same : W = primary.selected.weight := selected
  rw [same] at firstPrice
  refine ⟨QuarticPacketFamily.ofWeights
    ![primary.selected.weight,second.output.weight,third.output.weight,fourth.output.weight],?_⟩
  exact quarticPacketPrices_of_paidStages L m d block primary.selected (fun _ => (4,4))
    second third fourth K₀ E₀ firstPrice 4 4 (by norm_num) first remainder budget
    (fun _ => ⟨le_rfl,le_rfl⟩)

#print axioms registered_quartic_packet_of_history

end CriticalEmbedding.Convergence

end

noncomputable section
open Set Filter Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

/-- Put all late charges into the allowance of the same stage. -/
def registeredBlockWeight (book : Fin 3 → ℝ × ℝ) (first K E : ℝ) : ℝ :=
  max (registeredMixedSquares book) (max first (max (K^2) (E^2)))

theorem registered_block_gate {«D» h u : ℝ} (hp : 0 < h) (hu : u ≤ 1)
    (paid : ∀ cost gain : ℝ, cost ≤ «D» → 1/40 ≤ gain → cost*h^gain ≤ u)
    (book : Fin 3 → ℝ × ℝ) (first K E : ℝ)
    (fits : registeredBlockWeight book first K E ≤ «D») :
    registeredMixedSquares book ≤ «D» ∧ first*h^(1/40:ℝ) ≤ 3 ∧
    K*h^(3/160:ℝ) ≤ 1 ∧ E*h^(3/160:ℝ) ≤ 1 := by
  have one (c : ℝ) (hc : c^2 ≤ «D») : c*h^(3/160:ℝ) ≤ 1 := by
    have sq := (paid (c^2) (3/160+3/160) hc (by norm_num)).trans hu
    rw [Real.rpow_add hp,← pow_two,← mul_pow] at sq
    nlinarith only [sq,sq_nonneg (c*h^(3/160:ℝ)-1)]
  have a := max_le_iff.mp fits
  have b := max_le_iff.mp a.2
  have c := max_le_iff.mp b.2
  exact ⟨a.1, (paid first (1/40) b.1 le_rfl).trans (hu.trans (by norm_num)),
    one K c.1, one E c.2⟩

section RegisteredLoss

variable {κ «ι» J S F M : Type*} {n q : ℕ} [DecidableEq κ] [Fintype «ι»]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n))
  (β : Module.Basis J ℝ (StrongDual ℝ (E n))) (basis : Module.Basis J ℝ F)

/-- The primary rate also has the full 3/160 margin. -/
theorem registered_primary_loss (r m : ℕ) (R : Fin 3 → MixedInverseRates)
    (K : NativeGridSeedCosts) (count : ℝ≥0) (spatial : 2 * (n : ℝ) ≤ K.primaryCount.loss) :
    let P := nativeGridFeedbackParameters (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m R K count
    spatialPrimaryLoss n P.β P.β ≤ 1 / 160 := by
  intro P
  have fee := nativeGridFeedbackParameters_primary_fee (κ := κ) («ι» := «ι») (q := q) (M := M)
    j β basis r m R K count
  have counted := mul_le_mul_of_nonneg_right spatial (add_nonneg P.beta_pos.le P.eta_pos.le)
  have exactLoss : spatialPrimaryLoss n P.β P.β ≤ 2 * (n : ℝ) * (P.β + P.η) := by
    unfold spatialPrimaryLoss
    nlinarith only [mul_nonneg (Nat.cast_nonneg n) P.beta_pos.le,
      mul_nonneg (Nat.cast_nonneg n) P.eta_pos.le]
  exact (exactLoss.trans counted).trans fee

end RegisteredLoss

/-- Close the physical packet at the originally fixed block prices
from the selected history on that very site's windows. -/
theorem registered_fixed_packet_of_history
    {«ι» J S F M : Type*} {n q : ℕ} [Fintype «ι»] [DecidableEq «ι»]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    [T2Space M] [CompactSpace M]
    (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (dual : Module.Basis J ℝ (StrongDual ℝ (E n)))
    (basis : Module.Basis J ℝ F) (atlas : BufferedScalarAtlas «ι» n M)
    (geometry : MixedPriceGeometry atlas) (inverse : Fin 3 → MixedInverseRates)
    (cost : NativeGridSeedCosts)
    (chosen : PhysicalTransferBlocks atlas) (centers : «ι» → E n)
    (e : {v : ℝ // 0 < v}) (small : (e:ℝ) ≤ 1)
    (g : Reference.Draft.Metric n M) (Fout : M → E (criticalDim n))
    (smooth : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ Fout)
    (μ : ℝ) (μpos : 0 < μ) (μone : μ ≤ 1)
    (r : ℕ) (sampling : PhysicalFeedbackParameters n r)
    (state : PhysicalIterationState (n:=n) (M:=M))
    (phase₀ : «ι» → (ℕ ⊕ ℕ) → E n → ℝ) (wave₀ : «ι» → (ℕ ⊕ ℕ) → ℝ)
    (prices : QuarticBlockPrices chosen registeredBlockComparison registeredBlockVelocity)
    (move : ∀ i, (cost.meanMovement i:ℝ) ≤ 3) (error : ∀ i, (cost.meanError i:ℝ) ≤ 3)
    {«D» u : ℝ} (unit : u ≤ 1)
    (paid : ∀ a gain : ℝ, a ≤ «D» → 1/40 ≤ gain → a*state.amplitude^gain ≤ u) :
    let m := (chosen.block (r+1)).grade
    let site := physicalMixedSite atlas geometry centers e small (chosen.block r) g Fout smooth
      μ μpos μone r sampling.β sampling.beta_pos.le sampling.fine_width state phase₀ wave₀
    let raw := fun i : Fin 3 => MaterialGridKernelCosts.rates basis (inverse i)
    let P := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) j dual basis atlas geometry r m raw cost
    let book := spatialFeedbackPrices (q:=q) j dual basis atlas geometry r m inverse cost
    registeredMixedSquares book ≤ «D» →
    ∀ (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ) (box : Finset (Fin n → ℤ))
      (primary : PrimaryFeedbackComponents (site.withMaterialPhases phase wave) m 1 1)
      (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) primary.selected),
      cover.countRate ≤ cost.primaryCount.coefficient →
      (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*(P.β+P.η) →
      SpatialQuarticHistory (q:=q) j dual basis site phase wave r m inverse cost box primary.selected cover →
    PhysicalQuarticPacketSolve atlas centers e small chosen.block g Fout ((e:ℝ)*μ) r sampling.β state := by
  intro m site raw P book fits phase wave box primary cover many loss history
  exact registered_quartic_packet_of_history (q:=q) j dual basis site phase wave r m inverse cost box
    (chosen.block r) (registered_block_budgets prices r) primary (by norm_num) (by norm_num)
    cover many history move error unit paid loss fits

#print axioms registered_block_gate
#print axioms registered_primary_loss
#print axioms registered_fixed_packet_of_history

end CriticalEmbedding.Convergence

end

noncomputable section
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing

local notation "Pos" => {s : ℝ // 0 < s}

section RegisteredCountedAtoms
open scoped Classical
variable {n : ℕ}
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance registeredDiscountedChartFormNorm (n : ℕ) : NormedAddCommGroup (ChartForm (E n)) :=
  inferInstanceAs (NormedAddCommGroup (E n →L[ℝ] StrongDual ℝ (E n)))
@[reducible] private local instance registeredDiscountedChartFormSpace (n : ℕ) : NormedSpace ℝ (ChartForm (E n)) :=
  inferInstanceAs (NormedSpace ℝ (E n →L[ℝ] StrongDual ℝ (E n)))

private local instance registeredDiscountedFinMetric (N : ℕ) : MetricSpace (Fin N) :=
  (MetricSpace.induced (fun i : Fin N => (i.val : ℝ)) (Nat.cast_injective.comp Fin.val_injective) inferInstance).replaceTopology
    (by ext s; simp [isOpen_discrete])

private theorem registered_primary_sums {h loss A P E v e limit : ℝ} (hh : 0 < h) (small : h ≤ 1)
    (ha : 0 ≤ A) (hp : 0 ≤ P) (he : 0 ≤ E) (reserve : loss ≤ 1/160)
    (move : A*P*h^(3/160:ℝ) ≤ limit) (last : A*E*h^(3/160:ℝ) ≤ limit)
    (value : v ≤ A*P*h^(-loss)) (residual : e ≤ A*(E*h^(2:ℝ))*h^(-loss)) :
    |Real.sqrt h| * v ≤ limit*h^(1/2-1/40:ℝ) ∧
      |Real.sqrt h| * e ≤ limit*h^(2+1/8:ℝ) := by
  have same (a : ℝ) : A*a*h^(-loss) = (A*h^(3/160:ℝ))*a*h^(-(loss+3/160)) := by
    calc
      _ = A*a*(h^(3/160:ℝ)*h^(-(loss+3/160))) := by
        rw [←Real.rpow_add hh,show (3:ℝ)/160 + -(loss+3/160) = -loss by ring]
      _ = _ := by ring
  have accepted := spatialPrimary_two_charges hh small
    (mul_nonneg ha (Real.rpow_nonneg hh.le (3/160:ℝ))) hp he
    (show loss+3/160 ≤ 1/40 by linarith only [reserve]) (value.trans_eq (same P))
    (residual.trans_eq (same (E*h^(2:ℝ))))
  rw [mul_right_comm A P] at move
  rw [mul_right_comm A E] at last
  exact ⟨accepted.1.trans (mul_le_mul_of_nonneg_right move (Real.rpow_nonneg hh.le _)),
    accepted.2.trans (mul_le_mul_of_nonneg_right last (Real.rpow_nonneg hh.le _))⟩

variable {«ι» M : Type*} [Fintype «ι»] {N : ℕ}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
variable (L : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (B : Fin N → FixedGaussianMaterial L)
  (t : Fin N → ℝ) (law : Measure (Fin N)) [IsFiniteMeasure law]
  (G : GlobalSamplingPrimary (Fin N) n M)
local notation "waveAt" => (fun a : Fin N ↦ ((B a).width:ℝ)^2)
local notation "activeAt" => (fun b z ↦ activeIntegerPacketModes L.chart
  (fun a : Fin N ↦ (B a).source) (fun a ↦ (B a).body) b z)
local notation "readings" => (fixedLabelCells N).positions law id G

/-- The same counted atoms and homogeneous rows fit fixed primary prices. -/
def registeredPrimaryCostsAt (limit : ℝ) (m depth S : ℕ)
    (δ ν : ℝ) (hδ : 0 ≤ δ) (hν : 0 ≤ ν) (reserve : spatialPrimaryLoss n δ ν ≤ 1/160)
    (tags : ℕ) (halo radius freq shape E : ℝ≥0)
    (intensity : ∀ a : Fin N, t a ≤ (radius:ℝ)^2)
    (count : ∀ b z, z ∈ L.obs b →
      ((activeAt b z).card:ℝ) ≤ (tags:ℝ)*(2*(halo:ℝ)*L.amplitude^(-(δ+ν))+5)^n)
    (raw : ∀ a : Fin N, SampledGaussianMaterial (B a).chart (B a).body
      ((B a).onManifold (B a).nativeReal) ((B a).onManifold (B a).nativeImag)
      ((B a).extension.phase ∘ ((B a).chart.symm : X → M)) (waveAt a) (quarticFeedbackOrder m depth))
    (profile : ∀ a, (raw a).profile ≤ shape) (frequency : ∀ a, ‖(raw a).frequency‖ ≤ freq)
    (small : ∀ a : Fin N, ((B a).width:ℝ) ≤ 1) (band : ∀ a, L.δ ≤ waveAt a)
    (buffer : Pos)
    (sourceGain : ∀ a : Fin N, (waveAt a)*(((B a).width:ℝ)/buffer)^S ≤ L.amplitude^(2:ℝ))
    (row : Fin N → X → X → X → ℝ)
    (reconstructed : ∀ a : Fin N, ∀ x ∈ (B a).body, ∀ u v, (B a).spatialSite.sourceProjection
      L.reference L.σ u v =ᶠ[𝓝 x] ((waveAt a)*(((B a).width:ℝ)/buffer)^S) • row a u v)
    (regular : ∀ a : Fin N, ∀ x ∈ (B a).body, ∀ u v, ContDiffAt ℝ m (row a u v) x)
    (jet : ∀ a : Fin N, ∀ x ∈ (B a).body, ∀ k ≤ m, ∀ u v,
      L.δ^k*‖iteratedFDeriv ℝ k (row a u v) x‖ ≤ (E:ℝ)*‖u‖*‖v‖)
    (realEq : ∀ a, (readings).realPosition a = Real.sqrt (L.amplitude^((n:ℝ)*δ)) •
      (Real.sqrt (t a) • (B a).onManifold (B a).nativeReal))
    (imagEq : ∀ a, (readings).imagPosition a = Real.sqrt (L.amplitude^((n:ℝ)*δ)) •
      (Real.sqrt (t a) • (B a).onManifold (B a).nativeImag)) :
    let A := spatialPrimaryTotalPrice n tags 1 halo radius
    let g := quarticFeedbackOrder m depth
    let P := packetTransitionPrice (L.transition g) g*spatialPrimaryNativePrice g freq shape
    let Q := gaussianProjectionFactor L.atlas L.window L.closed L.inside m*E
    A*P*L.amplitude^(3/160:ℝ) ≤ limit → A*Q*L.amplitude^(3/160:ℝ) ≤ limit →
    SampledPrimaryCosts (fixedLabelCells N) law id G waveAt L m depth limit limit := by
  intro A g P Q move last
  let original := spatialPrimaryCosts_of_counted_atoms_direct L B t law G m depth S
    δ ν hδ hν (reserve.trans (by norm_num)) tags halo radius freq shape E intensity count
    raw profile frequency small band buffer sourceGain row reconstructed regular jet realEq imagEq
  let coef (a : Fin N) := Real.sqrt (L.amplitude^((n:ℝ)*δ))*Real.sqrt (t a)
  let h := L.amplitude
  let charge (b : «ι») (z : X) (C₀ : ℝ) (a : Fin N) := coef a * (if a ∈ activeAt b z then C₀ else 0)
  have hpos := L.positive
  have TR := L.atlas.integerPacketTransitionCost_spec L.window L.closed L.inside g
  have tr0 : 0 ≤ packetTransitionPrice (L.transition g) g := by
    have hT : 0 ≤ L.transition g := zero_le_one.trans TR.1
    unfold packetTransitionPrice
    positivity
  have ep0 := (gaussianProjectionFactor_spec L.atlas L.window L.closed L.inside m).2.1
  have Q0 : 0 ≤ Q := mul_nonneg ep0 E.2
  have P0 : 0 ≤ P := mul_nonneg tr0 (by unfold spatialPrimaryNativePrice; positivity)
  have A0 : 0 ≤ A := by dsimp [A,spatialPrimaryTotalPrice]; positivity
  have paid (b : «ι») (z : X) (hz : z ∈ L.obs b) (v : ℝ) (vn : 0 ≤ v) :
      ∑ a, charge b z v a ≤ A*v*h^(-spatialPrimaryLoss n δ ν) := by
    have grid := spatialPrimary_counted_atom_sum (n := n) (activeAt b z) tags h δ ν hpos L.small hδ hν
      halo radius t v vn intensity (count b z hz)
    have equal : (∑ a, charge b z v a) = ∑ a ∈ activeAt b z, coef a*v := by
      simp only [charge,mul_ite,mul_zero,activeIntegerPacketModes,Finset.sum_filter,Finset.mem_filter,Finset.mem_univ,true_and]
    exact equal.trans_le grid
  have realFee0 : 0 ≤ Q*h^(2:ℝ) := mul_nonneg Q0 (Real.rpow_nonneg hpos.le _)
  have totals (b : «ι») (z : X) (hz : z ∈ L.obs b) :=
    registered_primary_sums hpos L.small A0 P0 Q0 reserve move last
      (paid b z hz P P0) (paid b z hz (Q*h^(2:ℝ)) realFee0)
  refine ⟨original.value,original.error,original.wave_ne,original.native,original.homogeneous,?_,?_⟩
  · intro b z hz
    simp only [pow_one,zero_add,mul_zero,zero_div,Real.rpow_zero,mul_one]
    exact (totals b z hz).1
  · intro b z hz k hk
    simp only [pow_one]
    exact (totals b z hz).2

#print axioms registeredPrimaryCostsAt

def registeredPrimaryCosts (m depth S : ℕ)
    (δ ν : ℝ) (hδ : 0 ≤ δ) (hν : 0 ≤ ν) (reserve : spatialPrimaryLoss n δ ν ≤ 1/160)
    (tags : ℕ) (halo radius freq shape E : ℝ≥0)
    (intensity : ∀ a : Fin N, t a ≤ (radius:ℝ)^2)
    (count : ∀ b z, z ∈ L.obs b →
      ((activeAt b z).card:ℝ) ≤ (tags:ℝ)*(2*(halo:ℝ)*L.amplitude^(-(δ+ν))+5)^n)
    (raw : ∀ a : Fin N, SampledGaussianMaterial (B a).chart (B a).body
      ((B a).onManifold (B a).nativeReal) ((B a).onManifold (B a).nativeImag)
      ((B a).extension.phase ∘ ((B a).chart.symm : X → M)) (waveAt a) (quarticFeedbackOrder m depth))
    (profile : ∀ a, (raw a).profile ≤ shape) (frequency : ∀ a, ‖(raw a).frequency‖ ≤ freq)
    (small : ∀ a : Fin N, ((B a).width:ℝ) ≤ 1) (band : ∀ a, L.δ ≤ waveAt a)
    (buffer : Pos)
    (sourceGain : ∀ a : Fin N, (waveAt a)*(((B a).width:ℝ)/buffer)^S ≤ L.amplitude^(2:ℝ))
    (row : Fin N → X → X → X → ℝ)
    (reconstructed : ∀ a : Fin N, ∀ x ∈ (B a).body, ∀ u v, (B a).spatialSite.sourceProjection
      L.reference L.σ u v =ᶠ[𝓝 x] ((waveAt a)*(((B a).width:ℝ)/buffer)^S) • row a u v)
    (regular : ∀ a : Fin N, ∀ x ∈ (B a).body, ∀ u v, ContDiffAt ℝ m (row a u v) x)
    (jet : ∀ a : Fin N, ∀ x ∈ (B a).body, ∀ k ≤ m, ∀ u v,
      L.δ^k*‖iteratedFDeriv ℝ k (row a u v) x‖ ≤ (E:ℝ)*‖u‖*‖v‖)
    (realEq : ∀ a, (readings).realPosition a = Real.sqrt (L.amplitude^((n:ℝ)*δ)) •
      (Real.sqrt (t a) • (B a).onManifold (B a).nativeReal))
    (imagEq : ∀ a, (readings).imagPosition a = Real.sqrt (L.amplitude^((n:ℝ)*δ)) •
      (Real.sqrt (t a) • (B a).onManifold (B a).nativeImag)) :
    let A := spatialPrimaryTotalPrice n tags 1 halo radius
    let g := quarticFeedbackOrder m depth
    let P := packetTransitionPrice (L.transition g) g*spatialPrimaryNativePrice g freq shape
    let Q := gaussianProjectionFactor L.atlas L.window L.closed L.inside m*E
    A*P*L.amplitude^(3/160:ℝ) ≤ 1 → A*Q*L.amplitude^(3/160:ℝ) ≤ 1 →
    SampledPrimaryCosts (fixedLabelCells N) law id G waveAt L m depth 1 1 :=
  registeredPrimaryCostsAt L B t law G 1 m depth S δ ν hδ hν reserve tags halo radius freq shape E
    intensity count raw profile frequency small band buffer sourceGain row reconstructed regular jet realEq imagEq

#print axioms registeredPrimaryCosts
end RegisteredCountedAtoms
end CriticalEmbedding.Convergence
end

noncomputable section

open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Endpoint Reference Convergence Convergence.Smoothing Installation
open SignedPencils SignedPencils.P03 SignedPencils.P04
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open Correction.Phase1

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
open Module MeasureTheory Metric Filter IsManifold GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
  CriticalEmbedding.NewBatch09 CriticalEmbedding.Phase1 Correction.IntegerCarriers Endpoint.GaussianPrimary Endpoint.PrimaryGaussianTransport
open scoped BigOperators Classical
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false

/-- The first projected weight uses the installed fields and their
original labels. Only the two finite bounds are replaced. -/
theorem _root_.CriticalEmbedding.Endpoint.registered_charged_site_primary
    {«ι» I₁ : Type*} [Fintype «ι»] [Fintype I₁] {angle : I₁ → Type*}
    [∀ i, MeasurableSpace (angle i)] {law₁ : ∀ i, Measure (angle i)} {points : I₁ → ℕ}
    (atoms : ∀ i, Fin (points i) → OriginalAngularAtoms (law₁ i))
    (prim : ∀ i, Fin (points i) → GlobalSamplingPrimary (angle i) n M)
    (waves : (Σ j : (Σ i : I₁, Fin (points i)), Fin (atoms j.1 j.2).count) → ℝ)
    (site : MixedPhysicalSite Key «ι» n M) (m d S : ℕ) :
    let layout := Σ j : (Σ i : I₁, Fin (points i)), Fin 1 × Fin (atoms j.1 j.2).count
    let num := Fintype.card layout
    let enum : Fin num ≃ layout := (Fintype.equivFin layout).symm
    let chosen := fun a : layout ↦ (atoms a.1.1 a.1.2).positions (prim a.1.1 a.1.2)
    let flat : GlobalSamplingPrimary (Fin num) n M :=
      ⟨fun j ↦ (chosen (enum j)).realPosition (enum j).2.2,
       fun j ↦ (chosen (enum j)).imagPosition (enum j).2.2,
       fun j ↦ (chosen (enum j)).realSmooth (enum j).2.2,
       fun j ↦ (chosen (enum j)).imagSmooth (enum j).2.2⟩
    let wave := fun j : Fin num ↦ waves ⟨(enum j).1,(enum j).2.2⟩
    let cells := fixedLabelCells num
    let law := primaryAtomicLaw (fun _ : Fin num ↦ (1:ℝ))
    let U : MixedPhysicalWeight Key n M :=
      ⟨originalSiteLatticeWeight atoms prim waves,sampledPrimaryLabel⟩
    ∀ (B : Fin num → FixedGaussianMaterial site) (t : Fin num → ℝ)
    (δ ν : ℝ) (hδ : 0 ≤ δ) (hν : 0 ≤ ν) (reserve : spatialPrimaryLoss n δ ν ≤ 1/160)
    (tags : ℕ) (halo radius freq shape E : ℝ≥0)
    (intensity : ∀ a : Fin num, t a ≤ (radius:ℝ)^2)
    (count : ∀ b z, z ∈ site.obs b →
      ((activeIntegerPacketModes site.chart (fun a : Fin num ↦ (B a).source) (fun a ↦ (B a).body) b z).card:ℝ) ≤ (tags:ℝ)*(2*(halo:ℝ)*site.amplitude^(-(δ+ν))+5)^n)
    (raw : ∀ a : Fin num, SampledGaussianMaterial (B a).chart (B a).body
      ((B a).onManifold (B a).nativeReal) ((B a).onManifold (B a).nativeImag)
      ((B a).extension.phase ∘ ((B a).chart.symm : X → M)) (((B a).width:ℝ)^2) (quarticFeedbackOrder m d))
    (profile : ∀ a, (raw a).profile ≤ shape) (frequency : ∀ a, ‖(raw a).frequency‖ ≤ freq)
    (small : ∀ a : Fin num, ((B a).width:ℝ) ≤ 1) (band : ∀ a, site.δ ≤ ((B a).width:ℝ)^2)
    (buffer : {v : ℝ // 0 < v}) (sourceGain : ∀ a : Fin num,
      ((B a).width:ℝ)^2*(((B a).width:ℝ)/buffer)^S ≤ site.amplitude^(2:ℝ))
    (row : Fin num → X → X → X → ℝ)
    (reconstructed : ∀ a : Fin num, ∀ x ∈ (B a).body, ∀ u v, (B a).spatialSite.sourceProjection
      site.reference site.σ u v =ᶠ[𝓝 x] ((((B a).width:ℝ)^2)*(((B a).width:ℝ)/buffer)^S) • row a u v)
    (regular : ∀ a : Fin num, ∀ x ∈ (B a).body, ∀ u v, ContDiffAt ℝ m (row a u v) x)
    (jet : ∀ a : Fin num, ∀ x ∈ (B a).body, ∀ k ≤ m, ∀ u v,
      site.δ^k*‖iteratedFDeriv ℝ k (row a u v) x‖ ≤ (E:ℝ)*‖u‖*‖v‖)
    (hw : ∀ a, wave a = ((B a).width:ℝ)^2)
    (re : ∀ a, flat.realPosition a = Real.sqrt (site.amplitude^((n:ℝ)*δ)) •
      (Real.sqrt (t a) • (B a).onManifold (B a).nativeReal))
    (im : ∀ a, flat.imagPosition a = Real.sqrt (site.amplitude^((n:ℝ)*δ)) •
      (Real.sqrt (t a) • (B a).onManifold (B a).nativeImag)),
    let A := spatialPrimaryTotalPrice n tags 1 halo radius
    let g := quarticFeedbackOrder m d
    let K := A*(packetTransitionPrice (site.transition g) g*spatialPrimaryNativePrice g freq shape)
    let fee := A*(gaussianProjectionFactor site.atlas site.window site.closed site.inside m*E)
    K*site.amplitude^(3/160:ℝ) ≤ 1 → fee*site.amplitude^(3/160:ℝ) ≤ 1 →
    ∃ P : PrimaryFeedbackComponents site m 1 1, P.selected = U := by
  intro layout num enum chosen flat wave cells law U B t δ ν hδ hν reserve tags halo radius freq shape E
    intensity count raw profile frequency small band buffer sourceGain row reconstructed regular jet hw re im A g K fee move last
  have unitMass : cells.weight law = (fun _ ↦ 1) :=
    funext fun j ↦ primaryAtomicLaw_cell_weight (fun _ : Fin num ↦ (1:ℝ)) (fun _ ↦ zero_le_one) j
  have identity (P : GlobalSamplingPrimary (Fin num) n M) : cells.positions law id P = P := by
    cases P with
    | mk r₀ i₀ sr si =>
      simp only [MeanSamplingCells.positions,GlobalSamplingPrimary.select,
        GlobalSamplingPrimary.reweight,unitMass,id_eq,Real.sqrt_one,one_smul]
  let paid : SampledPrimaryCosts cells law id flat wave site m d 1 1 := by
    rw [show wave = (fun a ↦ ((B a).width:ℝ)^2) from funext hw]
    exact registeredPrimaryCosts site B t law flat m d S δ ν hδ hν reserve
      tags halo radius freq shape E intensity count raw profile frequency small band buffer sourceGain row
      reconstructed regular jet (fun a ↦ (congrArg (fun P : GlobalSamplingPrimary (Fin num) n M ↦ P.realPosition a) (identity flat)).trans (re a))
      (fun a ↦ (congrArg (fun P : GlobalSamplingPrimary (Fin num) n M ↦ P.imagPosition a) (identity flat)).trans (im a)) move last
  exact ⟨paid.components cells law id flat wave,
    (Endpoint.charged_site_primary_selected atoms prim waves site m d 1 1 paid).1.symm⟩

#print axioms CriticalEmbedding.Endpoint.registered_charged_site_primary

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open scoped Classical ContDiff Topology BigOperators NNReal

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n h : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]

open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers

/-- The first source tariff remains in the rate book. Only the
movement allowance is replaced in the block price. -/
def registeredFirstMovement (raw : NativeGridSeedCosts) : NativeGridSeedCosts :=
  {raw with meanMovement := fun i => if i = 0 then ⟨3,by norm_num⟩ else raw.meanMovement i}

private theorem registered_fixed_movement {h δ C : ℝ} (hp : 0 < h) (dp : 0 < δ)
    (gate : C*h^(1/40:ℝ) ≤ 3) :
    (Real.sqrt h)^2 * (C*δ^(-3/2:ℝ)) ≤ 3*(h^(1-1/40:ℝ)*δ^(-3/2:ℝ)) := by
  rw [Real.sq_sqrt hp.le]
  calc
    _ = C * (h^(1/40:ℝ)*h^(1-1/40:ℝ)) * δ^(-3/2:ℝ) := by
      rw [←Real.rpow_add hp,show (1:ℝ)/40+(1-1/40)=1 by norm_num,Real.rpow_one]
      ring
    _ = C*h^(1/40:ℝ) * (h^(1-1/40:ℝ)*δ^(-3/2:ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right gate
      (mul_nonneg (Real.rpow_nonneg hp.le _) (Real.rpow_nonneg dp.le _))

theorem registered_reprice_first_mean
    {q : ℕ} {Idx F : Type*} [DecidableEq L] [Fintype Idx] [DecidableEq Idx]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (dual : Module.Basis Idx ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis : Module.Basis Idx ℝ F)
    (site : MixedPhysicalSite (ℕ⊕ℕ) L n M) (phase : (ℕ⊕ℕ) → M → ℝ) (wave : (ℕ⊕ℕ) → ℝ)
    (stage m : ℕ) (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts)
    (U : MixedPhysicalWeight (ℕ⊕ℕ) n M)
    (old : MaterialGridMeanData (q:=q) tensor dual basis site phase wave stage m rates raw
      U U U (0:Fin 2).castSucc)
    (C : ℝ) (price : ∀ a z, old.value a z = C * site.δ^(-3/2:ℝ))
    (gate : C*site.amplitude^(1/40:ℝ) ≤ 3) :
    Nonempty (MaterialGridMeanData (q:=q) tensor dual basis site phase wave stage m rates
      (registeredFirstMovement raw) U U U (0:Fin 2).castSucc) := by
  let win : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
  let P := fun cost => pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) tensor dual basis
    site.atlas win stage m rates cost
  have fixed : P (registeredFirstMovement raw) = P raw := by
    dsimp only [P,pricedGridParameters]
    apply original_native_grid_parameters_of_losses
      (Key₁:=ℕ⊕ℕ) (Atlas₁:=L) (codim₁:=q) (Manifold₁:=M) tensor dual basis stage m
    · intro i
      rfl
    · rfl
    · rfl
    · intro i
      rfl
  refine ⟨⟨old.count,old.summands,old.value,old.error,old.movement,old.remaining,?_,old.paidError,?_⟩⟩
  · intro a z hz
    rw [price a z]
    change (Real.sqrt site.amplitude)^2 * (C*site.δ^(-3/2:ℝ)) ≤
      3 * (site.amplitude^((((1:ℕ):ℝ)+1)/2-1/40) * site.δ^(-3*((1:ℕ):ℝ)/2:ℝ))
    rw [Nat.cast_one,show ((1:ℝ)+1)/2 = 1 by norm_num,mul_one]
    exact registered_fixed_movement site.positive (Real.rpow_pos_of_pos site.positive _) gate
  · intro l hl a z hz
    obtain ⟨fee,bought,regular⟩ := old.jets l hl a z hz
    refine ⟨fee,?_,regular⟩
    change (raw.mean l).Pays site.amplitude site.δ
      ((P (registeredFirstMovement raw)).β+(P (registeredFirstMovement raw)).η) (l.val+1) (∑ i,fee i)
    rw [fixed]
    exact bought

theorem registered_two_components {n : ℕ} {f g : CriticalEmbedding.E n → ℝ}
    {z : CriticalEmbedding.E n} {j : ℕ} {δ a b c : ℝ} (positive : 0 ≤ δ)
    (p : Nonempty (QuarticComponentJet f z j δ a))
    (q : Nonempty (QuarticComponentJet g z j δ b)) (fee : a+b ≤ c) :
    Nonempty (QuarticComponentJet (f+g) z j δ c) := by
  obtain ⟨u⟩ := p
  obtain ⟨v⟩ := q
  let O := u.window ∩ v.window
  have op : IsOpen O := u.isOpen.inter v.isOpen
  have mem : z ∈ O := ⟨u.mem,v.mem⟩
  have uf := u.reg.mono (show O ⊆ u.window from inter_subset_left)
  have vg := v.reg.mono (show O ⊆ v.window from inter_subset_right)
  refine ⟨⟨O,op,mem,uf.add vg,?_⟩⟩
  rw [iteratedFDerivWithin_add_apply uf vg op.uniqueDiffOn mem]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg positive _)).trans
  rw [mul_add]
  exact (add_le_add (u.restrict_bound op mem) (v.restrict_bound op mem)).trans fee

/-- Changing positions in a counted atom list requires the jet of
the change of its diagonal. The original and corrected fields may
differ even at the center. Both error estimates use their own windows. -/
theorem registered_measured_diagonal_change {n : ℕ}
    (continuum frozen measured : CriticalEmbedding.E n → ChartForm (CriticalEmbedding.E n))
    (z u v : CriticalEmbedding.E n) (j : ℕ) {δ a K eps : ℝ} (positive : 0 < a)
    (width : 0 ≤ δ) (small : eps ≤ 1/2) (paid : K*a^(7/8:ℝ) ≤ eps)
    (old : Nonempty (QuarticComponentJet (fun y => (continuum y-frozen y) u v) z j δ
      ((2*eps*a^(9/8:ℝ))*(‖u‖*‖v‖))))
    (difference : Nonempty (QuarticComponentJet (fun y => (frozen y-measured y) u v) z j δ
      ((K*a^(2:ℝ))*(‖u‖*‖v‖)))) :
    (2*eps+eps)+eps ≤ 3 ∧
    Nonempty (QuarticComponentJet (fun y => (continuum y-measured y) u v) z j δ
      (((2*eps+eps)*a^(9/8:ℝ))*(‖u‖*‖v‖))) := by
  have discount : K*a^(2:ℝ) ≤ eps*a^(9/8:ℝ) := by
    have bound := mul_le_mul_of_nonneg_right paid (Real.rpow_pos_of_pos positive (9/8)).le
    rw [mul_assoc,← Real.rpow_add positive,show (7/8:ℝ)+9/8=2 by norm_num] at bound
    exact bound
  have eq : (fun y => (continuum y-measured y) u v) =
      (fun y => (continuum y-frozen y) u v) + (fun y => (frozen y-measured y) u v) := by
    funext y
    simp only [Pi.add_apply,ContinuousLinearMap.sub_apply,sub_add_sub_cancel]
  refine ⟨by linarith only [small],?_⟩
  rw [eq]
  refine registered_two_components width old difference ?_
  rw [←add_mul,add_mul (2*eps) eps]
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl discount)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))

#print axioms registered_measured_diagonal_change

/-- Use the actual measured positions throughout the first return. The two
comparison prices are independent so that a change of measured positions
can be charged on its observed diagonal. No equality of the actual fields
with the frozen Gaussian family is required. -/
theorem ReachedGaussianPartition.registered_measured_first_mean_data
    {q : ℕ} {Idx F : Type*} [DecidableEq L] [Fintype Idx] [DecidableEq Idx]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) tensor metric
      (law (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R)
    (dual : Module.Basis Idx ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis : Module.Basis Idx ℝ F)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ) (stage m order p J : ℕ)
    (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts)
    (scalar t : ℝ) (hw : 0 < t/128) (bumps : E₀.PhysicalBumps R (t/128))
    (count : ℕ) (counts : ∀ x : M, (R x).packet.count ≤ count)
    (rate value mass joint : ℝ) (positive : 0 < rate) (mpos : 1 ≤ mass)
    (B K : ℝ) (fee : ℕ → ℝ × ℝ)
    (rows : ∀ x : M, PurchasedNormalRowBounds (R x).normal metric J (R x).packet.window t B K)
    (coarse : Real.sqrt (site.amplitude^(blockExponent stage)) ≤ t/128)
    (exp : blockExponent stage ≤ site.exponent) (loss : (raw.mean 0).loss = 0) :
    let N := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc
    let w : {s : ℝ // 0 < s} := ⟨t/128,hw⟩
    let C := registeredFirstSourcePrice h tensor site.atlas ⟨site.window,site.closed,site.inside⟩
      p N count rate value mass joint positive B K fee
    N+p+5 ≤ J → C ≤ ((raw.mean 0).coefficient:ℝ) →
    (∀ x : M, (R x).ground.cut = physicalGroundCutoff n ∧
      (R x).packet.PolynomialGaussianBounds r rate value ∧
      ((compactMaterialHaar (R x).packet.commonBody (R x).packet.commonHaar).real univ ≤ mass ∧
        ∀ a, ((R x).packet.density a:ℝ) ≤ mass) ∧
      ∀ Z ⊆ (R x).packet.window, (R x).packet.JointCoefficientPrice J w Z joint) →
    (∀ k ≤ J, ∀ i : ↥E₀.labels, let O := (E₀.equation R i).domain
      let target := E₀.sharedTargets R order scalar k
      WeightedJetBound (J-k) w O (fun z ↦ (w:ℝ)^k • target.chartRead i z) (fee k).1 ∧
      ∀ a, WeightedJetBound (J-k) w O (fun z ↦ (w:ℝ)^k •
        target.densityRead R E₀ order k scalar i a z) (fee k).2) →
    ∀ (chart : L → M),
    (∀ i, (site.atlas.chart i).toPartialEquiv = extChartAt 𝓘(ℝ,CriticalEmbedding.E n) (chart i)) →
    (∀ i, originalCutoffBody site.atlas chart i ⊆ interior (site.window i)) →
    ∀ (step : {s : ℝ // 0 < s})
      (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
        OriginalAngularAtoms (E₀.gaussian R order i).law₀)
      (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
        GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
      (continuum : L → CriticalEmbedding.E n → ChartForm (CriticalEmbedding.E n)) (sampling eps : ℝ),
    let win : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let params := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) tensor dual basis site.atlas win stage m rates raw
    site.exponent = blockExponent stage + 2*params.β →
    ((N+3:ℕ):ℝ≥0)*(raw.mean 0).coefficient ≤ raw.meanMovement 0 →
    (raw.meanMovement 0:ℝ)*site.amplitude^(1/40:ℝ) ≤ 3 →
    sampling+eps ≤ (raw.meanError 0:ℝ) →
    let d := Real.sqrt site.δ
    (∀ o : L, let ob := site.chart o
      let physical := continuum o
      let sampled := fun z ↦ ∑ i : ↥E₀.labels, ∑ l, (atoms i l).diagonal (prim i l) ob z
      let leading := chartTensorField ob site.demand.val - chartTensorField ob
        (linearStrain (I:=𝓘(ℝ,CriticalEmbedding.E n)) site.σ site.reference
          (E₀.triangleMean R order p scalar d).field)
      ∀ z ∈ site.obs o, ∀ k ≤ N, ∀ u v : CriticalEmbedding.E n,
        Nonempty (QuarticComponentJet (fun y ↦ (physical y-sampled y) u v) z k site.δ
          ((sampling*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖))) ∧
        Nonempty (QuarticComponentJet (fun y ↦ (leading y-physical y) u v) z k site.δ
          ((eps*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖)))) →
    ∀ waves : (Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))),
      Fin (atoms j.1 j.2).count) → ℝ,
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim waves,sampledPrimaryLabel⟩
    Nonempty (MaterialGridMeanData (q:=q) tensor dual basis site phase wave stage m rates (registeredFirstMovement raw)
      U U U (0:Fin 2).castSucc) := by
  intro N w C enough bought rooms targets chart charted cover step atoms prim continuum sampling eps
    win params width movement gate budget d components waves U
  have inside (o : L) : site.obs o ⊆ CenteredGaussianMenu.sourceInterior site o :=
    observed_inside_physical_source site chart charted cover o
  obtain ⟨source⟩ := E₀.registered_first_mean_sources (q:=q) R dual basis phase wave
    stage m order p J rates raw scalar t hw bumps count counts rate value mass joint positive mpos
    B K fee rows coarse exp loss enough bought rooms targets
  let I₁ := Fin (p+1) × ↥E₀.labels
  let enum : Fin (Fintype.card I₁) ≃ I₁ := (Fintype.equivFin I₁).symm
  let means := fun a : Fin (Fintype.card I₁) ↦
    let P := E₀.triangleFields R order p scalar (enum a).1 (enum a).2
    let gain := d^(enum a).1.val
    (⟨gain • P.field,P.smooth.const_smul gain⟩ : QuarticMeanField n M)
  let price : ℝ≥0 := ((N+3:ℕ):ℝ≥0)*(raw.mean 0).coefficient
  have paid : (price:ℝ)*site.amplitude^(1/40:ℝ) ≤ 3 :=
    (mul_le_mul_of_nonneg_right (show (price:ℝ) ≤ (raw.meanMovement 0:ℝ) from movement)
      (Real.rpow_nonneg site.positive.le _)).trans gate
  have assembled : (finiteNormalMean Finset.univ means).field =
      (E₀.triangleMean R order p scalar d).field := by
    let F := E₀.triangleFields R order p scalar
    let f := fun a : I₁ ↦ d^a.1.val • (F a.1 a.2).field
    change (∑ a, f (enum a)) = _
    rw [enum.sum_comp]
    change (∑ a : Fin (p+1) × ↥E₀.labels, f a) = _
    rw [Fintype.sum_prod_type]
    change (∑ j : Fin (p+1), ∑ i : ↥E₀.labels, d^j.val • (F j i).field) =
      ∑ j : Fin (p+1), d^j.val • (∑ i : ↥E₀.labels, (F j i).field)
    simp only [Finset.smul_sum]
  refine registered_reprice_first_mean (q:=q) tensor dual basis site phase wave stage m rates raw U
    (originalSiteLatticeWeight_grid_mean (q:=q) tensor dual basis site phase wave
      stage m rates raw means source atoms prim waves continuum width loss movement ?_)
    price (fun _ _ => rfl) paid
  intro o z hz k hk u v
  obtain ⟨first,⟨second⟩⟩ := components o z hz k hk u v
  let e:=site.chart o
  let size:=‖u‖*‖v‖
  let hpow:=site.amplitude^(9/8:ℝ)
  refine ⟨(sampling)*hpow*size,eps*hpow*size,?_,?_,?_⟩
  · change (sampling)*hpow*size+eps*hpow*size≤
      ((raw.meanError 0:ℝ)*site.amplitude^(1+1/8:ℝ))*size
    rw [show (1+1/8:ℝ)=9/8 by norm_num,←add_mul,←add_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right budget
      (Real.rpow_nonneg site.positive.le _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  · simpa only [Pi.sub_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.sum_apply] using first
  · let supplied:=fun y=>quarticPacketComponent e u v site.demand.val y-
      quarticPacketComponent e u v (linearStrain (I:=𝓘(ℝ,CriticalEmbedding.E n)) site.slope site.G
        (finiteNormalMean Finset.univ means).field) y-continuum o y u v
    let expected:=fun y=>(chartTensorField e site.demand.val y-chartTensorField e
      (linearStrain (I:=𝓘(ℝ,CriticalEmbedding.E n)) site.σ site.reference (E₀.triangleMean R order p scalar d).field) y-continuum o y) u v
    have target:z∈e.target:=(interior_subset (inside o hz)).1
    let V:=second.window∩e.target
    have vo:IsOpen V:=second.isOpen.inter e.open_target
    have here:z∈V:=⟨second.mem,target⟩
    have same:EqOn supplied expected V:=by
      intro y hy
      have strain:=mixed_divided_strain_observer site (E₀.triangleMean R order p scalar d) e
        (nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale) hy.2
      have val : quarticPacketComponent e u v (linearStrain (I:=𝓘(ℝ,CriticalEmbedding.E n)) site.slope site.G
        (finiteNormalMean Finset.univ means).field) y =
        (chartTensorField e (linearStrain (I:=𝓘(ℝ,CriticalEmbedding.E n)) site.σ site.reference (E₀.triangleMean R order p scalar d).field) y) u v := by
        rw [assembled]
        exact congrArg (fun A:ChartForm (CriticalEmbedding.E n)=>A u v) strain
      dsimp only [expected,supplied,ContinuousLinearMap.sub_apply]
      exact congrArg (fun b:ℝ=>quarticPacketComponent e u v site.demand.val y-b-continuum o y u v) val
    change Nonempty (QuarticComponentJet supplied z k site.δ _)
    refine ⟨⟨V,vo,here,?_,?_⟩⟩
    · exact (second.reg.mono (show V⊆second.window from inter_subset_left)).congr_of_mem (fun _ hy=>same hy) here
    · rw [same.iteratedFDerivWithin (𝕜:=ℝ) k here]
      exact second.restrict_bound vo here

#print axioms ReachedGaussianPartition.registered_measured_first_mean_data

/-- At the installed amplitude this is the lower-priced form of the
same first mean. The finite summands keep their exact individual jets. -/
theorem ReachedGaussianPartition.registered_fixed_first_mean_data
    {q : ℕ} {Idx F : Type*} [DecidableEq L] [Fintype Idx] [DecidableEq Idx]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) tensor metric
      (law (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R)
    (dual : Module.Basis Idx ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis : Module.Basis Idx ℝ F)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ) (stage m order p J : ℕ)
    (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts)
    (scalar t : ℝ) (hw : 0 < t/128) (bumps : E₀.PhysicalBumps R (t/128))
    (count : ℕ) (counts : ∀ x : M, (R x).packet.count ≤ count)
    (rate value mass joint : ℝ) (positive : 0 < rate) (mpos : 1 ≤ mass)
    (B K : ℝ) (fee : ℕ → ℝ × ℝ)
    (rows : ∀ x : M, PurchasedNormalRowBounds (R x).normal metric J (R x).packet.window t B K)
    (coarse : Real.sqrt (site.amplitude^(blockExponent stage)) ≤ t/128)
    (exp : blockExponent stage ≤ site.exponent) (loss : (raw.mean 0).loss = 0) :
    let N := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc
    let w : {s : ℝ // 0 < s} := ⟨t/128,hw⟩
    let C := registeredFirstSourcePrice h tensor site.atlas ⟨site.window,site.closed,site.inside⟩
      p N count rate value mass joint positive B K fee
    N+p+5 ≤ J → C ≤ ((raw.mean 0).coefficient:ℝ) →
    (∀ x : M, (R x).ground.cut = physicalGroundCutoff n ∧
      (R x).packet.PolynomialGaussianBounds r rate value ∧
      ((compactMaterialHaar (R x).packet.commonBody (R x).packet.commonHaar).real univ ≤ mass ∧
        ∀ a, ((R x).packet.density a:ℝ) ≤ mass) ∧
      ∀ Z ⊆ (R x).packet.window, (R x).packet.JointCoefficientPrice J w Z joint) →
    (∀ k ≤ J, ∀ i : ↥E₀.labels, let O := (E₀.equation R i).domain
      let target := E₀.sharedTargets R order scalar k
      WeightedJetBound (J-k) w O (fun z ↦ (w:ℝ)^k • target.chartRead i z) (fee k).1 ∧
      ∀ a, WeightedJetBound (J-k) w O (fun z ↦ (w:ℝ)^k •
        target.densityRead R E₀ order k scalar i a z) (fee k).2) →
    ∀ (chart : L → M),
    (∀ i, (site.atlas.chart i).toPartialEquiv = extChartAt 𝓘(ℝ,CriticalEmbedding.E n) (chart i)) →
    (∀ i, originalCutoffBody site.atlas chart i ⊆ interior (site.window i)) →
    ∀ (par : PhysicalFeedbackParameters n stage)
      (fine : site.exponent = blockExponent stage + 2*par.β)
      (step : {s : ℝ // 0 < s})
      (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
        OriginalAngularAtoms (E₀.gaussian R order i).law₀) (eps : ℝ),
    let win : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let params := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) tensor dual basis site.atlas win stage m rates raw
    site.exponent = blockExponent stage + 2*params.β →
    ((N+3:ℕ):ℝ≥0)*(raw.mean 0).coefficient ≤ raw.meanMovement 0 →
    (raw.meanMovement 0:ℝ)*site.amplitude^(1/40:ℝ) ≤ 3 →
    2*eps+eps ≤ (raw.meanError 0:ℝ) →
    let band : site.exponent = blockExponent stage ∨ site.exponent = blockExponent stage+2*par.β :=
      Or.inr fine
    let d := Real.sqrt site.δ
    let prim := fun i ↦ E₀.chargedGridPrimary R order p scalar par band i d step
    (∀ o : L, let ob := site.chart o
      let physical := fun z ↦ ∑ i : ↥E₀.labels,
        chartTensorField ob (E₀.integratedRoomTensor R order p scalar par band i d).val z
      let sampled := fun z ↦ ∑ i : ↥E₀.labels, ∑ l, (atoms i l).diagonal (prim i l) ob z
      let leading := chartTensorField ob site.demand.val - chartTensorField ob
        (linearStrain (I:=𝓘(ℝ,CriticalEmbedding.E n)) site.σ site.reference
          (E₀.triangleMean R order p scalar d).field)
      ∀ z ∈ site.obs o, ∀ k ≤ N, ∀ u v : CriticalEmbedding.E n,
        Nonempty (QuarticComponentJet (fun y ↦ (physical y-sampled y) u v) z k site.δ
          ((2*eps*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖))) ∧
        Nonempty (QuarticComponentJet (fun y ↦ (leading y-physical y) u v) z k site.δ
          ((eps*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖)))) →
    ∀ waves : (Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))),
      Fin (atoms j.1 j.2).count) → ℝ,
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim waves,sampledPrimaryLabel⟩
    Nonempty (MaterialGridMeanData (q:=q) tensor dual basis site phase wave stage m rates (registeredFirstMovement raw)
      U U U (0:Fin 2).castSucc) := by
  intro N w C enough bought rooms targets chart charted cover par fine step atoms eps win params
    width movement gate budget band d prim components waves U
  let continuum := fun o : L => fun z : CriticalEmbedding.E n => ∑ i : ↥E₀.labels,
    chartTensorField (site.chart o) (E₀.integratedRoomTensor R order p scalar par band i d).val z
  exact E₀.registered_measured_first_mean_data (q:=q) R dual basis phase wave stage m order p J
    rates raw scalar t hw bumps count counts rate value mass joint positive mpos B K fee rows
    coarse exp loss enough bought rooms targets chart charted cover step atoms prim continuum
    (2*eps) eps width movement gate budget components waves

#print axioms ReachedGaussianPartition.registered_fixed_first_mean_data

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end
