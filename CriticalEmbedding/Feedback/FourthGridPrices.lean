import CriticalEmbedding.Feedback.FourthWindowCosts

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

private def FourthBound (f : ℝ → ℝ) : Prop := ∃ C ≥ (0:ℝ), ∀ a ≥ (1:ℝ), |f a| ≤ a*C

private theorem fourth_fixed (c : ℝ) : FourthBound (fun _ ↦ c) :=
  ⟨|c|,abs_nonneg _,fun _ h ↦ le_mul_of_one_le_left (abs_nonneg _) h⟩

private theorem fourth_variable (c : ℝ) : FourthBound (fun a ↦ a*c) := by
  refine ⟨|c|,abs_nonneg _,?_⟩
  intro a ha
  rw [abs_mul,abs_of_nonneg (zero_le_one.trans ha)]

private theorem fourth_left (c : ℝ) {f : ℝ → ℝ} (h : FourthBound f) :
    FourthBound (fun a ↦ c*f a) := by
  obtain ⟨C,hC,upper⟩ := h
  refine ⟨|c| * C,mul_nonneg (abs_nonneg _) hC,?_⟩
  intro a ha
  rw [abs_mul,mul_left_comm a]
  exact mul_le_mul_of_nonneg_left (upper a ha) (abs_nonneg _)

private theorem fourth_right (c : ℝ) {f : ℝ → ℝ} (h : FourthBound f) :
    FourthBound (fun a ↦ f a*c) := by
  simp only [mul_comm _ c]
  exact fourth_left c h

private theorem fourth_absolute {f : ℝ → ℝ} (h : FourthBound f) :
    FourthBound (fun a ↦ |f a|) := by
  simpa only [FourthBound,abs_abs] using h

private theorem fourth_add {f g : ℝ → ℝ} (hf : FourthBound f) (hg : FourthBound g) :
    FourthBound (fun a ↦ f a+g a) := by
  obtain ⟨C,hC,upper⟩ := hf
  obtain ⟨«D»,hD,other⟩ := hg
  refine ⟨C+«D»,add_nonneg hC hD,?_⟩
  intro a ha
  rw [mul_add]
  exact (abs_add_le _ _).trans (add_le_add (upper a ha) (other a ha))

private theorem fourth_max {f g : ℝ → ℝ} (hf : FourthBound f) (hg : FourthBound g) :
    FourthBound (fun a ↦ max (f a) (g a)) := by
  obtain ⟨C,hC,upper⟩ := hf
  obtain ⟨«D»,hD,other⟩ := hg
  refine ⟨max C «D»,hC.trans (le_max_left _ _),?_⟩
  intro a ha
  rw [mul_max_of_nonneg _ _ (zero_le_one.trans ha)]
  rcases le_total (f a) (g a) with le|ge
  · rw [max_eq_right le]
    exact (other a ha).trans (le_max_right _ _)
  · rw [max_eq_left ge]
    exact (upper a ha).trans (le_max_left _ _)

private theorem fourth_sum {I : Type*} [Fintype I] {f : I → ℝ → ℝ}
    (h : ∀ i, FourthBound (f i)) : FourthBound (fun a ↦ ∑ i, f i a) := by
  unfold FourthBound at h
  choose C nn paid using h
  refine ⟨∑ i,C i,Finset.sum_nonneg (fun i _ ↦ nn i),?_⟩
  intro a ha
  rw [Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ ↦ paid i a ha))

private theorem fourth_grid_basis_price {n : ℕ} (p N mesh count : ℕ) (i j : Fin n)
    (amp mass joint rate cap ν : ℝ) (hr : 0 < rate) (hν : 0 < ν) (fee : ℕ → ℝ) :
    FourthBound (fun gain ↦ physicalFrozenGridBasisFee p N mesh count i j amp mass joint rate cap ν
      hr hν (fun k ↦ gain*fee k)) := by
  unfold physicalFrozenGridBasisFee
  apply fourth_left
  apply fourth_sum
  intro b
  apply fourth_sum
  intro s
  apply fourth_right
  apply fourth_left
  exact fourth_add (fourth_fixed _) (fourth_left _ (fourth_variable _))

private theorem fourth_primary_basis_price {n : ℕ} (p N count : ℕ) (i j : Fin n)
    (amp mass joint rate cap ν : ℝ) (hr : 0 < rate) (hν : 0 < ν) (fee : ℕ → ℝ) :
    FourthBound (fun gain ↦ physicalTriangleBasisFee p N count i j amp mass joint rate cap ν
      hr hν (fun k ↦ gain*fee k)) := by
  unfold physicalTriangleBasisFee physicalPaddedTaylorPrice
  apply fourth_add
  · apply fourth_left
    apply fourth_sum
    intro b
    apply fourth_absolute
    apply fourth_right
    exact fourth_add (fourth_fixed _) (fourth_left _ (fourth_variable _))
  · apply fourth_sum
    intro b
    apply fourth_sum
    intro s
    apply fourth_left
    apply fourth_right
    exact fourth_add (fourth_fixed _) (fourth_left _ (fourth_absolute (fourth_variable _)))
variable {n h : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]

open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers

private theorem fourth_primary_price (atlas : BufferedScalarAtlas L n M)
    (geometry : MixedPriceGeometry atlas) (p N count : ℕ)
    (mass joint rate cap ν : ℝ) (hr : 0 < rate) (hν : 0 < ν) (fee : ℕ → ℝ) :
    FourthBound (fun gain ↦ physicalPositivePrimaryFee atlas geometry p N count mass joint rate cap ν
      hr hν (fun k ↦ gain*fee k)) := by
  unfold physicalPositivePrimaryFee
  apply fourth_left
  apply fourth_left
  apply fourth_sum
  intro pair
  exact fourth_absolute (fourth_primary_basis_price _ _ _ _ _ _ _ _ _ _ _ _ _ fee)

private theorem fourth_grid_price (p N mesh count : ℕ) (amp transition rate cap ν mass joint : ℝ)
    (hr : 0 < rate) (hν : 0 < ν) (fee : ℕ → ℝ) (overlap : ℕ) :
    FourthBound (fun gain ↦ physicalFrozenGridObserverFee n p N mesh count amp transition rate cap ν
      mass joint hr hν (fun k ↦ gain*fee k) overlap) := by
  unfold physicalFrozenGridObserverFee
  apply fourth_left
  apply fourth_left
  apply fourth_sum
  intro pair
  exact fourth_absolute (fourth_grid_basis_price _ _ _ _ _ _ _ _ _ _ _ _ _ _ fee)

private theorem fourth_movement_price (h : ℕ) (tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (atlas : BufferedScalarAtlas L n M) (geometry : MixedPriceGeometry atlas) (p N count : ℕ)
    (rate cap mass joint : ℝ) (hr : 0 < rate) (B K : ℝ) (price fee : ℕ → ℝ) :
    FourthBound (fun gain ↦ registeredFirstMeanPrice h tensor atlas geometry p N count
      rate cap mass joint hr B K (fun k ↦ (gain*price k,gain*fee k))) := by
  unfold registeredFirstMeanPrice
  apply fourth_max
  · apply fourth_left
    apply fourth_sum
    intro j
    apply fourth_absolute
    apply fourth_left
    apply fourth_add
    · exact fourth_left _ (fourth_variable _)
    · apply fourth_left
      apply fourth_right
      exact fourth_add (fourth_fixed _) (fourth_left _ (fourth_absolute (fourth_variable _)))
  · apply fourth_left
    apply fourth_left
    apply fourth_sum
    intro j
    apply fourth_absolute
    apply fourth_left
    apply fourth_add
    · exact fourth_left _ (fourth_variable _)
    · apply fourth_left
      apply fourth_right
      exact fourth_add (fourth_fixed _) (fourth_left _ (fourth_absolute (fourth_variable _)))

/-- All three prices precede the normalization, the mesh step, the
rooms and the feedback history. Their growth is at most linear in
the one multiplicative normalization of the fourth demand. -/
theorem exists_registered_fourth_grid_prices (h : ℕ)
    (tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (atlas : BufferedScalarAtlas L n M) (geometry : MixedPriceGeometry atlas)
    (p N mesh count : ℕ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (mass joint rate cap : ℝ) (hr : 0 < rate) (B K : ℝ) (price fee : ℕ → ℝ) :
    ∃ bound ≥ (0:ℝ), ∀ gain ≥ (1:ℝ),
      physicalFrozenGridPairFee atlas geometry p N mesh count par mass joint rate cap
        hr (fun k ↦ gain*fee k) ≤ gain*bound ∧
      physicalPositivePrimaryPairFee atlas geometry p N count par mass joint rate cap
        hr (fun k ↦ gain*fee k) ≤ gain*bound ∧
      registeredFirstMeanPrice h tensor atlas geometry p N count rate cap mass joint hr B K
        (fun k ↦ (gain*price k,gain*fee k)) ≤ gain*bound := by
  have gr : FourthBound (fun gain ↦ physicalFrozenGridPairFee atlas geometry p N mesh count
      par mass joint rate cap hr (fun k ↦ gain*fee k)) := by
    unfold physicalFrozenGridPairFee
    apply fourth_max (fourth_fixed _)
    apply fourth_max
    · exact fourth_grid_price (n:=n) p N mesh count _ _ rate cap _ mass joint hr _ fee _
    · exact fourth_grid_price (n:=n) p N mesh count _ _ rate cap _ mass joint hr _ fee _
  have ct : FourthBound (fun gain ↦ physicalPositivePrimaryPairFee atlas geometry p N count
      par mass joint rate cap hr (fun k ↦ gain*fee k)) := by
    unfold physicalPositivePrimaryPairFee
    apply fourth_max (fourth_fixed _)
    apply fourth_max
    · exact fourth_primary_price atlas geometry p N count mass joint rate cap _ hr _ fee
    · exact fourth_primary_price atlas geometry p N count mass joint rate cap _ hr _ fee
  have mv := fourth_movement_price h tensor atlas geometry p N count rate cap mass joint hr B K price fee
  obtain ⟨c,nn,paid⟩ := fourth_max gr (fourth_max ct mv)
  refine ⟨c,nn,?_⟩
  intro gain positive
  have total := (le_abs_self _).trans (paid gain positive)
  exact ⟨(max_le_iff.mp total).1,max_le_iff.mp (max_le_iff.mp total).2⟩

#print axioms exists_registered_fourth_grid_prices

/-- A single coefficient dominates all gains of at least one.
These operations also apply to the signed fourth remainder. -/
def RegisteredFourthGrowth (f : ℝ → ℝ) : Prop :=
  ∃ C ≥ (0:ℝ), ∀ g ≥ (1:ℝ), |f g| ≤ g*C

namespace RegisteredFourthGrowth

theorem fixed (c : ℝ) : RegisteredFourthGrowth (fun _ => c) := fourth_fixed c

theorem left (c : ℝ) {f : ℝ → ℝ} (hf : RegisteredFourthGrowth f) :
    RegisteredFourthGrowth (fun g => c*f g) := fourth_left c hf

theorem right (c : ℝ) {f : ℝ → ℝ} (hf : RegisteredFourthGrowth f) :
    RegisteredFourthGrowth (fun g => f g*c) := fourth_right c hf

theorem absolute {f : ℝ → ℝ} (hf : RegisteredFourthGrowth f) :
    RegisteredFourthGrowth (fun g => |f g|) := fourth_absolute hf

theorem add {f k : ℝ → ℝ} (hf : RegisteredFourthGrowth f) (hk : RegisteredFourthGrowth k) :
    RegisteredFourthGrowth (fun g => f g+k g) := fourth_add hf hk

theorem sup {f k : ℝ → ℝ} (hf : RegisteredFourthGrowth f) (hk : RegisteredFourthGrowth k) :
    RegisteredFourthGrowth (fun g => max (f g) (k g)) := fourth_max hf hk

theorem sum {I : Type*} [Fintype I] {f : I → ℝ → ℝ}
    (hf : ∀ i, RegisteredFourthGrowth (f i)) :
    RegisteredFourthGrowth (fun g => ∑ i, f i g) := fourth_sum hf

theorem range (k : ℕ) {f : ℕ → ℝ → ℝ} (hf : ∀ i, RegisteredFourthGrowth (f i)) :
    RegisteredFourthGrowth (fun g => ∑ i ∈ Finset.range k, f i g) := by
  have same (g) : (∑ i : Fin k, f i.val g) = ∑ i ∈ Finset.range k, f i g :=
    Fin.sum_univ_eq_sum_range (fun j => f j g) k
  simpa only [same] using (sum (f:=fun i : Fin k => f i.val) (fun i => hf i.val))

end RegisteredFourthGrowth

private theorem fourth_density_factor {density : ℝ → ℝ} (hd : FourthBound density)
    (mass K T c : ℝ) :
    FourthBound (fun g ↦ (1+mass)*(max 1 (mass*density g)*K)*T*c) :=
  fourth_right c (fourth_right T (fourth_left (1+mass)
    (fourth_right K (fourth_max (fourth_fixed 1) (fourth_left mass hd)))))

theorem registered_fourth_ground_growth (mass : ℝ) (density : ℝ → ℝ)
    (joint rate value ν : ℝ) (positive : 0 < rate) (posν : 0 < ν)
    (test : Fin n) (slot : (CriticalEmbedding.E n × CriticalEmbedding.E n) ⊕
      Option (CriticalEmbedding.E n)) (J q : ℕ)
    (hd : ∃ C ≥ (0:ℝ), ∀ g ≥ (1:ℝ), |density g| ≤ g*C) :
    ∃ C ≥ (0:ℝ), ∀ g ≥ (1:ℝ),
      |physicalGroundTaylorFee mass (density g) joint rate value ν positive posν test slot J q| ≤ g*C := by
  change FourthBound (fun g ↦
    physicalGroundTaylorFee mass (density g) joint rate value ν positive posν test slot J q)
  dsimp only [physicalGroundTaylorFee]
  exact fourth_density_factor (density:=density) hd mass _ _ _

theorem registered_fourth_width_growth (mass : ℝ) (density : ℝ → ℝ)
    (joint rate value : ℝ) (positive : 0 < rate)
    (test : Fin n) (slot : (CriticalEmbedding.E n × CriticalEmbedding.E n) ⊕
      Option (CriticalEmbedding.E n)) (J l : ℕ)
    (hd : ∃ C ≥ (0:ℝ), ∀ g ≥ (1:ℝ), |density g| ≤ g*C) :
    ∃ C ≥ (0:ℝ), ∀ g ≥ (1:ℝ),
      |physicalWidthCoefficientFee mass (density g) joint rate value positive test slot J l| ≤ g*C := by
  change FourthBound (fun g ↦
    physicalWidthCoefficientFee mass (density g) joint rate value positive test slot J l)
  dsimp only [physicalWidthCoefficientFee]
  exact fourth_density_factor (density:=density) hd mass _ _ _

#print axioms registered_fourth_ground_growth
#print axioms registered_fourth_width_growth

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

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Key" => (ℕ⊕ℕ)
local notation "Weight" => MixedPhysicalWeight Key n M
local notation "Site" => MixedPhysicalSite Key L n M

open Installation.PolarGap

/-- Prices for one unit of normalized fourth forcing, in the same
template coordinates as the two old stages. -/
def registeredFourthPrices
    (tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (atlas : BufferedScalarAtlas L n M) (geometry : MixedPriceGeometry atlas)
    (J count : ℕ) (mass joint rate value cap γ slow : ℝ) (positive : 0 < rate) (hγ : 0 < γ) :
    ℝ × (ℕ → ℝ) × (ℕ → ℝ) :=
    let initial := ‖integerFeedbackStressRead tensor‖*1
    let reserve := (exists_registered_fourth_reserve (StrongDual ℝ S) n count cap γ hγ).choose
    let base := reserve*(1+initial)
    let A := fun k ↦ (compact_material_native_transition_price atlas.chart atlas.smoothChart
      geometry.window (fun l ↦ (geometry.closed l).isCompact) geometry.inside (k+1)).choose
    let ampFee := fun k ↦ materialNativeAmplitudePrice atlas geometry (k+1)
    let sheet := fun k : ℕ ↦ (2:ℝ)^k*((k.factorial:ℝ)*materialSheetPrice
      (StrongDual ℝ S) n count cap γ hγ k*slow^k)
    let tensorFee := fun k b ↦ materialTensorPullbackPrice k (A k)*
      nativeMaterialCoefficientPrice n count k b (ampFee k) mass joint rate value positive
    let reader := ‖integerFeedbackStressRead tensor‖*(physicalMaterialOverlap (n:=n) M L:ℝ)
    let early := materialFeedbackPrice |initial| |mass| |reader| (fun j ↦ |sheet j|)
      (fun j k ↦ |tensorFee j k|) base J
    let density := fun k ↦ |sheet (J-k)| * max ‖base‖ (early k)
    (base,early,density)

/-- An independent smallness threshold pays the normalized tail and
all three fourth prices. It uses just the early prices and the four
fees supplied by an installation. -/
theorem exists_registered_fourth_threshold (h : ℕ)
    (tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (atlas : BufferedScalarAtlas L n M) (geometry : MixedPriceGeometry atlas)
    (p N mesh count : ℕ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (mass joint rate value cap γ slow : ℝ) (hr : 0 < rate) (hγ : 0 < γ) (B K : ℝ) :
    ∃ threshold > (0:ℝ), ∀ a > (0:ℝ), a ≤ threshold →
      let prices := registeredFourthPrices tensor atlas geometry (N+p+5) count mass joint rate value
        cap (γ/2) slow hr (half_pos hγ)
      let early := prices.2.1
      let fee := prices.2.2
      a^(fourthExitSlope stage)*(∑ s : Fin p, |fee (s.val+1)|) ≤ 1/2 ∧
      ∃ bound ≥ (0:ℝ), bound*a^(1/40:ℝ) ≤ 1/2 ∧ ∀ gain ≥ (1:ℝ),
        physicalFrozenGridPairFee atlas geometry p N mesh count par.secondary mass joint rate value
          hr (fun k ↦ gain*fee k) ≤ gain*bound ∧
        physicalPositivePrimaryPairFee atlas geometry p N count par.secondary mass joint rate value
          hr (fun k ↦ gain*fee k) ≤ gain*bound ∧
        registeredFirstMeanPrice h tensor atlas geometry p N count rate value mass joint hr B K
          (fun k ↦ (gain*early k,gain*fee k)) ≤ gain*bound := by
  let prices := registeredFourthPrices tensor atlas geometry (N+p+5) count mass joint rate value
    cap (γ/2) slow hr (half_pos hγ)
  let tail := ∑ s : Fin p, |prices.2.2 (s.val+1)|
  have nn : 0 ≤ tail := Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)
  obtain ⟨b,hb,buy⟩ := exists_registered_fourth_grid_prices h tensor atlas geometry p N mesh count
    par.secondary mass joint rate value hr B K prices.2.1 prices.2.2
  have t₁ := fixedSourceThreshold_spec nn (fourthExitSlope_spec stage).1
    (by norm_num : (0:ℝ)<1/2)
  have t₂ := fixedSourceThreshold_spec hb (by norm_num : (0:ℝ)<1/40)
    (by norm_num : (0:ℝ)<1/2)
  refine ⟨min (fixedSourceThreshold tail (fourthExitSlope stage) (1/2))
    (fixedSourceThreshold b (1/40) (1/2)),lt_min t₁.1 t₂.1,?_⟩
  intro a ha entry prices' early fee
  have first := t₁.2.2 a 1 ha (entry.trans (min_le_left _ _)) one_pos le_rfl 1 le_rfl tail nn le_rfl
  have second := t₂.2.2 a 1 ha (entry.trans (min_le_right _ _)) one_pos le_rfl 1 le_rfl b hb le_rfl
  simp only [one_mul,mul_one,pow_one] at first second
  rw [mul_comm] at second
  exact ⟨first,b,hb,second,buy⟩

#print axioms exists_registered_fourth_threshold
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

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Key" => (ℕ⊕ℕ)
local notation "Weight" => MixedPhysicalWeight Key n M
local notation "Site" => MixedPhysicalSite Key L n M

open Installation.PolarGap

private theorem fourth_weight_restrict {«D» V : Type*}
    [NormedAddCommGroup «D»] [NormedSpace ℝ «D»] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : «D» → V} {U Z : Set «D»} {J J₀ : ℕ} {w : Pos} {B : ℝ}
    (order : J ≤ J₀) (sub : Z ⊆ U) (price : WeightedJetBound J₀ w U f B) :
    WeightedJetBound J w Z f B :=
  ⟨price.1,fun k hk z hz ↦ price.2 k (hk.trans order) z (sub hz)⟩

section FourthReceipt
variable {site : MixedPhysicalSite (ℕ⊕ℕ) L n M}
  {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {metric : S ≃L[ℝ] StrongDual ℝ S}
  {r : ℝ}
variable {Hh : Type*} {i : L} {x : M}
    {laws : Hh → ∀ k, Measure (NativeMarkSource 96 k)}
    {bodies : Hh → ∀ k, Set (NativeMarkSource 96 k)}
    (A : OriginalSpatialSiteRoom (h:=h) site i tensor metric laws bodies r x)

/-- The original individual room before its partition is discarded.
Only the interior geometry and raw template data are needed in addition
to the normal, Gaussian and joint quotes. -/
def OriginalSpatialSiteRoom.FourthReceipt (J count : ℕ) (v : Pos)
    (t cap γ slow : ℝ) : Prop :=
  A.radius = t/4 ∧
  Metric.closedBall A.center (2*A.radius) ⊆ CenteredGaussianMenu.sourceInterior site i ∧
  A.active ⊆ site.obs i ∧
  ∃ m : ℕ, ∃ f : Fin m ≃ Fin A.packet.count, m ≤ count ∧
    (∀ z ∈ A.active, ‖A.packet.templateRaw f z‖ ≤ cap) ∧
    (∀ z ∈ A.active, ∀ a : Fin m, ∀ u : X, ‖u‖ = 1 →
      let p := A.packet.templateRaw f z a
      ∃ j, γ/2 ≤ inner ℝ (p.2.1 (p.1 j)) u) ∧
    WeightedJetBound J v A.active (A.packet.templateRaw f) slow

theorem OriginalSpatialSiteRoom.fourth_receipt_fit {J count : ℕ} {v w : Pos}
    {t cap γ slow : ℝ} (receipt : A.FourthReceipt J count v t cap γ slow)
    (length : 128*(w:ℝ) ≤ t) : 32*(w:ℝ) ≤ A.radius := by
  rw [receipt.1]
  linarith only [length]

variable (T : SymmetricTensorSection (I:=IM) (M:=M))
    (reg : ∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (chartTensorField ob T.val) ob.target)

theorem OriginalSpatialSiteRoom.fourth_cell_template (stage : ℕ) {J J₀ count : ℕ}
    (order : J ≤ J₀) {v w : Pos} (wv : (w:ℝ) ≤ v)
    {t cap γ slow : ℝ} (receipt : A.FourthReceipt J₀ count v t cap γ slow)
    (fit : 32*(w:ℝ) ≤ A.radius) :
    let R := A.fourthCell stage T reg w fit
    R.active ⊆ site.obs i ∧
    ∃ m : ℕ, ∃ f : Fin m ≃ Fin R.packet.count, m ≤ count ∧
      (∀ z ∈ R.active, ‖R.packet.templateRaw f z‖ ≤ cap) ∧
      (∀ z ∈ R.active, ∀ a : Fin m, ∀ u : X, ‖u‖ = 1 →
        let p := R.packet.templateRaw f z a
        ∃ j, γ/2 ≤ inner ℝ (p.2.1 (p.1 j)) u) ∧
      WeightedJetBound J w R.active (R.packet.templateRaw f) slow := by
  intro R
  have sub : R.active ⊆ A.active := Metric.ball_subset_ball fit
  obtain ⟨_,_,obs,m,f,num,full,«hull»,price⟩ := receipt
  exact ⟨sub.trans obs,m,f,num,(fun z hz ↦ full z (sub hz)),(fun z hz ↦ «hull» z (sub hz)),
    fourth_weight_restrict order sub (fourth_shorten_weight wv price)⟩

theorem OriginalSpatialSiteRoom.fourth_cell_restrict (stage : ℕ) {J J₀ : ℕ}
    (order : J ≤ J₀) {v w : Pos} (wv : (w:ℝ) ≤ v)
    (fit : 32*(w:ℝ) ≤ A.radius)
    {t B K rate value mass joint : ℝ} (le : 128*(w:ℝ) ≤ t)
    (rows : PurchasedNormalRowBounds A.normal metric J₀ A.packet.window t B K)
    (paid : A.ground.cut = physicalGroundCutoff n ∧
      A.packet.PolynomialGaussianBounds r rate value ∧
      ((compactMaterialHaar A.packet.commonBody A.packet.commonHaar).real univ ≤ mass ∧
        ∀ a, (A.packet.density a:ℝ) ≤ mass) ∧
      ∀ Z ⊆ A.packet.window, A.packet.JointCoefficientPrice J₀ v Z joint) :
    let R := A.fourthCell stage T reg w fit
    PurchasedNormalRowBounds R.normal metric J R.packet.window (128*(w:ℝ)) B K ∧
    R.ground.cut = physicalGroundCutoff n ∧
      R.packet.PolynomialGaussianBounds r rate value ∧
      ((compactMaterialHaar R.packet.commonBody R.packet.commonHaar).real univ ≤ mass ∧
        ∀ a, (R.packet.density a:ℝ) ≤ mass) ∧
      ∀ Z ⊆ R.packet.window, R.packet.JointCoefficientPrice J w Z joint := by
  intro R
  obtain ⟨normals,cut,gaussian,bill,fields⟩ :=
    A.fourthCell_payments stage T reg J₀ v w fit wv t B K rate value mass joint le rows paid
  refine ⟨⟨?_,?_⟩,cut,gaussian,bill,?_⟩
  · intro z hz
    obtain ⟨onto,sectionR,price,all⟩ := normals.1 z hz
    exact ⟨onto,sectionR,price,fun k hk ↦ all k (hk.trans (Nat.add_le_add_right order 513))⟩
  · intro u hu Z hZ
    obtain ⟨row,der,frame⟩ := normals.2 u hu Z hZ
    exact ⟨fourth_weight_restrict order Subset.rfl row,fourth_weight_restrict order Subset.rfl der,
      fourth_weight_restrict order Subset.rfl frame⟩
  · intro Z hZ
    unfold MaterialHaarRoom.JointCoefficientPrice
    intro Θ body j count field agrees l
    exact fourth_weight_restrict order Subset.rfl (fields Z hZ j count field agrees l)

#print axioms OriginalSpatialSiteRoom.fourth_cell_template
#print axioms OriginalSpatialSiteRoom.fourth_cell_restrict
end FourthReceipt
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

noncomputable section
namespace CriticalEmbedding.Convergence

private theorem fourth_charge_piece {a bound ratio fee gain : ℝ}
    (ha : 0 < a) (nn : 0 ≤ bound) (positive : 0 ≤ ratio)
    (cheap : bound*a^(1/40:ℝ) ≤ 1/2)
    (power : gain*ratio ≤ a^(1/8+1/40:ℝ)) (quote : fee ≤ gain*bound) :
    ratio*fee ≤ (1/2:ℝ)*a^(1/8:ℝ) := by
  calc
    _ ≤ ratio*(gain*bound) := mul_le_mul_of_nonneg_left quote positive
    _ = (gain*ratio)*bound := by ring
    _ ≤ a^(1/8+1/40:ℝ)*bound := mul_le_mul_of_nonneg_right power nn
    _ = (bound*a^(1/40:ℝ))*a^(1/8:ℝ) := by rw [Real.rpow_add ha]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right cheap (Real.rpow_nonneg ha.le _)

private theorem fourth_charge_movement {a e u w bound fee : ℝ}
    (ha : 0 < a) (small : a ≤ 1) (he : 0 ≤ e) (hu : e ≤ u)
    (nn : 0 ≤ bound) (cheap : bound*a^(1/40:ℝ) ≤ 1/2) (within : a^u ≤ w)
    (quote : fee ≤ ((a^e)^(-3:ℝ)*a^(-(e/32)))*bound) :
    fee/w ≤ 3*a^(-(1/40:ℝ))*(a^u)^(-9/2:ℝ) := by
  let gain := (a^e)^(-3:ℝ)*a^(-(e/32))
  have gp : 0 < gain := mul_pos (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos ha _) _)
    (Real.rpow_pos_of_pos ha _)
  have dp := Real.rpow_pos_of_pos ha u
  have paid : bound ≤ 3*a^(-(1/40:ℝ)) := by
    rw [Real.rpow_neg ha.le,←div_eq_mul_inv]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos ha _)).mpr (cheap.trans (by norm_num))
  calc
    _ ≤ (gain*bound)/w := div_le_div_of_nonneg_right quote (dp.le.trans within)
    _ ≤ (gain*bound)/a^u := div_le_div_of_nonneg_left (mul_nonneg gp.le nn) dp within
    _ = bound*(gain*(a^u)^(-1:ℝ)) := by rw [Real.rpow_neg dp.le,Real.rpow_one]; ring
    _ ≤ bound*(a^u)^(-9/2:ℝ) :=
      mul_le_mul_of_nonneg_left (registered_fourth_scale ha small he hu) nn
    _ ≤ _ := mul_le_mul_of_nonneg_right paid (Real.rpow_nonneg dp.le _)

/-- The fourth comparison takes place at the new sampling amplitude,
while its physical prices are charged to the old amplitude. -/
theorem registered_fourth_charges {n stage mesh : ℕ} (par : PhysicalFeedbackParameters n stage)
    {a : ℝ} (ha : 0 < a) (small : a ≤ 1) (degree : (9/8:ℝ) < (mesh:ℝ)*par.β) :
    let e := blockExponent stage
    let p := nativeGridFeedbackDepth n stage - 520
    let gain := (a^e)^(-3:ℝ)*a^(-(e/32))
    let w := Real.sqrt (a^e)
    let δ := secondaryAmplitude a ^ e
    let d := Real.sqrt δ
    let step := d*a^par.β
    1 ≤ gain ∧ d/w = a^(fourthExitSlope stage) ∧ 0 < step ∧ step ≤ d ∧
    ∀ bound ≥ (0:ℝ), bound*a^(1/40:ℝ) ≤ 1/2 →
    ∀ grid cont move angular : ℝ, grid ≤ gain*bound → cont ≤ gain*bound → move ≤ gain*bound →
      angular ≤ (3/2:ℝ)*a^(1/8:ℝ) →
      ((((d/w)^(p+1)+(step/d)^mesh)*grid+angular)+cont*(d/w)^(p+1) ≤ 3*a^(1/8:ℝ)) ∧
      move/w ≤ 3*a^(-(1/40:ℝ))*δ^(-9/2:ℝ) := by
  intro e p gain w δ d step
  have he : 0 < e := blockExponent_pos stage
  have he' : e ≤ 1/32768 := blockExponent_le stage
  have width : δ = a^(e+2*fourthExitSlope stage) := (secondaryAmplitude_angular ha par).2.2.2
  have dp : 0 < d := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos ha _) _)
  have wp : 0 < w := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos ha _)
  have ap := Real.rpow_pos_of_pos ha par.β
  refine ⟨?_,?_,mul_pos dp ap,mul_le_of_le_one_right dp.le
    (Real.rpow_le_one ha.le small par.beta_pos.le),?_⟩
  · dsimp only [gain]
    rw [←Real.rpow_mul ha.le,←Real.rpow_add ha]
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge ha small
      (show e*(-3:ℝ) + -(e/32) ≤ 0 by linarith only [he])
  · dsimp only [d,w]
    rw [width,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,←Real.rpow_mul ha.le,←Real.rpow_mul ha.le,
      ←Real.rpow_sub ha]
    congr 1
    ring
  intro bound nn cheap grid cont move angular g c m angle
  have spatial : gain*(d/w)^(p+1) ≤ a^(1/8+1/40:ℝ) := by
    dsimp only [d]
    rw [width]
    exact fourthExitSlope_zero_price n stage ha small
  have fine : gain*(step/d)^mesh ≤ a^(1/8+1/40:ℝ) := by
    have ratio : step/d = a^par.β := (div_eq_iff dp.ne').mpr (mul_comm _ _)
    rw [ratio,←Real.rpow_natCast (a^par.β),←Real.rpow_mul ha.le]
    dsimp only [gain]
    rw [←Real.rpow_mul ha.le,←Real.rpow_add ha,←Real.rpow_add ha]
    exact Real.rpow_le_rpow_of_exponent_ge ha small (by linarith only [degree,he'])
  have ratio := div_nonneg dp.le wp.le
  have q₁ := fourth_charge_piece ha nn (pow_nonneg ratio _) cheap spatial g
  have q₂ := fourth_charge_piece ha nn
    (pow_nonneg (div_nonneg (mul_pos dp ap).le dp.le) _) cheap fine g
  have q₃ := fourth_charge_piece ha nn (pow_nonneg ratio _) cheap spatial c
  constructor
  · linarith only [q₁,q₂,q₃,angle]
  · rw [width]
    have le : e ≤ e + 2*fourthExitSlope stage := by linarith only [(fourthExitSlope_spec stage).1]
    refine fourth_charge_movement ha small he.le le nn cheap ?_ m
    dsimp only [w]
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul ha.le]
    exact Real.rpow_le_rpow_of_exponent_ge ha small (by linarith only [le,he])

#print axioms registered_fourth_charges
end CriticalEmbedding.Convergence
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

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Key" => (ℕ⊕ℕ)
local notation "Weight" => MixedPhysicalWeight Key n M
local notation "Site" => MixedPhysicalSite Key L n M

open Installation.PolarGap

variable {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) tensor metric
      (law (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R)

private theorem ReachedGaussianPartition.fourth_grid_at_width
    (order p N J Ngrid : ℕ) (enough : N+p+5 ≤ J)
    (scalar : ℝ) (w : Pos) (bumps : E₀.PhysicalBumps R w)
    (count : ℕ) (counts : ∀ x : M, (R x).packet.count ≤ count)
    (rate value mass joint : ℝ) (positive : 0 < rate) (mpos : 1 ≤ mass)
    (B K : ℝ) (fee : ℕ → ℝ × ℝ)
    (rows : ∀ x : M, PurchasedNormalRowBounds (R x).normal metric J (R x).packet.window (128*(w:ℝ)) B K)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x h₀ : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β) (hh : 0 < h₀)
    (width : h₀^x = site.δ) (step : Pos) (angular : ℝ)
    (inside : ∀ o, site.obs o ⊆ CenteredGaussianMenu.sourceInterior site o) :
    let C := registeredFirstMeanPrice h tensor site.atlas ⟨site.window,site.closed,site.inside⟩
      p N count rate value mass joint positive B K fee
    let G := E₀.gaussian R order
    let H₀ := E₀.sharedTargets R order scalar
    let d := Real.sqrt (h₀^x)
    let prices := fun j ↦ (fee j).2
    let gridFee := physicalFrozenGridPairFee site.atlas ⟨site.window,site.closed,site.inside⟩
      p N Ngrid count par mass joint rate value positive prices
    let contFee := physicalPositivePrimaryPairFee site.atlas ⟨site.window,site.closed,site.inside⟩
      p N count par mass joint rate value positive prices
    let left := ((d/(w:ℝ))^(p+1)+((step:ℝ)/d)^Ngrid)*gridFee+angular
    let right := contFee*(d/(w:ℝ))^(p+1)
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
    (∀ i : ↥E₀.labels, ∀ a, E₀.admitsBand R order par x h₀ i a) → d ≤ w → (step:ℝ) ≤ d →
    (∀ (i : ↥E₀.labels) a (z : (E₀.equation R i).domain), (1/2:ℝ) ≤
      ∑ j : Fin (p+1), d^j.val * (H₀ j.val).intensities R E₀ j.val scalar i z
        ((G i).labels z a).1 ((G i).labels z a).2) →
    E₀.SitewisePrimaryReturn R order p N scalar par band h₀ d step angular left right ∧
    ∀ a z, z ∈ site.obs a →
      meanObservationPrice ((E₀.triangleMean R order p scalar d).field ∘
        ((site.chart a).symm : CriticalEmbedding.E n → M)) z N site.δ ≤ C / (w:ℝ) := by
  obtain ⟨t,hw,eq⟩ : ∃ t : ℝ, ∃ hw : 0 < t/128, w = (⟨t/128,hw⟩:Pos) := by
    have prod : 128*(w:ℝ)/128 = (w:ℝ) := by ring
    exact ⟨128*(w:ℝ),by rw [prod]; exact w.property,Subtype.ext prod.symm⟩
  subst w
  have reset : 128*((⟨t/128,hw⟩:Pos):ℝ) = t := by change 128*(t/128) = t; ring
  rw [reset] at rows
  exact E₀.registered_fourth_grid_estimates R order p N J Ngrid enough scalar t hw bumps count counts
    rate value mass joint positive mpos B K fee rows par band hh width step angular inside

/-- Same partition, same slots and one density solution for a given
fourth detector. The resulting scalar and spacing precede the angular
sample and its eventual frequency assignment. -/
theorem ReachedGaussianPartition.registered_fourth_paid_grid {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) (order N mesh count : ℕ)
    (degree : (9/8:ℝ) < (mesh:ℝ)*par.β)
    (mass joint rate value cap γ slow : ℝ) (hr : 0 < rate) (hγ : 0 < γ) (B K : ℝ)
    (mpos : 1 ≤ mass) (oneSlow : 1 ≤ slow)
    (width : secondaryAmplitude site.amplitude ^ blockExponent stage = site.δ)
    (inside : ∀ o, site.obs o ⊆ CenteredGaussianMenu.sourceInterior site o) :
    let a := site.amplitude
    let e := blockExponent stage
    let p := nativeGridFeedbackDepth n stage-520
    let J := N+p+5
    let w : Pos := ⟨Real.sqrt (a^e),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let gain := (a^e)^(-3:ℝ)*a^(-(e/32))
    let h₀ := secondaryAmplitude a
    let d := Real.sqrt (h₀^e)
    let geometry : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let prices := registeredFourthPrices tensor site.atlas geometry J count mass joint rate value
      cap (γ/2) slow hr (half_pos hγ)
    let scalar := gain*prices.1
    let step : Pos := ⟨d*a^par.β,(registered_fourth_charges par site.positive site.small degree).2.2.1⟩
    a ≤ (exists_registered_fourth_threshold h tensor site.atlas geometry p N mesh count par mass joint
      rate value cap γ slow hr hγ B K).choose →
    E₀.PhysicalBumps R w → d ≤ w → (∀ i a', E₀.admitsBand R order par.secondary e h₀ i a') →
    (∀ x : M, (R x).packet.count ≤ count) →
    (∀ x : M, PurchasedNormalRowBounds (R x).normal metric J (R x).packet.window (128*(w:ℝ)) B K) →
    (∀ x : M, (R x).ground.cut = physicalGroundCutoff n ∧
      (R x).packet.PolynomialGaussianBounds r rate value ∧
      ((compactMaterialHaar (R x).packet.commonBody (R x).packet.commonHaar).real univ ≤ mass ∧
        ∀ l, ((R x).packet.density l:ℝ) ≤ mass) ∧
      ∀ Z ⊆ (R x).packet.window, (R x).packet.JointCoefficientPrice J w Z joint) →
    (∀ x : M, (R x).active ⊆ site.obs (owner x) ∧
      ∃ m : ℕ, ∃ f : Fin m ≃ Fin (R x).packet.count, m ≤ count ∧
        (∀ z ∈ (R x).active, ‖(R x).packet.templateRaw f z‖ ≤ cap) ∧
        (∀ z ∈ (R x).active, ∀ l : Fin m, ∀ u : X, ‖u‖ = 1 →
          let q := (R x).packet.templateRaw f z l
          ∃ j, γ/2 ≤ inner ℝ (q.2.1 (q.1 j)) u) ∧
        WeightedJetBound J w (R x).active ((R x).packet.templateRaw f) slow) →
    ∀ bill : ℝ, bill ≤ 1 →
    (∀ o z, z ∈ site.obs o → ∃ O, IsOpen O ∧ z ∈ O ∧ O ⊆ (site.chart o).target ∧
      ForcingJet (quarticFeedbackSourceOrder N (nativeGridFeedbackDepth n stage) 2) w O {z}
        (gain⁻¹ • chartTensorField (site.chart o) site.demand.val) bill) →
    (∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (gain⁻¹ • chartTensorField ob site.demand.val) ob.target) →
    ∀ angular ≤ (3/2:ℝ)*a^(1/8:ℝ), ∃ left right : ℝ, left+right ≤ 3*a^(1/8:ℝ) ∧
      E₀.SitewisePrimaryReturn R order p N scalar par.secondary (x:=e) (Or.inl rfl)
        h₀ d step angular left right ∧
      ∀ o z, z ∈ site.obs o →
        meanObservationPrice ((E₀.triangleMean R order p scalar d).field ∘
          ((site.chart o).symm : X → M)) z N site.δ ≤ 3*a^(-(1/40:ℝ))*site.δ^(-9/2:ℝ) := by
  intro a e p J w gain h₀ d geometry prices scalar step entry bumps within admitted counts rows rooms
    raw bill cheap paid smooth angular angle
  have charge := registered_fourth_charges par site.positive site.small degree
  obtain ⟨tail,bound,nn,pre,all⟩ := (exists_registered_fourth_threshold h tensor site.atlas geometry
    p N mesh count par mass joint rate value cap γ slow hr hγ B K).choose_spec.2 a site.positive entry
  obtain ⟨gridBill,contBill,moveBill⟩ := all gain charge.1
  have fresh (o : L) (z : X) (hz : z ∈ site.obs o) :
      ∃ O, IsOpen O ∧ z ∈ O ∧ O ⊆ (site.chart o).target ∧
        ForcingJet (quarticFeedbackSourceOrder N (nativeGridFeedbackDepth n stage) 2) w O {z}
          (gain⁻¹ • chartTensorField (site.chart o) site.demand.val) 1 := by
    obtain ⟨O,op,hit,sub,jet⟩ := paid o z hz
    exact ⟨O,op,hit,sub,jet.increase cheap⟩
  choose m slots data using fun i : ↥E₀.labels ↦ (raw i.val).2
  have plen : p ≤ J := by dsimp only [J]; omega
  have jets := E₀.registered_fourth_shared_jets R order p J _ count plen
    (fourthExitSlope_order n stage N).1 w bumps rate value mass joint cap (γ/2) slow gain 1 hr
    mpos (half_pos hγ) oneSlow charge.1 zero_le_one m slots (fun i ↦ (data i).1)
    (fun i ↦ (raw i.val).1) fresh smooth rooms (fun i ↦ (data i).2.1)
    (fun i ↦ (data i).2.2.1) (fun i ↦ (data i).2.2.2)
  have tail' : d/(w:ℝ)*(∑ s : Fin p, |prices.2.2 (s.val+1)|) ≤ 1/2 := by
    have eq : d/(w:ℝ) = a^(fourthExitSlope stage) := charge.2.1
    rw [eq]
    exact tail
  let fee := fun k ↦ (gain*prices.2.1 k,gain*prices.2.2 k)
  have two := E₀.fourth_grid_at_width R order p N J mesh le_rfl scalar w bumps count counts rate value
    mass joint hr mpos B K fee rows par.secondary (Or.inl rfl) (site.secondary stage).positive width
    step angular inside rooms jets.1 admitted within charge.2.2.2.1
    (jets.2 d (Real.sqrt_nonneg _) within tail')
  obtain ⟨errors,travel⟩ := charge.2.2.2.2 bound nn pre _ _ _ angular gridBill contBill moveBill angle
  refine ⟨_,_,errors,two.1,?_⟩
  intro o z hz
  rw [width] at travel
  exact (two.2 o z hz).trans travel

#print axioms ReachedGaussianPartition.registered_fourth_paid_grid

set_option maxHeartbeats 2500000 in
/-- The same cash estimate as in the fourth grid purchase only uses half
a movement unit. This bound is applied before widening to the old cap 3. -/
theorem registered_fourth_signed_motion_reserve
    {a bound fee : ℝ} (ha : 0 < a) (small : a ≤ 1) (stage : ℕ)
    (nn : 0 ≤ bound) (cheap : bound*a^(1/40:ℝ) ≤ 1/2) :
    let e := blockExponent stage
    let gain := (a^e)^(-3:ℝ)*a^(-(e/32))
    let δ := secondaryAmplitude a ^ e
    fee ≤ gain*bound →
    fee / Real.sqrt (a^e) ≤ (1/2:ℝ)*a^(-(1/40:ℝ))*δ^(-9/2:ℝ) := by
  intro e gain δ quote
  let u := (4097/4096:ℝ)*e
  have he : 0 < e := blockExponent_pos stage
  have hu : e ≤ u := by dsimp only [u]; linarith only [he]
  have width : δ = a^u := by
    dsimp only [δ,secondaryAmplitude,u]
    rw [← Real.rpow_mul ha.le]
  have gp : 0 < gain := mul_pos (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos ha _) _)
    (Real.rpow_pos_of_pos ha _)
  have dp := Real.rpow_pos_of_pos ha u
  have within : a^u ≤ Real.sqrt (a^e) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul ha.le]
    exact Real.rpow_le_rpow_of_exponent_ge ha small (by linarith only [hu,he])
  have paid : bound ≤ (1/2:ℝ)*a^(-(1/40:ℝ)) := by
    rw [Real.rpow_neg ha.le,← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos ha _)).mpr cheap
  rw [width]
  calc
    _ ≤ (gain*bound)/Real.sqrt (a^e) := div_le_div_of_nonneg_right quote (dp.le.trans within)
    _ ≤ (gain*bound)/a^u := div_le_div_of_nonneg_left (mul_nonneg gp.le nn) dp within
    _ = bound*(gain*(a^u)^(-1:ℝ)) := by rw [Real.rpow_neg dp.le,Real.rpow_one]; ring
    _ ≤ bound*(a^u)^(-9/2:ℝ) :=
      mul_le_mul_of_nonneg_left (registered_fourth_scale ha small he.le hu) nn
    _ ≤ _ := mul_le_mul_of_nonneg_right paid (Real.rpow_nonneg dp.le _)

#print axioms registered_fourth_signed_motion_reserve

set_option maxHeartbeats 5500000 in
/-- The old triangle only spends half a movement unit. The angular
reserve and the original pair of error witnesses remain unchanged. -/
theorem ReachedGaussianPartition.registered_fourth_paid_grid_reserve_half {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) (order N mesh count : ℕ)
    (degree : (9/8:ℝ) < (mesh:ℝ)*par.β)
    (mass joint rate value cap γ slow : ℝ) (hr : 0 < rate) (hγ : 0 < γ) (B K : ℝ)
    (mpos : 1 ≤ mass) (oneSlow : 1 ≤ slow)
    (width : secondaryAmplitude site.amplitude ^ blockExponent stage = site.δ)
    (inside : ∀ o, site.obs o ⊆ CenteredGaussianMenu.sourceInterior site o) :
    let a := site.amplitude
    let e := blockExponent stage
    let p := nativeGridFeedbackDepth n stage-520
    let J := N+p+5
    let w : Pos := ⟨Real.sqrt (a^e),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let gain := (a^e)^(-3:ℝ)*a^(-(e/32))
    let h₀ := secondaryAmplitude a
    let d := Real.sqrt (h₀^e)
    let geometry : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let prices := registeredFourthPrices tensor site.atlas geometry J count mass joint rate value
      cap (γ/2) slow hr (half_pos hγ)
    let scalar := gain*prices.1
    let step : Pos := ⟨d*a^par.β,(registered_fourth_charges par site.positive site.small degree).2.2.1⟩
    a ≤ (exists_registered_fourth_threshold h tensor site.atlas geometry p N mesh count par mass joint
      rate value cap γ slow hr hγ B K).choose →
    E₀.PhysicalBumps R w → d ≤ w → (∀ i a', E₀.admitsBand R order par.secondary e h₀ i a') →
    (∀ x : M, (R x).packet.count ≤ count) →
    (∀ x : M, PurchasedNormalRowBounds (R x).normal metric J (R x).packet.window (128*(w:ℝ)) B K) →
    (∀ x : M, (R x).ground.cut = physicalGroundCutoff n ∧
      (R x).packet.PolynomialGaussianBounds r rate value ∧
      ((compactMaterialHaar (R x).packet.commonBody (R x).packet.commonHaar).real univ ≤ mass ∧
        ∀ l, ((R x).packet.density l:ℝ) ≤ mass) ∧
      ∀ Z ⊆ (R x).packet.window, (R x).packet.JointCoefficientPrice J w Z joint) →
    (∀ x : M, (R x).active ⊆ site.obs (owner x) ∧
      ∃ m : ℕ, ∃ f : Fin m ≃ Fin (R x).packet.count, m ≤ count ∧
        (∀ z ∈ (R x).active, ‖(R x).packet.templateRaw f z‖ ≤ cap) ∧
        (∀ z ∈ (R x).active, ∀ l : Fin m, ∀ u : X, ‖u‖ = 1 →
          let q := (R x).packet.templateRaw f z l
          ∃ j, γ/2 ≤ inner ℝ (q.2.1 (q.1 j)) u) ∧
        WeightedJetBound J w (R x).active ((R x).packet.templateRaw f) slow) →
    ∀ bill : ℝ, bill ≤ 1 →
    (∀ o z, z ∈ site.obs o → ∃ O, IsOpen O ∧ z ∈ O ∧ O ⊆ (site.chart o).target ∧
      ForcingJet (quarticFeedbackSourceOrder N (nativeGridFeedbackDepth n stage) 2) w O {z}
        (gain⁻¹ • chartTensorField (site.chart o) site.demand.val) bill) →
    (∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (gain⁻¹ • chartTensorField ob site.demand.val) ob.target) →
    ∀ angular changeFee : ℝ, angular+changeFee ≤ (3/2:ℝ)*a^(1/8:ℝ) →
      ∃ left right : ℝ, left+changeFee+right ≤ 3*a^(1/8:ℝ) ∧
      E₀.SitewisePrimaryReturn R order p N scalar par.secondary (x:=e) (Or.inl rfl)
        h₀ d step angular left right ∧
      ∀ o z, z ∈ site.obs o →
        meanObservationPrice ((E₀.triangleMean R order p scalar d).field ∘
          ((site.chart o).symm : X → M)) z N site.δ ≤ (1/2:ℝ)*a^(-(1/40:ℝ))*site.δ^(-9/2:ℝ) := by
  intro a e p J w gain h₀ d geometry prices scalar step entry bumps within admitted counts rows rooms
    raw bill cheap paid smooth angular changeFee angle
  have charge := registered_fourth_charges par site.positive site.small degree
  obtain ⟨tail,bound,nn,pre,all⟩ := (exists_registered_fourth_threshold h tensor site.atlas geometry
    p N mesh count par mass joint rate value cap γ slow hr hγ B K).choose_spec.2 a site.positive entry
  obtain ⟨gridBill,contBill,moveBill⟩ := all gain charge.1
  have fresh (o : L) (z : X) (hz : z ∈ site.obs o) :
      ∃ O, IsOpen O ∧ z ∈ O ∧ O ⊆ (site.chart o).target ∧
        ForcingJet (quarticFeedbackSourceOrder N (nativeGridFeedbackDepth n stage) 2) w O {z}
          (gain⁻¹ • chartTensorField (site.chart o) site.demand.val) 1 := by
    obtain ⟨O,op,hit,sub,jet⟩ := paid o z hz
    exact ⟨O,op,hit,sub,jet.increase cheap⟩
  choose m slots data using fun i : ↥E₀.labels ↦ (raw i.val).2
  have plen : p ≤ J := by dsimp only [J]; omega
  have jets := E₀.registered_fourth_shared_jets R order p J _ count plen
    (fourthExitSlope_order n stage N).1 w bumps rate value mass joint cap (γ/2) slow gain 1 hr
    mpos (half_pos hγ) oneSlow charge.1 zero_le_one m slots (fun i ↦ (data i).1)
    (fun i ↦ (raw i.val).1) fresh smooth rooms (fun i ↦ (data i).2.1)
    (fun i ↦ (data i).2.2.1) (fun i ↦ (data i).2.2.2)
  have tail' : d/(w:ℝ)*(∑ s : Fin p, |prices.2.2 (s.val+1)|) ≤ 1/2 := by
    have eq : d/(w:ℝ) = a^(fourthExitSlope stage) := charge.2.1
    rw [eq]
    exact tail
  let fee := fun k ↦ (gain*prices.2.1 k,gain*prices.2.2 k)
  have two := E₀.fourth_grid_at_width R order p N J mesh le_rfl scalar w bumps count counts rate value
    mass joint hr mpos B K fee rows par.secondary (Or.inl rfl) (site.secondary stage).positive width
    step angular inside rooms jets.1 admitted within charge.2.2.2.1
    (jets.2 d (Real.sqrt_nonneg _) within tail')
  obtain ⟨errors,_⟩ := charge.2.2.2.2 bound nn pre _ _ _ (angular+changeFee) gridBill contBill moveBill angle
  rw [← add_assoc _ angular changeFee] at errors
  refine ⟨_,_,errors,two.1,?_⟩
  intro o z hz
  have travel := registered_fourth_signed_motion_reserve site.positive site.small stage nn pre moveBill
  change _ ≤ (1/2:ℝ)*site.amplitude^(-(1/40:ℝ))*
    (secondaryAmplitude site.amplitude ^ blockExponent stage)^(-9/2:ℝ) at travel
  rw [width] at travel
  exact (two.2 o z hz).trans travel

#print axioms ReachedGaussianPartition.registered_fourth_paid_grid_reserve_half

set_option maxHeartbeats 5500000 in
/-- Reserve the unused part of the original angular allowance without
altering the density, grid, triangle or total price. -/
theorem ReachedGaussianPartition.registered_fourth_paid_grid_reserve {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) (order N mesh count : ℕ)
    (degree : (9/8:ℝ) < (mesh:ℝ)*par.β)
    (mass joint rate value cap γ slow : ℝ) (hr : 0 < rate) (hγ : 0 < γ) (B K : ℝ)
    (mpos : 1 ≤ mass) (oneSlow : 1 ≤ slow)
    (width : secondaryAmplitude site.amplitude ^ blockExponent stage = site.δ)
    (inside : ∀ o, site.obs o ⊆ CenteredGaussianMenu.sourceInterior site o) :
    let a := site.amplitude
    let e := blockExponent stage
    let p := nativeGridFeedbackDepth n stage-520
    let J := N+p+5
    let w : Pos := ⟨Real.sqrt (a^e),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let gain := (a^e)^(-3:ℝ)*a^(-(e/32))
    let h₀ := secondaryAmplitude a
    let d := Real.sqrt (h₀^e)
    let geometry : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let prices := registeredFourthPrices tensor site.atlas geometry J count mass joint rate value
      cap (γ/2) slow hr (half_pos hγ)
    let scalar := gain*prices.1
    let step : Pos := ⟨d*a^par.β,(registered_fourth_charges par site.positive site.small degree).2.2.1⟩
    a ≤ (exists_registered_fourth_threshold h tensor site.atlas geometry p N mesh count par mass joint
      rate value cap γ slow hr hγ B K).choose →
    E₀.PhysicalBumps R w → d ≤ w → (∀ i a', E₀.admitsBand R order par.secondary e h₀ i a') →
    (∀ x : M, (R x).packet.count ≤ count) →
    (∀ x : M, PurchasedNormalRowBounds (R x).normal metric J (R x).packet.window (128*(w:ℝ)) B K) →
    (∀ x : M, (R x).ground.cut = physicalGroundCutoff n ∧
      (R x).packet.PolynomialGaussianBounds r rate value ∧
      ((compactMaterialHaar (R x).packet.commonBody (R x).packet.commonHaar).real univ ≤ mass ∧
        ∀ l, ((R x).packet.density l:ℝ) ≤ mass) ∧
      ∀ Z ⊆ (R x).packet.window, (R x).packet.JointCoefficientPrice J w Z joint) →
    (∀ x : M, (R x).active ⊆ site.obs (owner x) ∧
      ∃ m : ℕ, ∃ f : Fin m ≃ Fin (R x).packet.count, m ≤ count ∧
        (∀ z ∈ (R x).active, ‖(R x).packet.templateRaw f z‖ ≤ cap) ∧
        (∀ z ∈ (R x).active, ∀ l : Fin m, ∀ u : X, ‖u‖ = 1 →
          let q := (R x).packet.templateRaw f z l
          ∃ j, γ/2 ≤ inner ℝ (q.2.1 (q.1 j)) u) ∧
        WeightedJetBound J w (R x).active ((R x).packet.templateRaw f) slow) →
    ∀ bill : ℝ, bill ≤ 1 →
    (∀ o z, z ∈ site.obs o → ∃ O, IsOpen O ∧ z ∈ O ∧ O ⊆ (site.chart o).target ∧
      ForcingJet (quarticFeedbackSourceOrder N (nativeGridFeedbackDepth n stage) 2) w O {z}
        (gain⁻¹ • chartTensorField (site.chart o) site.demand.val) bill) →
    (∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (gain⁻¹ • chartTensorField ob site.demand.val) ob.target) →
    ∀ angular changeFee : ℝ, angular+changeFee ≤ (3/2:ℝ)*a^(1/8:ℝ) →
      ∃ left right : ℝ, left+changeFee+right ≤ 3*a^(1/8:ℝ) ∧
      E₀.SitewisePrimaryReturn R order p N scalar par.secondary (x:=e) (Or.inl rfl)
        h₀ d step angular left right ∧
      ∀ o z, z ∈ site.obs o →
        meanObservationPrice ((E₀.triangleMean R order p scalar d).field ∘
          ((site.chart o).symm : X → M)) z N site.δ ≤ 3*a^(-(1/40:ℝ))*site.δ^(-9/2:ℝ) := by
  intro a e p J w gain h₀ d geometry prices scalar step entry bumps within admitted counts rows rooms
    raw bill cheap paid smooth angular changeFee angle
  obtain ⟨left,right,errors,grid,travel⟩ :=
    E₀.registered_fourth_paid_grid_reserve_half R par order N mesh count degree
      mass joint rate value cap γ slow hr hγ B K mpos oneSlow width inside
      entry bumps within admitted counts rows rooms raw bill cheap paid smooth angular changeFee angle
  refine ⟨left,right,errors,grid,?_⟩
  intro o z hz
  exact (travel o z hz).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (show (1/2:ℝ) ≤ 3 by norm_num) (Real.rpow_nonneg site.positive.le _))
    (Real.rpow_nonneg (Real.rpow_nonneg site.positive.le _) _))

#print axioms ReachedGaussianPartition.registered_fourth_paid_grid_reserve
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

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Key" => (ℕ⊕ℕ)
local notation "Weight" => MixedPhysicalWeight Key n M
local notation "Site" => MixedPhysicalSite Key L n M

open Installation.PolarGap

private theorem fourth_moment_price (atlas : BufferedScalarAtlas L n M)
    (geometry : MixedPriceGeometry atlas) (p N degree count : ℕ)
    (r rate value ν mass cost coord : ℝ) (positive : 0 < rate) (hν : 0 < ν)
    (price fee : ℕ → ℝ) :
    FourthBound (fun gain ↦ r^(degree+1)*physicalMomentObserverFee atlas geometry p N degree count
      rate value ν mass cost coord positive hν (fun k ↦ (gain*price k,gain*fee k))) := by
  apply fourth_left
  unfold physicalMomentObserverFee
  apply fourth_left
  apply fourth_left
  apply fourth_right
  apply fourth_left
  apply fourth_right
  unfold physicalDensityPolynomialFee
  apply fourth_sum
  intro i
  exact fourth_left _ (fourth_absolute (fourth_variable _))

private theorem fourth_angular_charge {stage : ℕ} {a β : ℝ} {«D» : ℕ}
    (ha : 0 < a) (small : a ≤ 1) (degree : (9/8:ℝ) < («D»:ℝ)*β)
    {fee bound r : ℝ} (nn : 0 ≤ bound) (cheap : bound*a^(1/40:ℝ) ≤ 1/2) :
    let e := blockExponent stage
    let gain := (a^e)^(-3:ℝ)*a^(-(e/32))
    r^«D»*fee ≤ gain*bound → (r*a^β)^«D»*fee ≤ (1/2:ℝ)*a^(1/8:ℝ) := by
  intro e gain paid
  have he : e ≤ 1/32768 := blockExponent_le stage
  have fine : gain*(a^β)^«D» ≤ a^(1/8+1/40:ℝ) := by
    rw [←Real.rpow_natCast (a^β),←Real.rpow_mul ha.le]
    dsimp only [gain]
    rw [←Real.rpow_mul ha.le,←Real.rpow_add ha,←Real.rpow_add ha]
    exact Real.rpow_le_rpow_of_exponent_ge ha small (by linarith only [degree,he])
  rw [mul_pow,mul_comm (r^«D»),mul_assoc]
  exact fourth_charge_piece ha nn (pow_nonneg (Real.rpow_nonneg ha.le _) _) cheap fine paid

/-- This threshold is chosen before the room labels, the amplitude and
the moment packets. It uses the old angular inventory with its original
degree and radius, at the new exponent for the observation width. -/
theorem exists_registered_fourth_angular_threshold
    (tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (atlas : BufferedScalarAtlas L n M) (geometry : MixedPriceGeometry atlas)
    (p N degree count : ℕ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (mass joint rate value cap γ slow r cost coord : ℝ) (hr : 0 < rate) (hγ : 0 < γ) :
    ∃ threshold > (0:ℝ), ∀ a > (0:ℝ), a ≤ 1 → a ≤ threshold →
      (9/8:ℝ) < ((degree+1:ℕ):ℝ)*par.β →
      let e := blockExponent stage
      let gain := (a^e)^(-3:ℝ)*a^(-(e/32))
      let prices := registeredFourthPrices tensor atlas geometry (N+p+5) count mass joint rate value
        cap (γ/2) slow hr (half_pos hγ)
      let band : e = blockExponent stage ∨ e = blockExponent stage+2*par.secondary.β := Or.inl rfl
      (r*a^par.β)^(degree+1)*physicalMomentObserverFee atlas geometry p N degree count rate value
        (2*par.secondary.β/e) mass cost coord hr (physical_band_radius par.secondary band).1
        (fun k ↦ (gain*prices.2.1 k,gain*prices.2.2 k)) ≤ (1/2:ℝ)*a^(1/8:ℝ) := by
  let prices := registeredFourthPrices tensor atlas geometry (N+p+5) count mass joint rate value
    cap (γ/2) slow hr (half_pos hγ)
  obtain ⟨b,hb,pay⟩ := fourth_moment_price atlas geometry p N degree count r rate value
    (2*par.secondary.β/blockExponent stage) mass cost coord hr
    (physical_band_radius par.secondary (Or.inl rfl)).1 prices.2.1 prices.2.2
  have t := fixedSourceThreshold_spec hb (by norm_num : (0:ℝ)<1/40) (by norm_num : (0:ℝ)<1/2)
  refine ⟨fixedSourceThreshold b (1/40) (1/2),t.1,?_⟩
  intro a ha small entry fine e gain prices' band
  have buy := t.2.2 a 1 ha entry one_pos le_rfl 1 le_rfl b hb le_rfl
  simp only [one_mul,mul_one,pow_one] at buy
  rw [mul_comm] at buy
  have hg := (registered_fourth_charges par ha small fine).1
  exact fourth_angular_charge (stage:=stage) ha small fine hb buy
    ((le_abs_self _).trans (pay gain hg))

#print axioms exists_registered_fourth_angular_threshold
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
