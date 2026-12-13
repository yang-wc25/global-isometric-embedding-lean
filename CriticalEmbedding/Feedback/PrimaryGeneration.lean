import CriticalEmbedding.Feedback.FundedInstallation

noncomputable section

namespace CriticalEmbedding.Convergence

open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open Endpoint Installation Correction.Phase1 Smoothing
open scoped BigOperators ContDiff Topology NNReal

/-- Generate the three later weights from the chosen primary and the selected
grid sources. The middle solve needs only its nonzero words. The final source
can use the normalized fourth tensor of the realized second and third weights. -/
theorem spatial_generation_of_selected_primary
    {«ι» J S F M : Type*} {n q : ℕ} [Fintype «ι»] [DecidableEq «ι»]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    [T2Space M] [CompactSpace M]
    (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (dual : Module.Basis J ℝ (StrongDual ℝ (E n)))
    (basis : Module.Basis J ℝ F) (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (r m : ℕ) (inverse : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (o : «ι» → E n) (b : {t : ℝ // 0 < t}) (box : Finset (Fin n → ℤ))
    (stencil : ∀ a x, x ∈ tsupport (site.atlas.part a) →
      gridCardinalStencil (nativeChart (site.chart a) (o a) b x) ⊆ box)
    {K₀ E₀ : ℝ≥0} (U : MixedPhysicalWeight (ℕ ⊕ ℕ) n M)
    (primary : PrimaryFeedbackComponents (site.withMaterialPhases phase wave) m K₀ E₀)
    (same : primary.selected = U) (zero : U.weight.mean = 0)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (many : cover.countRate ≤ cost.primaryCount.coefficient)
    (carry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a) :
    let L := site.withMaterialPhases phase wave
    let d := nativeGridFeedbackDepth n r
    let Q := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
    let raw := fun i : Fin 3 => MaterialGridKernelCosts.rates basis (inverse i)
    let R := fun i : Fin 3 => (raw i).buffered
    let P := nativeGridFeedbackParameters (κ:=ℕ ⊕ ℕ) («ι»:=«ι») (q:=q) (M:=M)
      j dual basis r m R Q (nativeGridCountRate «ι» n)
    let book := prepaidGridBook (κ:=ℕ ⊕ ℕ) («ι»:=«ι») (q:=q) (M:=M)
      j dual basis m d R Q (nativeGridCountRate «ι» n)
    let rates := prepaidGridRates (κ:=ℕ ⊕ ℕ) («ι»:=«ι») (q:=q) (M:=M)
      j dual basis r m d R Q (nativeGridCountRate «ι» n) P
    let order := quarticFeedbackSourceOrder m d
    let stage := fun (i : Fin 3) (V : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) =>
      MixedStageInput (Cut:=(Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))) (q:=q)
        j dual basis L (R i) (rates i) (quarticFeedbackBase m d i) d U V U i cover
    let source := fun (V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) (i : Fin 3) =>
      SelectedMaterialGridForcing (q:=q) j dual basis site phase wave r m raw cost o b box U cover V Z i
    (b:ℝ) ≤ 1 →
    (∀ y, y = blockExponent r ∨ y = blockExponent r + 2*P.β → Real.sqrt (site.amplitude^y) ≤ b) →
    site.exponent = blockExponent r + 2*P.β →
    site.amplitude ≤ prepaidGridCap (κ:=ℕ ⊕ ℕ) («ι»:=«ι») (q:=q) (M:=M) j dual basis r m d R Q →
    (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*(P.β+P.η) →
    (∀ (i : Fin 3) (y : ℝ), (y = blockExponent r ∨ y = blockExponent r + 2*P.β) →
      ∀ a z, z ∈ L.obs a →
        let w : {t : ℝ // 0 < t} :=
          ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
        L.observedVelocityWindow U a (order i) w (book.2 0) (P.β+P.η) 0 z) →
    source U U 0 →
    (∀ s : stage 0 U, MaterialGridReturn j dual basis site phase wave r m raw cost box U cover s →
      SelectedMaterialGridWords (q:=q) j dual basis site phase wave r m raw cost o b box U cover
        (s.output j dual basis) U 1) →
    (∀ (s : stage 0 U) (t : stage 1 (s.output j dual basis)),
      MaterialGridReturn j dual basis site phase wave r m raw cost box U cover s →
      MaterialGridReturn j dual basis site phase wave r m raw cost box U cover t →
      (t.output j dual basis).weight.mean = 0 →
      let T := mixedFourthZeroTensor L U (s.output j dual basis) (t.output j dual basis)
      let A₀ := (site.amplitude^(blockExponent r))^(-3:ℝ)*site.amplitude^(-(blockExponent r/32))
      let w : {v : ℝ // 0 < v} := ⟨Real.sqrt (site.amplitude^(blockExponent r)),
        Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
      let rate := quarticGramSeedRate (order 2) (book.2 0) (book.2 1) (book.2 2) 2
      (∀ a z, z ∈ L.obs a → ∃ O : Set (E n), IsOpen O ∧ z ∈ O ∧ O ⊆ (L.chart a).target ∧
        ForcingJet (order 2) w O {z} (A₀⁻¹ • chartTensorField (L.chart a) T.val)
          ((rate.coefficient:ℝ)*site.amplitude^(blockExponent r/64))) →
      (∀ ob : OpenPartialHomeomorph M (E n), ob ∈ maximalAtlas 𝓘(ℝ,E n) ∞ M →
        ContDiffOn ℝ ∞ (A₀⁻¹ • chartTensorField ob T.val) ob.target) →
      Nonempty (source (s.output j dual basis) (t.output j dual basis) 2)) →
    ∃ (φ : (ℕ ⊕ ℕ) → M → ℝ) («ω» : (ℕ ⊕ ℕ) → ℝ) (cuts : Finset (Fin n → ℤ))
      (entry : PrimaryFeedbackComponents (site.withMaterialPhases φ «ω») m K₀ E₀)
      (atlas : MixedPrimaryCover (site.withMaterialPhases φ «ω») entry.selected),
      atlas.countRate ≤ cost.primaryCount.coefficient ∧
      Nonempty (SpatialQuarticHistory (q:=q) j dual basis site φ «ω» r m inverse cost cuts entry.selected atlas) := by
  subst U
  let U := primary.selected
  intro L d Q raw R P book rates order stage source small fits width cap loss velocity
    firstData secondWords fourthData
  obtain ⟨s,hs,t,ht,_,v,hv⟩ := exists_selected_history_with_zero_cubic_mean (q:=q)
    j dual basis site phase wave r m raw cost o b box stencil U cover small fits width cap
    many loss carry velocity firstData zero secondWords
    (fun s t hs ht cubic => fourthData s t hs ht cubic
      (MaterialGridReturn.normalized_fourth_tensor_of_modes j dual basis site phase wave r m
        raw cost box U cover s t hs ht.1 width cap many loss zero (velocity 2))
      (MaterialGridReturn.normalized_fourth_tensor_regular_of_modes j dual basis site phase wave r m
        raw cost box U cover s t hs ht.1 width cap many loss zero (velocity 2)))
  have history : SpatialQuarticHistory (q:=q) j dual basis site phase wave r m inverse cost box U cover :=
    ⟨s,hs,t,ht,v,hv⟩
  exact ⟨phase,wave,box,primary,cover,many,⟨history⟩⟩

#print axioms spatial_generation_of_selected_primary

section InstalledSpatialGrid
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance obstructionFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance obstructionFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 150000

variable {«ι» J S F M : Type*} {n q : ℕ} [Fintype «ι»] [DecidableEq «ι»]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    [T2Space M] [CompactSpace M]
    (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (dual : Module.Basis J ℝ (StrongDual ℝ (E n)))
    (basis : Module.Basis J ℝ F)

/-- The exact three source obligations remaining on a fixed mesh after
the state, geometry and entry estimates have been supplied. -/
def SelectedSpatialSourceObstruction
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M)
    (r m : ℕ) (inverse : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (K₀ E₀ : ℝ≥0) (o : «ι» → E n) (b : {t : ℝ // 0 < t}) (box : Finset (Fin n → ℤ)) : Prop :=
  ∀ (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (U : MixedPhysicalWeight (ℕ ⊕ ℕ) n M)
    (primary : PrimaryFeedbackComponents (site.withMaterialPhases phase wave) m K₀ E₀),
    primary.selected = U → U.weight.mean = 0 →
    ∀ cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U,
    cover.countRate ≤ cost.primaryCount.coefficient →
    let L := site.withMaterialPhases phase wave
    let d := nativeGridFeedbackDepth n r
    let Q := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
    let raw := fun i : Fin 3 => MaterialGridKernelCosts.rates basis (inverse i)
    let R := fun i : Fin 3 => (raw i).buffered
    let P := nativeGridFeedbackParameters (κ:=ℕ ⊕ ℕ) («ι»:=«ι») (q:=q) (M:=M)
      j dual basis r m R Q (nativeGridCountRate «ι» n)
    let book := prepaidGridBook (κ:=ℕ ⊕ ℕ) («ι»:=«ι») (q:=q) (M:=M)
      j dual basis m d R Q (nativeGridCountRate «ι» n)
    let rates := prepaidGridRates (κ:=ℕ ⊕ ℕ) («ι»:=«ι») (q:=q) (M:=M)
      j dual basis r m d R Q (nativeGridCountRate «ι» n) P
    let order := quarticFeedbackSourceOrder m d
    let stage := fun (i : Fin 3) (V : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) =>
      MixedStageInput (Cut:=(Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))) (q:=q)
        j dual basis L (R i) (rates i) (quarticFeedbackBase m d i) d U V U i cover
    let source := fun (V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) (i : Fin 3) =>
      SelectedMaterialGridForcing (q:=q) j dual basis site phase wave r m raw cost o b box U cover V Z i
    (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*(P.β+P.η) →
    (∀ (i : Fin 3) (y : ℝ), (y = blockExponent r ∨ y = blockExponent r + 2*P.β) →
      ∀ a z, z ∈ L.obs a →
        let w : {t : ℝ // 0 < t} :=
          ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
        L.observedVelocityWindow U a (order i) w (book.2 0) (P.β+P.η) 0 z) →
    source U U 0 →
    (∀ s : stage 0 U, MaterialGridReturn j dual basis site phase wave r m raw cost box U cover s →
      SelectedMaterialGridWords (q:=q) j dual basis site phase wave r m raw cost o b box U cover
        (s.output j dual basis) U 1) →
    (∀ (s : stage 0 U) (t : stage 1 (s.output j dual basis)),
      MaterialGridReturn j dual basis site phase wave r m raw cost box U cover s →
      MaterialGridReturn j dual basis site phase wave r m raw cost box U cover t →
      (t.output j dual basis).weight.mean = 0 →
      let T := mixedFourthZeroTensor L U (s.output j dual basis) (t.output j dual basis)
      let A₀ := (site.amplitude^(blockExponent r))^(-3:ℝ)*site.amplitude^(-(blockExponent r/32))
      let w : {v : ℝ // 0 < v} := ⟨Real.sqrt (site.amplitude^(blockExponent r)),
        Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
      let rate := quarticGramSeedRate (order 2) (book.2 0) (book.2 1) (book.2 2) 2
      (∀ a z, z ∈ L.obs a → ∃ O : Set (E n), IsOpen O ∧ z ∈ O ∧ O ⊆ (L.chart a).target ∧
        ForcingJet (order 2) w O {z} (A₀⁻¹ • chartTensorField (L.chart a) T.val)
          ((rate.coefficient:ℝ)*site.amplitude^(blockExponent r/64))) →
      (∀ ob : OpenPartialHomeomorph M (E n), ob ∈ maximalAtlas 𝓘(ℝ,E n) ∞ M →
        ContDiffOn ℝ ∞ (A₀⁻¹ • chartTensorField ob T.val) ob.target) →
      Nonempty (source (s.output j dual basis) (t.output j dual basis) 2)) →
    False

/-- Price the fourth Gram tensor at its actual receiving order.
Only this stage's inverse rates and seed enter the original atlas book. -/
def installedSpatialGramRate
    (ag : BufferedScalarAtlas «ι» n M) (geometry : MixedPriceGeometry ag)
    (r m : ℕ) (inverse : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts) : ForcingSeedRate :=
  let d := nativeGridFeedbackDepth n r
  let Q := cost.physicalAtlasPrices ag geometry.window geometry.closed geometry.inside r m
  let R := fun i : Fin 3 ↦ (MaterialGridKernelCosts.rates basis (inverse i)).buffered
  let book := prepaidGridBook (κ:=ℕ ⊕ ℕ) («ι»:=«ι») (q:=q) (M:=M)
    j dual basis m d R Q (nativeGridCountRate «ι» n)
  quarticGramSeedRate (quarticFeedbackSourceOrder m d 2) (book.2 0) (book.2 1) (book.2 2) 2

/-- Elect both the requested price and the unit price before the failure. -/
def installedSpatialGramLimit (r : ℕ) (rate : ForcingSeedRate) (target : ℝ)
    (positive : 0 < target) : {x : ℝ // 0 < x} :=
  ⟨fixedSourceThreshold (rate.coefficient:ℝ) (blockExponent r/64) (min target 1),
    (fixedSourceThreshold_spec rate.coefficient.property
      (div_pos (blockExponent_pos r) (by norm_num : (0:ℝ) < 64)) (lt_min positive zero_lt_one)).1⟩

theorem installedSpatialGramLimit_spec (r : ℕ) (rate : ForcingSeedRate) (target : ℝ)
    (positive : 0 < target) {h : ℝ} (hp : 0 < h)
    (small : h ≤ (installedSpatialGramLimit r rate target positive:ℝ)) :
    (rate.coefficient:ℝ)*h^(blockExponent r/64) ≤ min target 1 := by
  have gain : 0 < blockExponent r/64 := div_pos (blockExponent_pos r) (by norm_num)
  have buy := fixedSourceThreshold_spec rate.coefficient.property gain (lt_min positive zero_lt_one)
  simpa only [one_mul,pow_one,mul_comm] using
    buy.2.2 h 1 hp small zero_lt_one le_rfl 1 le_rfl
      (rate.coefficient:ℝ) rate.coefficient.property le_rfl


/-- Locate the first unavailable source on a selected cell, or a missing
mean. After the quadratic and cubic words, the same pair of returns has
zero cubic mean and its normalized tensor satisfies the original, requested
and unit prices on one neighborhood in each chart. -/
def FailedSpatialSourceReturn
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M)
    (r m : ℕ) (inverse : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (K₀ E₀ : ℝ≥0) (o : «ι» → E n) (b : {t : ℝ // 0 < t}) (box : Finset (Fin n → ℤ)) (target : ℝ) : Prop :=
  ∀ (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (U : MixedPhysicalWeight (ℕ ⊕ ℕ) n M)
    (primary : PrimaryFeedbackComponents (site.withMaterialPhases phase wave) m K₀ E₀),
    primary.selected = U → U.weight.mean = 0 →
    ∀ cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U,
    cover.countRate ≤ cost.primaryCount.coefficient →
    let L := site.withMaterialPhases phase wave
    let d := nativeGridFeedbackDepth n r
    let Q := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
    let raw := fun i : Fin 3 => MaterialGridKernelCosts.rates basis (inverse i)
    let R := fun i : Fin 3 => (raw i).buffered
    let P := nativeGridFeedbackParameters (κ:=ℕ ⊕ ℕ) («ι»:=«ι») (q:=q) (M:=M)
      j dual basis r m R Q (nativeGridCountRate «ι» n)
    let book := prepaidGridBook (κ:=ℕ ⊕ ℕ) («ι»:=«ι») (q:=q) (M:=M)
      j dual basis m d R Q (nativeGridCountRate «ι» n)
    let rates := prepaidGridRates (κ:=ℕ ⊕ ℕ) («ι»:=«ι») (q:=q) (M:=M)
      j dual basis r m d R Q (nativeGridCountRate «ι» n) P
    let order := quarticFeedbackSourceOrder m d
    let stage := fun (i : Fin 3) (V : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) =>
      MixedStageInput (Cut:=(Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))) (q:=q)
        j dual basis L (R i) (rates i) (quarticFeedbackBase m d i) d U V U i cover
    let words := fun (V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) (i : Fin 3) ↦
      SelectedMaterialGridWords (q:=q) j dual basis site phase wave r m raw cost o b box U cover V Z i
    let means := fun (V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) (i : Fin 3) ↦
      MaterialGridMeanData (q:=q) j dual basis site phase wave r m raw cost U V Z i
    let missing := fun (V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) (i : Fin 3) ↦
      ∃ c l, ∀ W, ¬ SelectedGridWordInput (q:=q) j dual basis site phase wave r m raw cost o b box
        U cover V Z i c l W
    (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*(P.β+P.η) →
    (∀ (i : Fin 3) (y : ℝ), (y = blockExponent r ∨ y = blockExponent r + 2*P.β) →
      ∀ a z, z ∈ L.obs a →
        let w : {t : ℝ // 0 < t} :=
          ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
        L.observedVelocityWindow U a (order i) w (book.2 0) (P.β+P.η) 0 z) →
    missing U U 0 ∨ ¬ Nonempty (means U U 0) ∨
    words U U 0 ∧ Nonempty (means U U 0) ∧
    ∃ s : stage 0 U, MaterialGridReturn j dual basis site phase wave r m raw cost box U cover s ∧
      (missing (s.output j dual basis) U 1 ∨
       words (s.output j dual basis) U 1 ∧
       ∃ t : stage 1 (s.output j dual basis),
         MaterialGridReturn j dual basis site phase wave r m raw cost box U cover t ∧
         (t.output j dual basis).weight.mean = 0 ∧
         let T := mixedFourthZeroTensor L U (s.output j dual basis) (t.output j dual basis)
         let A₀ := (site.amplitude^(blockExponent r))^(-3:ℝ)*site.amplitude^(-(blockExponent r/32))
         let w : {v : ℝ // 0 < v} := ⟨Real.sqrt (site.amplitude^(blockExponent r)),
           Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
         let rate := quarticGramSeedRate (order 2) (book.2 0) (book.2 1) (book.2 2) 2
         (∀ a z, z ∈ L.obs a → ∃ O : Set (E n), IsOpen O ∧ z ∈ O ∧ O ⊆ (L.chart a).target ∧
           ForcingJet (order 2) w O {z} (A₀⁻¹ • chartTensorField (L.chart a) T.val)
             ((rate.coefficient:ℝ)*site.amplitude^(blockExponent r/64)) ∧
           ForcingJet (order 2) w O {z} (A₀⁻¹ • chartTensorField (L.chart a) T.val) target ∧
           ForcingJet (order 2) w O {z} (A₀⁻¹ • chartTensorField (L.chart a) T.val) 1) ∧
         (∀ ob : OpenPartialHomeomorph M (E n), ob ∈ maximalAtlas 𝓘(ℝ,E n) ∞ M →
           ContDiffOn ℝ ∞ (A₀⁻¹ • chartTensorField ob T.val) ob.target) ∧
         (missing (s.output j dual basis) (t.output j dual basis) 2 ∨
          ¬ Nonempty (means (s.output j dual basis) (t.output j dual basis) 2)))

/-- Extract the failed source without imposing a cubic or fourth solve
on fields outside the two actual returns. -/
theorem SelectedSpatialSourceObstruction.failed_return
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M)
    (r m : ℕ) (inverse : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (K₀ E₀ : ℝ≥0) (o : «ι» → E n) (b : {t : ℝ // 0 < t}) (box : Finset (Fin n → ℤ))
    (target : ℝ)
    (blocked : SelectedSpatialSourceObstruction (q:=q) j dual basis site r m inverse cost K₀ E₀ o b box)
    (paid :
      let rate := installedSpatialGramRate (q:=q) j dual basis site.atlas
        ⟨site.window,site.closed,site.inside⟩ r m inverse cost
      (rate.coefficient:ℝ)*site.amplitude^(blockExponent r/64) ≤ min target 1) :
    FailedSpatialSourceReturn (q:=q) j dual basis site r m inverse cost K₀ E₀ o b box target := by
  classical
  unfold FailedSpatialSourceReturn
  intro phase wave U primary same zero cover many L d Q raw R P book rates order stage words means
    missing loss velocity
  have locate (V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) (i : Fin 3)
      (absent : ¬ words V Z i) : missing V Z i := by
    by_contra noMissing
    apply absent
    intro c l
    by_contra noWord
    exact noMissing ⟨c,l,fun W ok ↦ noWord ⟨W,ok⟩⟩
  by_cases firstWords : words U U 0
  case neg => exact Or.inl (locate U U 0 firstWords)
  right
  by_cases firstMean : Nonempty (means U U 0)
  case neg => exact Or.inl firstMean
  right
  refine ⟨firstWords,firstMean,?_⟩
  obtain ⟨mean⟩ := firstMean
  by_contra noReturn
  refine blocked phase wave U primary same zero cover many loss velocity ⟨firstWords,mean⟩ ?_ ?_
  · intro s hs
    by_contra absent
    exact noReturn ⟨s,hs,Or.inl (locate (s.output j dual basis) U 1 absent)⟩
  intro s t hs ht cubic T A₀ w rate jets regular
  by_contra absent
  apply noReturn
  refine ⟨s,hs,?_⟩
  by_cases supplied : words (s.output j dual basis) U 1
  case neg => exact Or.inl (locate (s.output j dual basis) U 1 supplied)
  refine Or.inr ⟨supplied,t,ht,cubic,?_,regular,?_⟩
  · intro a z hz
    obtain ⟨O,op,hit,inside,jet⟩ := jets a z hz
    have price : (rate.coefficient:ℝ)*site.amplitude^(blockExponent r/64) ≤ min target 1 := paid
    exact ⟨O,op,hit,inside,jet,jet.increase (price.trans (min_le_left _ _)),
      jet.increase (price.trans (min_le_right _ _))⟩
  by_cases ok : words (s.output j dual basis) (t.output j dual basis) 2
  · right
    rintro ⟨last⟩
    exact absent ⟨⟨ok,last⟩⟩
  exact Or.inl (locate (s.output j dual basis) (t.output j dual basis) 2 ok)

#print axioms installedSpatialGramLimit_spec
#print axioms SelectedSpatialSourceObstruction.failed_return

/-- The common determinant price may be smaller than one. Pay its
exact value before installing the map, so that the unchanged mesh fits
the phase collar even in that case. -/
def installedSpatialCollarLimit {r : ℕ} (P : PhysicalFeedbackParameters n r)
    (cost : NativeGridSeedCosts) : {t : ℝ // 0 < t} :=
  let C := commonMaterialDeterminantPrice cost.determinant
  ⟨(C:ℝ)^(1/P.detLoss),Real.rpow_pos_of_pos C.2 _⟩

theorem installedSpatialCollarLimit_spec {r : ℕ} (P : PhysicalFeedbackParameters n r)
    (cost : NativeGridSeedCosts) {h : ℝ} (hp : 0 < h)
    (small : h ≤ (installedSpatialCollarLimit P cost:ℝ)) :
    h^P.detLoss ≤ (commonMaterialDeterminantPrice cost.determinant:ℝ)*1 := by
  let C := commonMaterialDeterminantPrice cost.determinant
  have hd : 0 < P.detLoss :=
    add_pos_of_pos_of_nonneg P.eta_pos (mul_nonneg (by positivity) P.beta_pos.le)
  have paid : h^P.detLoss ≤ ((C:ℝ)^(1/P.detLoss))^P.detLoss :=
    Real.rpow_le_rpow hp.le small hd.le
  rw [← Real.rpow_mul C.2.le,div_mul_cancel₀ _ hd.ne',Real.rpow_one] at paid
  exact paid.trans_eq (mul_one _).symm

/-- Use the actual grade, attenuation and observation bodies of the
failed state. One mesh handles all three stages and either width band.
The origin may be chosen after seeing its spacing. -/
theorem PhysicalIterationStandard.exists_failed_spatial_mesh
    (ag : BufferedScalarAtlas «ι» n M) (collar : MaterialPhaseCollar ag (spatialObservedPriceGeometry ag).window)
    (plan : SpatialGridPriceBook) {blocks : PhysicalTransferBlocks ag}
    {comparison velocity : ℕ → ℝ≥0} (ticket : ObservedQuarticBlockPrices blocks comparison velocity)
    {c : «ι» → E n} {s : {v : ℝ // 0 < v}} {hs : (s:ℝ) ≤ 1}
    {g : Reference.Draft.Metric n M} {Fstar : M → E (criticalDim n)}
    (smooth : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ Fstar)
    {μ : ℝ} (hμ : 0 < μ) (hμ₁ : μ ≤ 1) {r : ℕ} {p : PhysicalIterationState (n:=n) (M:=M)}
    (std : PhysicalIterationStandard ag c s hs blocks.block g Fstar ((s:ℝ)*μ) r p)
    (eligible : p.amplitude ≤ SpatialGridPriceBook.fundedCap (q:=q) j dual basis ag
      (spatialObservedPriceGeometry ag) collar plan r) :
    let geometry := spatialObservedPriceGeometry ag
    let m := Checks.outputGrade (blockExponent (r+1))
    let raw := fun i : Fin 3 ↦ MaterialGridKernelCosts.rates basis (plan.inverse r i)
    let P := pricedGridParameters (κ:=ℕ ⊕ ℕ) (q:=q) j dual basis ag geometry r m raw (plan.seed r)
    let windows : FeedbackMaterialWindows ag (ℕ ⊕ ℕ) := ⟨geometry,fun _ _ _ ↦ 0,fun _ _ ↦ 0⟩
    let site := reachedMixedPhysicalSite ag blocks c s hs g Fstar smooth μ hμ hμ₁ r P p windows
    let fraction := SpatialGridPriceBook.fundedFraction j dual basis ag geometry collar plan r
    p.amplitude ≤ (installedSpatialCollarLimit P (plan.seed r):ℝ) →
    (let actual := (blocks.block (r+1)).grade
     ¬ ∃ (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ) (cuts : Finset (Fin n → ℤ))
        (primary : PrimaryFeedbackComponents (site.withMaterialPhases phase wave) actual
          (plan.primaryK r) (plan.primaryFee r))
        (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) primary.selected),
      cover.countRate ≤ (plan.seed r).primaryCount.coefficient ∧
      Nonempty (SpatialQuarticHistory (q:=q) j dual basis site phase wave r actual
        (plan.inverse r) (plan.seed r) cuts primary.selected cover)) →
    ∃ b : {t : ℝ // 0 < t},
      (b:ℝ) = physicalGridSpacing p.amplitude p.width (blocks.block r).ε P.detLoss fraction ∧
      (b:ℝ) ≤ 1 ∧ 2*materialGridRadius n b ≤ ag.radius ∧ 2*materialGridRadius n b ≤ collar.radius ∧
      (∀ y, y = blockExponent r ∨ y = blockExponent r+2*P.β → Real.sqrt (site.amplitude^y) ≤ b) ∧
      (∀ Δ : ℝ, site.amplitude^P.detLoss ≤ (commonMaterialDeterminantPrice (plan.seed r).determinant:ℝ)*Δ →
        materialGridRadius n b ≤ (commonMaterialSpectralFraction
          (fun i ↦ (plan.kernel r i).spectralFraction j dual basis (plan.inverse r i)):ℝ)*Δ) ∧
      (∀ (i : Fin 3) (Δ : ℝ), site.amplitude^P.detLoss ≤ ((plan.seed r).determinant i:ℝ)*Δ →
        (b:ℝ) ≤ Δ ∧ materialGridRadius n b ≤
          ((plan.kernel r i).spectralFraction j dual basis (plan.inverse r i):ℝ)*Δ) ∧
      ∀ o : «ι» → E n, ∃ box : Finset (Fin n → ℤ),
        ∃ stencil : ∀ a z, z ∈ tsupport (site.atlas.part a) →
          gridCardinalStencil (nativeChart (site.chart a) (o a) b z) ⊆ box,
        (∀ z, ((physicalGridPartition site.atlas site.center site.scale o b box stencil).fintsupport z).card ≤
          Fintype.card «ι»*2^n) ∧
        SelectedSpatialSourceObstruction (q:=q) j dual basis site r m (plan.inverse r) (plan.seed r)
          (plan.primaryK r) (plan.primaryFee r) o b box := by
  intro geometry m raw P windows site fraction small missing
  let factors := fun i : Fin 3 ↦ (plan.kernel r i).spectralFraction j dual basis (plan.inverse r i)
  let common := commonMaterialSpectralFraction factors
  let spectral : {t : ℝ // 0 < t} :=
    ⟨min (min 1 (common:ℝ)) ((collar.radius:ℝ)/2),
      lt_min (lt_min zero_lt_one common.2) (half_pos collar.radius.2)⟩
  let C := commonMaterialDeterminantPrice (plan.seed r).determinant
  have price := pricedGridAmplitudeCap_spec (κ:=ℕ ⊕ ℕ) (q:=q) j dual basis ag geometry r m raw (plan.seed r) fraction
  obtain ⟨hb,one,atlas,bands,span⟩ := std.material_grid_spacing (ticket.prices r).2.1 P spectral C
    (eligible.trans price.2.2.1)
  let b : {t : ℝ // 0 < t} :=
    ⟨physicalGridSpacing p.amplitude p.width (blocks.block r).ε P.detLoss fraction,hb⟩
  have phase : materialGridRadius n b ≤ (collar.radius:ℝ)/2 :=
    ((span 1 (installedSpatialCollarLimit_spec P (plan.seed r) p.positive small)).trans_eq
      (mul_one _)).trans (min_le_right _ _)
  refine ⟨b,rfl,one,atlas,by linarith only [phase],bands,?_,?_,?_⟩
  · intro Δ floor
    have pos := pos_of_mul_pos_right ((Real.rpow_pos_of_pos p.positive _).trans_le floor) C.2.le
    exact (span Δ floor).trans (mul_le_mul_of_nonneg_right
      ((min_le_left _ _).trans (min_le_right _ _)) pos.le)
  · intro i Δ floor
    have pos := pos_of_mul_pos_right ((Real.rpow_pos_of_pos p.positive _).trans_le floor)
      ((plan.seed r).determinant i).2.le
    have paid := span Δ (floor.trans (mul_le_mul_of_nonneg_right
      (le_commonMaterialDeterminantPrice (plan.seed r).determinant i) pos.le))
    have base : (b:ℝ) ≤ materialGridRadius n b := by
      apply le_mul_of_one_le_left b.2.le
      linarith only [Real.sqrt_nonneg (n:ℝ)]
    have slim : (spectral:ℝ) ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
    have share : (spectral:ℝ) ≤ factors i := (min_le_left _ _).trans
      ((min_le_right _ _).trans (commonMaterialSpectralFraction_le factors i))
    exact ⟨base.trans (paid.trans (mul_le_of_le_one_left pos.le slim)),
      paid.trans (mul_le_mul_of_nonneg_right share pos.le)⟩
  intro o
  obtain ⟨box,stencil⟩ := exists_gridStencil_truncation site.atlas site.center site.scale o b
  refine ⟨box,stencil,(physicalGridPartition_spec site.atlas site.center site.scale o b box stencil).2.2.1,?_⟩
  unfold SelectedSpatialSourceObstruction
  intro phase₀ wave U primary same zero cover many L d Q raw' R P' book rates order stage source
    loss velocity₀ firstData secondWords fourthData
  apply missing
  have gradeEq : (blocks.block (r+1)).grade = m := (ticket.prices (r+1)).1
  rw [gradeEq]
  exact spatial_generation_of_selected_primary (q:=q) j dual basis site phase₀ wave r m (plan.inverse r)
    (plan.seed r) o b box stencil U primary same zero cover many (spatialObservedPriceGeometry_carries ag)
    one bands rfl (eligible.trans price.2.2.2) loss velocity₀ firstData secondWords fourthData

#print axioms installedSpatialCollarLimit_spec
#print axioms PhysicalIterationStandard.exists_failed_spatial_mesh

end InstalledSpatialGrid

section FundedBand
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Installation.FirstJetClass
open Endpoint.GaussianPrimary CriticalEmbedding.NewBatch09 Correction.IntegerCarriers
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance fundedBandFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance fundedBandFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 150000

variable {idx M : Type*} {n r : ℕ} [Fintype idx] [DecidableEq idx]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ,E n) M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "IM" => 𝓘(ℝ,X)

/-- The same threshold pays either band against any of the three
determinant prices. It is independent of the map, origins and budget. -/
def fundedBandLimit (r : ℕ) (cost : NativeGridSeedCosts) (tol : {v : ℝ // 0 < v}) :
    {v : ℝ // 0 < v} :=
  let D₀ := commonMaterialDeterminantPrice cost.determinant
  ⟨fixedSourceThreshold (D₀:ℝ) (physicalFeedbackGain r) (tol:ℝ),
    (fixedSourceThreshold_spec D₀.2.le (physicalFeedbackGain_pos r) tol.2).1⟩

private theorem funded_band_transfer {x b d R : ℝ} (hb : 0 < b)
    (hd : 0 ≤ d) (ratio : d / b ≤ R) (k : ℕ) (hx : 0 ≤ x) {K : ℝ}
    (row : b^k*x ≤ K) : d^k*x ≤ R^k*K := by
  calc
    _ = (d/b)^k*(b^k*x) := by rw [← mul_assoc,← mul_pow,div_mul_cancel₀ _ hb.ne']
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (div_nonneg hd hb.le) ratio k) row
      (mul_nonneg (pow_nonneg hb.le k) hx) (pow_nonneg ((div_nonneg hd hb.le).trans ratio) k)

/-- Measured demand and comparison jets on the same site. The Hessian
is that of the updated comparison, with no division by the slope.
The demand may be tested at any finite order, chosen even after entry. -/
def FundedBandRows (ag : BufferedScalarAtlas idx n M) (P : PhysicalFeedbackParameters n r)
    (cost : NativeGridSeedCosts) (N : ℕ) (L : ℝ) (tol : {v : ℝ // 0 < v})
    (site : MixedPhysicalSite Key idx n M) : Prop :=
  ∀ (a : Fin 3) (Δ : ℝ), site.amplitude^P.detLoss ≤ (cost.determinant a:ℝ)*Δ →
  ∀ y : ℝ, y = blockExponent r ∨ y = blockExponent r + 2*P.β →
    let d := Real.sqrt (site.amplitude^y)
    0 < Δ ∧ ∀ i, ∀ z ∈ site.obs i,
      let f := nativePosition (site.reference ∘ ((ag.chart i).symm : X → M)) (site.center i) site.scale
      (∀ k ≤ 2, ‖iteratedFDeriv ℝ k (fderiv ℝ f) z‖ ≤ L) ∧
      (∀ k : ℕ, 1 ≤ k → k+1 ≤ N →
        d^k * ‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian f) z‖ ≤ ((tol:ℝ)*Δ)^k) ∧
      ∀ J : ℕ, ∀ k ≤ J,
        d^k * ‖iteratedFDeriv ℝ k (chartTensorField (site.chart i) site.demand.val) z‖ ≤
          ((tol:ℝ)*Δ)^k * (exists_physicalMixedSite_demand_forcingJet_bound (κ:=Key) ag
            (Checks.outputGrade (blockExponent r)) J).choose

theorem PhysicalIterationStandard.funded_band_rows
    {ag : BufferedScalarAtlas idx n M} {blocks : PhysicalTransferBlocks ag}
    {comparison velocity : ℕ → ℝ≥0} (ticket : ObservedQuarticBlockPrices blocks comparison velocity)
    {c : idx → X} {s : {v : ℝ // 0 < v}} (hs : (s:ℝ) ≤ 1)
    {g : Reference.Draft.Metric n M} {Fstar : M → Y} (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fstar)
    {μ L α guard : ℝ} (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (hg : 0 < guard)
    {budget : ℕ → ℝ} {p : PhysicalIterationState (n:=n) (M:=M)} {N : ℕ}
    (std : PhysicalIterationStandard ag c s hs blocks.block g Fstar ((s:ℝ)*μ) r p)
    (entry : p.amplitude ≤ finiteExitCap ag blocks budget guard hg r)
    (source : PhysicalCorrectionOrderAt ag c s blocks.block g Fstar μ L α guard r N p)
    (P : PhysicalFeedbackParameters n r) (windows : FeedbackMaterialWindows ag Key)
    (cost : NativeGridSeedCosts) (tol : {v : ℝ // 0 < v})
    (small : p.amplitude ≤ (fundedBandLimit r cost tol:ℝ)) :
    FundedBandRows ag P cost N L tol
      (reachedMixedPhysicalSite ag blocks c s hs g Fstar smooth μ hμ hμ₁ r P p windows) := by
  let C := commonMaterialDeterminantPrice cost.determinant
  let b := p.width*p.amplitude^(blocks.block r).ε
  let site := reachedMixedPhysicalSite ag blocks c s hs g Fstar smooth μ hμ hμ₁ r P p windows
  have width := physicalUniformThreshold_buffer ag blocks.block budget guard hg r p.positive
    (entry.trans (Endpoint.finiteExitCap_le_uniform ag blocks budget guard hg r))
    p.width_pos p.width_le_one
  have hb : 0 < b := width.1
  have pay : (C:ℝ)*p.amplitude^(physicalFeedbackGain r) ≤ (tol:ℝ) := by
    have fee := (fixedSourceThreshold_spec C.2.le (physicalFeedbackGain_pos r) tol.2).2.2
      p.amplitude 1 p.positive small zero_lt_one le_rfl 1 le_rfl (C:ℝ) C.2.le le_rfl
    rw [one_mul,pow_one,mul_comm] at fee
    exact fee
  intro a Δ reserve y band d
  have pos : 0 < Δ := pos_of_mul_pos_right
    ((Real.rpow_pos_of_pos p.positive _).trans_le reserve) (cost.determinant a).2.le
  have all : p.amplitude^P.detLoss ≤ (C:ℝ)*Δ :=
    reserve.trans (mul_le_mul_of_nonneg_right (le_commonMaterialDeterminantPrice cost.determinant a) pos.le)
  have row := std.feedback_windows (ticket.prices r).2.1 P C.2 all band
  have ratio : d / b ≤ (tol:ℝ)*Δ := by
    apply (div_le_iff₀ hb).mpr
    have f : d / (b*Δ) ≤ (tol:ℝ) := row.2.2.2.2.2.2.2.1.trans pay
    exact ((div_le_iff₀ (mul_pos hb pos)).mp f).trans_eq (by ring)
  refine ⟨pos,?_⟩
  intro i z hz f
  have array := (source.native_source hs).2.2 i z hz
  refine ⟨array.2.1,?_,?_⟩
  · intro k hk high
    have scale : b^k * ‖iteratedFDeriv ℝ (k+1) (fderiv ℝ f) z‖ ≤ 1 :=
      array.2.2.1 (k+1) (by omega) high
    change d^k * ‖iteratedFDeriv ℝ k (fderiv ℝ (fderiv ℝ f)) z‖ ≤ _
    rw [norm_iteratedFDeriv_fderiv]
    exact (funded_band_transfer hb row.2.1.le ratio k (norm_nonneg _) scale).trans_eq (mul_one _)
  · intro J k hk
    have paid := (exists_physicalMixedSite_demand_forcingJet_bound (κ:=Key) ag
      (Checks.outputGrade (blockExponent r)) J).choose_spec.2 windows.geometry c s hs
      (blocks.block r) (ticket.prices r).1 g Fstar smooth μ hμ hμ₁ r P.β P.beta_pos.le P.fine_width
      p windows.phase windows.wavelength std.1 width.2.2 ⟨b,hb⟩ le_rfl i
    exact funded_band_transfer hb row.2.1.le ratio k (norm_nonneg _) (paid.budget.2.2 k hk z hz)

#print axioms PhysicalIterationStandard.funded_band_rows
end FundedBand

end CriticalEmbedding.Convergence
end
