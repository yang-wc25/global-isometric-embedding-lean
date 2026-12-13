import CriticalEmbedding.Coefficients.NativeReachedPacketObservation
import CriticalEmbedding.Convergence.PhysicalSpatialCollaredAssembly
import CriticalEmbedding.Endpoint.NativeOriginalCubature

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

end CriticalEmbedding.Convergence

end

noncomputable section

namespace CriticalEmbedding.Convergence

open Set Manifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open Endpoint Installation Correction.Phase1 Smoothing
open scoped ContDiff Topology NNReal

/-- Consume one generated spatial history on this state. Its cover belongs
to the selected primary. Its three later weights use the same windows and
the same price schedule as the chosen physical blocks. -/
theorem physicalQuarticPacketSolve_of_spatial_generation
    {«ι» J S F M : Type*} {n q : ℕ} [Fintype «ι»] [DecidableEq «ι»]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    [T2Space M] [CompactSpace M]
    (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (dual : Module.Basis J ℝ (StrongDual ℝ (E n)))
    (basis : Module.Basis J ℝ F) (atlas : BufferedScalarAtlas «ι» n M)
    (geometry : MixedPriceGeometry atlas) (inverse : ℕ → Fin 3 → MixedInverseRates)
    (cost : ℕ → NativeGridSeedCosts) (primaryK primaryFee : ℕ → ℝ≥0)
    (chosen : PhysicalTransferBlocks atlas) (centers : «ι» → E n)
    (e : {v : ℝ // 0 < v}) (small : (e:ℝ) ≤ 1)
    (g : Reference.Draft.Metric n M) (Fout : M → E (criticalDim n))
    (smooth : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ Fout)
    (μ : ℝ) (μpos : 0 < μ) (μone : μ ≤ 1)
    (r : ℕ) (sampling : PhysicalFeedbackParameters n r)
    (state : PhysicalIterationState (n:=n) (M:=M))
    (phase₀ : «ι» → (ℕ ⊕ ℕ) → E n → ℝ) (wave₀ : «ι» → (ℕ ⊕ ℕ) → ℝ) :
    let grade := fun k => Checks.outputGrade (blockExponent (k+1))
    let book := fun k m => spatialFeedbackPrices (q:=q) j dual basis atlas geometry k m (inverse k) (cost k)
    let K := fun k m => (Fin.cases (primaryK k) (fun i => (book k m i).1.toNNReal) : Fin 4 → ℝ≥0)
    let fee := fun k m => (Fin.cases (primaryFee k) (fun i => (book k m i).2.toNNReal) : Fin 4 → ℝ≥0)
    QuarticBlockPrices chosen
      (fun k => quarticBlockComparisonPrice (grade k) (K k (grade k)) (fee k (grade k)))
      (fun k => quarticBlockVelocityPrice (K k (grade k))) →
    let m := (chosen.block (r+1)).grade
    let site := physicalMixedSite atlas geometry centers e small (chosen.block r) g Fout smooth
      μ μpos μone r sampling.β sampling.beta_pos.le sampling.fine_width state phase₀ wave₀
    (∃ (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ) (box : Finset (Fin n → ℤ))
       (primary : PrimaryFeedbackComponents (site.withMaterialPhases phase wave) m (primaryK r) (primaryFee r))
       (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) primary.selected),
       cover.countRate ≤ (cost r).primaryCount.coefficient ∧
       Nonempty (SpatialQuarticHistory (q:=q) j dual basis site phase wave r m
         (inverse r) (cost r) box primary.selected cover)) →
    PhysicalQuarticPacketSolve atlas centers e small chosen.block g Fout ((e:ℝ)*μ) r sampling.β state := by
  intro grade book K fee prices m site generation
  obtain ⟨phase,wave,box,primary,cover,many,⟨history⟩⟩ := generation
  let windows : FeedbackMaterialWindows atlas (ℕ ⊕ ℕ) := ⟨geometry,phase₀,wave₀⟩
  obtain ⟨selected,raw⟩ := reached_quartic_components_of_spatial_history (q:=q)
    j dual basis atlas chosen centers e small g Fout smooth μ μpos μone r sampling windows
    (inverse r) (cost r) (primaryK r) (primaryFee r) state phase wave box primary cover many history
  have same : m = grade r := (prices (r+1)).1
  have velocity : quarticBlockVelocityPrice (K r m) ≤ (chosen.block r).velocityPrice := by
    rw [same]
    exact (prices r).2.2.2.ge
  have comparison : quarticBlockComparisonPrice m (K r m) (fee r m) ≤ (chosen.block r).comparisonPrice := by
    rw [same]
    exact (prices r).2.2.1.ge
  exact physicalQuarticPacketSolve_of_components atlas centers e small chosen.block g Fout
    ((e:ℝ)*μ) r sampling.β state (K r m) (fee r m) velocity comparison (selected:=selected) raw

#print axioms physicalQuarticPacketSolve_of_spatial_generation

end CriticalEmbedding.Convergence

end

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Reference Endpoint Convergence Convergence.Smoothing Correction.Phase1 Installation
open SignedPencils SignedPencils.P03 SignedPencils.P04
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open scoped ContDiff Topology NNReal

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M]
  {L : Type*} [Fintype L]

/-- The window purchased for the preferred chart contains the entire
support of its partition row, with the original chart and atlas. -/
theorem registered_geometry_carries
    (atlas : BufferedScalarAtlas L n M) (chart : L → M)
    (charts : ∀ i, (atlas.chart i).toPartialEquiv = extChartAt 𝓘(ℝ,CriticalEmbedding.E n) (chart i))
    (geometry : MixedPriceGeometry atlas)
    (cover : ∀ i, originalCutoffBody atlas chart i ⊆ interior (geometry.window i)) (i : L) :
    tsupport (atlas.part i) ⊆ geometry.window i := by
  intro x hx
  have inside := atlas.subordinate i hx
  have one : atlas.cutoff i (atlas.chart i x) = 1 :=
    atlas.plateau i x hx (Metric.mem_ball_self atlas.radius_pos)
  apply interior_subset
  apply cover i
  refine ⟨atlas.chart i x,subset_tsupport _ (one.trans_ne one_ne_zero),?_⟩
  change (extChartAt 𝓘(ℝ,CriticalEmbedding.E n) (chart i)).symm (atlas.chart i x) = x
  exact (congrArg (fun e : PartialEquiv M (CriticalEmbedding.E n) => e.symm (atlas.chart i x))
    (charts i)).symm.trans ((atlas.chart i).left_inv inside)

#print axioms registered_geometry_carries

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end
