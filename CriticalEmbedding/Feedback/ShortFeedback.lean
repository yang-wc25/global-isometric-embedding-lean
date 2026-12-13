import CriticalEmbedding.Feedback.QuadraticVelocity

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

variable {q : ℕ} {Idx F : Type*} [Fintype Idx] [DecidableEq Idx]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {atlas : BufferedScalarAtlas L n M}
  (tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis Idx ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis : Module.Basis Idx ℝ F)
  (geometry : MixedPriceGeometry atlas)

local notation "Pos" => {s : ℝ // 0 < s}

variable [DecidableEq L]

/-- One advance purchase for the shortened physical history, at the same
sampling parameters as the original charged primary election. The
installation is evaluated at exactly those parameters. -/
private theorem registered_short_feedback_purchase_budget
    (comparison velocityFee : ℕ → ℝ≥0)
    (budgets : ∀ B : PhysicalTransferBlocks atlas, QuarticBlockPrices B comparison velocityFee →
      ∀ r : ℕ, 4*(4:ℝ) ≤ (B.block r).velocityPrice ∧
        4*4+(2:ℝ)^(B.block (r+1)).grade*(10*4^2) ≤ (B.block r).comparisonPrice)
    (stage m : ℕ) (inverse : Fin 3 → MixedInverseRates) (kernel : Fin 3 → MaterialGridKernelCosts)
    (raw : NativeGridSeedCosts) (tags : ℕ) (halo radius freq shape err : ℝ≥0)
    (B K shift : ℝ) :
    let cost := registeredFirstMovement raw
    let depth := nativeGridFeedbackDepth n stage
    let H := quarticFeedbackOrder m depth
    let rates := fun i : Fin 3 => MaterialGridKernelCosts.rates basis (inverse i)
    let P := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) tensor dual basis atlas geometry stage m rates cost
    let spectral := commonMaterialSpectralFraction
      (fun i => (kernel i).spectralFraction tensor dual basis (inverse i))
    let Q := cost.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside stage m
    let R := fun i : Fin 3 => (rates i).buffered
    let extra := registeredQuadraticVelocity (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M)
      tensor dual basis stage m R Q
    let full := cost.registeredQuadraticReserve extra.coefficient
    let later := full.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside stage m
    let book := prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M)
      tensor dual basis m depth R later (nativeGridCountRate L n)
    let fourth := quarticGramSeedRate (quarticFeedbackSourceOrder m depth 2)
      (book.2 0) (book.2 1) (book.2 2) 2
    let N := quarticFeedbackBase m depth 2
    let movement := registeredFourthFieldPrice q (N+3) tensor atlas geometry B K 1
    let A := spatialPrimaryTotalPrice n tags 1 halo radius
    let T := atlas.integerPacketTransitionCost geometry.window geometry.closed geometry.inside H
    let V := A*(packetTransitionPrice T H * spatialPrimaryNativePrice H freq shape)
    let E := A*(gaussianProjectionFactor atlas geometry.window geometry.closed geometry.inside m*err)
    ∃ W : ℝ, ∃ cap : Pos, ∀ u a : ℝ, ∀ hp : 0 < a, a ≤ u → u ≤ 1 → u ≤ (cap:ℝ) →
      (∀ c g : ℝ, c ≤ max 1 |W| → 1/40 ≤ g → c*a^g ≤ u) →
      OriginalChargedRadialMeshAt atlas geometry P spectral
        (commonMaterialDeterminantPrice cost.determinant) a hp ∧
      a ≤ prepaidGridCap (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M) tensor dual basis stage m depth R Q ∧
      (fourth.coefficient:ℝ)*a^(blockExponent stage/64) ≤ 1 ∧
      a ≤ registeredQuadraticCap (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M) tensor dual basis stage m (R 0) Q ∧
      (raw.meanMovement 0:ℝ)*a^(1/40:ℝ) ≤ 3 ∧
      ((N+3:ℕ):ℝ)*movement*a^(1/40:ℝ) ≤ 3 ∧
      V*a^(3/160:ℝ) ≤ 1 ∧ E*a^(3/160:ℝ) ≤ 1 ∧
      u ≤ 1/2 ∧ shift*a^(7/8:ℝ) ≤ u ∧
      ∀ (chosen : PhysicalTransferBlocks atlas)
        (prices : QuarticBlockPrices chosen comparison velocityFee)
        (_ : (chosen.block (stage+1)).grade = m)
        (centers : L → CriticalEmbedding.E n) (e : Pos) (small : (e:ℝ) ≤ 1)
        (g : Reference.Draft.Metric n M) (Fout : M → CriticalEmbedding.E (criticalDim n))
        (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fout)
        (μ : ℝ) (μpos : 0 < μ) (μone : μ ≤ 1)
        (state : PhysicalIterationState (n:=n) (M:=M)) (_ : state.amplitude = a)
        (phase₀ : L → (ℕ ⊕ ℕ) → CriticalEmbedding.E n → ℝ) (wave₀ : L → (ℕ ⊕ ℕ) → ℝ)
        (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
        (U : MixedPhysicalWeight (ℕ⊕ℕ) n M),
        let site := physicalMixedSite atlas geometry centers e small (chosen.block stage) g Fout smooth
          μ μpos μone stage P.β P.beta_pos.le P.fine_width state phase₀ wave₀
        let installed := site.withMaterialPhases phase wave
        (∀ i, (cost.meanMovement i:ℝ) = 3) → (∀ i, (cost.meanError i:ℝ) = 3) →
        (∃ primary : PrimaryFeedbackComponents installed m 1 1, primary.selected = U) →
        ∀ (cover : MixedPrimaryCover installed U), cover.countRate ≤ cost.primaryCount.coefficient →
          (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*(P.β+P.η) →
          (∃ box : Finset (Fin n → ℤ), Nonempty (RegisteredFeedbackHistory (q:=q)
            tensor dual basis site phase wave stage m rates cost box U cover)) →
          PhysicalQuarticPacketSolve atlas centers e small chosen.block g Fout ((e:ℝ)*μ)
            stage (fourthExitSlope stage) state := by
  intro cost depth H rates P spectral Q R extra full later book fourth N movement A T V E
  let election := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) tensor dual basis atlas geometry stage m rates full
  have same : election = P := by
    dsimp only [election,P,pricedGridParameters]
    apply original_native_grid_parameters_of_losses
      (Key₁:=ℕ⊕ℕ) (Atlas₁:=L) (codim₁:=q) (Manifold₁:=M) tensor dual basis stage m
    · intro i
      rfl
    · rfl
    · rfl
    · intro i
      fin_cases i <;> rfl
  obtain ⟨W,limit,buy⟩ := registered_physical_price (q:=q) tensor dual basis geometry stage m inverse kernel
    (raw.registeredQuadraticReserve extra.coefficient) tags halo radius freq shape err B K shift
  refine ⟨W,limit,?_⟩
  intro u a hp below one cap paid
  obtain ⟨mesh,bulk,cheap,squares,short,earlyMove,earlyLast,first,last,velocity,variation,half,changeFee,_⟩ :=
    buy u a hp below one cap paid
  have charged : OriginalChargedRadialMeshAt atlas geometry P spectral
      (commonMaterialDeterminantPrice cost.determinant) a hp := by
    rw [← same]
    exact mesh
  refine ⟨charged,bulk,cheap,short,first,last,velocity,variation,half,changeFee,?_⟩
  intro chosen prices grade centers e eone g Fout smooth μ μpos μone state amplitude phase₀ wave₀
    phase wave U site installed move error bought cover many loss history
  obtain ⟨primary,selected⟩ := bought
  obtain ⟨box,⟨chain⟩⟩ := history
  have settle (c g : ℝ) (hc : c ≤ max 1 |W|) (hg : 1/40 ≤ g) :
      c*site.amplitude^g ≤ u := by
    change c*state.amplitude^g ≤ u
    rw [amplitude]
    exact paid c g hc hg
  have budget : 4*(4:ℝ) ≤ (chosen.block stage).velocityPrice ∧
      4*4+(2:ℝ)^m*(10*4^2) ≤ (chosen.block stage).comparisonPrice := by
    rw [← grade]
    exact budgets chosen prices stage
  have returned := RegisteredFeedbackHistory.packet (q:=q) tensor dual basis site phase wave stage m
    rates cost box U cover chain (chosen.block stage) budget primary selected many loss
    (fun i => (move i).le) (fun i => (error i).le) one settle squares
  have hmove : state.amplitude = a := amplitude
  rw [← hmove] at earlyMove earlyLast
  have packet := returned earlyMove earlyLast
  have byGrade (k : ℕ) (eq : k = m) :
      ∃ T : QuarticPacketFamily n M, ∀ a z, z ∈ installed.obs a →
        Nonempty (QuarticPacketPrices T installed.demand installed.reference (installed.chart a) z
          (chosen.block stage) k (Real.sqrt site.amplitude) installed.σ site.amplitude installed.δ) := by
    rw [eq]
    exact packet
  exact PhysicalQuarticPacketSolve.atFourthExit P (byGrade _ grade)

theorem registered_short_feedback_purchase
    (stage m : ℕ) (inverse : Fin 3 → MixedInverseRates) (kernel : Fin 3 → MaterialGridKernelCosts)
    (raw : NativeGridSeedCosts) (tags : ℕ) (halo radius freq shape err : ℝ≥0)
    (B K shift : ℝ) :
    let cost := registeredFirstMovement raw
    let depth := nativeGridFeedbackDepth n stage
    let H := quarticFeedbackOrder m depth
    let rates := fun i : Fin 3 => MaterialGridKernelCosts.rates basis (inverse i)
    let P := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) tensor dual basis atlas geometry stage m rates cost
    let spectral := commonMaterialSpectralFraction
      (fun i => (kernel i).spectralFraction tensor dual basis (inverse i))
    let Q := cost.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside stage m
    let R := fun i : Fin 3 => (rates i).buffered
    let extra := registeredQuadraticVelocity (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M)
      tensor dual basis stage m R Q
    let full := cost.registeredQuadraticReserve extra.coefficient
    let later := full.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside stage m
    let book := prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M)
      tensor dual basis m depth R later (nativeGridCountRate L n)
    let fourth := quarticGramSeedRate (quarticFeedbackSourceOrder m depth 2)
      (book.2 0) (book.2 1) (book.2 2) 2
    let N := quarticFeedbackBase m depth 2
    let movement := registeredFourthFieldPrice q (N+3) tensor atlas geometry B K 1
    let A := spatialPrimaryTotalPrice n tags 1 halo radius
    let T := atlas.integerPacketTransitionCost geometry.window geometry.closed geometry.inside H
    let V := A*(packetTransitionPrice T H * spatialPrimaryNativePrice H freq shape)
    let E := A*(gaussianProjectionFactor atlas geometry.window geometry.closed geometry.inside m*err)
    ∃ W : ℝ, ∃ cap : Pos, ∀ u a : ℝ, ∀ hp : 0 < a, a ≤ u → u ≤ 1 → u ≤ (cap:ℝ) →
      (∀ c g : ℝ, c ≤ max 1 |W| → 1/40 ≤ g → c*a^g ≤ u) →
      OriginalChargedRadialMeshAt atlas geometry P spectral
        (commonMaterialDeterminantPrice cost.determinant) a hp ∧
      a ≤ prepaidGridCap (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M) tensor dual basis stage m depth R Q ∧
      (fourth.coefficient:ℝ)*a^(blockExponent stage/64) ≤ 1 ∧
      a ≤ registeredQuadraticCap (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M) tensor dual basis stage m (R 0) Q ∧
      (raw.meanMovement 0:ℝ)*a^(1/40:ℝ) ≤ 3 ∧
      ((N+3:ℕ):ℝ)*movement*a^(1/40:ℝ) ≤ 3 ∧
      V*a^(3/160:ℝ) ≤ 1 ∧ E*a^(3/160:ℝ) ≤ 1 ∧
      u ≤ 1/2 ∧ shift*a^(7/8:ℝ) ≤ u ∧
      ∀ (chosen : PhysicalTransferBlocks atlas)
        (prices : QuarticBlockPrices chosen registeredBlockComparison registeredBlockVelocity)
        (_ : (chosen.block (stage+1)).grade = m)
        (centers : L → CriticalEmbedding.E n) (e : Pos) (small : (e:ℝ) ≤ 1)
        (g : Reference.Draft.Metric n M) (Fout : M → CriticalEmbedding.E (criticalDim n))
        (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fout)
        (μ : ℝ) (μpos : 0 < μ) (μone : μ ≤ 1)
        (state : PhysicalIterationState (n:=n) (M:=M)) (_ : state.amplitude = a)
        (phase₀ : L → (ℕ ⊕ ℕ) → CriticalEmbedding.E n → ℝ) (wave₀ : L → (ℕ ⊕ ℕ) → ℝ)
        (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
        (U : MixedPhysicalWeight (ℕ⊕ℕ) n M),
        let site := physicalMixedSite atlas geometry centers e small (chosen.block stage) g Fout smooth
          μ μpos μone stage P.β P.beta_pos.le P.fine_width state phase₀ wave₀
        let installed := site.withMaterialPhases phase wave
        (∀ i, (cost.meanMovement i:ℝ) = 3) → (∀ i, (cost.meanError i:ℝ) = 3) →
        (∃ primary : PrimaryFeedbackComponents installed m 1 1, primary.selected = U) →
        ∀ (cover : MixedPrimaryCover installed U), cover.countRate ≤ cost.primaryCount.coefficient →
          (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*(P.β+P.η) →
          (∃ box : Finset (Fin n → ℤ), Nonempty (RegisteredFeedbackHistory (q:=q)
            tensor dual basis site phase wave stage m rates cost box U cover)) →
          PhysicalQuarticPacketSolve atlas centers e small chosen.block g Fout ((e:ℝ)*μ)
            stage (fourthExitSlope stage) state :=
  registered_short_feedback_purchase_budget (q:=q) tensor dual basis geometry
    registeredBlockComparison registeredBlockVelocity (fun _ prices r => registered_block_budgets prices r)
    stage m inverse kernel raw tags halo radius freq shape err B K shift

#print axioms registered_short_feedback_purchase

/-- Numerical entries computed from the four material prices.
No state, primary field, or choice of grid is part of the quote. -/
structure RegisteredPhysicalQuote where
  inverse : Fin 3 → MixedInverseRates
  kernel : Fin 3 → MaterialGridKernelCosts
  pre : ℝ
  mass : ℝ≥0
  intensity : ℝ≥0
  shape : ℝ≥0
  frequency : ℝ≥0
  tags : ℕ
  halo : ℝ≥0
  radius : ℝ≥0
  error : ℝ≥0
  shift : ℝ

/-- The quantities still available at a failed state after paying the
material prices. The final exclusion concerns precisely its own primary
and the selected continuation of those same fields. -/
def RegisteredPhysicalQuote.PaidFailure
    (stage m count slots : ℕ) (det : Fin 3 → Pos) (d : ℕ) (power : Pos)
    (P : PhysicalFeedbackParameters n stage) (reply : RegisteredPhysicalQuote)
    (B K u : ℝ) (chosen : PhysicalTransferBlocks atlas)
    (centers : L → CriticalEmbedding.E n) (e : Pos) (small : (e:ℝ) ≤ 1)
    (g : Reference.Draft.Metric n M) (Fout : M → CriticalEmbedding.E (criticalDim n))
    (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fout)
    (μ : ℝ) (μpos : 0 < μ) (μone : μ ≤ 1) (state : PhysicalIterationState (n:=n) (M:=M))
    (spatialLoss : ℕ := 0) : Prop :=
  let raw := registeredPhysicalAtomsFrom geometry stage m count slots (registeredReservedSeed det spatialLoss) d power reply.pre
    reply.mass reply.intensity reply.shape reply.frequency
  let cost := registeredFirstMovement raw
  let depth := nativeGridFeedbackDepth n stage
  let H := quarticFeedbackOrder m depth
  let rates := fun i : Fin 3 => MaterialGridKernelCosts.rates basis (reply.inverse i)
  let spectral := commonMaterialSpectralFraction
    (fun i => (reply.kernel i).spectralFraction tensor dual basis (reply.inverse i))
  let Q := cost.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside stage m
  let R := fun i : Fin 3 => (rates i).buffered
  let extra := registeredQuadraticVelocity (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M)
    tensor dual basis stage m R Q
  let full := cost.registeredQuadraticReserve extra.coefficient
  let later := full.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside stage m
  let book := prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M)
    tensor dual basis m depth R later (nativeGridCountRate L n)
  let fourth := quarticGramSeedRate (quarticFeedbackSourceOrder m depth 2)
    (book.2 0) (book.2 1) (book.2 2) 2
  let N := quarticFeedbackBase m depth 2
  let movement := registeredFourthFieldPrice q (N+3) tensor atlas geometry B K 1
  let A := spatialPrimaryTotalPrice n reply.tags 1 reply.halo reply.radius
  let T := atlas.integerPacketTransitionCost geometry.window geometry.closed geometry.inside H
  let V := A*(packetTransitionPrice T H * spatialPrimaryNativePrice H reply.frequency reply.shape)
  let E := A*(gaussianProjectionFactor atlas geometry.window geometry.closed geometry.inside m*reply.error)
  let a := state.amplitude
  pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) tensor dual basis atlas geometry stage m rates cost = P ∧
  spatialPrimaryLoss n P.β P.β ≤ 1/160 ∧
  OriginalChargedRadialMeshAt atlas geometry P spectral
    (commonMaterialDeterminantPrice det) a state.positive ∧
  a ≤ prepaidGridCap (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M) tensor dual basis stage m depth R later ∧
  (fourth.coefficient:ℝ)*a^(blockExponent stage/64) ≤ 1 ∧
  a ≤ registeredQuadraticCap (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M) tensor dual basis stage m (R 0) Q ∧
  (raw.meanMovement 0:ℝ)*a^(1/40:ℝ) ≤ 3 ∧
  ((N+3:ℕ):ℝ)*movement*a^(1/40:ℝ) ≤ 3 ∧
  V*a^(3/160:ℝ) ≤ 1 ∧ E*a^(3/160:ℝ) ≤ 1 ∧
  u ≤ 1/2 ∧ reply.shift*a^(7/8:ℝ) ≤ u ∧
  ∀ (phase₀ : L → (ℕ ⊕ ℕ) → CriticalEmbedding.E n → ℝ) (wave₀ : L → (ℕ ⊕ ℕ) → ℝ)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ) (U : MixedPhysicalWeight (ℕ⊕ℕ) n M),
    let site := physicalMixedSite atlas geometry centers e small (chosen.block stage) g Fout smooth
      μ μpos μone stage P.β P.beta_pos.le P.fine_width state phase₀ wave₀
    let installed := site.withMaterialPhases phase wave
    (∃ primary : PrimaryFeedbackComponents installed m 1 1, primary.selected = U) →
    ∀ (cover : MixedPrimaryCover installed U), cover.countRate ≤ cost.primaryCount.coefficient →
      (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*(P.β+P.η) →
      ∀ box : Finset (Fin n → ℤ), ¬ Nonempty (RegisteredFeedbackHistory (q:=q)
        tensor dual basis site phase wave stage m rates cost box U cover)

/-- Choose the amplitude weight and the cap before looking at a state.
At failure the common election and all numerical debits are automatic. -/
theorem registered_paid_failure_budget
    (comparison velocityFee : ℕ → ℝ≥0)
    (budgets : ∀ B : PhysicalTransferBlocks atlas, QuarticBlockPrices B comparison velocityFee →
      ∀ r : ℕ, 4*(4:ℝ) ≤ (B.block r).velocityPrice ∧
        4*4+(2:ℝ)^(B.block (r+1)).grade*(10*4^2) ≤ (B.block r).comparisonPrice)
    (stage m count slots : ℕ) (det : Fin 3 → Pos) (d : ℕ) (power : Pos)
    (early : Fin 3 → MixedInverseRates) (reply : RegisteredPhysicalQuote) (B K : ℝ)
    (spatialLoss : ℕ := 0) :
    let P := registeredCalibratedStart (q:=q) tensor dual basis geometry stage m early
      (registeredReservedSeed det spatialLoss) d power
    ∃ W : ℝ, ∃ limit : Pos, ∀ u : ℝ, u ≤ 1 → u ≤ (limit:ℝ) →
    ∀ (chosen : PhysicalTransferBlocks atlas)
      (prices : QuarticBlockPrices chosen comparison velocityFee)
      (_ : (chosen.block (stage+1)).grade = m)
      (centers : L → CriticalEmbedding.E n) (e : Pos) (small : (e:ℝ) ≤ 1)
      (g : Reference.Draft.Metric n M) (Fout : M → CriticalEmbedding.E (criticalDim n))
      (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fout)
      (μ : ℝ) (μpos : 0 < μ) (μone : μ ≤ 1) (state : PhysicalIterationState (n:=n) (M:=M)),
      state.amplitude ≤ u →
      (∀ c v : ℝ, c ≤ max 1 |W| → 1/40 ≤ v → c*state.amplitude^v ≤ u) →
      (¬ PhysicalQuarticPacketSolve atlas centers e small chosen.block g Fout ((e:ℝ)*μ)
        stage (fourthExitSlope stage) state) →
      reply.PaidFailure (q:=q) tensor dual basis geometry stage m count slots det d power P
        B K u chosen centers e small g Fout smooth μ μpos μone state spatialLoss := by
  intro P
  let raw := registeredPhysicalAtomsFrom geometry stage m count slots (registeredReservedSeed det spatialLoss) d power reply.pre
    reply.mass reply.intensity reply.shape reply.frequency
  let rates := fun i : Fin 3 => MaterialGridKernelCosts.rates basis (reply.inverse i)
  have election := registered_physical_election_from (q:=q) tensor dual basis geometry stage m count slots
    (registeredReservedSeed det spatialLoss)
    d power reply.pre reply.mass reply.intensity reply.shape reply.frequency early rates
  have priced := registered_reserved_atoms_paid geometry stage m count slots spatialLoss det d power reply.pre
    reply.mass reply.intensity reply.shape reply.frequency
  obtain ⟨W,limit,buy⟩ := registered_short_feedback_purchase_budget (q:=q) tensor dual basis geometry comparison velocityFee budgets
    stage m reply.inverse reply.kernel raw reply.tags reply.halo reply.radius reply.frequency
    reply.shape reply.error B K reply.shift
  refine ⟨W,limit,?_⟩
  intro u one small chosen prices grade centers e eone g Fout smooth μ μpos μone state below paid failed
  obtain ⟨mesh,grid,cheap,short,first,last,velocity,variation,half,changeFee,solve⟩ :=
    buy u state.amplitude state.positive below one small paid
  have same : pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) tensor dual basis atlas geometry stage m rates
      (registeredFirstMovement raw) = P := election.2.1
  have reserve := election.2.2
  change spatialPrimaryLoss n P.β P.β ≤ 1/160 at reserve
  rw [← same] at reserve ⊢
  refine ⟨rfl,reserve,mesh,grid,cheap,short,first,last,velocity,variation,half,changeFee,?_⟩
  intro phase₀ wave₀ phase wave U site installed primary cover many loss box history
  exact failed (solve chosen prices grade centers e eone g Fout smooth μ μpos μone state rfl
    phase₀ wave₀ phase wave U priced.2.2.2.2.2.2.1 priced.2.2.2.2.2.2.2 primary cover many loss ⟨box,history⟩)

theorem registered_paid_failure
    (stage m count slots : ℕ) (det : Fin 3 → Pos) (d : ℕ) (power : Pos)
    (early : Fin 3 → MixedInverseRates) (reply : RegisteredPhysicalQuote) (B K : ℝ) :
    let P := registeredCalibratedStart (q:=q) tensor dual basis geometry stage m early
      (registeredPhysicalSeed det) d power
    ∃ W : ℝ, ∃ limit : Pos, ∀ u : ℝ, u ≤ 1 → u ≤ (limit:ℝ) →
    ∀ (chosen : PhysicalTransferBlocks atlas)
      (prices : QuarticBlockPrices chosen registeredBlockComparison registeredBlockVelocity)
      (_ : (chosen.block (stage+1)).grade = m)
      (centers : L → CriticalEmbedding.E n) (e : Pos) (small : (e:ℝ) ≤ 1)
      (g : Reference.Draft.Metric n M) (Fout : M → CriticalEmbedding.E (criticalDim n))
      (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fout)
      (μ : ℝ) (μpos : 0 < μ) (μone : μ ≤ 1) (state : PhysicalIterationState (n:=n) (M:=M)),
      state.amplitude ≤ u →
      (∀ c v : ℝ, c ≤ max 1 |W| → 1/40 ≤ v → c*state.amplitude^v ≤ u) →
      (¬ PhysicalQuarticPacketSolve atlas centers e small chosen.block g Fout ((e:ℝ)*μ)
        stage (fourthExitSlope stage) state) →
      reply.PaidFailure (q:=q) tensor dual basis geometry stage m count slots det d power P
        B K u chosen centers e small g Fout smooth μ μpos μone state :=
  registered_paid_failure_budget (q:=q) tensor dual basis geometry
    registeredBlockComparison registeredBlockVelocity (fun _ prices r => registered_block_budgets prices r)
    stage m count slots det d power early reply B K

#print axioms registered_paid_failure

/-- Buy the two announced observation coefficients before choosing the state.
The elected losses and the first entry of the book do not change. -/
def registeredRepricedCosts (cost : NativeGridSeedCosts) (fee : Fin 2 → ForcingSeedRate) :
    NativeGridSeedCosts :=
  {cost with mean := fun i => ⟨(cost.mean i).coefficient+(fee i).coefficient,(cost.mean i).loss⟩}

def registeredRepricedFourth
    (stage m count slots : ℕ) (det : Fin 3 → Pos) (d : ℕ) (power : Pos)
    (reply : RegisteredPhysicalQuote) (fee : Fin 2 → ForcingSeedRate)
    (spatialLoss : ℕ := 0) : ForcingSeedRate :=
  let raw := registeredPhysicalAtomsFrom geometry stage m count slots (registeredReservedSeed det spatialLoss) d power reply.pre
    reply.mass reply.intensity reply.shape reply.frequency
  let cost := registeredFirstMovement raw
  let depth := nativeGridFeedbackDepth n stage
  let rates := fun i : Fin 3 => MaterialGridKernelCosts.rates basis (reply.inverse i)
  let Q := cost.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside stage m
  let R := fun i : Fin 3 => (rates i).buffered
  let full := registeredRepricedCosts cost fee
  let later := full.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside stage m
  let book := prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M)
    tensor dual basis m depth R later (nativeGridCountRate L n)
  let fourth := quarticGramSeedRate (quarticFeedbackSourceOrder m depth 2)
    (book.2 0) (book.2 1) (book.2 2) 2
  fourth

/-- This cap is selected with the quote, independently of the primary, the
chosen state and its two return spectra. -/
def registeredRepricedCap (stage : ℕ) (fourth : ForcingSeedRate) (old : Pos) : Pos :=
  let scale := fixedSourceThreshold (fourth.coefficient:ℝ) (blockExponent stage/64) 1
  have buy := fixedSourceThreshold_spec fourth.coefficient.2
    (show 0 < blockExponent stage/64 from div_pos (blockExponent_pos stage) (by norm_num))
    zero_lt_one
  ⟨min (old:ℝ) scale,lt_min old.property buy.1⟩

theorem registered_repriced_cap_paid (stage : ℕ) (fourth : ForcingSeedRate) (old : Pos)
    {a : ℝ} (hp : 0 < a) (below : a ≤ (registeredRepricedCap stage fourth old:ℝ)) :
    a ≤ (old:ℝ) ∧ (fourth.coefficient:ℝ)*a^(blockExponent stage/64) ≤ 1 := by
  let scale := fixedSourceThreshold (fourth.coefficient:ℝ) (blockExponent stage/64) 1
  have buy := fixedSourceThreshold_spec fourth.coefficient.2
    (show 0 < blockExponent stage/64 from div_pos (blockExponent_pos stage) (by norm_num))
    zero_lt_one
  change a ≤ min (old:ℝ) scale at below
  have fine := below.trans (min_le_right _ _)
  refine ⟨below.trans (min_le_left _ _),?_⟩
  simpa only [one_mul,pow_one,mul_comm] using
      buy.2.2 a 1 hp fine zero_lt_one le_rfl 1 le_rfl
        (fourth.coefficient:ℝ) fourth.coefficient.2 le_rfl

/-- Keep the original failure and pay the new seed on the same state.
The smaller positive threshold is fixed before the state is quantified. -/
theorem registered_repriced_failure_budget
    (comparison velocityFee : ℕ → ℝ≥0)
    (budgets : ∀ B : PhysicalTransferBlocks atlas, QuarticBlockPrices B comparison velocityFee →
      ∀ r : ℕ, 4*(4:ℝ) ≤ (B.block r).velocityPrice ∧
        4*4+(2:ℝ)^(B.block (r+1)).grade*(10*4^2) ≤ (B.block r).comparisonPrice)
    (stage m count slots : ℕ) (det : Fin 3 → Pos) (d : ℕ) (power : Pos)
    (early : Fin 3 → MixedInverseRates) (reply : RegisteredPhysicalQuote) (B K : ℝ)
    (fee : Fin 2 → ForcingSeedRate) (spatialLoss : ℕ := 0) :
    let P := registeredCalibratedStart (q:=q) tensor dual basis geometry stage m early
      (registeredReservedSeed det spatialLoss) d power
    let fourth := registeredRepricedFourth (q:=q) tensor dual basis geometry stage m count slots det d power reply fee spatialLoss
    ∃ W : ℝ, ∃ limit : Pos, ∀ u : ℝ, u ≤ 1 → u ≤ (limit:ℝ) →
    ∀ (chosen : PhysicalTransferBlocks atlas)
      (prices : QuarticBlockPrices chosen comparison velocityFee)
      (_ : (chosen.block (stage+1)).grade = m)
      (centers : L → CriticalEmbedding.E n) (e : Pos) (small : (e:ℝ) ≤ 1)
      (g : Reference.Draft.Metric n M) (Fout : M → CriticalEmbedding.E (criticalDim n))
      (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fout)
      (μ : ℝ) (μpos : 0 < μ) (μone : μ ≤ 1) (state : PhysicalIterationState (n:=n) (M:=M)),
      state.amplitude ≤ u →
      (∀ c v : ℝ, c ≤ max 1 |W| → 1/40 ≤ v → c*state.amplitude^v ≤ u) →
      (¬ PhysicalQuarticPacketSolve atlas centers e small chosen.block g Fout ((e:ℝ)*μ)
        stage (fourthExitSlope stage) state) →
      reply.PaidFailure (q:=q) tensor dual basis geometry stage m count slots det d power P
        B K u chosen centers e small g Fout smooth μ μpos μone state spatialLoss ∧
      (fourth.coefficient:ℝ)*state.amplitude^(blockExponent stage/64) ≤ 1 := by
  intro P fourth
  obtain ⟨W,old,buy⟩ := registered_paid_failure_budget (q:=q) tensor dual basis geometry
    comparison velocityFee budgets stage m count slots det d power early reply B K spatialLoss
  refine ⟨W,registeredRepricedCap stage fourth old,?_⟩
  intro u one small chosen prices grade centers e eone g Fout smooth μ μpos μone state below paid failed
  have bounds := registered_repriced_cap_paid stage fourth old state.positive (below.trans small)
  have cap : u ≤ (old:ℝ) := small.trans (show (registeredRepricedCap stage fourth old:ℝ) ≤ (old:ℝ) from min_le_left _ _)
  exact ⟨buy u one cap chosen prices grade centers e eone g Fout smooth μ μpos μone state below paid failed,
    bounds.2⟩

#print axioms registered_repriced_failure_budget

local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Weight" => MixedPhysicalWeight (ℕ⊕ℕ) n M

/-- Fix the primary price inputs before building the stage schedule. -/
def RegisteredPhysicalQuote.withPrimaryCount (reply : RegisteredPhysicalQuote)
    (count slots : ℕ) : RegisteredPhysicalQuote :=
  { reply with tags := count*slots, halo := 2, radius := reply.mass*reply.intensity }

/-- For the installed site both scalar purchase inequalities follow
from the failed-state quote with the very same early grid count. -/
theorem RegisteredPhysicalQuote.PaidFailure.primary_prices
    (stage m count slots : ℕ) (det : Fin 3 → Pos) (d : ℕ) (power : Pos)
    (P : PhysicalFeedbackParameters n stage) (reply : RegisteredPhysicalQuote)
    (B K u : ℝ) (chosen : PhysicalTransferBlocks atlas)
    (centers : L → CriticalEmbedding.E n) (e : Pos) (small : (e:ℝ) ≤ 1)
    (g : Reference.Draft.Metric n M) (Fout : M → CriticalEmbedding.E (criticalDim n))
    (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fout)
    (μ : ℝ) (μpos : 0 < μ) (μone : μ ≤ 1) (state : PhysicalIterationState (n:=n) (M:=M))
    {spatialLoss : ℕ}
    (failed : (reply.withPrimaryCount count slots).PaidFailure (q:=q) tensor dual basis geometry stage m count slots det d power P
      B K u chosen centers e small g Fout smooth μ μpos μone state spatialLoss)
    (phase₀ : L → (ℕ ⊕ ℕ) → X → ℝ) (wave₀ : L → (ℕ ⊕ ℕ) → ℝ) :
    let site := physicalMixedSite atlas geometry centers e small (chosen.block stage) g Fout smooth
      μ μpos μone stage P.β P.beta_pos.le P.fine_width state phase₀ wave₀
    let H := quarticFeedbackOrder m (nativeGridFeedbackDepth n stage)
    let A := spatialPrimaryTotalPrice n (count*slots) 1 2 (reply.mass*reply.intensity)
    spatialPrimaryLoss n P.β P.β ≤ 1/160 ∧
    A*(packetTransitionPrice (site.transition H) H*
        spatialPrimaryNativePrice H reply.frequency reply.shape)*site.amplitude^(3/160:ℝ) ≤ 1 ∧
    A*(gaussianProjectionFactor site.atlas site.window site.closed site.inside m*reply.error)*
      site.amplitude^(3/160:ℝ) ≤ 1 := by
  intro site H A
  obtain ⟨_,reserve,_,_,_,_,_,_,move,last,_⟩ := failed
  exact ⟨reserve,move,last⟩

#print axioms RegisteredPhysicalQuote.withPrimaryCount
#print axioms RegisteredPhysicalQuote.PaidFailure.primary_prices

/-- At the failed state the charged mesh supplies the chart collar and
spectral radii for all three returns. A single measured primary and its
transported rows therefore suffice. The fourth comparison is requested
only on the secondary and tertiary fields actually bought. -/
theorem RegisteredPhysicalQuote.PaidFailure.reject
    (stage m count slots : ℕ) (det : Fin 3 → Pos) (d : ℕ) (power : Pos)
    (P : PhysicalFeedbackParameters n stage) (reply : RegisteredPhysicalQuote)
    (B K u : ℝ) (chosen : PhysicalTransferBlocks atlas)
    (centers : L → CriticalEmbedding.E n) (e : Pos) (small : (e:ℝ) ≤ 1)
    (g : Reference.Draft.Metric n M) (Fout : M → CriticalEmbedding.E (criticalDim n))
    (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fout)
    (μ : ℝ) (μpos : 0 < μ) (μone : μ ≤ 1) (state : PhysicalIterationState (n:=n) (M:=M))
    {spatialLoss : ℕ}
    (failed : reply.PaidFailure (q:=q) tensor dual basis geometry stage m count slots det d power P
      B K u chosen centers e small g Fout smooth μ μpos μone state spatialLoss)
    (phase₀ : L → (ℕ ⊕ ℕ) → X → ℝ) (wave₀ : L → (ℕ ⊕ ℕ) → ℝ)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ) (U : Weight) :
  let raw := registeredPhysicalAtomsFrom geometry stage m count slots (registeredReservedSeed det spatialLoss) d power reply.pre
    reply.mass reply.intensity reply.shape reply.frequency
  let cost := registeredFirstMovement raw
  let depth := nativeGridFeedbackDepth n stage
  let rates := fun i : Fin 3 => MaterialGridKernelCosts.rates basis (reply.inverse i)
  let Q := cost.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside stage m
  let R := fun i : Fin 3 => (rates i).buffered
  let extra := registeredQuadraticVelocity (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M)
    tensor dual basis stage m R Q
  let full := cost.registeredQuadraticReserve extra.coefficient
  let later := full.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside stage m
  let book := prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M)
    tensor dual basis m depth R later (nativeGridCountRate L n)
  let fourth := quarticGramSeedRate (quarticFeedbackSourceOrder m depth 2)
    (book.2 0) (book.2 1) (book.2 2) 2
  let start := prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M)
    tensor dual basis m depth R Q (nativeGridCountRate L n)
  let site := physicalMixedSite atlas geometry centers e small (chosen.block stage) g Fout smooth
    μ μpos μone stage P.β P.beta_pos.le P.fine_width state phase₀ wave₀
  let installed := site.withMaterialPhases phase wave
  let coarse := blockExponent stage
  let b : Pos := ⟨Real.sqrt (site.amplitude^coarse),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
  let N := quarticFeedbackSourceOrder m depth
  (∀ a, tsupport (atlas.part a) ⊆ geometry.window a) →
  (∃ primary : PrimaryFeedbackComponents installed m 1 1, primary.selected = U) →
  ∀ cover : MixedPrimaryCover installed U, cover.countRate ≤ cost.primaryCount.coefficient →
    (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*(P.β+P.η) →
    (∀ (i : Fin 3) (y : ℝ), y = coarse ∨ y = coarse+2*P.β →
      ∀ a z, z ∈ site.obs a →
      let w : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
      installed.observedVelocityWindow U a (N i) w (start.2 0) (P.β+P.η) 0 z) →
    Nonempty (MaterialGridMeanData (q:=q) tensor dual basis site phase wave stage m rates cost U U U 0) →
    U.weight.mean = 0 →
    ∀ origins : L → X,
    RegisteredCellCarriers (q:=q) tensor dual basis site phase wave stage m rates cost origins b
      U cover reply.inverse reply.kernel →
    (∀ V Z : Weight,
      installed.uses V (installed.forcing U U U 0) → installed.uses Z (installed.forcing U V U 1) →
      Z.weight.mean = 0 →
      let T := mixedFourthZeroTensor installed U V Z
      let A₀ := (site.amplitude^coarse)^(-3:ℝ)*site.amplitude^(-(coarse/32))
      (fourth.coefficient:ℝ)*site.amplitude^(coarse/64) ≤ 1 →
      (∀ a z, z ∈ installed.obs a → ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ (installed.chart a).target ∧
        ForcingJet (N 2) b O {z} (A₀⁻¹ • chartTensorField (installed.chart a) T.val)
          ((fourth.coefficient:ℝ)*site.amplitude^(coarse/64))) →
      (∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
        ContDiffOn ℝ ∞ (A₀⁻¹ • chartTensorField ob T.val) ob.target) →
      Nonempty (CommonGridFourthNormalMeans full site phase wave stage m U V Z)) →
    False := by
  obtain ⟨election,_,mesh,grid,cheap,short,_,_,_,_,_,_,reject⟩ := failed
  subst P
  intro raw cost depth rates Q R extra full later book fourth start site installed coarse b N carry
    primary cover many loss velocity mean zero origins supplied last
  obtain ⟨first⟩ := mean
  obtain ⟨box,stencil⟩ := exists_gridStencil_truncation site.atlas site.center site.scale origins b
  obtain ⟨smallMesh,_,_,collar,fits,size⟩ := mesh
  apply reject phase₀ wave₀ phase wave U primary cover many loss box
  refine registered_feedback_from_carriers (q:=q) tensor dual basis site phase wave stage m rates cost
    origins b box stencil U cover reply.inverse reply.kernel (fun _ => rfl)
    collar size supplied smallMesh fits rfl short grid many loss carry velocity first zero ?_
  intro s t _ _ cubic V Z T w A₀ rate jets regular
  obtain ⟨paid⟩ := last V Z (s.uses_source tensor dual basis) (t.uses_source tensor dual basis)
    cubic cheap jets regular
  exact ⟨paid.materialMean (q:=q) tensor dual basis reply.inverse full site phase wave stage m U V Z⟩

#print axioms RegisteredPhysicalQuote.PaidFailure.reject

set_option maxHeartbeats 6500000 in
/-- At failure the actual mesh, all discount exponents and the fourth
coefficient are already fixed. The old and exit sites have identical
charts and material phases. The tensor therefore has the same physical
reading even though its next observation width is smaller. -/
theorem RegisteredPhysicalQuote.PaidFailure.radial_pair
    (stage m count slots : ℕ) (det : Fin 3 → Pos) (d : ℕ) (power : Pos)
    (P : PhysicalFeedbackParameters n stage) (reply : RegisteredPhysicalQuote)
    (B K u : ℝ) (chosen : PhysicalTransferBlocks atlas)
    (centers : L → CriticalEmbedding.E n) (e : Pos) (small : (e:ℝ) ≤ 1)
    (g : Reference.Draft.Metric n M) (Fout : M → CriticalEmbedding.E (criticalDim n))
    (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fout)
    (μ : ℝ) (μpos : 0 < μ) (μone : μ ≤ 1) (state : PhysicalIterationState (n:=n) (M:=M))
    {spatialLoss : ℕ}
    (failed : reply.PaidFailure (q:=q) tensor dual basis geometry stage m count slots det d power P
      B K u chosen centers e small g Fout smooth μ μpos μone state spatialLoss)
    (phase₀ : L → (ℕ ⊕ ℕ) → X → ℝ) (wave₀ : L → (ℕ ⊕ ℕ) → ℝ)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ) (U : Weight) :
  let raw := registeredPhysicalAtomsFrom geometry stage m count slots (registeredReservedSeed det spatialLoss) d power reply.pre
    reply.mass reply.intensity reply.shape reply.frequency
  let cost := registeredFirstMovement raw
  let depth := nativeGridFeedbackDepth n stage
  let rates := fun i : Fin 3 => MaterialGridKernelCosts.rates basis (reply.inverse i)
  let Q := cost.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside stage m
  let R := fun i : Fin 3 => (rates i).buffered
  let extra := registeredQuadraticVelocity (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M)
    tensor dual basis stage m R Q
  let full := cost.registeredQuadraticReserve extra.coefficient
  let later := full.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside stage m
  let book := prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M)
    tensor dual basis m depth R later (nativeGridCountRate L n)
  let fourth := quarticGramSeedRate (quarticFeedbackSourceOrder m depth 2)
    (book.2 0) (book.2 1) (book.2 2) 2
  let start := prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M)
    tensor dual basis m depth R Q (nativeGridCountRate L n)
  let site := physicalMixedSite atlas geometry centers e small (chosen.block stage) g Fout smooth
    μ μpos μone stage P.β P.beta_pos.le P.fine_width state phase₀ wave₀
  let installed := site.withMaterialPhases phase wave
  let coarse := blockExponent stage
  let b : Pos := ⟨Real.sqrt (site.amplitude^coarse),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
  let N := quarticFeedbackSourceOrder m depth
  (∀ a, tsupport (atlas.part a) ⊆ geometry.window a) →
  ∀ cover : MixedPrimaryCover installed U, cover.countRate ≤ cost.primaryCount.coefficient →
    (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*(P.β+P.η) →
    (∀ (i : Fin 3) (y : ℝ), y = coarse ∨ y = coarse+2*P.β →
      ∀ a z, z ∈ site.obs a →
      let w : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
      installed.observedVelocityWindow U a (N i) w (start.2 0) (P.β+P.η) 0 z) →
    Nonempty (MaterialGridMeanData (q:=q) tensor dual basis site phase wave stage m rates cost U U U 0) →
    U.weight.mean = 0 →
    ∀ origins : L → X,
    RegisteredCellCarriers (q:=q) tensor dual basis site phase wave stage m rates cost origins b
      U cover reply.inverse reply.kernel →
    let live := (site.fourthExit stage).withMaterialPhases phase wave
    let gain := (site.amplitude^coarse)^(-3:ℝ)*site.amplitude^(-(coarse/32))
    let limit := registeredRadialReturnCap (κ:=ℕ⊕ℕ) (q:=q) atlas geometry stage m rates cost tensor dual basis
    ∃ V Z : Weight, Z.weight.mean = 0 ∧ Z.hasLetterOrder 3 ∧
      (∀ i, ∃ (a : L) (p : Finset (ℕ⊕ℕ)) (O : Set X),
        V.label i ∈ selectedReturnWordSet p 2 O (live.forcing U U U 0 a)) ∧
      (∀ i, ∃ (a : L) (p : Finset (ℕ⊕ℕ)) (O : Set X),
        Z.label i ∈ selectedReturnWordSet p 3 O (live.forcing U V U 1 a)) ∧
      (∀ a z, z ∈ site.obs a → ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ (site.chart a).target ∧
        ForcingJet (N 2) b O {z}
          (gain⁻¹ • chartTensorField (site.chart a) (mixedFourthZeroTensor live U V Z).val) 1) ∧
      (site.amplitude ≤ (limit:ℝ) →
        ∃ second : PaidQuarticStage installed (quarticFeedbackBase m depth 0) U U U 0 (4,4),
        ∃ third : PaidQuarticStage installed (quarticFeedbackBase m depth 1) U second.output U 1 (4,4),
          second.output = V ∧ third.output = Z) := by
  obtain ⟨election,_,mesh,grid,cheap,short,_⟩ := failed
  subst P
  intro raw cost depth rates Q R extra full later book fourth start site installed coarse b N carry
    cover many loss velocity mean zero origins supplied live gain limit
  obtain ⟨first⟩ := mean
  obtain ⟨box,stencil⟩ := exists_gridStencil_truncation site.atlas site.center site.scale origins b
  obtain ⟨smallMesh,_,_,collar,fits,size⟩ := mesh
  obtain ⟨_,_,_,_,_,_,move,error⟩ := registered_reserved_atoms_paid geometry stage m count slots spatialLoss det
    d power reply.pre reply.mass reply.intensity reply.shape reply.frequency
  obtain ⟨V,Z,empty,order,quadratic,cubic,jets,prices⟩ := registered_radial_pair_from_carriers
    (q:=q) tensor dual basis site phase wave stage m rates cost origins b box stencil U cover
    reply.inverse reply.kernel (fun _ => rfl) collar size supplied smallMesh fits rfl short grid
    many loss carry velocity first zero (fun i => (move i).le) (fun i => (error i).le)
  refine ⟨V,Z,empty,order,quadratic,cubic,?_,prices⟩
  intro a z hz
  obtain ⟨O,opened,hit,target,jet⟩ := jets a z hz
  exact ⟨O,opened,hit,target,jet.increase cheap⟩

#print axioms RegisteredPhysicalQuote.PaidFailure.radial_pair

set_option maxHeartbeats 8000000 in
/-- Apply the fourth reserve to the actual three fields. Only their coarse
observations enter this estimate, independently of the mode solver. -/
theorem RegisteredPhysicalQuote.PaidFailure.radial_split_jet
    (stage m count slots : ℕ) (det : Fin 3 → Pos) (d : ℕ) (power : Pos)
    (P : PhysicalFeedbackParameters n stage) (reply : RegisteredPhysicalQuote)
    (B K u : ℝ) (chosen : PhysicalTransferBlocks atlas)
    (centers : L → CriticalEmbedding.E n) (e : Pos) (small : (e:ℝ) ≤ 1)
    (g : Reference.Draft.Metric n M) (Fout : M → CriticalEmbedding.E (criticalDim n))
    (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fout)
    (μ : ℝ) (μpos : 0 < μ) (μone : μ ≤ 1) (state : PhysicalIterationState (n:=n) (M:=M))
    {spatialLoss : ℕ}
    (failed : reply.PaidFailure (q:=q) tensor dual basis geometry stage m count slots det d power P
      B K u chosen centers e small g Fout smooth μ μpos μone state spatialLoss)
    (phase₀ : L → (ℕ ⊕ ℕ) → X → ℝ) (wave₀ : L → (ℕ ⊕ ℕ) → ℝ)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ) (U V Z : Weight) :
  let raw := registeredPhysicalAtomsFrom geometry stage m count slots (registeredReservedSeed det spatialLoss) d power reply.pre
    reply.mass reply.intensity reply.shape reply.frequency
  let cost := registeredFirstMovement raw
  let depth := nativeGridFeedbackDepth n stage
  let rates := fun i : Fin 3 => MaterialGridKernelCosts.rates basis (reply.inverse i)
  let Q := cost.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside stage m
  let R := fun i : Fin 3 => (rates i).buffered
  let extra := registeredQuadraticVelocity (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M)
    tensor dual basis stage m R Q
  let full := cost.registeredQuadraticReserve extra.coefficient
  let later := full.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside stage m
  let book := prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M)
    tensor dual basis m depth R later (nativeGridCountRate L n)
  let fourth := quarticGramSeedRate (quarticFeedbackSourceOrder m depth 2)
    (book.2 0) (book.2 1) (book.2 2) 2
  let start := prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M)
    tensor dual basis m depth R Q (nativeGridCountRate L n)
  let site := physicalMixedSite atlas geometry centers e small (chosen.block stage) g Fout smooth
    μ μpos μone stage P.β P.beta_pos.le P.fine_width state phase₀ wave₀
  let installed := site.withMaterialPhases phase wave
  let coarse := blockExponent stage
  let b : Pos := ⟨Real.sqrt (site.amplitude^coarse),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
  let N := quarticFeedbackSourceOrder m depth
  (∀ a z, z ∈ site.obs a → installed.observedVelocityWindow U a (N 2) b (start.2 0) (P.β+P.η) 0 z) →
  (∀ a z, z ∈ site.obs a → installed.observedVelocityWindow V a (N 2) b (book.2 1) (P.β+P.η) 1 z) →
  (∀ a z, z ∈ site.obs a → installed.observedVelocityWindow Z a (N 2) b (book.2 2) (P.β+P.η) 2 z) →
    let live := (site.fourthExit stage).withMaterialPhases phase wave
    let gain := (site.amplitude^coarse)^(-3:ℝ)*site.amplitude^(-(coarse/32))
      ∀ a z, z ∈ site.obs a → ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ (site.chart a).target ∧
        ForcingJet (N 2) b O {z}
          (gain⁻¹ • chartTensorField (site.chart a) (mixedFourthZeroTensor live U V Z).val) 1 := by
  obtain ⟨election,_,_,_,cheap,_⟩ := failed
  subst P
  intro raw cost depth rates Q R extra full later book fourth start site installed coarse b N
    primary readV readZ live gain a z hz
  have same := (registered_quadratic_velocity_purchase (q:=q) tensor dual basis site stage m rates cost).1
  obtain ⟨O,opened,hit,target,jet⟩ := registered_fourth_from_coarse_windows (q:=q)
    tensor dual basis site phase wave stage m rates full U V Z
    (by rw [same] <;> rfl)
    (by intro i x hx; rw [same]; exact primary i x hx)
    (by intro i x hx; rw [same]; exact readV i x hx)
    (by intro i x hx; rw [same]; exact readZ i x hx) a z hz
  exact ⟨O,opened,hit,target,jet.increase cheap⟩

#print axioms RegisteredPhysicalQuote.PaidFailure.radial_split_jet

set_option maxHeartbeats 8000000 in
/-- Read the three actual fields against the repriced book. The original
failure supplies the election, while the new cap pays the seed. -/
theorem RegisteredPhysicalQuote.PaidFailure.radial_repriced_jet
    (stage m count slots : ℕ) (det : Fin 3 → Pos) (d : ℕ) (power : Pos)
    (P : PhysicalFeedbackParameters n stage) (reply : RegisteredPhysicalQuote)
    (B K u : ℝ) (chosen : PhysicalTransferBlocks atlas)
    (centers : L → CriticalEmbedding.E n) (e : Pos) (small : (e:ℝ) ≤ 1)
    (g : Reference.Draft.Metric n M) (Fout : M → CriticalEmbedding.E (criticalDim n))
    (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fout)
    (μ : ℝ) (μpos : 0 < μ) (μone : μ ≤ 1) (state : PhysicalIterationState (n:=n) (M:=M))
    {spatialLoss : ℕ}
    (failed : reply.PaidFailure (q:=q) tensor dual basis geometry stage m count slots det d power P
      B K u chosen centers e small g Fout smooth μ μpos μone state spatialLoss)
    (phase₀ : L → (ℕ ⊕ ℕ) → X → ℝ) (wave₀ : L → (ℕ ⊕ ℕ) → ℝ)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ) (U V Z : Weight)
    (fee : Fin 2 → ForcingSeedRate) (old : Pos)
    (entered : state.amplitude ≤ (registeredRepricedCap stage
      (registeredRepricedFourth (q:=q) tensor dual basis geometry stage m count slots det d power reply fee spatialLoss) old:ℝ)) :
  let raw := registeredPhysicalAtomsFrom geometry stage m count slots (registeredReservedSeed det spatialLoss) d power reply.pre
    reply.mass reply.intensity reply.shape reply.frequency
  let cost := registeredFirstMovement raw
  let depth := nativeGridFeedbackDepth n stage
  let rates := fun i : Fin 3 => MaterialGridKernelCosts.rates basis (reply.inverse i)
  let Q := cost.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside stage m
  let R := fun i : Fin 3 => (rates i).buffered
  let full := registeredRepricedCosts cost fee
  let later := full.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside stage m
  let book := prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M)
    tensor dual basis m depth R later (nativeGridCountRate L n)
  let fourth := quarticGramSeedRate (quarticFeedbackSourceOrder m depth 2)
    (book.2 0) (book.2 1) (book.2 2) 2
  let start := prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M)
    tensor dual basis m depth R Q (nativeGridCountRate L n)
  let site := physicalMixedSite atlas geometry centers e small (chosen.block stage) g Fout smooth
    μ μpos μone stage P.β P.beta_pos.le P.fine_width state phase₀ wave₀
  let installed := site.withMaterialPhases phase wave
  let coarse := blockExponent stage
  let b : Pos := ⟨Real.sqrt (site.amplitude^coarse),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
  let N := quarticFeedbackSourceOrder m depth
  (∀ i : Fin 2, (fee i).loss ≤ (start.2 i.succ).loss) →
  (∀ a z, z ∈ site.obs a → installed.observedVelocityWindow U a (N 2) b (start.2 0) (P.β+P.η) 0 z) →
  (∀ a z, z ∈ site.obs a → installed.observedVelocityWindow V a (N 2) b (fee 0) (P.β+P.η) 1 z) →
  (∀ a z, z ∈ site.obs a → installed.observedVelocityWindow Z a (N 2) b (fee 1) (P.β+P.η) 2 z) →
    let live := (site.fourthExit stage).withMaterialPhases phase wave
    let gain := (site.amplitude^coarse)^(-3:ℝ)*site.amplitude^(-(coarse/32))
      ∀ a z, z ∈ site.obs a → ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ (site.chart a).target ∧
        ForcingJet (N 2) b O {z}
          (gain⁻¹ • chartTensorField (site.chart a) (mixedFourthZeroTensor live U V Z).val) 1 := by
  have election := failed.1
  subst P
  intro raw cost depth rates Q R full later book fourth start site installed coarse b N
    loss primary readV readZ live gain a z hz
  have cheap := (registered_repriced_cap_paid stage fourth old state.positive entered).2
  have same : nativeGridFeedbackParameters (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M)
      tensor dual basis stage m R later (nativeGridCountRate L n) =
      nativeGridFeedbackParameters (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M)
      tensor dual basis stage m R Q (nativeGridCountRate L n) := by
    apply original_native_grid_parameters_of_losses
      (Key₁:=ℕ⊕ℕ) (Atlas₁:=L) (codim₁:=q) (Manifold₁:=M) tensor dual basis stage m
    · intro i
      rfl
    · rfl
    · rfl
    · intro i
      fin_cases i <;> rfl
  let par := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) tensor dual basis atlas geometry stage m rates cost
  have move (i : Fin 2) (W : Weight) (o : L) (x : X)
      (available : installed.observedVelocityWindow W o (N 2) b (fee i) (par.β+par.η) (i.val+1) x) :
      installed.observedVelocityWindow W o (N 2) b (book.2 i.succ) (par.β+par.η) (i.val+1) x := by
    have coeff : (fee i).coefficient ≤ (book.2 i.succ).coefficient := by
      have algebra (a b c : ℝ≥0) : c ≤ a+c+b :=
        (le_add_of_nonneg_left (show 0 ≤ a from bot_le)).trans
          (le_add_of_nonneg_right (show 0 ≤ b from bot_le))
      fin_cases i <;> exact algebra _ _ _
    have powerEq : (book.2 i.succ).loss = (start.2 i.succ).loss := by fin_cases i <;> rfl
    obtain ⟨O,prices,op,hit,target,rows,charge⟩ := available
    refine ⟨O,prices,op,hit,target,rows,charge.nonneg,charge.bound.trans ?_⟩
    have larger : ((fee i).coefficient:ℝ) ≤ ((book.2 i.succ).coefficient:ℝ) := by
      exact_mod_cast coeff
    have lossLe : ((fee i).loss:ℝ) ≤ ((book.2 i.succ).loss:ℝ) := by
      rw [powerEq]
      exact_mod_cast loss i
    have hτ : 0 ≤ par.β+par.η := add_nonneg par.beta_pos.le par.eta_pos.le
    unfold ForcingSeedRate.value
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul larger (Real.rpow_le_rpow_of_exponent_ge site.positive site.small
        (mul_le_mul_of_nonneg_right (neg_le_neg lossLe) hτ)) (Real.rpow_nonneg site.positive.le _)
        (book.2 i.succ).coefficient.property) (Real.rpow_nonneg (Real.rpow_nonneg site.positive.le _) _)
  obtain ⟨O,opened,hit,target,jet⟩ := registered_fourth_from_coarse_windows (q:=q)
    tensor dual basis site phase wave stage m rates full U V Z
    (by rw [same] <;> rfl)
    (by intro i x hx; rw [same]; exact primary i x hx)
    (by intro i x hx; rw [same]; exact move 0 V i x (readV i x hx))
    (by intro i x hx; rw [same]; exact move 1 Z i x (readZ i x hx)) a z hz
  exact ⟨O,opened,hit,target,jet.increase cheap⟩

#print axioms RegisteredPhysicalQuote.PaidFailure.radial_repriced_jet
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
