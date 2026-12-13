import CriticalEmbedding.Convergence.PhysicalSpatialParameterElection

/-! Recover the feedback degrees from the prepaid losses before fixing the number of cells. -/

noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

section OriginalFixedMomentParameterOrder

open Convergence Convergence.Smoothing Endpoint Installation Correction.Phase1
open scoped NNReal

variable {Key₁ Atlas₁ Index₁ Stress₁ Normal₁ Manifold₁ : Type*} {dim₁ codim₁ : ℕ}
  [DecidableEq Key₁] [Fintype Atlas₁] [Fintype Index₁] [DecidableEq Index₁]
  [NormedAddCommGroup Stress₁] [InnerProductSpace ℝ Stress₁] [FiniteDimensional ℝ Stress₁]
  [NormedAddCommGroup Normal₁] [NormedSpace ℝ Normal₁]
  [TopologicalSpace Manifold₁] [ChartedSpace (E dim₁) Manifold₁]
  [IsManifold 𝓘(ℝ,E dim₁) ∞ Manifold₁] [T2Space Manifold₁]

variable (stress₁ : Stress₁ ≃ₗ[ℝ] SymmetricSquare (E dim₁))
  (dual₁ : Module.Basis Index₁ ℝ (StrongDual ℝ (E dim₁)))
  (normal₁ : Module.Basis Index₁ ℝ Normal₁)

/-- The actual three-stage source and velocity books read only the
losses of their four primitive rate fields. The returned word has the
same proved loss at each fixed grade, even when its determinant price,
unit inverse, chart tariff and all finite coefficients change. -/
theorem original_prepaid_grid_book_losses
    (m depth : ℕ) (rates rates' : Fin 3 → MixedInverseRates)
    (costs costs' : NativeGridSeedCosts) (count count' : ℝ≥0)
    (masks : ∀ i, (costs.mask i).loss = (costs'.mask i).loss)
    (primary : costs.primary.loss = costs'.primary.loss)
    (letters : costs.primaryCount.loss = costs'.primaryCount.loss)
    (means : ∀ i, (costs.mean i).loss = (costs'.mean i).loss) :
    let left := prepaidGridBook (κ:=Key₁) («ι»:=Atlas₁) (q:=codim₁) (M:=Manifold₁)
      stress₁ dual₁ normal₁ m depth rates costs count
    let right := prepaidGridBook (κ:=Key₁) («ι»:=Atlas₁) (q:=codim₁) (M:=Manifold₁)
      stress₁ dual₁ normal₁ m depth rates' costs' count'
    ∀ i : Fin 3, (left.1 i).loss = (right.1 i).loss ∧
      (left.2 i).loss = (right.2 i).loss := by
  classical
  have word (i : Fin 3) :
      (prepaidGridReturn (κ:=Key₁) («ι»:=Atlas₁) (q:=codim₁) (M:=Manifold₁)
        stress₁ dual₁ normal₁ (rates i) (quarticFeedbackBase m depth i)
          depth (costs.det i)).2.loss =
      (prepaidGridReturn (κ:=Key₁) («ι»:=Atlas₁) (q:=codim₁) (M:=Manifold₁)
        stress₁ dual₁ normal₁ (rates' i) (quarticFeedbackBase m depth i)
          depth (costs'.det i)).2.loss := by
    exact (prepaidGridReturn_spec (κ:=Key₁) («ι»:=Atlas₁) (q:=codim₁) (M:=Manifold₁)
      stress₁ dual₁ normal₁ (rates i) (quarticFeedbackBase m depth i)
        depth (costs.det i)).2.trans
      (prepaidGridReturn_spec (κ:=Key₁) («ι»:=Atlas₁) (q:=codim₁) (M:=Manifold₁)
        stress₁ dual₁ normal₁ (rates' i) (quarticFeedbackBase m depth i)
          depth (costs'.det i)).2.symm
  intro left right i
  fin_cases i <;> constructor <;>
    simp [left,right,prepaidGridBook,quarticSuccessiveSeedRates,
      foldedPhysicalSeedRate,quarticGramSeedRate,seedGramRate,mixedActiveSeedRate,
      ForcingSeedRate.fixed,ForcingSeedRate.times,ForcingSeedRate.plus,
      ForcingSeedRate.positiveRate,masks,primary,letters,means,word]

/-- Equality of the primitive loss inventory gives equality of the
actual selected beta and eta, not merely the same inequalities.
All numerical coefficients are allowed to differ. -/
theorem original_native_grid_parameters_of_losses
    (r m : ℕ) (rates rates' : Fin 3 → MixedInverseRates)
    (costs costs' : NativeGridSeedCosts) (count count' : ℝ≥0)
    (masks : ∀ i, (costs.mask i).loss = (costs'.mask i).loss)
    (primary : costs.primary.loss = costs'.primary.loss)
    (letters : costs.primaryCount.loss = costs'.primaryCount.loss)
    (means : ∀ i, (costs.mean i).loss = (costs'.mean i).loss) :
    nativeGridFeedbackParameters (κ:=Key₁) («ι»:=Atlas₁) (q:=codim₁) (M:=Manifold₁)
      stress₁ dual₁ normal₁ r m rates costs count =
    nativeGridFeedbackParameters (κ:=Key₁) («ι»:=Atlas₁) (q:=codim₁) (M:=Manifold₁)
      stress₁ dual₁ normal₁ r m rates' costs' count' := by
  have book := original_prepaid_grid_book_losses (Key₁:=Key₁) (Atlas₁:=Atlas₁)
    (codim₁:=codim₁) (Manifold₁:=Manifold₁) stress₁ dual₁ normal₁ m
      (nativeGridFeedbackDepth dim₁ r) rates rates' costs costs' count count'
      masks primary letters means
  have same :
      nativeGridParameterLoss (κ:=Key₁) («ι»:=Atlas₁) (q:=codim₁) (M:=Manifold₁)
        stress₁ dual₁ normal₁ r m rates costs count =
      nativeGridParameterLoss (κ:=Key₁) («ι»:=Atlas₁) (q:=codim₁) (M:=Manifold₁)
        stress₁ dual₁ normal₁ r m rates' costs' count' := by
    funext i
    simp only [nativeGridParameterLoss,letters,(book i).1]
  simp only [nativeGridFeedbackParameters,same]

/-- A fixed positive moment rule changes the original finite
coefficients, but its cardinality, cutoff price, shape price and
frequency do not change the original grid feedback parameters.
Both sides include the actual determinant buffer, observation masks
and returned-chart purchase. -/
theorem original_fixed_moment_grid_parameters
    (atlas : BufferedScalarAtlas Atlas₁ dim₁ Manifold₁)
    (windows : MixedPriceGeometry atlas) (r m : ℕ)
    (rates : Fin 3 → MixedInverseRates) (costs : NativeGridSeedCosts)
    (nodes nodes' : ℕ) (cut shape frequency cut' shape' frequency' : ℝ≥0) :
    pricedGridParameters (κ:=Key₁) (q:=codim₁) stress₁ dual₁ normal₁ atlas windows r m rates
      (costs.withFixedMomentGaussian atlas windows r m nodes cut shape frequency) =
    pricedGridParameters (κ:=Key₁) (q:=codim₁) stress₁ dual₁ normal₁ atlas windows r m rates
      (costs.withFixedMomentGaussian atlas windows r m nodes' cut' shape' frequency') := by
  unfold pricedGridParameters
  apply original_native_grid_parameters_of_losses
    (Key₁:=Key₁) (Atlas₁:=Atlas₁) (codim₁:=codim₁) (Manifold₁:=Manifold₁)
      stress₁ dual₁ normal₁ r m
  · intro i
    rfl
  · rfl
  · rfl
  · intro i
    rfl

/-- Select the angular polynomial degree from the actual feedback
parameters before buying its fixed positive number of nodes and
finite Gaussian prices. The same parameters are retained by every
later fixed moment purchase, so no reciprocal-exponent/count cycle
enters the first amplitude choice. -/
theorem original_fixed_moment_degree_before_count
    (atlas : BufferedScalarAtlas Atlas₁ dim₁ Manifold₁)
    (windows : MixedPriceGeometry atlas) (r m : ℕ)
    (rates : Fin 3 → MixedInverseRates) (costs : NativeGridSeedCosts) (required : ℝ) :
    let early := pricedGridParameters (κ:=Key₁) (q:=codim₁)
      stress₁ dual₁ normal₁ atlas windows r m rates
      (costs.withFixedMomentGaussian atlas windows r m 1 1 1 1)
    ∃ degree : ℕ, 0 < degree ∧ required < ((degree+1:ℕ):ℝ)*early.β ∧
      ∀ (nodes : ℕ) (cut shape frequency : ℝ≥0),
        pricedGridParameters (κ:=Key₁) (q:=codim₁)
          stress₁ dual₁ normal₁ atlas windows r m rates
          (costs.withFixedMomentGaussian atlas windows r m nodes cut shape frequency) = early := by
  intro early
  obtain ⟨degree,large⟩ := exists_nat_gt (max 0 (required/early.β))
  have positive : (0:ℝ) < degree := (le_max_left _ _).trans_lt large
  have divided : required/early.β < degree := (le_max_right _ _).trans_lt large
  have paid : required < (degree:ℝ)*early.β := (div_lt_iff₀ early.beta_pos).mp divided
  refine ⟨degree,by exact_mod_cast positive,?_,?_⟩
  · push_cast
    nlinarith only [paid,early.beta_pos]
  · intro nodes cut shape frequency
    exact original_fixed_moment_grid_parameters (Key₁:=Key₁) (codim₁:=codim₁)
      stress₁ dual₁ normal₁ atlas windows r m rates costs nodes 1 cut shape frequency 1 1 1


/-- The full spatial primary inventory includes the real lattice loss.
Only its finite coefficient depends on the number of angular nodes. -/
def spatialMomentGaussianSeedCosts
    (costs : NativeGridSeedCosts) (atlas : BufferedScalarAtlas Atlas₁ dim₁ Manifold₁)
    (windows : MixedPriceGeometry atlas) (r m multiplicity nodes : ℕ)
    (mass intensity shape frequency : ℝ≥0) : NativeGridSeedCosts :=
  let actual := {costs with
    primaryCount := primaryGridCountRate dim₁ (multiplicity*nodes) 2 2}
  actual.withSampledPrimary atlas windows.window windows.closed windows.inside
    r m mass intensity shape frequency

theorem spatialMomentGaussianSeedCosts_losses
    (costs : NativeGridSeedCosts) (atlas : BufferedScalarAtlas Atlas₁ dim₁ Manifold₁)
    (windows : MixedPriceGeometry atlas) (r m multiplicity nodes : ℕ)
    (mass intensity shape frequency : ℝ≥0) :
    let actual := spatialMomentGaussianSeedCosts costs atlas windows r m multiplicity nodes
      mass intensity shape frequency
    actual.primaryCount.loss = (dim₁:ℝ≥0)*2 ∧
      actual.primary.loss = (dim₁:ℝ≥0)*2+
        quarticFeedbackOrder m (nativeGridFeedbackDepth dim₁ r) := by
  constructor <;> rfl

/-- The real spatial count and primary velocity losses are fixed before
the angular cardinality or any numerical profile price is chosen.
The equality includes the original atlas and all returned word prices. -/
theorem original_spatial_moment_grid_parameters
    (atlas : BufferedScalarAtlas Atlas₁ dim₁ Manifold₁)
    (windows : MixedPriceGeometry atlas) (r m : ℕ)
    (rates : Fin 3 → MixedInverseRates) (costs : NativeGridSeedCosts)
    (multiplicity nodes multiplicity' nodes' : ℕ)
    (mass intensity shape frequency mass' intensity' shape' frequency' : ℝ≥0) :
    pricedGridParameters (κ:=Key₁) (q:=codim₁) stress₁ dual₁ normal₁ atlas windows r m rates
      (spatialMomentGaussianSeedCosts costs atlas windows r m multiplicity nodes mass intensity shape frequency) =
    pricedGridParameters (κ:=Key₁) (q:=codim₁) stress₁ dual₁ normal₁ atlas windows r m rates
      (spatialMomentGaussianSeedCosts costs atlas windows r m multiplicity' nodes' mass' intensity' shape' frequency') := by
  unfold pricedGridParameters
  apply original_native_grid_parameters_of_losses
    (Key₁:=Key₁) (Atlas₁:=Atlas₁) (codim₁:=codim₁) (Manifold₁:=Manifold₁)
      stress₁ dual₁ normal₁ r m
  · intro i
    rfl
  · rfl
  · rfl
  · intro i
    rfl

/-- Buy the angular degree from the parameters containing the true
spatial count loss. All later finite moment layouts and profile prices
retain these exact parameters, before the first amplitude is chosen. -/
theorem original_spatial_moment_degree_before_count
    (atlas : BufferedScalarAtlas Atlas₁ dim₁ Manifold₁)
    (windows : MixedPriceGeometry atlas) (r m : ℕ)
    (rates : Fin 3 → MixedInverseRates) (costs : NativeGridSeedCosts) (required : ℝ) :
    let early := pricedGridParameters (κ:=Key₁) (q:=codim₁)
      stress₁ dual₁ normal₁ atlas windows r m rates
      (spatialMomentGaussianSeedCosts costs atlas windows r m 1 1 1 1 1 1)
    ∃ degree : ℕ, 0 < degree ∧ required < ((degree+1:ℕ):ℝ)*early.β ∧
      ∀ (multiplicity nodes : ℕ) (mass intensity shape frequency : ℝ≥0),
        pricedGridParameters (κ:=Key₁) (q:=codim₁)
          stress₁ dual₁ normal₁ atlas windows r m rates
          (spatialMomentGaussianSeedCosts costs atlas windows r m multiplicity nodes mass intensity shape frequency) =
            early := by
  intro early
  obtain ⟨degree,large⟩ := exists_nat_gt (max 0 (required/early.β))
  have positive : (0:ℝ) < degree := (le_max_left _ _).trans_lt large
  have divided : required/early.β < degree := (le_max_right _ _).trans_lt large
  have paid : required < (degree:ℝ)*early.β := (div_lt_iff₀ early.beta_pos).mp divided
  refine ⟨degree,by exact_mod_cast positive,?_,?_⟩
  · push_cast
    nlinarith only [paid,early.beta_pos]
  · intro multiplicity nodes mass intensity shape frequency
    exact original_spatial_moment_grid_parameters (Key₁:=Key₁) (codim₁:=codim₁)
      stress₁ dual₁ normal₁ atlas windows r m rates costs multiplicity nodes 1 1
        mass intensity shape frequency 1 1 1 1

/-- Buy the three finite prices of the original first mean before its
amplitude is selected. The exponent of every primitive rate is retained.
In particular this purchase cannot silently replace a nonzero mean loss
by the fixed-price exponent. -/
def originalFirstMeanSeedCosts (costs : NativeGridSeedCosts) (grade : ℕ)
    (source position velocity : ℝ≥0) : NativeGridSeedCosts :=
  let amount := max (costs.mean 0).coefficient (max source (max position velocity))
  {costs with
    mean := fun i => {costs.mean i with
      coefficient := if i = 0 then amount else (costs.mean i).coefficient}
    meanMovement := fun i => if i = 0 then
      max (costs.meanMovement i) (((grade+3:ℕ):ℝ≥0)*amount) else costs.meanMovement i}

theorem originalFirstMeanSeedCosts_paid (costs : NativeGridSeedCosts) (grade : ℕ)
    (source position velocity : ℝ≥0) :
    let paid := originalFirstMeanSeedCosts costs grade source position velocity
    source ≤ (paid.mean 0).coefficient ∧ position ≤ (paid.mean 0).coefficient ∧
      velocity ≤ (paid.mean 0).coefficient ∧
      (((grade+3:ℕ):ℝ≥0)*(paid.mean 0).coefficient ≤ paid.meanMovement 0) ∧
      (∀ i, (costs.mean i).coefficient ≤ (paid.mean i).coefficient) ∧
      (∀ i, costs.meanMovement i ≤ paid.meanMovement i) ∧
      (∀ i, (paid.mean i).loss = (costs.mean i).loss) ∧ paid.meanError = costs.meanError := by
  classical
  intro paid
  have s : source ≤ max (costs.mean 0).coefficient (max source (max position velocity)) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have p : position ≤ max (costs.mean 0).coefficient (max source (max position velocity)) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have v : velocity ≤ max (costs.mean 0).coefficient (max source (max position velocity)) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨?_,?_,?_,?_,?_,?_,fun _ => rfl,rfl⟩
  · simpa only [paid,originalFirstMeanSeedCosts,ite_true] using s
  · simpa only [paid,originalFirstMeanSeedCosts,ite_true] using p
  · simpa only [paid,originalFirstMeanSeedCosts,ite_true] using v
  · simp only [paid,originalFirstMeanSeedCosts,ite_true]
    exact le_max_right _ _
  · intro i
    by_cases zero : i = 0
    · subst i
      simp only [paid,originalFirstMeanSeedCosts,ite_true]
      exact le_max_left _ _
    · simp only [paid,originalFirstMeanSeedCosts,zero,ite_false,le_refl]
  · intro i
    by_cases zero : i = 0
    · subst i
      simp only [paid,originalFirstMeanSeedCosts,ite_true]
      exact le_max_left _ _
    · simp only [paid,originalFirstMeanSeedCosts,zero,ite_false,le_refl]

/-- Paying the actual first mean does not move either selected exponent.
The changed movement coefficient is read later by the same amplitude cap. -/
theorem original_first_mean_grid_parameters
    (atlas : BufferedScalarAtlas Atlas₁ dim₁ Manifold₁)
    (windows : MixedPriceGeometry atlas) (r m : ℕ)
    (rates : Fin 3 → MixedInverseRates) (costs : NativeGridSeedCosts)
    (grade : ℕ) (source position velocity : ℝ≥0) :
    pricedGridParameters (κ:=Key₁) (q:=codim₁) stress₁ dual₁ normal₁ atlas windows r m rates
      (originalFirstMeanSeedCosts costs grade source position velocity) =
    pricedGridParameters (κ:=Key₁) (q:=codim₁) stress₁ dual₁ normal₁ atlas windows r m rates costs := by
  unfold pricedGridParameters
  apply original_native_grid_parameters_of_losses
    (Key₁:=Key₁) (Atlas₁:=Atlas₁) (codim₁:=codim₁) (Manifold₁:=Manifold₁)
      stress₁ dual₁ normal₁ r m
  · intro i
    rfl
  · rfl
  · rfl
  · intro i
    rfl

/-- The original sampled-primary constructor, with both the physical
lattice loss and the finite spectral calibration bought before beta
and eta. The mass roots, actual profile, and material frequency are
still those used by `withSampledPrimary`. -/
def calibratedSpatialMomentGaussianSeedCosts {Test : Type*} [Fintype Test]
    (costs : NativeGridSeedCosts) (atlas : BufferedScalarAtlas Atlas₁ dim₁ Manifold₁)
    (windows : MixedPriceGeometry atlas) (r m multiplicity nodes : ℕ)
    (dimension : Test → ℕ) (exponent : Test → {s : ℝ // 0 < s})
    (mass intensity shape frequency : ℝ≥0) : NativeGridSeedCosts :=
  let actual := {costs with
    primaryCount := samplingGridCountRate dim₁ (multiplicity*nodes) 2 dimension exponent}
  actual.withSampledPrimary atlas windows.window windows.closed windows.inside
    r m mass intensity shape frequency

theorem calibratedSpatialMomentGaussianSeedCosts_losses {Test : Type*} [Fintype Test]
    (costs : NativeGridSeedCosts) (atlas : BufferedScalarAtlas Atlas₁ dim₁ Manifold₁)
    (windows : MixedPriceGeometry atlas) (r m multiplicity nodes : ℕ)
    (dimension : Test → ℕ) (exponent : Test → {s : ℝ // 0 < s})
    (mass intensity shape frequency : ℝ≥0) :
    let actual := calibratedSpatialMomentGaussianSeedCosts costs atlas windows r m multiplicity nodes
      dimension exponent mass intensity shape frequency
    actual.primaryCount.loss = (dim₁:ℝ≥0)*2 + finiteSpectralCalibration dim₁ dimension exponent ∧
      actual.primary.loss = ((dim₁:ℝ≥0)*2 + finiteSpectralCalibration dim₁ dimension exponent) +
        quarticFeedbackOrder m (nativeGridFeedbackDepth dim₁ r) ∧
      (∀ i, (actual.mean i).loss = (costs.mean i).loss) := by
  exact ⟨rfl,rfl,fun _ => rfl⟩

/-- Once the genuine sublevel dimensions and exponents have been fixed,
the actual parameter selector is independent of all finite node counts,
Gaussian prices and first-mean coefficients. Only the preselected mean
losses are required to agree. -/
theorem original_calibrated_spatial_moment_grid_parameters {Test : Type*} [Fintype Test]
    (atlas : BufferedScalarAtlas Atlas₁ dim₁ Manifold₁)
    (windows : MixedPriceGeometry atlas) (r m : ℕ)
    (rates : Fin 3 → MixedInverseRates) (costs costs' : NativeGridSeedCosts)
    (dimension : Test → ℕ) (exponent : Test → {s : ℝ // 0 < s})
    (means : ∀ i, (costs.mean i).loss = (costs'.mean i).loss)
    (multiplicity nodes multiplicity' nodes' : ℕ)
    (mass intensity shape frequency mass' intensity' shape' frequency' : ℝ≥0) :
    pricedGridParameters (κ:=Key₁) (q:=codim₁) stress₁ dual₁ normal₁ atlas windows r m rates
      (calibratedSpatialMomentGaussianSeedCosts costs atlas windows r m multiplicity nodes
        dimension exponent mass intensity shape frequency) =
    pricedGridParameters (κ:=Key₁) (q:=codim₁) stress₁ dual₁ normal₁ atlas windows r m rates
      (calibratedSpatialMomentGaussianSeedCosts costs' atlas windows r m multiplicity' nodes'
        dimension exponent mass' intensity' shape' frequency') := by
  unfold pricedGridParameters
  apply original_native_grid_parameters_of_losses
    (Key₁:=Key₁) (Atlas₁:=Atlas₁) (codim₁:=codim₁) (Manifold₁:=Manifold₁)
      stress₁ dual₁ normal₁ r m
  · intro i
    rfl
  · rfl
  · rfl
  · intro i
    exact means i

/-- The same P pays the spatial count, both Gaussian radii, and the
strict spectral gap needed by the actual joint dependency graph. -/
theorem original_calibrated_spatial_moment_window {Test : Type*} [Fintype Test]
    (atlas : BufferedScalarAtlas Atlas₁ dim₁ Manifold₁)
    (windows : MixedPriceGeometry atlas) (r m : ℕ)
    (rates : Fin 3 → MixedInverseRates) (costs : NativeGridSeedCosts)
    (multiplicity nodes : ℕ) (dimension : Test → ℕ) (exponent : Test → {s : ℝ // 0 < s})
    (mass intensity shape frequency : ℝ≥0) :
    let actual := calibratedSpatialMomentGaussianSeedCosts costs atlas windows r m multiplicity nodes
      dimension exponent mass intensity shape frequency
    let P := pricedGridParameters (κ:=Key₁) (q:=codim₁)
      stress₁ dual₁ normal₁ atlas windows r m rates actual
    P.β < P.η ∧ spatialPrimaryLoss dim₁ P.β P.β ≤ 1/40 ∧
      P.β+P.β ≤ 2*(P.β+P.η) ∧
      P.detLoss < physicalFeedbackMargin r-P.β-P.β ∧
      ∀ i, 12*(dim₁:ℝ)*(P.β+P.β+P.β) <
        min (P.η-P.β) ((exponent i:ℝ)*P.η-2*(dimension i:ℝ)*P.β) := by
  intro actual P
  apply nativeGridFeedbackParameters_sampling_window
    (κ:=Key₁) («ι»:=Atlas₁) (q:=codim₁) (M:=Manifold₁)
    stress₁ dual₁ normal₁ r m (fun i => (rates i).buffered)
    (actual.physicalAtlasPrices atlas windows.window windows.closed windows.inside r m)
    (nativeGridCountRate Atlas₁ dim₁) dimension exponent
  · exact samplingGridCountRate_spatial dim₁ (multiplicity*nodes) 2 dimension exponent
  · exact samplingGridCountRate_spectral dim₁ (multiplicity*nodes) 2 dimension exponent

/-- Reserve a prescribed loss before choosing the feedback exponents.
The spectral test keeps its true dimension d. Only the count used for
pricing is enlarged. Each of the two Gaussian returns can spend its
full count allowance on the moment and spectral factors simultaneously. -/
theorem original_calibrated_gaussian_moment_reserve
    (atlas : BufferedScalarAtlas Atlas₁ dim₁ Manifold₁)
    (windows : MixedPriceGeometry atlas) (r m : ℕ) (costs : NativeGridSeedCosts)
    (multiplicity nodes d : ℕ) (power : {s : ℝ // 0 < s}) (budget : ℝ≥0)
    (mass intensity shape frequency : ℝ≥0) :
    let paid := d + ⌈(budget:ℝ)*(power:ℝ)/2⌉₊
    let actual := calibratedSpatialMomentGaussianSeedCosts costs atlas windows r m multiplicity nodes
      (fun _ : Unit => paid) (fun _ : Unit => power) mass intensity shape frequency
    let growth := fun i : Fin 2 => ((i.val+1:ℕ):ℝ≥0)*actual.primaryCount.loss
    (∀ i, budget ≤ growth i) ∧
    ∀ h β η : ℝ, 0 < h → h ≤ 1 → 0 ≤ β → 0 ≤ η →
      h^((power:ℝ)*η-2*(d:ℝ)*β) ≤ h^((power:ℝ)*η-2*(paid:ℝ)*β) ∧
      ∀ i, ∀ a b : ℝ, a ≤ (budget:ℝ) → b ≤ (budget:ℝ) →
        h^(-a*β)*h^(-b*η) ≤ h^(-(growth i:ℝ)*(β+η)) := by
  intro paid actual growth
  have raised : (d:ℝ) ≤ (paid:ℝ) := by
    exact_mod_cast (show d ≤ paid from Nat.le_add_right _ _)
  have spectral : spectralCalibration dim₁ paid power ≤ actual.primaryCount.loss :=
    samplingGridCountRate_spectral dim₁ (multiplicity*nodes) 2
      (fun _ : Unit => paid) (fun _ : Unit => power) ()
  have funds : budget ≤ actual.primaryCount.loss := by
    refine le_trans ?_ spectral
    change (budget:ℝ) ≤ (spectralCalibration dim₁ paid power:ℝ)
    rw [spectralCalibration_spec]
    apply (le_div_iff₀ power.property).2
    have rounded : (budget:ℝ)*(power:ℝ)/2 ≤
        (⌈(budget:ℝ)*(power:ℝ)/2⌉₊:ℝ) := Nat.le_ceil _
    dsimp only [paid]
    rw [Nat.cast_add]
    linarith only [rounded,show (0:ℝ) ≤ (dim₁:ℝ) from Nat.cast_nonneg _,
      show (0:ℝ) ≤ (d:ℝ) from Nat.cast_nonneg _]
  have cover (i : Fin 2) : budget ≤ growth i := by
    have one : (1:ℝ≥0) ≤ ((i.val+1:ℕ):ℝ≥0) := by
      exact_mod_cast (show 1 ≤ i.val+1 from Nat.succ_pos _)
    exact funds.trans (le_mul_of_one_le_left (by positivity) one)
  refine ⟨cover,?_⟩
  intro h β η hp small bp ep
  constructor
  · apply Real.rpow_le_rpow_of_exponent_ge hp small
    linarith only [mul_le_mul_of_nonneg_right raised bp]
  · intro i a b ha hb
    have room : (budget:ℝ) ≤ (growth i:ℝ) := cover i
    rw [← Real.rpow_add hp]
    apply Real.rpow_le_rpow_of_exponent_ge hp small
    linarith only [mul_le_mul_of_nonneg_right (ha.trans room) bp,
      mul_le_mul_of_nonneg_right (hb.trans room) ep]

#print axioms original_calibrated_gaussian_moment_reserve

/-- The second mean is a summand of the third velocity. Its entire
loss reaches the third folded source through the ordered primary/third
Gram term. This uses the selector of the actual book, including when
the numerical coefficient of that mean vanishes. -/
theorem original_prepaid_second_mean_loss
    (r m : ℕ) (rates : Fin 3 → MixedInverseRates) (costs : NativeGridSeedCosts)
    (count : ℝ≥0) :
    let P := nativeGridFeedbackParameters (κ:=Key₁) («ι»:=Atlas₁) (q:=codim₁) (M:=Manifold₁)
      stress₁ dual₁ normal₁ r m rates costs count
    let growth := fun i : Fin 2 => ((i.val+1:ℕ):ℝ≥0)*costs.primaryCount.loss
    ((costs.mean 1).loss:ℝ)*P.β < P.η ∧
    ∀ (L : ℕ) (rect : Fin (L+1) → Finset (ℕ × ℕ)),
      let degree := fun j => (rect j).sup Prod.fst
      let K := ∑ j, degree j
      (K:ℝ) ≤ ((costs.mean 1).loss:ℝ) →
      ∀ h R H : ℝ, 0 < h → h ≤ 1 → 0 ≤ H →
        (∀ k : ℕ, R^k ≤ H^k*h^(-((k:ℝ)*P.β))) →
        ∀ s : ℕ, (∏ j, R^(degree j))*(h^(-P.η))^s ≤
          H^K*h^(-(((s+1:ℕ):ℝ)*P.η)) ∧
        ∀ i, ((s+1:ℕ):ℝ) ≤ (growth i:ℝ) →
          (∏ j, R^(degree j))*(h^(-P.η))^s ≤ H^K*h^(-(growth i:ℝ)*(P.β+P.η)) := by
  intro P growth
  let depth := nativeGridFeedbackDepth dim₁ r
  let book := prepaidGridBook (κ:=Key₁) («ι»:=Atlas₁) (q:=codim₁) (M:=Manifold₁)
    stress₁ dual₁ normal₁ m depth rates costs count
  let fees := nativeGridParameterLoss (κ:=Key₁) («ι»:=Atlas₁) (q:=codim₁) (M:=Manifold₁)
    stress₁ dual₁ normal₁ r m rates costs count
  have folded (N : ℕ) (mask U V W : ForcingSeedRate) :
      W.loss ≤ (foldedPhysicalSeedRate stress₁ N 1 mask U V W 2).loss := by
    let Q := quarticGramSeedRate N U V W 2
    have gram : W.loss ≤ (seedGramRate N U W).loss :=
      le_add_of_nonneg_left (show 0 ≤ (0:ℝ≥0)+U.loss from bot_le)
    have inGram : W.loss ≤ Q.loss := by
      change W.loss ≤ max (max (seedGramRate N U W).loss (seedGramRate N W U).loss)
        (seedGramRate N V V).loss
      exact gram.trans ((le_max_left _ _).trans (le_max_left _ _))
    change W.loss ≤ (0 + mask.loss) + max Q.loss Q.loss
    rw [zero_add,max_self]
    exact inGram.trans (le_add_of_nonneg_left bot_le)
  let word₁ := (prepaidGridReturn (κ:=Key₁) («ι»:=Atlas₁) (q:=codim₁) (M:=Manifold₁)
    stress₁ dual₁ normal₁ (rates 1) (quarticFeedbackBase m depth 1) depth (costs.det 1)).2
  let rest₁ := mixedActiveSeedRate 3 costs.primaryCount (ForcingSeedRate.fixed count)
    ((ForcingSeedRate.fixed (costs.chart 1)).times ((book.1 1).positiveRate.times word₁))
  have third : book.2 2 = (costs.mean 1).plus rest₁ := rfl
  have carried : (costs.mean 1).loss ≤ (book.2 2).loss := by
    rw [third]
    change (costs.mean 1).loss ≤ max (costs.mean 1).loss rest₁.loss
    exact le_max_left _ _
  have source : (costs.mean 1).loss ≤ (book.1 2).loss := by
    have stage : book.1 2 = foldedPhysicalSeedRate stress₁
        (quarticFeedbackSourceOrder m depth 2) 1 (costs.mask 2)
        (book.2 0) (book.2 1) (book.2 2) 2 :=
      prepaidGridBook_stage (κ:=Key₁) («ι»:=Atlas₁) (q:=codim₁) (M:=Manifold₁)
        stress₁ dual₁ normal₁ m depth rates costs count 2
    rw [stage]
    exact carried.trans (folded (quarticFeedbackSourceOrder m depth 2) (costs.mask 2)
      (book.2 0) (book.2 1) (book.2 2))
  have priced : ((costs.mean 1).loss:ℝ) ≤ fees 2 := by
    change ((costs.mean 1).loss:ℝ) ≤ (((2:Fin 3).val+2:ℕ):ℝ)*(costs.primaryCount.loss:ℝ) +
      ((book.1 2).loss:ℝ)
    exact (NNReal.coe_le_coe.mpr source).trans (le_add_of_nonneg_left (by positivity))
  have budget := priced.trans (feedbackLossTotal_term Finset.univ fees (Finset.mem_univ 2))
  have pos := feedbackLossTotal_nonneg Finset.univ fees
  have balance : P.η = feedbackSamplingDenominator dim₁ (feedbackLossTotal Finset.univ fees)*P.β :=
    physicalSamplingParameters_balance dim₁ r _ pos
  have strict : ((costs.mean 1).loss:ℝ)*P.β < P.η := by
    rw [balance]
    exact mul_lt_mul_of_pos_right (budget.trans_lt
      (feedbackSamplingDenominator_bounds dim₁ pos).2.2) P.beta_pos
  refine ⟨strict,?_⟩
  intro L rect degree K covered h R H hp small posH moments s
  have pre : (K:ℝ)*P.β < P.η :=
    (mul_le_mul_of_nonneg_right covered P.beta_pos.le).trans_lt strict
  have chain (t : Finset (Fin (L+1))) :
      (∏ j ∈ t, R^(degree j)) = R^(∑ j ∈ t, degree j) := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih => rw [Finset.prod_insert ha,Finset.sum_insert ha,pow_add,ih]
  have combined : (∏ j, R^(degree j))*(h^(-P.η))^s ≤
      H^K*h^(-(((s+1:ℕ):ℝ)*P.η)) := by
    rw [chain]
    refine (mul_le_mul_of_nonneg_right (moments K)
      (pow_nonneg (Real.rpow_nonneg hp.le _) _)).trans ?_
    rw [mul_assoc,← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg posH _)
    apply Real.rpow_le_rpow_of_exponent_ge hp small
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [pre]
  refine ⟨combined,?_⟩
  intro i room
  apply combined.trans
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg posH _)
  apply Real.rpow_le_rpow_of_exponent_ge hp small
  have avail : 0 ≤ (growth i:ℝ) := (growth i).property
  linarith only [mul_le_mul_of_nonneg_right room P.eta_pos.le,
    mul_nonneg avail P.beta_pos.le]

#print axioms original_prepaid_second_mean_loss

/-- Each active partition function lies on the plateau of a compactly
supported chart cutoff. The finitely many inverse images cover the source. -/
private theorem calibratedAtlasCompact
    (atlas : BufferedScalarAtlas Atlas₁ dim₁ Manifold₁) : CompactSpace Manifold₁ := by
  let K := fun i => (atlas.chart i).symm '' tsupport (atlas.cutoff i)
  have compact (i : Atlas₁) : IsCompact (K i) :=
    (atlas.compactCutoff i).isCompact.image_of_continuousOn
      ((atlas.chart i).continuousOn_symm.mono (atlas.supportCutoff i))
  have cover : (⋃ i, K i) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨i,hi⟩ := atlas.part.exists_pos_of_mem (Set.mem_univ x)
    have active : x ∈ tsupport (atlas.part i) := subset_tsupport _ hi.ne'
    have one : atlas.cutoff i (atlas.chart i x) = 1 :=
      atlas.plateau i x active (Metric.mem_ball_self atlas.radius_pos)
    exact Set.mem_iUnion.mpr ⟨i,atlas.chart i x,subset_tsupport _ (one.trans_ne one_ne_zero),
      (atlas.chart i).left_inv (atlas.subordinate i active)⟩
  exact ⟨cover ▸ isCompact_iUnion compact⟩

/-- The first amplitude cap includes the actual enlarged source book,
all returned unit inverses, and the simultaneous original bad-event
prices. It is chosen before the physical grid and its random labels. -/
theorem original_calibrated_spatial_moment_cap {Test : Type*} [Fintype Test]
    (atlas : BufferedScalarAtlas Atlas₁ dim₁ Manifold₁)
    (windows : MixedPriceGeometry atlas) (r m : ℕ)
    (rates : Fin 3 → MixedInverseRates) (costs : NativeGridSeedCosts)
    (multiplicity nodes : ℕ) (dimension : Test → ℕ) (exponent : Test → {s : ℝ // 0 < s})
    (mass intensity shape frequency : ℝ≥0)
    (fraction : {s : ℝ // 0 < s}) (ordinary angular dependence : Test → ℝ≥0) :
    let actual := calibratedSpatialMomentGaussianSeedCosts costs atlas windows r m multiplicity nodes
      dimension exponent mass intensity shape frequency
    let P := pricedGridParameters (κ:=Key₁) (q:=codim₁)
      stress₁ dual₁ normal₁ atlas windows r m rates actual
    ∃ cap : ℝ, 0 < cap ∧ cap < 1 ∧
      cap ≤ pricedGridAmplitudeCap (κ:=Key₁) (q:=codim₁)
        stress₁ dual₁ normal₁ atlas windows r m rates actual fraction ∧
      ∀ h : ℝ, 0 < h → h ≤ cap → ∀ i,
        ((ordinary i:ℝ)*h^(P.η-P.β) +
          (angular i:ℝ)*h^((exponent i:ℝ)*P.η-2*(dimension i:ℝ)*P.β)) *
            (1+(dependence i:ℝ)*h^(-(12*(dim₁:ℝ)*(P.β+P.β+P.β)))) ≤ 1/4 := by
  intro actual P
  have elected := original_calibrated_spatial_moment_window (Key₁:=Key₁) (codim₁:=codim₁)
    stress₁ dual₁ normal₁ atlas windows r m rates costs multiplicity nodes
      dimension exponent mass intensity shape frequency
  obtain ⟨cap,positive,small,paid⟩ := exists_finite_sampling_power_cap P
    (fun i => (exponent i:ℝ)) dimension elected.2.2.2.2 ordinary angular dependence
  let entry := pricedGridAmplitudeCap (κ:=Key₁) (q:=codim₁)
    stress₁ dual₁ normal₁ atlas windows r m rates actual fraction
  letI : CompactSpace Manifold₁ := calibratedAtlasCompact atlas
  have early := pricedGridAmplitudeCap_spec (κ:=Key₁) (q:=codim₁)
    stress₁ dual₁ normal₁ atlas windows r m rates actual fraction
  refine ⟨min entry cap,lt_min early.1 positive,
    (min_le_right _ _).trans_lt small,min_le_left _ _,?_⟩
  intro h hh hc i
  exact paid h hh (hc.trans (min_le_right _ _)) i

/-- Choose the moment degree from the truly calibrated P, then buy the
finite rule, profiles and first mean without changing that P. This is
the order required before the first physical amplitude can be chosen. -/
theorem original_calibrated_moment_degree_before_count {Test : Type*} [Fintype Test]
    (atlas : BufferedScalarAtlas Atlas₁ dim₁ Manifold₁)
    (windows : MixedPriceGeometry atlas) (r m : ℕ)
    (rates : Fin 3 → MixedInverseRates) (costs : NativeGridSeedCosts)
    (dimension : Test → ℕ) (exponent : Test → {s : ℝ // 0 < s}) (required : ℝ) :
    let early := pricedGridParameters (κ:=Key₁) (q:=codim₁)
      stress₁ dual₁ normal₁ atlas windows r m rates
      (calibratedSpatialMomentGaussianSeedCosts costs atlas windows r m 1 1
        dimension exponent 1 1 1 1)
    ∃ degree : ℕ, 0 < degree ∧ required < ((degree+1:ℕ):ℝ)*early.β ∧
      ∀ (grade multiplicity nodes : ℕ) (source position velocity mass intensity shape frequency : ℝ≥0),
        pricedGridParameters (κ:=Key₁) (q:=codim₁)
          stress₁ dual₁ normal₁ atlas windows r m rates
          (calibratedSpatialMomentGaussianSeedCosts
            (originalFirstMeanSeedCosts costs grade source position velocity)
            atlas windows r m multiplicity nodes dimension exponent mass intensity shape frequency) = early := by
  intro early
  obtain ⟨degree,large⟩ := exists_nat_gt (max 0 (required/early.β))
  have positive : (0:ℝ) < degree := (le_max_left _ _).trans_lt large
  have divided : required/early.β < degree := (le_max_right _ _).trans_lt large
  have paid : required < (degree:ℝ)*early.β := (div_lt_iff₀ early.beta_pos).mp divided
  refine ⟨degree,by exact_mod_cast positive,?_,?_⟩
  · push_cast
    nlinarith only [paid,early.beta_pos]
  · intro grade multiplicity nodes source position velocity mass intensity shape frequency
    exact original_calibrated_spatial_moment_grid_parameters (Key₁:=Key₁) (codim₁:=codim₁)
      stress₁ dual₁ normal₁ atlas windows r m rates
      (originalFirstMeanSeedCosts costs grade source position velocity) costs dimension exponent
      (fun _ => rfl) multiplicity nodes 1 1 mass intensity shape frequency 1 1 1 1

/-- The calibrated count pays the original finite physical cells. Its
spectral reserve is an early enlargement of the same valid count bound. -/
theorem original_calibrated_spatial_count {Test Cell : Type*} [Fintype Test]
    (atlas : BufferedScalarAtlas Atlas₁ dim₁ Manifold₁)
    (windows : MixedPriceGeometry atlas) (r m : ℕ)
    (rates : Fin 3 → MixedInverseRates) (costs : NativeGridSeedCosts)
    (multiplicity nodes : ℕ) (dimension : Test → ℕ) (exponent : Test → {s : ℝ // 0 < s})
    (mass intensity shape frequency : ℝ≥0) (cells : Finset Cell) :
    let actual := calibratedSpatialMomentGaussianSeedCosts costs atlas windows r m multiplicity nodes
      dimension exponent mass intensity shape frequency
    let P := pricedGridParameters (κ:=Key₁) (q:=codim₁)
      stress₁ dual₁ normal₁ atlas windows r m rates actual
    ∀ h δ : ℝ, 0 < h → h ≤ 1 → 0 ≤ δ →
      (cells.card:ℝ) ≤ (multiplicity*nodes:ℕ)*(2*(2*h^(-(P.β+P.β)))+5)^dim₁ →
      actual.primaryCount.Pays h δ (P.β+P.η) 0 (cells.card:ℝ) := by
  intro actual P h δ hh small hδ count
  exact samplingGridCountRate_original_count P (multiplicity*nodes) 2 dimension exponent cells
    hh small hδ count

end OriginalFixedMomentParameterOrder

#print axioms original_prepaid_grid_book_losses
#print axioms original_native_grid_parameters_of_losses
#print axioms original_fixed_moment_grid_parameters
#print axioms original_fixed_moment_degree_before_count
#print axioms spatialMomentGaussianSeedCosts_losses
#print axioms original_spatial_moment_grid_parameters
#print axioms original_spatial_moment_degree_before_count
#print axioms originalFirstMeanSeedCosts_paid
#print axioms original_first_mean_grid_parameters
#print axioms calibratedSpatialMomentGaussianSeedCosts_losses
#print axioms original_calibrated_spatial_moment_grid_parameters
#print axioms original_calibrated_spatial_moment_window
#print axioms original_calibrated_gaussian_moment_reserve
#print axioms original_prepaid_second_mean_loss
#print axioms original_calibrated_spatial_moment_cap
#print axioms original_calibrated_moment_degree_before_count
#print axioms original_calibrated_spatial_count

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
