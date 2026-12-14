import CriticalEmbedding.Convergence.Smoothing.FixedMomentParameterOrder
import CriticalEmbedding.Feedback.HistoryGridPurchase
import CriticalEmbedding.Feedback.HistoryFineTerminal

/-! # The actual spectral count and the first-mean book

Choose the finite list of sublevel dimensions and powers before computing
the two exponents. The later number of nodes, the Gaussian bounds, and the
first-mean coefficient all enter the book used by the grid. Each physical
sublevel test spends the singleton count associated with its own row.
-/

noncomputable section
open Function Manifold IsManifold Set Filter Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Convergence Installation Endpoint Correction.Phase1 Convergence.Smoothing
open CriticalEmbedding.Feedback.PhysicalBand
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096

variable {κ «ι» J S F M Test : Type*} {n q ℓ : ℕ} [DecidableEq κ] [Fintype «ι»] [DecidableEq «ι»]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J] [Fintype Test]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
  (stress : S ≃ₗ[ℝ] SymmetricSquare (E n)) (dual : Module.Basis J ℝ (StrongDual ℝ (E n)))
  (basis : Module.Basis J ℝ F)

local notation "Pos" => {s : ℝ // 0 < s}

/-- In particular, for a one-entry menu the loss of the actual physical
inventory is definitionally the number in the terminal price. -/
theorem history_real_count (A : BufferedScalarAtlas «ι» n M) (win : MixedPriceGeometry A)
    (r m : ℕ) (raw : NativeGridSeedCosts) (dimension : Test → ℕ) (power : Test → Pos)
    (rooms nodes : ℕ) (mass intensity shape frequency : ℝ≥0) :
    let N := quarticFeedbackBase m (nativeGridFeedbackDepth n r) (0 : Fin 2).castSucc
    let purchased := calibratedSpatialMomentGaussianSeedCosts raw A win r m rooms nodes
      dimension power mass intensity shape frequency
    let costs := historyFirstBook N purchased
    let installed := costs.physicalAtlasPrices A win.window win.closed win.inside r m
    costs.primaryCount.loss = (n:ℝ≥0)*2 + finiteSpectralCalibration n dimension power ∧
    installed.primaryCount = costs.primaryCount ∧
    ∀ i : Test, (n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => dimension i)
      (fun _ : Unit => power i) ≤ installed.primaryCount.loss := by
  intro N purchased costs installed
  refine ⟨rfl,rfl,?_⟩
  intro i
  change _ ≤ (n:ℝ≥0)*2 + finiteSpectralCalibration n dimension power
  refine add_le_add le_rfl ?_
  simpa only [finiteSpectralCalibration,Fintype.sum_unique] using
    spectralCalibration_le_finite n dimension power i

#print axioms history_real_count

/-- The only unfixed mean loss is the second one. In particular one
may first compute every finite grade and then fill all coefficients.
The equality concerns the complete parameter structure. -/
theorem history_calibrated_election (A : BufferedScalarAtlas «ι» n M) (win : MixedPriceGeometry A)
    (r m : ℕ) (early : Fin 3 → MixedInverseRates) (seed : NativeGridSeedCosts)
    (dimension : Test → ℕ) (power : Test → Pos) :
    let N := quarticFeedbackBase m (nativeGridFeedbackDepth n r) (0 : Fin 2).castSucc
    let prior := calibratedSpatialMomentGaussianSeedCosts seed A win r m 1 1
      dimension power 1 1 1 1
    let par := pricedGridParameters (κ:=κ) (q:=q) stress dual basis A win r m early
      (historyFirstBook N prior)
    (∀ i, 12*(n:ℝ)*(par.β+par.β+par.β) <
      min (par.η-par.β) ((power i:ℝ)*par.η-2*(dimension i:ℝ)*par.β)) ∧
    ∀ (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts),
      (raw.mean 1).loss = (seed.mean 1).loss →
      ∀ (rooms nodes : ℕ) (mass intensity shape frequency : ℝ≥0),
      let purchased := calibratedSpatialMomentGaussianSeedCosts raw A win r m rooms nodes
        dimension power mass intensity shape frequency
      pricedGridParameters (κ:=κ) (q:=q) stress dual basis A win r m rates
        (historyFirstBook N purchased) = par := by
  intro N prior par
  have gaps := original_calibrated_spatial_moment_window (Key₁:=κ) (codim₁:=q)
    stress dual basis A win r m early (historyFirstBook N seed) 1 1 dimension power 1 1 1 1
  refine ⟨gaps.2.2.2.2,?_⟩
  intro rates raw matched rooms nodes mass intensity shape frequency purchased
  unfold par pricedGridParameters
  apply original_native_grid_parameters_of_losses
    (Key₁:=κ) (Atlas₁:=«ι») (codim₁:=q) (Manifold₁:=M) stress dual basis r m
  · intro i
    rfl
  · rfl
  · rfl
  · intro i
    fin_cases i
    · rfl
    · exact matched

#print axioms history_calibrated_election

/-- Each row keeps the physical dimension, power, and finite product
of its own return. The threshold is simultaneous over the entire menu. -/
theorem history_calibrated_terminal (A : BufferedScalarAtlas «ι» n M) (win : MixedPriceGeometry A)
    (r m : ℕ) (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts)
    (dimension : Test → ℕ) (power : Test → Pos)
    (rooms nodes : ℕ) (mass intensity shape frequency : ℝ≥0)
    (schedule : ℓ = 2*nativeGridFeedbackDepth n r+1)
    (fee : Fin (ℓ+1) → ℝ) (nn : ∀ i, 0 ≤ fee i)
    (initial : ℝ) (start : 0 ≤ initial) (old err : Pos) :
    let N := quarticFeedbackBase m (nativeGridFeedbackDepth n r) (0 : Fin 2).castSucc
    let purchased := calibratedSpatialMomentGaussianSeedCosts raw A win r m rooms nodes
      dimension power mass intensity shape frequency
    let costs := historyFirstBook N purchased
    let par := pricedGridParameters (κ:=κ) (q:=q) stress dual basis A win r m rates costs
    let gain := 7*(blockExponent r/5120)
    let Q := (∏ i, fee i)*initial
    let limit := min (old:ℝ) (((err:ℝ)/(1+|Q|))^2)
    0 < limit ∧ limit ≤ old ∧
    ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ limit →
    let vals := registeredFineValues fee h par.η gain initial
    ∀ i : Test,
    let C₀ := (↑((n:ℝ≥0)*2 + finiteSpectralCalibration n
      (fun _ : Unit => dimension i) (fun _ : Unit => power i)) : ℝ)
    vals (ℓ+1)*h^(-(4*C₀*(par.β+par.η))) ≤ h^(2:ℝ)*(err:ℝ) := by
  intro N purchased costs par gain Q limit
  have angle := (history_priced_reserve (κ:=κ) (q:=q) stress dual basis A win r m rates costs).1
  have count := history_fourth_count (κ:=κ) (q:=q) stress dual basis A win r m rates costs
  have paid := history_fine_terminal par angle count schedule fee nn initial start old err
  refine ⟨paid.1,paid.2.1,?_⟩
  intro h hp small entered vals i C₀
  have included : C₀ ≤ (costs.primaryCount.loss:ℝ) :=
    NNReal.coe_le_coe.mpr ((history_real_count A win r m raw dimension power rooms nodes
      mass intensity shape frequency).2.2 i)
  have row : 4*C₀*(par.β+par.η) ≤ 1/160 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left included (by norm_num : (0:ℝ) ≤ 4))
      (add_nonneg par.beta_pos.le par.eta_pos.le)).trans count
  exact (history_fine_terminal par angle row schedule fee nn initial start old err).2.2
    h hp small entered

#print axioms history_calibrated_terminal

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
