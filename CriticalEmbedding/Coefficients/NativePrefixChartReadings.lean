import CriticalEmbedding.Coefficients.NativePrefixChartMaterials

/-! The actual chart representatives together with the prices needed for
terminal validity. The estimates hold on the terminal patch itself.
The matrix, the ordinary fitted array and all weighted weak vectors are
read from the same ordinary and pulse realization. -/

noncomputable section
open Set Function Manifold Topology GlobalEmbedding.Paper
open scoped Classical ContDiff BigOperators

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Installation Installation.NativeAccelerationJets Installation.FiniteInstallationFamily
  Installation.PolarGap Installation.PulseStageMetricBudget Installation.NativeTangentialLeakageJets
  Installation.FiniteStageMetricBudget Convergence Convergence.Smoothing

variable {n m k N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] {«ι» : Type*} [Fintype «ι»]
local notation "X" => CriticalEmbedding.E n
set_option Elab.async false in
set_option autoImplicit false in
/-- These bounds use the unnormalized slope L and error cap of the
original pulse. The first two fields identify both constitutive maps
and all transported ambient vectors over the same open chart set. -/
structure PrefixChartReadings
    (data : Recipe M m k) (bank : InitialColumns M N m k) (F : M → CriticalEmbedding.E N)
    (chart : OpenPartialHomeomorph M (CriticalEmbedding.E n)) (O : Set (CriticalEmbedding.E n)) (J : ℕ)
    (width : Fin m → Installation.FiniteInstallationFamily.Scale) (pulse : Installation.FiniteInstallationFamily.Scale)
    (slopes : Fin m → ℝ) (pSlope L B a C cap : ℝ) : Prop where
  before :
    let localData := data.inChart chart
    let localBank := bank.inChart chart
    let previous := ordinaryPrefix (n := n) localData localBank
      (F ∘ (chart.symm : CriticalEmbedding.E n → M)) width slopes m
    (realize (n := n) data bank F width slopes pulse pSlope m).InChart previous chart O
  after :
    let localData := data.inChart chart
    let localBank := bank.inChart chart
    let previous := ordinaryPrefix (n := n) localData localBank
      (F ∘ (chart.symm : CriticalEmbedding.E n → M)) width slopes m
    let following := pulseStep (n := n) localData localBank previous pulse pSlope
    (realize (n := n) data bank F width slopes pulse pSlope (m+1)).InChart following chart O
  old_smooth :
    let localData := data.inChart chart
    let localBank := bank.inChart chart
    let previous := ordinaryPrefix (n := n) localData localBank
      (F ∘ (chart.symm : CriticalEmbedding.E n → M)) width slopes m
    ContDiffOn ℝ ∞ previous.F O
  post_smooth :
    let localData := data.inChart chart
    let localBank := bank.inChart chart
    let previous := ordinaryPrefix (n := n) localData localBank
      (F ∘ (chart.symm : CriticalEmbedding.E n → M)) width slopes m
    let following := pulseStep (n := n) localData localBank previous pulse pSlope
    ContDiffOn ℝ ∞ following.F O
  shape :
    let localData := data.inChart chart
    let localBank := bank.inChart chart
    let previous := ordinaryPrefix (n := n) localData localBank
      (F ∘ (chart.symm : CriticalEmbedding.E n → M)) width slopes m
    let following := pulseStep (n := n) localData localBank previous pulse pSlope
    JetBudget (J+1) pulse O O (oldError following.F L
      (pulseFittedArray localData localBank previous pulse pSlope)) cap
  first_bound :
    let localData := data.inChart chart
    let localBank := bank.inChart chart
    let previous := ordinaryPrefix (n := n) localData localBank
      (F ∘ (chart.symm : CriticalEmbedding.E n → M)) width slopes m
    let following := pulseStep (n := n) localData localBank previous pulse pSlope
    WeightedJetBound (J+2) pulse O (fderiv ℝ following.F) C
  derivative_gap :
    let localData := data.inChart chart
    let localBank := bank.inChart chart
    let previous := ordinaryPrefix (n := n) localData localBank
      (F ∘ (chart.symm : CriticalEmbedding.E n → M)) width slopes m
    let following := pulseStep (n := n) localData localBank previous pulse pSlope
    ∀ y∈O, ‖fderiv ℝ following.F y-fderiv ℝ previous.F y‖ < (ordinaryReserves B a m).2/6
  floor :
    let localData := data.inChart chart
    let localBank := bank.inChart chart
    let previous := ordinaryPrefix (n := n) localData localBank
      (F ∘ (chart.symm : CriticalEmbedding.E n → M)) width slopes m
    let following := pulseStep (n := n) localData localBank previous pulse pSlope
    ∀ y∈O, fderiv ℝ following.F y∈FirstJetClass.firstJets
      (ordinaryReserves B a (m+1)).1 (ordinaryReserves B a (m+1)).2
  materials :
    let localData := data.inChart chart
    let localBank := bank.inChart chart
    let previous := ordinaryPrefix (n := n) localData localBank
      (F ∘ (chart.symm : CriticalEmbedding.E n → M)) width slopes m
    let following := pulseStep (n := n) localData localBank previous pulse pSlope
    let inventory := ordinaryInventory localBank
      (fun (j : Fin k) (x : CriticalEmbedding.E n) => localData.weight j x • localBank.weak j x)
    ∀ j : Fin m ⊕ (Unit ⊕ Fin k),ContDiffOn ℝ ∞ (following.read (inventory j)) O ∧
      WeightedJetBound (J+1) pulse O (following.read (inventory j)) C ∧
      ∀ y∈O, following.read (inventory j) y∈firstJetNormal (fderiv ℝ following.F y)

/-- Restrict an original before/after chart to its last open patch
without having to compare unrelated choices of pulse representative. -/
theorem cut_prefix_chart {source : State M N} {representative : State X N}
    {domain sub : Set X} {chart : OpenPartialHomeomorph M X}
    (h : source.InChart representative chart domain) (smaller : sub⊆domain) :
    source.InChart representative chart sub :=
  ⟨h.map_eq.mono smaller,h.operator_eq.mono smaller⟩

set_option Elab.async false in
set_option autoImplicit false in
set_option trace.Elab.definition.header true in
set_option trace.Elab.definition.value true in
/-- The native local terminal realization agrees with the actual pulse
step and the preceding state with its ordinary prefix. -/
theorem prefixChartReadings_of_realization
    (data : Recipe M m k) (bank : InitialColumns M N m k) (F : M → CriticalEmbedding.E N)
    (chart : OpenPartialHomeomorph M (CriticalEmbedding.E n)) (O : Set (CriticalEmbedding.E n)) (J : ℕ)
    (width : Fin m → Installation.FiniteInstallationFamily.Scale) (pulse : Installation.FiniteInstallationFamily.Scale)
    (slopes : Fin m → ℝ) (pSlope L B a C cap : ℝ)
    {P e₀ : ℝ} {r₀ : Installation.FiniteInstallationFamily.Scale}
    {Ω : ℕ → Set (CriticalEmbedding.E n)}
    (inDomain : O⊆Ω m)
    (before : (realize (n := n) data bank F width slopes pulse pSlope m).InChart
      (realize (n := n) (data.inChart chart) (bank.inChart chart)
        (F ∘ (chart.symm : CriticalEmbedding.E n → M)) width slopes pulse pSlope m) chart (Ω m))
    (after : (realize (n := n) data bank F width slopes pulse pSlope (m+1)).InChart
      (realize (n := n) (data.inChart chart) (bank.inChart chart)
        (F ∘ (chart.symm : CriticalEmbedding.E n → M)) width slopes pulse pSlope (m+1)) chart O)
    (hslopes : (fun i => L*(width i:ℝ))=slopes)
    (ordinary : let localData := data.inChart chart
      let localBank := bank.inChart chart
      OrdinaryPrefixBound J m localData localBank
        (fun (j : Fin k) (x : CriticalEmbedding.E n) => localData.weight j x • localBank.weak j x)
        (F ∘ (chart.symm : CriticalEmbedding.E n → M)) Ω r₀ width L B a e₀ P)
    (hshape : let localData := data.inChart chart
      let localBank := bank.inChart chart
      let previous := ordinaryPrefix (n := n) localData localBank
        (F ∘ (chart.symm : CriticalEmbedding.E n → M)) width slopes m
      let following := pulseStep (n := n) localData localBank previous pulse pSlope
      JetBudget (J+1) pulse O O (oldError following.F L
        (pulseFittedArray localData localBank previous pulse pSlope)) cap)
    (hdf : let localData := data.inChart chart
      let localBank := bank.inChart chart
      let previous := ordinaryPrefix (n := n) localData localBank
        (F ∘ (chart.symm : CriticalEmbedding.E n → M)) width slopes m
      let following := pulseStep (n := n) localData localBank previous pulse pSlope
      WeightedJetBound (J+2) pulse O (fderiv ℝ following.F) C)
    (hs : let localData := data.inChart chart
      let localBank := bank.inChart chart
      let previous := ordinaryPrefix (n := n) localData localBank
        (F ∘ (chart.symm : CriticalEmbedding.E n → M)) width slopes m
      let following := pulseStep (n := n) localData localBank previous pulse pSlope
      ContDiffOn ℝ ∞ following.F O)
    (hgap : let localData := data.inChart chart
      let localBank := bank.inChart chart
      let previous := ordinaryPrefix (n := n) localData localBank
        (F ∘ (chart.symm : CriticalEmbedding.E n → M)) width slopes m
      let following := pulseStep (n := n) localData localBank previous pulse pSlope
      ∀ y∈O, ‖fderiv ℝ following.F y-fderiv ℝ previous.F y‖ < (ordinaryReserves B a m).2/6)
    (hf : let localData := data.inChart chart
      let localBank := bank.inChart chart
      let previous := ordinaryPrefix (n := n) localData localBank
        (F ∘ (chart.symm : CriticalEmbedding.E n → M)) width slopes m
      let following := pulseStep (n := n) localData localBank previous pulse pSlope
      ∀ y∈O, fderiv ℝ following.F y∈FirstJetClass.firstJets
        (ordinaryReserves B a (m+1)).1 (ordinaryReserves B a (m+1)).2)
    (hm : let localData := data.inChart chart
      let localBank := bank.inChart chart
      let previous := ordinaryPrefix (n := n) localData localBank
        (F ∘ (chart.symm : CriticalEmbedding.E n → M)) width slopes m
      let following := pulseStep (n := n) localData localBank previous pulse pSlope
      let inventory := ordinaryInventory localBank
        (fun (j : Fin k) (x : CriticalEmbedding.E n) => localData.weight j x • localBank.weak j x)
      ∀ j : Fin m ⊕ (Unit ⊕ Fin k), ContDiffOn ℝ ∞ (following.read (inventory j)) O ∧
        WeightedJetBound (J+1) pulse O (following.read (inventory j)) C ∧
        ∀ y∈O, following.read (inventory j) y∈firstJetNormal (fderiv ℝ following.F y)) :
    PrefixChartReadings data bank F chart O J width pulse slopes pSlope L B a C cap := by
  let localData := data.inChart chart
  let localBank := bank.inChart chart
  let localMap := F ∘ (chart.symm : CriticalEmbedding.E n → M)
  let previous := ordinaryPrefix (n := n) localData localBank localMap width slopes m
  let following := pulseStep (n := n) localData localBank previous pulse pSlope
  have restricted : (realize (n := n) data bank F width slopes pulse pSlope m).InChart
      (realize (n := n) localData localBank localMap width slopes pulse pSlope m) chart O :=
    cut_prefix_chart before inDomain
  have beforeOn : (realize (n := n) data bank F width slopes pulse pSlope m).InChart previous chart O := by
    simpa only [realize, if_pos (le_refl m), previous] using restricted
  have afterOn : (realize (n := n) data bank F width slopes pulse pSlope (m+1)).InChart following chart O := by
    simpa only [realize, if_neg (Nat.not_succ_le_self m), following, previous, localData, localBank, localMap] using after
  have previousSmooth : ContDiffOn ℝ ∞ previous.F O := by
    simpa only [previous, localData, localBank, localMap, hslopes] using ordinary.smooth.mono inDomain
  exact {
    before := beforeOn
    after := afterOn
    old_smooth := previousSmooth
    post_smooth := hs
    shape := hshape
    first_bound := hdf
    derivative_gap := hgap
    floor := hf
    materials := hm
  }

#print axioms prefixChartReadings_of_realization
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
