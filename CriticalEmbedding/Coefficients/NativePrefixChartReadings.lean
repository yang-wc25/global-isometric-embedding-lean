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
local notation "Y" => CriticalEmbedding.E N

variable (data : Recipe M m k) (bank : InitialColumns M N m k) (F : M → Y)
  (chart : OpenPartialHomeomorph M X) (O : Set X) (J : ℕ)
  (width : Fin m → Installation.FiniteInstallationFamily.Scale) (pulse : Installation.FiniteInstallationFamily.Scale) (slopes : Fin m → ℝ) (pSlope L B a C cap : ℝ)

local notation "d₀" => data.inChart chart
local notation "b₀" => bank.inChart chart
local notation "F₀" => (F ∘ (chart.symm : X → M))
local notation "actual" => realize (n := n) data bank F width slopes pulse pSlope
local notation "old" => ordinaryPrefix (n := n) d₀ b₀ F₀ width slopes m
local notation "post" => pulseStep (n := n) d₀ b₀ old pulse pSlope
local notation "menu" => ordinaryInventory b₀ (fun (j : Fin k) (x : X) => Recipe.weight d₀ j x • InitialColumns.weak b₀ j x)

set_option Elab.async false in
set_option trace.Elab.inductive true in
set_option trace.Elab.structure true in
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

/-- The native local terminal realization agrees with the actual pulse
step and the preceding state with its ordinary prefix. -/
theorem prefixChartReadings_of_realization {P e₀ : ℝ} {r₀ : Installation.FiniteInstallationFamily.Scale} {Ω : ℕ → Set X}
    (inDomain : O⊆Ω m)
    (before : (actual m).InChart (realize (n := n) d₀ b₀ F₀ width slopes pulse pSlope m) chart (Ω m))
    (after : (actual (m+1)).InChart (realize (n := n) d₀ b₀ F₀ width slopes pulse pSlope (m+1)) chart O)
    (hslopes : (fun i => L*(width i:ℝ))=slopes)
    (ordinary : OrdinaryPrefixBound J m d₀ b₀ (fun j x => (d₀).weight j x • (b₀).weak j x)
      F₀ Ω r₀ width L B a e₀ P)
    (hshape : JetBudget (J+1) pulse O O (oldError (post).F L (pulseFittedArray d₀ b₀ old pulse pSlope)) cap)
    (hdf : WeightedJetBound (J+2) pulse O (fderiv ℝ (post).F) C)
    (hs : ContDiffOn ℝ ∞ (post).F O)
    (hgap : ∀ y∈O, ‖fderiv ℝ (post).F y-fderiv ℝ (old).F y‖ < (ordinaryReserves B a m).2/6)
    (hf : ∀ y∈O,fderiv ℝ (post).F y∈FirstJetClass.firstJets
      (ordinaryReserves B a (m+1)).1 (ordinaryReserves B a (m+1)).2)
    (hm : ∀ j : Fin m ⊕ (Unit ⊕ Fin k),ContDiffOn ℝ ∞ ((post).read (menu j)) O ∧ WeightedJetBound (J+1) pulse O ((post).read (menu j)) C ∧
      ∀ y∈O, (post).read (menu j) y∈firstJetNormal (fderiv ℝ (post).F y)) :
    _root_.CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.PrefixChartReadings
      data bank F chart O J width pulse slopes pSlope L B a C cap := by
  refine ⟨?_,?_,?_,hs,hshape,hdf,hgap,hf,hm⟩
  · simpa only [realize,if_pos (le_refl m)] using cut_prefix_chart before inDomain
  · simpa only [realize,if_neg (Nat.not_succ_le_self m)] using after
  · simpa only [hslopes] using ordinary.smooth.mono inDomain

#print axioms prefixChartReadings_of_realization
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
