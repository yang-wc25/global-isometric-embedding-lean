import CriticalEmbedding.Feedback.PhysicalJointLayers
import CriticalEmbedding.Feedback.PhysicalRadialLayout
import CriticalEmbedding.Feedback.PhysicalJointNormal
import CriticalEmbedding.Feedback.PhysicalRegionMultiplicity
import CriticalEmbedding.Feedback.HistoryRadialStrata
import CriticalEmbedding.Feedback.HistoryGridPurchase

/-! Fix a single upper bound from the registered radial laws. For the
actual first mean the exit cost keeps the full correction order. Both
the continuum and lattice errors are charged before the first site. -/

noncomputable section
open IsManifold Set Function Metric Filter MeasureTheory Manifold Bundle
  GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Correction.IntegerCarriers
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096

universe uIdx
variable {n stage m : ℕ} {idx : Type uIdx} {M : Type*} [Fintype idx] [DecidableEq idx]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ,E n) M]
local notation "X" => E n
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Weight" => MixedPhysicalWeight Key n M
local notation "IM" => 𝓘(ℝ,X)
local notation "Tensor" => SymmetricTensorSection (I:=IM) (M:=M)
local notation "Pos" => {s : ℝ // 0 < s}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup


open Endpoint.PhysicalAngles Endpoint.SpatialGaussianFamily Endpoint.PhysicalSampleRoom
open CriticalEmbedding.SignedPencils.P04
private theorem radialMeanBorel (k : ℕ) :
    BorelSpace (NativeMarkSource 96 k) := by infer_instance

attribute [local instance 2100] radialMeanBorel
attribute [local instance] layoutRadialHaar

local notation "laws₀" => (fun k => nativeRadialLaw (volume : Measure (NativeMarkSource 96 k)))
local notation "bodies₀" => (fun k => nativeRadialBody (nativeSamplingUnitBall k))

theorem radial_mean_budget
    {q : ℕ} {J F : Type*} {S : Type} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (stress : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts)
    (count arityCap overlap moment cap : ℕ) :
    let depth := (refinement_depth stage).choose
    let N := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc
    let cost := historyFirstBook N raw
    let par := pricedGridParameters (κ:=Key) (q:=q) stress dual basis atlas win stage m rates cost
    let size := normalRegionCount n (Fintype.card idx) overlap
    blockExponent stage/640 ≤ stepExponent par depth * (moment:ℝ) →
    ((N+3:ℕ):ℝ)*par.β ≤ par.η ∧
    ∃ mass ≥ (1:ℝ),
    ∀ (need : ℕ → ℕ) (blocks : ℕ → TransferBlock) (Q : ℕ) (ρ : ℝ)
      (c : ℝ) (hc : 0 < c) (degree : Fin depth → ℕ)
      (floor R₀ angular spatial Rad : Fin depth → ℝ) (cut : ℕ → ℝ),
    (∀ i, 0 < floor i) → (∀ i, 0 ≤ R₀ i) → (∀ i, 0 ≤ Rad i) → (∀ j, 0 ≤ cut j) →
    let output := fun i : Fin depth => historyGrade depth N need i.succ
    let initial := max 0 (exitGainPrice (n:=n) (blocks stage) Q ρ)
    let start := fun i : Fin depth => if i.val = 0 then initial else 1
    let mask := fun i : Fin depth => cut (output i+1)
    ∃ total atom : Fin depth → ℝ,
      (∀ i, 0 ≤ total i) ∧ (∀ i, 0 ≤ atom i) ∧
      (∀ i, PreparedLayout.{uIdx,0} (M:=M) (Y:=fun k => NativeMarkSource 96 (k+1))
        laws₀ bodies₀ par depth count arityCap moment mass c hc (output i) N (degree i)
        stress (start i) (floor i) (R₀ i) (angular i) (spatial i) (Rad i) (mask i) (total i) (atom i)) ∧
      let work := fun i => max (output i+moment+n+1) (N+3)
      let base := fun i => historyPurchaseBase stress (R₀ i) (start i) (floor i)
      let fees := fun i => historyPurchaseFee stress (degree i) (work i) count c (spatial i)
        (R₀ i) mass (start i) (floor i) hc
      let ratio := fun i => historyPurchaseRatio stress (degree i) (work i) count c (spatial i)
        (R₀ i) mass (start i) (floor i) hc
      let error := fun i => bandContinuumFee stress c (spatial i) (R₀ i) mass (base i) hc
        (fees i) (degree i) (output i) moment count (mask i) + (count:ℝ) * (mass * total i)
      (∀ i, 0 < ratio i ∧ ratio i ≤ 1) ∧ (∀ i, 0 ≤ error i) ∧
      ∀ (k : ℕ) (row inverse : ℝ) (bill : Fin depth → ℝ) (old : Fin depth → Pos),
        let normal := fun i => jointNormalCost stress atlas win k N (output i) moment (degree i) count
          c (spatial i) (R₀ i) mass (start i) (floor i) hc row inverse (cut (N+3))
        ∃ limit : Pos, EntryForRoomsWith.{0,0,0} atlas win par N output (fun _ => size)
          (fun _ => count) (fun _ => cap) bill (fun _ => 2) atom error normal
          (fun _ => ((cost.mean 0).coefficient:ℝ)/2) ratio old limit := by
  intro depth N cost par size order
  obtain ⟨small,enough⟩ := history_priced_reserve (κ:=Key) (q:=q) stress dual basis atlas win stage m rates cost
  have positive : 0 < depth := (refinement_depth stage).choose_spec.1
  obtain ⟨mass,one,prepaid⟩ :=
    joint_layer_entry.{uIdx} (M:=M) (S:=S) (idx:=idx) (Y:=fun k => NativeMarkSource 96 (k+1))
      laws₀ bodies₀ par positive small count arityCap moment cap order
      (fun k => (history_radial_sheet k).1) (fun k => (history_radial_sheet k).2.1)
      (fun k => (history_radial_sheet k).2.2)
  refine ⟨enough,mass,one,?_⟩
  intro need blocks Q ρ c hc degree floor R₀ angular spatial Rad cut hf hr nr nc output initial start mask
  have hi (i : Fin depth) : 0 ≤ start i := by
    dsimp only [start]
    split
    · exact le_max_left _ _
    · exact zero_le_one
  obtain ⟨total,atom,nt,na,paid,width,err,entry⟩ := prepaid stress c hc N output degree
    start floor R₀ angular spatial Rad mask hi hf hr nr (fun i => nc _)
  refine ⟨total,atom,nt,na,paid,?_⟩
  intro work base fees ratio error
  refine ⟨width,err,?_⟩
  intro k row inverse bill old normal
  have positiveFee : 0 < ((cost.mean 0).coefficient:ℝ)/2 :=
    half_pos (zero_lt_one.trans_le (history_first_book N raw).2.2.2.1)
  obtain ⟨limit,applyRooms,_⟩ := entry atlas win (fun _ => size) bill normal
    (fun _ => ((cost.mean 0).coefficient:ℝ)/2) (fun _ => positiveFee) old
  exact ⟨limit,applyRooms⟩

#print axioms radial_mean_budget
end CriticalEmbedding.Feedback.PhysicalBand
