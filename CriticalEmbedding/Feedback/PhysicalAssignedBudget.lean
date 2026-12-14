import CriticalEmbedding.Feedback.PhysicalMeanBudget
import CriticalEmbedding.Feedback.PhysicalMaterialRoom
import CriticalEmbedding.Feedback.PhysicalInstalledGrades
import CriticalEmbedding.Feedback.PhysicalPartitionPurchase
import CriticalEmbedding.Feedback.PhysicalMaterialGate

/-! Use the backward grades, the physical material bound, and the
one fixed family of cut prices in the radial purchase. The constants
and amplitude gates are available before choosing any failed state. -/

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

universe uHost uMask uM uIdx
variable {n stage m : ℕ} {idx : Type uIdx} {M : Type uM} [Fintype idx] [DecidableEq idx]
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
private theorem radialAssignedBorel (k : ℕ) :
    BorelSpace (NativeMarkSource 96 k) := by infer_instance

attribute [local instance 2100] radialAssignedBorel
attribute [local instance] layoutRadialHaar

local notation "laws₀" => (fun k => nativeRadialLaw (volume : Measure (NativeMarkSource 96 k)))
local notation "bodies₀" => (fun k => nativeRadialBody (nativeSamplingUnitBall k))

open MaterialHaarRoom

theorem assigned_mean_budget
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
    ∀ (request : ℕ → Finset (ℕ × ℕ)) (material : ℕ) (blocks aux : ℕ → TransferBlock) (ρ : ℝ)
      (k : ℕ) (bound δ highSlow : ℝ) (hd : 0 < δ)
      (c : ℝ) (hc : 0 < c) (angular spatial Rad row inverse : ℝ), 0 ≤ Rad →
    let degree := fun _ : Fin depth => moment
    let grade := selectedMaterialGrade request par N moment degree
    let output := fun i : Fin depth => grade i.succ
    grade 0+1 ≤ material →
    let Q := max (blocks (stage+1)).grade (max 1 material+514)
    let charges := fun j => { (blocks j) with
      overlap := (aux j).overlap, partitionPrice := (aux j).partitionPrice,
      transitionPrice := (aux j).transitionPrice }
    let initial := max 0 (exitGainPrice (n:=n) (charges stage) Q ρ)
    let start := fun i : Fin depth => if i.val = 0 then initial else 1
    let cut := (registered_partition_purchase.{uMask,uM,uIdx} atlas win overlap).choose
    let floor := Real.exp (-((bound*bound)*((count:ℝ)/δ)))
    let work := fun i => max (output i+moment+n+1) (N+3)
    grade 0 ≤ material ∧ material ≤ Q ∧
    (∀ i : Fin depth, work i+moment ≤ grade i.castSucc ∧ grade i.castSucc+1 ≤ material) ∧
    ∃ rank : historyMaterialDepth n moment N output degree ≤ material,
    let buy := physical_material_room.{uHost,uIdx} (M:=M) (Vg:=S) («ι»:=idx) (qFrame:=k)
      par (refinement_depth stage).choose_spec.1 count moment N material output degree rank
        bound δ highSlow hd
    let R₀ := buy.choose
    let a := (material_radius_entry stage).choose
    let b := buy.choose_spec.2.choose
    let gate : Pos := ⟨min (a:ℝ) (b:ℝ),lt_min a.property b.property⟩
    ∃ total atom : Fin depth → ℝ,
      (∀ i, 0 ≤ total i) ∧ (∀ i, 0 ≤ atom i) ∧
      (∀ i, PreparedLayout.{uIdx,0} (M:=M) (Y:=fun j => NativeMarkSource 96 (j+1))
        laws₀ bodies₀ par depth count arityCap moment mass c hc (output i) N moment
        stress (start i) floor (R₀ i) angular spatial Rad (cut (output i+1)) (total i) (atom i)) ∧
      let base := fun i => historyPurchaseBase stress (R₀ i) (start i) floor
      let fees := fun i => historyPurchaseFee stress moment (work i) count c spatial
        (R₀ i) mass (start i) floor hc
      let ratio := fun i => historyPurchaseRatio stress moment (work i) count c spatial
        (R₀ i) mass (start i) floor hc
      let error := fun i => bandContinuumFee stress c spatial (R₀ i) mass (base i) hc
        (fees i) moment (output i) moment count (cut (output i+1)) + (count:ℝ) * (mass * total i)
      let normal := fun i => jointNormalCost stress atlas win k N (output i) moment moment count
        c spatial (R₀ i) mass (start i) floor hc row inverse (cut (N+3))
      (∀ i, 0 < ratio i ∧ ratio i ≤ 1) ∧ (∀ i, 0 ≤ error i) ∧
      ∀ bill : Fin depth → ℝ, ∃ limit : Pos, EntryForRoomsWith.{0,0,0}
        atlas win par N output (fun _ => size) (fun _ => count) (fun _ => cap)
        bill (fun _ => 2) atom error normal (fun _ => ((cost.mean 0).coefficient:ℝ)/2)
        ratio (fun _ => gate) limit := by
  intro depth N cost par size order
  obtain ⟨enough,mass,one,book⟩ := radial_mean_budget (q:=q) (stage:=stage) (m:=m)
    stress dual basis atlas win rates raw count arityCap overlap moment cap order
  refine ⟨enough,mass,one,?_⟩
  intro request material blocks aux ρ k bound δ highSlow hd c hc angular spatial Rad row inverse hr
    degree grade output paid Q charges initial start cut floor work
  obtain ⟨_,low,high,rank,_,layers⟩ :=
    installed_material_grades (levels:=depth) request par N moment material (blocks (stage+1)).grade paid
  refine ⟨low,high,fun i => ⟨(layers i).2.1,(layers i).2.2.1⟩,rank,?_⟩
  intro buy R₀ a b gate
  let extra := fun J => historyLayerOrder n N moment J + Finset.univ.sup degree
  let need := historyProfileDemand request par extra
  have cuts : ∀ j, 0 ≤ cut j := fun j =>
    ((registered_partition_purchase.{uMask,uM,uIdx} atlas win overlap).choose_spec.1 j).le
  obtain ⟨total,atom,nt,na,prepared,width,err,enter⟩ := book need charges Q ρ c hc degree
    (fun _ => floor) R₀ (fun _ => angular) (fun _ => spatial) (fun _ => Rad) cut
    (fun _ => Real.exp_pos _) buy.choose_spec.1 (fun _ => hr) cuts
  refine ⟨total,atom,nt,na,prepared,?_⟩
  intro base fees ratio error normal
  exact ⟨width,err,fun bill => enter k row inverse bill (fun _ => gate)⟩

#print axioms assigned_mean_budget
end CriticalEmbedding.Feedback.PhysicalBand
