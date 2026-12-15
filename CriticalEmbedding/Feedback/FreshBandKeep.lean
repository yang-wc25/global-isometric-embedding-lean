import CriticalEmbedding.Feedback.FreshBandChargedLayer
import CriticalEmbedding.Feedback.PhysicalOrderMean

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

variable {n stage m : ℕ} {idx M : Type*} [Fintype idx] [DecidableEq idx]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ,E n) M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Weight" => MixedPhysicalWeight Key n M
local notation "IM" => 𝓘(ℝ,X)
local notation "Tensor" => SymmetricTensorSection (I:=IM) (M:=M)
local notation "Pos" => {s : ℝ // 0 < s}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
open CriticalEmbedding.Endpoint.GaussianPrimary CriticalEmbedding.Endpoint.PhysicalSampleRoom
open CriticalEmbedding.Endpoint.SpatialGaussianFamily CriticalEmbedding.NewBatch09
open CriticalEmbedding.NewBatch08 GlobalEmbedding.Upgrade

local notation "AddrK" => ℕ × ℕ × (Fin n → ℤ)
local notation "MarkK" => PolynomialMark (Fin 1) n (criticalDim n)

/-- The return length, grades, solution constants and measured invoices
are fixed before the amplitude gate.  The signed path is retained by
the same step giving the local normal and solved grid.  The output is
the first mean at these positions; it says nothing about later means. -/
theorem broad_installed_keep
    {q : ℕ} {J F : Type*} {S : Type} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (stress : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts) (fraction : Pos)
    (ℓ : ℕ) (grades : ℕ → ℕ)
    (freq right : ℝ) (charges solution : Fin (ℓ+1) → ℝ) (startRate : ℝ)
    (need : ℕ → ℕ) (count cap overlap : ℕ)
    (bill atom error normal ratio credit : Fin (refinement_depth stage).choose → ℝ)
    (old : Fin (refinement_depth stage).choose → Pos) (limLeaf : Pos)
    (C : ℝ) (cn : 0 ≤ C) (funded : ∀ i, credit i ≤ C) (nn : ∀ i, 0 ≤ atom i) :
    let depth := (refinement_depth stage).choose
    let N := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc
    let cost := historyFirstBook N raw
    let par := pricedGridParameters (κ:=Key) (q:=q) stress dual basis atlas win stage m rates cost
    let grade := historyGrade depth N need
    let out := fun i : Fin depth => grade i.succ
    let fee := fun _ : Fin depth => ((cost.mean 0).coefficient:ℝ)/2
    let quote := fun t : Fin depth => earlyLayerQuote atlas win (out t) (bill t)
      (normalRegionCount n (Fintype.card idx) overlap) count cap 2 (atom t) (error t)
    EntryForRoomsWith.{0,0,0} atlas win par N out
      (fun _ => normalRegionCount n (Fintype.card idx) overlap) (fun _ => count) (fun _ => cap)
      bill (fun _ => 2) atom error normal fee ratio old limLeaf →
    ∃ limit : Pos,
    (limit:ℝ) ≤ pricedGridAmplitudeCap (κ:=Key) (q:=q) stress dual basis atlas win stage m rates cost fraction ∧
    (limit:ℝ) ≤ pricedGridAmplitudeCap (κ:=Key) (q:=q) stress dual basis atlas win stage m rates
      (compactPhysicalBook cost) fraction ∧
    ∀ (centers : idx → X) (scale : Pos) (hs : (scale:ℝ) ≤ 1)
      (blocks : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
      (F₀ : M → Y) (sm : ContMDiff IM 𝓘(ℝ,Y) ∞ F₀)
      (μ L α ρ : ℝ) (mp : 0 < μ) (unit : μ ≤ 1) (floor : 0 < α)
      (p : PhysicalIterationState (n:=n) (M:=M))
      (phase : idx → Key → X → ℝ) (tune : idx → Key → ℝ),
    ∀ Q : ℕ, PhysicalCorrectionOrderAt atlas centers scale blocks g F₀ μ L α ρ stage Q p →
    ∀ order : ℕ, order ≤ Q →
    PhysicalIterationStandard atlas centers scale hs blocks g F₀ ((scale:ℝ)*μ) stage p →
    (blocks stage).ε = blockExponent stage/2048 → p.amplitude ≤ (limit:ℝ) →
    let site := physicalMixedSite atlas win centers scale hs (blocks stage) g F₀ sm μ mp unit stage
      par.β par.beta_pos.le par.fine_width p phase tune
    let h := site.amplitude
    let initial := max 0 (exitGainPrice (n:=n) (blocks stage) Q ρ)
    let r := h^(blockExponent stage/4096)
    let s := fun i : Fin depth => r^i.val
    let v : Pos := ⟨Real.sqrt (h^blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d := fun i : Fin (depth+1) => (⟨bandWidth par depth h i.val,
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
    grade 0 ≤ order →
    let u : Pos := ⟨33*h^(blockExponent stage/2-blockExponent stage/640)/128,
      by have hh : 0 < h := site.positive; positivity⟩
    h ≤ 1 →
    ∀ {k:ℕ} {Room:Type*} [Fintype Room] (owner : Room → idx) (center : Room → X)
      (mask : Room → M → ℝ)
      (charts : Fin depth → Tensor → ∀i,NormalMeanChart S k site.reference (site.chart (owner i)) site.σ)
      (source : Fin depth → Tensor → Room → AddrK → ℝ → MarkK → BroadTrace n → Prop),
    (∀ i, ball (center i) (32*(u:ℝ)) ⊆ (site.chart (owner i)).target) →
    (∀ x, ∑ i, mask i x = 1) →
    (∀ x, (Finset.univ.filter (fun i => x ∈ tsupport
      (materialPhysicalBump (site.chart (owner i)) (center i) u))).card ≤ overlap) →
    (∀ t : Fin depth, (d t.succ:ℝ)*(2/h^par.β) ≤ (u:ℝ)) →
    let readSlot := fun (i:Fin depth) (T:Tensor) =>
      broadRoomKeep site par owner center u (d i.succ) (charts i T)
        freq right charges solution startRate grades (source i T)
    let keep := fun (i:Fin depth) (T:Tensor) =>
      broadInstalledKeep site par owner (d i.succ) count cap overlap (atom i) (readSlot i T)
    (∀ i : Fin depth, N+3 ≤ grade i.castSucc → need (grade i.succ) ≤ grade i.castSucc →
      8*(grade i.succ+1)+1+1 ≤ order → grade i.castSucc ≤ order →
      ∀ T : Tensor, Priced site T (grade i.castSucc) (d i.castSucc)
        (if i.val = 0 then initial else 1) →
      broadRoomSupply S site par atlas win owner center mask T (N+2) (out i) order count cap
        u v (d i.succ) (normal i) (atom i) (error i) (credit i) L α (bill i) (readSlot i T)) →
    ∃ T : Fin (depth+1) → Tensor, ∃ family : Fin depth → PhysicalBand n M,
      T 0 = site.demand ∧
      (∀ i : Fin depth, keep i (T i.castSucc) (family i)) ∧
      (∀ i : Fin depth, T i.succ = renormalize ((family i).defect site (T i.castSucc)) r) ∧
      let U := total family s
      ∀ (phase' : Key → M → ℝ) (tune' : Key → ℝ) (V Z : Weight),
        Nonempty (MaterialGridMeanData (q:=q) stress dual basis site phase' tune'
          stage m rates (compactPhysicalBook cost) U V Z (0:Fin 2).castSucc) := by
  intro depth N cost par grade out fee quote entry
  obtain ⟨limMean,cap₁,cap₂,run⟩ :=
    installed_grid_mean_at (stage:=stage) (m:=m) (q:=q)
      stress dual basis atlas win rates raw fraction need quote 2 C cn
  let limit : Pos := ⟨min (limMean:ℝ) (limLeaf:ℝ),lt_min limMean.property limLeaf.property⟩
  refine ⟨limit,(min_le_left _ _).trans cap₁,(min_le_left _ _).trans cap₂,?_⟩
  intro centers scale hs blocks g F₀ sm μ L α ρ mp unit floor p phase tune Q current order le
    std exp small site h initial r s v d start u h1 k Room _ owner center mask charts source
    inside partition many narrow readSlot keep ready
  have smallMean : p.amplitude ≤ (limMean:ℝ) := small.trans (min_le_left _ _)
  have smallLeaf : site.amplitude ≤ (limLeaf:ℝ) := small.trans (min_le_right _ _)
  refine run centers scale hs blocks g F₀ sm μ L α ρ mp unit floor p phase tune
    Q current order le std exp smallMean start keep ?_
  intro t base nextOrder high carry T priced
  obtain ⟨P,placed,normalP,solved⟩ := broad_charged_layer (S:=S)
    atlas win par N count cap overlap out bill atom error normal fee ratio old limLeaf entry
    site rfl rfl rfl smallLeaf t (nn t) owner center u inside mask partition many
    T (grade t.castSucc) order (if t.val = 0 then initial else 1) (credit t) C L α (funded t)
    (charts t T) freq right charges solution startRate grades (source t T)
    priced (ready t base nextOrder high carry T priced)
  exact ⟨P,broad_charged_count site par owner center u (d t.succ) (charts t T)
      freq right charges solution startRate grades (source t T) count cap overlap (atom t) P
      h1 (narrow t) inside many placed,normalP,solved⟩

#print axioms broad_installed_keep
end CriticalEmbedding.Feedback.PhysicalBand
end
