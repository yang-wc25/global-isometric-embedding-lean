import CriticalEmbedding.Feedback.HistoryGridPurchase
import CriticalEmbedding.Feedback.PhysicalGridOrder
import CriticalEmbedding.Feedback.PhysicalScaledDemand
import CriticalEmbedding.Feedback.HistoryBandMovement
import CriticalEmbedding.Feedback.PhysicalCompactBook

/-! Assemble the sampled mean at material order while keeping the
original high-order correction. In particular the initial tensor
retains the exit price at Q, even when the first plan reads fewer jets. -/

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

theorem installed_grid_mean_at
    {q : ℕ} {J F : Type*} {S : Type} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (stress : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts) (fraction : Pos)
    (need : ℕ → ℕ) (quote : Fin (refinement_depth stage).choose → ℝ)
    (radius C : ℝ) (cn : 0 ≤ C) :
    let depth := (refinement_depth stage).choose
    let N := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc
    let cost := historyFirstBook N raw
    let par := pricedGridParameters (κ:=Key) (q:=q) stress dual basis atlas win stage m rates cost
    let grade := historyGrade depth N need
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
    ∀ (keep : Fin depth → Tensor → PhysicalBand n M → Prop),
    (∀ i : Fin depth, N+3 ≤ grade i.castSucc → need (grade i.succ) ≤ grade i.castSucc →
      8*(grade i.succ+1)+1+1 ≤ order → grade i.castSucc ≤ order →
      ∀ T : Tensor, Priced site T (grade i.castSucc) (d i.castSucc)
        (if i.val = 0 then initial else 1) →
      ∃ P : PhysicalBand n M, keep i T P ∧
        Nonempty (LocalNormals S site P (N+2) v (((cost.mean 0).coefficient:ℝ)/2)) ∧
        SolvedGrid.{0,_,_,0} S par (grade i.succ) order radius C L α (quote i) site T (d i.succ) P) →
    ∃ T : Fin (depth+1) → Tensor, ∃ family : Fin depth → PhysicalBand n M,
      T 0 = site.demand ∧
      (∀ i : Fin depth, keep i (T i.castSucc) (family i)) ∧
      (∀ i : Fin depth, T i.succ = renormalize ((family i).defect site (T i.castSucc)) r) ∧
      let U := total family s
      ∀ (phase' : Key → M → ℝ) (tune' : Key → ℝ) (V Z : Weight),
        Nonempty (MaterialGridMeanData (q:=q) stress dual basis site phase' tune'
          stage m rates (compactPhysicalBook cost) U V Z (0:Fin 2).castSucc) := by
  intro depth N cost par grade
  obtain ⟨positive,enough⟩ := (refinement_depth stage).choose_spec
  have angular : par.η < blockExponent stage/400000 :=
    (history_priced_reserve (κ:=Key) (q:=q) stress dual basis atlas win stage m rates cost).1
  obtain ⟨loss,reserve,margin,_⟩ := history_first_book N raw
  obtain ⟨last,high⟩ := history_grade depth N need
  obtain ⟨gate,grid⟩ := installed_grid_at (S:=S) (M:=M) (idx:=idx) par angular radius C cn
  obtain ⟨old,early⟩ := refinement_gate stage quote (fun _ => gate)
  obtain ⟨_,cap,before,after,_,spend⟩ := physical_compact_installation_gate (κ:=Key) (q:=q)
    stress dual basis atlas win stage m rates cost fraction
  refine ⟨⟨min (old:ℝ) (cap:ℝ),lt_min old.property cap.property⟩,
    (min_le_right _ _).trans before,(min_le_right _ _).trans after,?_⟩
  intro centers scale hs blocks g F₀ sm μ L α ρ mp unit floor p phase tune Q source order le
    std exp small site h initial r s v d start keep generate
  have bounds : h ≤ (old:ℝ) ∧ h ≤ (cap:ℝ) := le_min_iff.mp small
  obtain ⟨unitH,smallR,slots⟩ := early h p.positive bounds.1
  have base : Priced site site.demand (grade 0) v initial :=
    initial_layer_price
      (scaled_installed_demand atlas win centers scale hs blocks g F₀ sm μ L α ρ mp unit p par
        phase tune Q source std exp) (start.trans le)
  refine first_mean_by_refinement_at (q:=q) (stage:=stage) (m:=m)
    stress dual basis site rates cost positive enough.le grade initial keep
    rfl loss reserve (spend h p.positive bounds.2) margin smallR last.ge base ?_
  intro i T current
  have carry : grade i.castSucc ≤ order := (high i).2.2.2.trans start
  have budget : 8*(grade i.succ+1)+1+1 ≤ order := (high i).2.2.1.trans carry
  obtain ⟨P,ok,normal,solved⟩ := generate i (high i).1 (high i).2.1 budget carry T current
  refine ⟨P,ok,normal,?_⟩
  have width : (d i.succ:ℝ) ≤ Real.sqrt (h^blockExponent stage) :=
    (band_range par positive p.positive unitH i.succ.val (Nat.le_of_lt_succ i.succ.isLt)).2.2.1
  have applied := grid atlas win centers scale hs blocks g F₀ sm μ L α ρ mp unit floor p phase
    tune Q source order le std exp (slots i).1 (grade i.succ) budget (quote i) T (d i.succ) P
    width solved
  intro j
  exact (applied j).increase (slots i).2

#print axioms installed_grid_mean_at
end CriticalEmbedding.Feedback.PhysicalBand
