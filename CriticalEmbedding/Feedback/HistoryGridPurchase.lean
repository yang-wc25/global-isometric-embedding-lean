import CriticalEmbedding.Feedback.HistoryParameterReserve
import CriticalEmbedding.Feedback.InstalledGridMean

/-! # An early grade schedule and a single installed first mean

The function of required input orders is defined on all output orders
before any stage is realized. Work backwards from the order of the
first return. The first fixed mean price and both reserves are installed
before the feedback parameters and the amplitude cap are selected. -/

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

/-- The constructor is used on the uninstalled data. In particular it
does not transport any old estimate for a first mean with positive loss. -/
def historyFirstBook (N : ℕ) (raw : NativeGridSeedCosts) : NativeGridSeedCosts :=
  let fee := max 1 (raw.mean 0).coefficient
  { raw with
    mean := fun i => if i = 0 then ForcingSeedRate.fixed fee else raw.mean i
    meanMovement := fun i => if i = 0 then max (raw.meanMovement 0) (((N+3:ℕ):ℝ≥0)*fee)
      else raw.meanMovement i
    meanError := fun i => if i = 0 then max 1 (raw.meanError 0) else raw.meanError i }

theorem history_first_book (N : ℕ) (raw : NativeGridSeedCosts) :
    let cost := historyFirstBook N raw
    (cost.mean 0).loss = 0 ∧
    ((N+3:ℕ):ℝ≥0)*(cost.mean 0).coefficient ≤ cost.meanMovement 0 ∧
    1 ≤ (cost.meanError 0:ℝ) ∧ 1 ≤ ((cost.mean 0).coefficient:ℝ) ∧
    cost.mean 1 = raw.mean 1 ∧
    (∀ i, (raw.mean i).coefficient ≤ (cost.mean i).coefficient) ∧
    (∀ i, raw.meanMovement i ≤ cost.meanMovement i) ∧
    (∀ i, raw.meanError i ≤ cost.meanError i) := by
  intro cost
  have err : (1:ℝ≥0) ≤ cost.meanError 0 := le_max_left _ _
  have first : (1:ℝ≥0) ≤ (cost.mean 0).coefficient := le_max_left _ _
  refine ⟨rfl,le_max_right _ _,?_,?_,by simp [cost,historyFirstBook],?_,?_,?_⟩
  · exact_mod_cast err
  · exact_mod_cast first
  · intro i
    by_cases h : i = 0
    · subst i
      exact le_max_right _ _
    · simp only [cost,historyFirstBook,h,ite_false,le_refl]
  · intro i
    by_cases h : i = 0
    · subst i
      exact le_max_left _ _
    · simp only [cost,historyFirstBook,h,ite_false,le_refl]
  · intro i
    by_cases h : i = 0
    · subst i
      exact le_max_right _ _
    · simp only [cost,historyFirstBook,h,ite_false,le_refl]

#print axioms historyFirstBook
#print axioms history_first_book

def historyPredecessor (N : ℕ) (need : ℕ → ℕ) (k : ℕ) : ℕ :=
  max (N+3) (max (need k) (8*(k+1)+1+1))

def historyBackward (N : ℕ) (need : ℕ → ℕ) : ℕ → ℕ
  | 0 => N
  | i+1 => historyPredecessor N need (historyBackward N need i)

def historyGrade (depth N : ℕ) (need : ℕ → ℕ) (i : Fin (depth+1)) : ℕ :=
  historyBackward N need (depth-i.val)

theorem history_grade (depth N : ℕ) (need : ℕ → ℕ) :
    let grade := historyGrade depth N need
    grade (Fin.last depth) = N ∧
    ∀ i : Fin depth, N+3 ≤ grade i.castSucc ∧
      need (grade i.succ) ≤ grade i.castSucc ∧
      8*(grade i.succ+1)+1+1 ≤ grade i.castSucc ∧
      grade i.castSucc ≤ grade 0 := by
  intro grade
  have increasing : Monotone (historyBackward N need) := by
    apply monotone_nat_of_le_succ
    intro i
    change historyBackward N need i ≤ historyPredecessor N need (historyBackward N need i)
    exact le_trans (by omega : historyBackward N need i ≤ 8*(historyBackward N need i+1)+1+1)
      ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨?_,?_⟩
  · change historyBackward N need (depth-depth) = N
    rw [Nat.sub_self,historyBackward]
  intro i
  have step : grade i.castSucc = historyPredecessor N need (grade i.succ) := by
    change historyBackward N need (depth-i.val) =
      historyPredecessor N need (historyBackward N need (depth-(i.val+1)))
    have shift : depth-i.val = depth-(i.val+1)+1 := by omega
    rw [shift,historyBackward]
  have high : grade i.castSucc ≤ grade 0 := by
    change historyBackward N need (depth-i.val) ≤ historyBackward N need (depth-0)
    exact increasing (by omega)
  rw [step] at high ⊢
  exact ⟨le_max_left ..,(le_max_left ..).trans (le_max_right ..),
    (le_max_right ..).trans (le_max_right ..),high⟩

#print axioms historyPredecessor
#print axioms historyBackward
#print axioms historyGrade
#print axioms history_grade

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

/-- The initial correction order may be raised further by the same
material purchase. Only the one-step construction is passed the actual
priced predecessor tensor. No choice of its grade uses that tensor. -/
theorem history_installed_grid
    {q : ℕ} {J F : Type*} {S : Type} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (stress : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts)
    (need : ℕ → ℕ) (quote : Fin (refinement_depth stage).choose → ℝ)
    (radius C : ℝ) (cn : 0 ≤ C) :
    let depth := (refinement_depth stage).choose
    let N := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc
    let cost := historyFirstBook N raw
    let par := pricedGridParameters (κ:=Key) (q:=q) stress dual basis atlas win stage m rates cost
    let grade := historyGrade depth N need
    ∃ limit : Pos,
    ∀ (centers : idx → X) (scale : Pos) (hs : (scale:ℝ) ≤ 1)
      (blocks : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
      (F₀ : M → Y) (sm : ContMDiff IM 𝓘(ℝ,Y) ∞ F₀)
      (μ L α ρ : ℝ) (mp : 0 < μ) (unit : μ ≤ 1) (floor : 0 < α)
      (p : PhysicalIterationState (n:=n) (M:=M))
      (phase : idx → Key → X → ℝ) (tune : idx → Key → ℝ),
    ∀ order : ℕ, PhysicalCorrectionOrderAt atlas centers scale blocks g F₀ μ L α ρ stage order p →
    PhysicalIterationStandard atlas centers scale hs blocks g F₀ μ stage p →
    (blocks stage).ε = blockExponent stage/2048 → p.amplitude ≤ (limit:ℝ) →
    let site := physicalMixedSite atlas win centers scale hs (blocks stage) g F₀ sm μ mp unit stage
      par.β par.beta_pos.le par.fine_width p phase tune
    let h := site.amplitude
    let initial := max 0 (exitGainPrice (n:=n) (blocks stage) order ρ)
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
        SolvedGrid S par (grade i.succ) order radius C L α (quote i) site T (d i.succ) P) →
    ∃ T : Fin (depth+1) → Tensor, ∃ family : Fin depth → PhysicalBand n M,
      T 0 = site.demand ∧
      (∀ i : Fin depth, keep i (T i.castSucc) (family i)) ∧
      (∀ i : Fin depth, T i.succ = renormalize ((family i).defect site (T i.castSucc)) r) ∧
      let U := total family s
      ∀ (phase' : Key → M → ℝ) (tune' : Key → ℝ) (V Z : Weight),
        Nonempty (MaterialGridMeanData (q:=q) stress dual basis site phase' tune'
          stage m rates cost U V Z (0:Fin 2).castSucc) := by
  intro depth N cost par grade
  obtain ⟨positive,enough⟩ := (refinement_depth stage).choose_spec
  have angular : par.η < blockExponent stage/400000 :=
    (history_priced_reserve (κ:=Key) (q:=q) stress dual basis atlas win stage m rates cost).1
  obtain ⟨loss,reserve,margin,_⟩ := history_first_book N raw
  obtain ⟨last,high⟩ := history_grade depth N need
  obtain ⟨limit,run⟩ := installed_grid_mean (q:=q) (m:=m) (stage:=stage)
    stress dual basis atlas win rates cost positive enough.le grade quote radius C cn
    angular loss reserve margin last.ge
  refine ⟨limit,?_⟩
  intro centers scale hs blocks g F₀ sm μ L α ρ mp unit floor p phase tune order
    source std exp small site h initial r s v d start keep generate
  have carry (i : Fin depth) : grade i.castSucc ≤ order := (high i).2.2.2.trans start
  have budget (i : Fin depth) : 8*(grade i.succ+1)+1+1 ≤ order :=
    (high i).2.2.1.trans (carry i)
  exact run centers scale hs blocks g F₀ sm μ L α ρ mp unit floor p phase tune order
    source std exp small start budget keep
    (fun i => generate i (high i).1 (high i).2.1 (budget i) (carry i))

#print axioms history_installed_grid

end CriticalEmbedding.Feedback.PhysicalBand
