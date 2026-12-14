import CriticalEmbedding.Feedback.HistoryFlightPrice
import CriticalEmbedding.Feedback.PhysicalHistorySelection
import CriticalEmbedding.Feedback.PhysicalHistoryWidth
import CriticalEmbedding.Feedback.BandSchedule
import CriticalEmbedding.Convergence.ReferenceCoefficientThresholds

/-! Buy the reserve and the entire local history before its realization.

The scalar recursion depends on the fixed stress coordinates and the
prior coefficient bounds. It contains no Gaussian family, chart, state,
angular node or representative. The consumer constructs the smooth
representatives of the actual triangular history and proves positivity
for every width satisfying the same prior ratio.
-/

noncomputable section
open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation GaussianPrimary
open CriticalEmbedding.Feedback CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev purchaseFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev purchaseFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev purchaseFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] purchaseFormNorm purchaseFormSeminorm purchaseFormSpace

private abbrev purchaseReaderNorm (V S : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] : Norm (ChartForm V →L[ℝ] StrongDual ℝ S) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := ChartForm V) (F := StrongDual ℝ S)

attribute [local instance 2400] purchaseReaderNorm

private abbrev purchaseShapeAdd (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] :
    AddCommMonoid (StrongDual ℝ V × ChartForm V × ChartForm V × W × W) := by
  letI : AddCommMonoid (StrongDual ℝ V) :=
    inferInstanceAs (AddCommMonoid (V →L[ℝ] ℝ))
  letI : AddCommMonoid (ChartForm V) :=
    inferInstanceAs (AddCommMonoid (V →L[ℝ] StrongDual ℝ V))
  infer_instance

attribute [local instance 2500] purchaseShapeAdd

namespace SpatialGaussianFamily

theorem flight_moment_price_nonneg (n count q : ℕ) (rate : ℝ)
    {mass B : ℝ} (hm : 0 ≤ mass) (hb : 0 ≤ B) :
    0 ≤ flightMomentPrice n count q rate mass B := by
  have envelope := normalEnvelopeMass_nonneg n ((rate/2)/2)
  unfold flightMomentPrice
  positivity

/-- Positivity of the numerical recursion does not require an actual
history or a successful election. The source price is nonnegative for
every numerical argument, including those reached recursively. -/
theorem local_flight_price_nonneg (n count depth : ℕ) (initial rate mass : ℝ)
    (source : ℕ → ℝ → ℝ) (hi : 0 ≤ initial) (hm : 0 ≤ mass)
    (nn : ∀ j B, 0 ≤ source j B) (j : ℕ) :
    0 ≤ localFlightPrice n count depth initial rate mass source j := by
  cases j with
  | zero => simpa only [local_flight_price_zero] using hi
  | succ j =>
    rw [local_flight_price_succ]
    exact Finset.sum_nonneg (fun b _ => flight_moment_price_nonneg n count (b.val+1)
      rate hm (nn _ _))

variable {n : ℕ} {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Cov" => StrongDual ℝ S

def historyPurchaseBase (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (response initial floor : ℝ) : ℝ :=
  historyReserveBase (historyHeadPrice response (‖integerFeedbackStressRead tensor‖) initial) floor

def historyPurchaseFee (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (degree N count : ℕ) (rate joint response mass initial floor : ℝ) (hc : 0 < rate) : ℕ → ℝ :=
  localFlightPrice n count (N+degree) (‖integerFeedbackStressRead tensor‖*initial) rate mass
    (historySourceRate tensor rate joint hc (historyPurchaseBase tensor response initial floor) response mass)

def historyPurchaseRatio (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (degree N count : ℕ) (rate joint response mass initial floor : ℝ) (hc : 0 < rate) : ℝ :=
  historyReserveRatio (fun j : Fin degree =>
    response * historyPurchaseFee tensor degree N count rate joint response mass initial floor hc (j.val+1))

theorem history_purchase_fee_nonneg (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (degree N count : ℕ) (rate joint response mass initial floor : ℝ) (hc : 0 < rate)
    (hm : 0 ≤ mass) (hi : 0 ≤ initial) (j : ℕ) :
    0 ≤ historyPurchaseFee tensor degree N count rate joint response mass initial floor hc j := by
  apply local_flight_price_nonneg
  · exact mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) hi
  · exact hm
  · exact history_source_rate_nonneg tensor rate joint hc
      (historyPurchaseBase tensor response initial floor) response mass

theorem history_purchase_ratio (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (degree N count : ℕ) (rate joint response mass initial floor : ℝ) (hc : 0 < rate)
    (hr : 0 ≤ response) (hm : 0 ≤ mass) (hi : 0 ≤ initial) :
    0 < historyPurchaseRatio tensor degree N count rate joint response mass initial floor hc ∧
      historyPurchaseRatio tensor degree N count rate joint response mass initial floor hc ≤ 1 := by
  refine ⟨(history_reserve_ratio _ (fun j => mul_nonneg hr
    (history_purchase_fee_nonneg tensor degree N count rate joint response mass initial floor hc hm hi
      (j.val+1)))).1,?_⟩
  exact min_le_left _ _

/-- The amplitude entry is chosen from numerical data before any
physical family. It pays an arbitrary positive exponent in the width
ratio and is therefore usable for each band of the installed grid. -/
theorem history_purchase_entry (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (degree N count : ℕ) (rate joint response mass initial floor : ℝ) (hc : 0 < rate)
    (hr : 0 ≤ response) (hm : 0 ≤ mass) (hi : 0 ≤ initial)
    (gain : ℝ) (positive : 0 < gain) :
    ∃ limit : Pos, ∀ h : ℝ, 0 < h → h ≤ (limit:ℝ) → h ≤ 1 ∧
      h^gain ≤ historyPurchaseRatio tensor degree N count rate joint response mass initial floor hc := by
  have ratio := (history_purchase_ratio tensor degree N count rate joint response mass initial floor hc hr hm hi).1
  obtain ⟨lp,small,paid⟩ := fixedSourceThreshold_spec (K:=1) zero_le_one positive ratio
  refine ⟨⟨_,lp⟩,?_⟩
  intro h hp within
  exact ⟨within.trans small.le,by
    simpa only [one_mul,pow_one,mul_one] using
      paid h 1 hp within one_pos le_rfl 1 le_rfl 1 zero_le_one le_rfl⟩

#print axioms flight_moment_price_nonneg
#print axioms local_flight_price_nonneg
#print axioms history_purchase_fee_nonneg
#print axioms history_purchase_ratio
#print axioms history_purchase_entry

/-- Each installed band spends the actual exponent `beta / levels`.
The common entry is fixed before any band, history or physical state. -/
theorem history_purchase_band_entry {stage levels : ℕ}
    (par : PhysicalFeedbackParameters n stage) (levelsPositive : 0 < levels)
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (degree N count : ℕ) (rate joint response mass initial floor : ℝ) (hc : 0 < rate)
    (hr : 0 ≤ response) (hm : 0 ≤ mass) (hi : 0 ≤ initial) :
    ∃ limit : Pos, ∀ h : ℝ, 0 < h → h ≤ (limit:ℝ) → h ≤ 1 ∧
      ∀ i : Fin levels,
        bandWidth par levels h (i.val+1) / bandWidth par levels h i.val ≤
          historyPurchaseRatio tensor degree N count rate joint response mass initial floor hc ∧
        bandWidth par levels h (i.val+1) ≤ bandWidth par levels h i.val := by
  obtain ⟨limit,paid⟩ := history_purchase_entry tensor degree N count rate joint response mass
    initial floor hc hr hm hi (stepExponent par levels) (step_range par levelsPositive).1
  refine ⟨limit,?_⟩
  intro h hp within
  obtain ⟨unit,cap⟩ := paid h hp within
  refine ⟨unit,?_⟩
  intro i
  have positive : 0 < bandWidth par levels h i.val :=
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have same := (band_step par levelsPositive hp unit i.val).2.2.2.2.2
  have ratio : bandWidth par levels h (i.val+1) / bandWidth par levels h i.val ≤
      historyPurchaseRatio tensor degree N count rate joint response mass initial floor hc := by
    apply (div_le_iff₀ positive).mpr
    rw [same,mul_comm _ (bandWidth par levels h i.val)]
    exact mul_le_mul_of_nonneg_left cap positive.le
  exact ⟨ratio,(div_le_one positive).mp (ratio.trans
    (history_purchase_ratio tensor degree N count rate joint response mass initial floor hc hr hm hi).2)⟩

#print axioms history_purchase_band_entry

/-- The grades and scalar prices may differ by layer. All of them are
fixed before the state, and the common entry pays the actual numerical
recursion of every layer at once. No physical centre count is used. -/
theorem history_purchase_grid_entry {stage levels : ℕ}
    (par : PhysicalFeedbackParameters n stage) (levelsPositive : 0 < levels)
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (degree order count : Fin levels → ℕ)
    (rate joint response mass initial floor : Fin levels → ℝ)
    (hc : ∀ i, 0 < rate i) (hr : ∀ i, 0 ≤ response i)
    (hm : ∀ i, 0 ≤ mass i) (hi : ∀ i, 0 ≤ initial i) :
    let price := fun i => historyPurchaseFee tensor (degree i) (order i) (count i)
      (rate i) (joint i) (response i) (mass i) (initial i) (floor i) (hc i)
    let ratio := fun i => historyPurchaseRatio tensor (degree i) (order i) (count i)
      (rate i) (joint i) (response i) (mass i) (initial i) (floor i) (hc i)
    ∃ limit : Pos, ∀ h : ℝ, 0 < h → h ≤ (limit:ℝ) → h ≤ 1 ∧
      ∀ i : Fin levels,
        bandWidth par levels h (i.val+1) / bandWidth par levels h i.val ≤ ratio i ∧
        bandWidth par levels h (i.val+1) ≤ bandWidth par levels h i.val ∧
        (bandWidth par levels h (i.val+1) / bandWidth par levels h i.val) *
          (∑ j : Fin (degree i), response i * price i (j.val+1)) ≤ 1/2 := by
  intro price ratio
  have positive (i : Fin levels) : 0 < ratio i :=
    (history_purchase_ratio tensor (degree i) (order i) (count i) (rate i) (joint i)
      (response i) (mass i) (initial i) (floor i) (hc i) (hr i) (hm i) (hi i)).1
  obtain ⟨limit,paid⟩ := common_history_band_entry par levelsPositive ratio positive
  refine ⟨limit,?_⟩
  intro h hp within
  obtain ⟨unit,each⟩ := paid h hp within
  refine ⟨unit,?_⟩
  intro i
  have nn (j : Fin (degree i)) : 0 ≤ response i * price i (j.val+1) :=
    mul_nonneg (hr i) (history_purchase_fee_nonneg tensor (degree i) (order i) (count i)
      (rate i) (joint i) (response i) (mass i) (initial i) (floor i) (hc i) (hm i) (hi i) _)
  have bill := (history_reserve_ratio (fun j : Fin (degree i) => response i * price i (j.val+1)) nn).2
    _ (each i).1 (each i).2
  have width : 0 < bandWidth par levels h i.val :=
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  exact ⟨(each i).2,(div_le_one width).mp bill.1,bill.2⟩

#print axioms history_purchase_grid_entry

private theorem purchase_restrict_jet {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {p m : ℕ} {v : Pos} {W : Set X} {f : X → Y} {R : ℝ}
    (h : ForcingJet m v W W f R) (le : p ≤ m) : ForcingJet p v W W f R :=
  ⟨h.smooth,h.smooth.of_le (by simp),h.budget.2.1,fun k hk => h.budget.2.2 k (hk.trans le)⟩

variable {k : ℕ} {«ι» M I P : Type*} [Fintype «ι»] [Fintype I]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
  {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
  {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}
local notation "O" => «D».domain
local notation "Z" => P × (ℝ × X)

/-- Construct the paid representatives, then prove positivity for all
admissible later widths. The original triangular history and native
readings are retained in the conclusion, so sampling consumes the
constructed objects rather than requesting another priced history. -/
theorem purchased_local_history (G : SpatialGaussianFamily A I)
    (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
    (T : SymmetricTensorSection (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M))
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (stress : «D».stress = tensor)
    (degree N count : ℕ) (v : Pos) (small : (v:ℝ) ≤ 1) (size : Fintype.card I ≤ count)
    (rate joint R mass initial floor : ℝ) (hc : 0 < rate) (hr : 0 ≤ R)
    (hm : 0 ≤ mass) (hi : 0 ≤ initial) (hf : 0 < floor)
    (compact : IsCompact (closure O)) (collar : closure O ⊆ (site.chart i).target)
    (regular : ContDiffOn ℝ ∞ (chartTensorField (site.chart i) T.val) (site.chart i).target)
    (target : ForcingJet (N+degree) v O O (chartTensorField (site.chart i) T.val) initial)
    (unit : ∀ a, G.Coefficients a unitIntensity)
    (thick : ∀ a, closure O ⊆ interior (unit a).compactCenters)
    (density : I → ℝ) (fixed : ∀ a, (unit a).density = fun _ => density a)
    (cost : ∀ a, |density a| ≤ mass) (law : G.law₀.real univ ≤ mass)
    (transport : ∀ a, G.transport a = ContinuousLinearEquiv.refl ℝ _)
    (geo : ∀ a, G.SelectedLabelGeometry a)
    (offset : ∀ a, ForcingJet (N+degree) v O O (geo a).offset R)
    (response : ∀ a, ForcingJet (N+degree) v O O (geo a).response R)
    (l : ∀ a, Fin (G.menu a).size) (single : ∀ a, (G.menu a).size = 1)
    (cut : ∀ a, (G.menu a).cutoff = physicalGroundCutoff n)
    (coords : ∀ a, (G.menu a).coordinate = (groundParameterMenu n rate joint hc).coordinate)
    (grade : ∀ a, (G.menu a).grade = fun _ => 0)
    (powers : ∀ a, (G.menu a).multi = fun _ _ => 0)
    (germ : ∀ a, ∀ θ : Kθ, ∀ x ∈ O, ∀ᶠ p in 𝓝 (θ.val,((0:ℝ),x)),
      ((unit a).raw p).width = p.2.1 ∧ ((unit a).raw p).weight = 1)
    (shape : ∀ a, WeightedJetBound (N+degree) v {p : Z | p.1 ∈ Kθ ∧ p.2.2 ∈ O}
      (flightRawShape (l a) (unit a).raw) joint)
    (damping : ∀ a, ∀ θ : Kθ, ∀ x ∈ O, ∀ y : X,
      rate*‖y‖^2 ≤ ((unit a).raw (θ.val,(0,x))).damping y y)
    (plateau : ∀ (z : O) b, (A z).mask b ≠ 0 → (A z).guard b = 1)
    (guard : ∀ (z : O) b, ((A z).guard b)^2 ≤ 1)
    (weight : ∀ (z : O) b j, ((A z).menu b).positiveWeight j ∈ Icc floor (count:ℝ)) :
    let C := historyPurchaseBase tensor R initial floor
    let price := historyPurchaseFee tensor degree N count rate joint R mass initial floor hc
    let ratio := historyPurchaseRatio tensor degree N count rate joint R mass initial floor hc
    let source := historySourceRate tensor rate joint hc C R mass
    let B := fun p => source (N+degree-p) (price p)
    ∃ H : ℕ → X → Cov, ∃ reg : ∀ j, ContDiff ℝ ∞ (H j),
    ∃ same : ∀ j (z : O), H j z.val = (constructedMeanGrade A
      (fun y => «D».readGlobalMeanTensor T y.val) C (G.table pol).operator j).1 z,
      (∀ j ≤ N+degree, ForcingJet (N+degree-j) v O O ((v:ℝ)^j • H j) (price j)) ∧
      (∀ j ≤ degree, ForcingJet N v O O ((v:ℝ)^j • H j) (price j)) ∧
      (∀ j ≤ degree, G.NativeHistoryBound pol T C j N v
        (triangularHistoryPrice degree B (rate/2) 1 mass) ((rate/2)/2)) ∧
      ∀ d : Pos, (d:ℝ)/(v:ℝ) ≤ ratio →
        (∀ (z : O) b j, G.historyIntensity pol T C degree d z b j ∈
          Icc (0:ℝ) (C*(count:ℝ)+historyHeadPrice R (‖integerFeedbackStressRead tensor‖) initial+1/2)) ∧
        (∀ (z : O) b j, (A z).guard b = 1 → 1/2 ≤ G.historyIntensity pol T C degree d z b j) := by
  intro C price ratio source B
  obtain ⟨H,reg,same,all,jets,_tower,native⟩ :=
    G.paid_local_flight pol T C tensor stress degree N count v small size rate joint R mass initial hc
      compact collar regular target unit thick density fixed cost law transport geo offset response
      l single cut coords grade powers germ shape damping
  refine ⟨H,reg,same,all,jets,native,?_⟩
  intro d narrow
  have reader := fun a => purchase_restrict_jet (response a) (Nat.le_add_right N degree)
  have base := purchase_restrict_jet target (Nat.le_add_right N degree)
  let head := historyHeadPrice R (‖integerFeedbackStressRead tensor‖) initial
  let fee := fun j : Fin degree => R*price (j.val+1)
  have positive : 0 ≤ head := mul_nonneg hr (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) hi)
  have nn (j : Fin degree) : 0 ≤ fee j := mul_nonneg hr
    (history_purchase_fee_nonneg tensor degree N count rate joint R mass initial floor hc hm hi _)
  have headPaid (z : O) b j : |G.signedPart pol T C 0 z b j| ≤ head := by
    simpa only [head,historyHeadPrice,stress] using G.signed_head_response pol T geo reader base C z b j
  have tail := G.signed_tail_response pol T C geo reader
    (fun j : Fin (degree+1) => H j.val) (fun j z => same j.val z)
    (fun j => price j.val) (fun j => jets j.val (by omega))
  have both (z : O) b j := G.prepaid_history_intensity pol T degree v d head floor count
    positive hf (Nat.cast_nonneg count) fee nn narrow z b j (plateau z b) (guard z b)
      (weight z b j) (headPaid z b j) (tail z b j)
  exact ⟨fun z b j => (both z b j).1,fun z b j => (both z b j).2⟩

#print axioms purchased_local_history
end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
