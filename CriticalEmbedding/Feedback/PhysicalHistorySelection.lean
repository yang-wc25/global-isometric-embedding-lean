import CriticalEmbedding.Feedback.PhysicalHistoryReserve
import CriticalEmbedding.Feedback.PhysicalBandIntensity
import CriticalEmbedding.Feedback.PhysicalSelectedPrice

/-! Select the reserve from the purchased response and the original target.

The label bound and visibility margin determine a common positive floor
before any Gaussian family is evaluated. The higher grades belong to the
history formed with that very reserve. Their normalized derivatives pay
the width ratio; no new intensity, law, or label set is selected.
-/

noncomputable section
open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical NNReal
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation GaussianPrimary
open CriticalEmbedding.Feedback

def historyWeightFloor (column gap : ℝ) (count : ℕ) : ℝ :=
  Real.exp (-(column*(count:ℝ)/gap))

def historyHeadPrice (response read tensor : ℝ) : ℝ := response*(read*tensor)

def historyResponseTail {degree : ℕ} (response : ℝ) (fee : Fin (degree+1) → ℝ) :
    Fin degree → ℝ := fun j => response*fee j.succ

theorem history_weight_floor (column gap : ℝ) (count : ℕ) :
    0 < historyWeightFloor column gap count := Real.exp_pos _

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev selectedChartFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev selectedChartFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev selectedChartFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] selectedChartFormNorm selectedChartFormSeminorm selectedChartFormSpace

private abbrev selectedStressReaderNorm (V S : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] : Norm (ChartForm V →L[ℝ] StrongDual ℝ S) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := ChartForm V) (F := StrongDual ℝ S)

attribute [local instance 2400] selectedStressReaderNorm

variable {n k : ℕ} {«ι» M I P : Type*} {S : Type} [Fintype «ι»] [Fintype I]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}
variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
  {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}

namespace SpatialGaussianFamily
variable (G : SpatialGaussianFamily A I)

include G in
/-- An upper bound on the original finite label set suffices. The
floor does not use the eventually elected size or a chosen multiplier. -/
theorem prepaid_menu_weights (count : ℕ) {column gap : ℝ}
    (nc : 0 ≤ column) (pg : 0 < gap) (size : Fintype.card I ≤ count)
    (visible : ∀ (z : «D».domain) b, ∀ u : E ((A z).menu b).dim, ‖u‖ = 1 →
      ∃ j, gap ≤ inner ℝ (((A z).menu b).vector j) u)
    (bounded : ∀ (z : «D».domain) b j, ‖((A z).menu b).vector j‖ ≤ column) :
    ∀ (z : «D».domain) b j, ((A z).menu b).positiveWeight j ∈
      Icc (historyWeightFloor column gap count) (count:ℝ) := by
  have card : (Fintype.card I:ℝ) ≤ (count:ℝ) := Nat.cast_le.mpr size
  have smaller : column*(Fintype.card I:ℝ)/gap ≤ column*(count:ℝ)/gap :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left card nc) pg.le
  intro z b j
  have actual := G.menu_weight_bounds_of_unit z b pg (visible z b) j (bounded z b j)
  rw [← mul_div_assoc] at actual
  exact ⟨(Real.exp_le_exp.mpr (neg_le_neg smaller)).trans actual.1,actual.2.trans card⟩

/-- Both the head and every signed tail are evaluated on the same
history, whose reserve is the explicit function of prior scalar prices.
The conclusion is the nonnegative whole-space weight used by sampling. -/
theorem selected_history_weights_of_paid
    (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
    (T : SymmetricTensorSection (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M))
    (degree m count : ℕ) (w d : Pos) (floor response read tensor : ℝ)
    (pf : 0 < floor) (nu : 0 ≤ response)
    (nr : 0 ≤ read) (nt : 0 ≤ tensor)
    (geo : ∀ a, G.SelectedLabelGeometry a)
    (reader : ∀ a, ForcingJet m w «D».domain «D».domain (geo a).response response)
    (target : ForcingJet m w «D».domain «D».domain (chartTensorField (site.chart i) T.val) tensor)
    (stress : ‖integerFeedbackStressRead «D».stress‖ ≤ read)
    (plateau : ∀ (z : «D».domain) b, (A z).mask b ≠ 0 → (A z).guard b = 1)
    (guard : ∀ (z : «D».domain) b, ((A z).guard b)^2 ≤ 1)
    (weight : ∀ (z : «D».domain) b j, ((A z).menu b).positiveWeight j ∈
      Icc floor (count:ℝ)) :
    let head := historyHeadPrice response read tensor
    let reserve := historyReserveBase head floor
    ∀ (H : Fin (degree+1) → X → StrongDual ℝ S) (fee : Fin (degree+1) → ℝ),
      (∀ j (z : «D».domain), H j z.val =
        (constructedMeanGrade A (fun z => «D».readGlobalMeanTensor T z.val)
          reserve (G.table pol).operator j.val).1 z) →
      (∀ j, ForcingJet m w «D».domain «D».domain ((w:ℝ)^j.val • H j) (fee j)) →
      (d:ℝ)/(w:ℝ) ≤ historyReserveRatio (historyResponseTail response fee) →
      (∀ a x, x ∈ «D».domain → ∀ θ : Kθ,
        0 ≤ G.jacobian a x * ((G.menu a).mark θ ((d:ℝ),x)).weight) →
      (∀ (z : «D».domain) b l, G.historyIntensity pol T reserve degree d z b l ∈
        Icc (0:ℝ) (reserve*(count:ℝ)+head+1/2)) ∧
      (∀ a x θ, 0 ≤ G.historyWeight pol T reserve degree a d x θ) := by
  intro head reserve H fee same jets small gain
  have hh : 0 ≤ head := mul_nonneg nu (mul_nonneg nr nt)
  have base : ∀ (z : «D».domain) b l,
      |G.signedPart pol T reserve 0 z b l| ≤ head := by
    intro z b l
    exact (G.signed_head_response pol T geo reader target reserve z b l).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right stress nt) nu)
  have tail := G.signed_tail_response pol T reserve geo reader H same fee jets
  have positive (j : Fin degree) : 0 ≤ historyResponseTail response fee j :=
    mul_nonneg nu (jets j.succ).budget.2.1
  exact G.prepaid_history_weights pol T degree w d head floor count hh
    pf (Nat.cast_nonneg count)
    (historyResponseTail response fee) positive small plateau guard
    weight base tail gain

/-- A quantitative visibility margin is one producer of the paid weights. -/
theorem selected_history_weights
    (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
    (T : SymmetricTensorSection (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M))
    (degree m count : ℕ) (w d : Pos) (column gap response read tensor : ℝ)
    (nc : 0 ≤ column) (pg : 0 < gap) (nu : 0 ≤ response)
    (nr : 0 ≤ read) (nt : 0 ≤ tensor)
    (size : Fintype.card I ≤ count)
    (geo : ∀ a, G.SelectedLabelGeometry a)
    (reader : ∀ a, ForcingJet m w «D».domain «D».domain (geo a).response response)
    (target : ForcingJet m w «D».domain «D».domain (chartTensorField (site.chart i) T.val) tensor)
    (stress : ‖integerFeedbackStressRead «D».stress‖ ≤ read)
    (visible : ∀ (z : «D».domain) b, ∀ u : E ((A z).menu b).dim, ‖u‖ = 1 →
      ∃ j, gap ≤ inner ℝ (((A z).menu b).vector j) u)
    (bounded : ∀ (z : «D».domain) b j, ‖((A z).menu b).vector j‖ ≤ column)
    (plateau : ∀ (z : «D».domain) b, (A z).mask b ≠ 0 → (A z).guard b = 1)
    (guard : ∀ (z : «D».domain) b, ((A z).guard b)^2 ≤ 1) :
    let head := historyHeadPrice response read tensor
    let floor := historyWeightFloor column gap count
    let reserve := historyReserveBase head floor
    ∀ (H : Fin (degree+1) → X → StrongDual ℝ S) (fee : Fin (degree+1) → ℝ),
      (∀ j (z : «D».domain), H j z.val =
        (constructedMeanGrade A (fun z => «D».readGlobalMeanTensor T z.val)
          reserve (G.table pol).operator j.val).1 z) →
      (∀ j, ForcingJet m w «D».domain «D».domain ((w:ℝ)^j.val • H j) (fee j)) →
      (d:ℝ)/(w:ℝ) ≤ historyReserveRatio (historyResponseTail response fee) →
      (∀ a x, x ∈ «D».domain → ∀ θ : Kθ,
        0 ≤ G.jacobian a x * ((G.menu a).mark θ ((d:ℝ),x)).weight) →
      (∀ (z : «D».domain) b l, G.historyIntensity pol T reserve degree d z b l ∈
        Icc (0:ℝ) (reserve*(count:ℝ)+head+1/2)) ∧
      (∀ a x θ, 0 ≤ G.historyWeight pol T reserve degree a d x θ) := by
  exact G.selected_history_weights_of_paid pol T degree m count w d
    (historyWeightFloor column gap count) response read tensor
    (history_weight_floor column gap count) nu nr nt geo reader target stress plateau guard
    (G.prepaid_menu_weights count nc pg size visible bounded)

#print axioms prepaid_menu_weights
#print axioms selected_history_weights_of_paid
#print axioms selected_history_weights
end SpatialGaussianFamily
#print axioms history_weight_floor
end CriticalEmbedding.Endpoint
