import CriticalEmbedding.Feedback.HistoryQuarticTests
import CriticalEmbedding.Feedback.HistoryLayerCluster

/-! # A single draw in the original moment cells for the whole history

The dependency neighbourhood is counted before evaluating the
history.  All later occupied labels use the retained coordinates of
this draw.  A zero-intensity deletion can only remove tests.
-/

noncomputable section
open Set Function MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical NNReal ENNReal
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Convergence Endpoint Installation
open CriticalEmbedding.Feedback CriticalEmbedding.Feedback.PhysicalBand
open NativeStress CriticalEmbedding.Phase1 SignedPencils.P04
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false

private theorem history_cell_probability {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] (U : Set Y) (meas : MeasurableSet U)
    (pos : 0 < μ U) :
    IsProbabilityMeasure (samplingProbability (μ.comap ((↑) : U → Y))) := by
  let fiber := μ.comap ((↑) : U → Y)
  have whole : fiber univ = μ U := by
    rw [show fiber univ = μ (Subtype.val '' (univ : Set U)) from
      comap_subtype_coe_apply meas μ univ]
    simp
  letI : IsFiniteMeasure fiber := ⟨by rw [whole]; exact measure_lt_top μ U⟩
  exact samplingProbability_univ fiber (whole.trans_ne pos.ne')

/-- No event probability is conditioned on a previously elected
angle. Separate copies of a repeated letter use one coordinate.
The one-site estimate comes from the original unnormalized law. -/
theorem history_layer_draw {n stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (c : ℝ) (dv levels roomCap sheets slots : ℕ) (span ordinary mixed reserve : ℝ≥0)
    (positive : 0 < reserve)
    (gap : 12*(n:ℝ)*(par.β+par.β+par.β) < min (par.η-par.β) (c*par.η-2*(dv:ℝ)*par.β)) :
    ∃ entry > 0, entry ≤ 1 ∧ ∀ h : ℝ, 0 < h → h ≤ entry →
    let halo := (span:ℝ)*h^(blockExponent stage/2-par.β)
    let cap := ⌈∑ i : Fin levels, ((roomCap*sheets*slots:ℕ):ℝ)*
      (2*(halo/historyLayerSpacing par h i)+5)^n⌉₊
    let ord := h^par.η
    let tol := h^par.detLoss
    0 ≤ halo ∧ halo ≤ 33*h^(blockExponent stage/2-blockExponent stage/640)/128 ∧
    ∀ {Key I S : Type*} [Fintype Key] [DecidableEq Key] [Fintype I] [DecidableEq I]
      [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
      (Θ : Key → Type*) [∀ a, MeasurableSpace (Θ a)] (μ : ∀ a, Measure (Θ a))
      [∀ a, IsFiniteMeasure (μ a)] (U : ∀ a, Set (Θ a)),
      (∀ a, MeasurableSet (U a) ∧ (reserve:ℝ) ≤ (μ a).real (U a)) →
      ∀ zone : Key → Finset Key, (∀ a, (zone a).card ≤ cap) →
      ∀ (tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
        (basis : QuarticStratumTest Key → I → StrongDual ℝ (CriticalEmbedding.E n))
        (rows : QuarticStratumTest Key → I → S) (ratio : ∀ a, Θ a → ℝ)
        (freq : ∀ e : QuarticStratumTest Key, ∀ a, Θ a → StrongDual ℝ (CriticalEmbedding.E n))
        (wave : Key → ℝ) (fast : QuarticStratumTest Key → ℝ),
      (∀ e a, Measurable (freq e a)) →
      (∀ a, (μ a).real (spectralFailure (ratio a) ord) ≤ (ordinary:ℝ)*h^(par.η-par.β)) →
      (∀ (s : Fin 4 → Fin 3) (letters : Fin 4 → Key), (some s,letters) ∈ registeredClusterTests zone →
        let e : QuarticStratumTest Key := (some s,letters)
        let m := quarticOccurrenceWord s letters
        let coeff := fun i => (m i:ℝ)*(fast e/wave i)
        ∃ a ∈ m.support, ∃ b ∈ m.support, a ≠ b ∧ ∀ shift : StrongDual ℝ (CriticalEmbedding.E n),
          ((μ a).prod (μ b)).real {x : Θ a × Θ b |
            |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
              (shift+coeff a • freq e a x.1+coeff b • freq e b x.2)).det| ≤ tol} ≤
                (mixed:ℝ)*h^(c*par.η-2*(dv:ℝ)*par.β)) →
      ∃ draw : ∀ a, Θ a, (∀ a, draw a ∈ U a) ∧
        (∀ a, a ∈ zone a → draw a ∉ spectralFailure (ratio a) ord) ∧
        ∀ m : Key →₀ ℤ, 2 ≤ m.support.card → (∑ a ∈ m.support, |(m a:ℝ)|) ≤ 4 →
        (∀ a ∈ m.support, ∀ b ∈ m.support, b ∈ zone a) →
        ∃ s : Fin 4 → Fin 3, ∃ l : Fin 4 → Key,
          let e : QuarticStratumTest Key := (some s,l)
          e ∈ registeredClusterTests zone ∧ quarticOccurrenceWord s l = m ∧
          (∀ i, l i ∈ m.support) ∧
          tol < |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
            (∑ a ∈ m.support, ((m a:ℝ)*(fast e/wave a)) • freq e a (draw a))).det| := by
  obtain ⟨entry,pos,unit,paid⟩ :=
    history_layer_cluster par c dv levels roomCap sheets slots span ordinary mixed reserve gap
  refine ⟨entry,pos,unit,?_⟩
  intro h hp small halo cap ord tol
  obtain ⟨nn,short,_,numeric⟩ := paid h hp small
  refine ⟨nn,short,?_⟩
  intro Key I S fKey dKey fI dI normS spaceS finS Θ measurable μ finite U cell
    zone count tensor basis rows ratio freq wave fast readable single paired
  let law := fun a => samplingProbability ((μ a).comap ((↑) : U a → Θ a))
  have floor (a : Key) : (reserve:ℝ≥0∞) ≤ μ a (U a) := by
    have lower := ENNReal.ofReal_le_ofReal (cell a).2
    simpa only [ENNReal.ofReal_coe_nnreal,measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top (μ a) (U a))] using lower
  letI prob (a : Key) : IsProbabilityMeasure (law a) :=
    history_cell_probability (μ a) (U a) (cell a).1
      (lt_of_lt_of_le (show (0:ℝ≥0∞) < (reserve:ℝ≥0∞) by exact_mod_cast positive) (floor a))
  let tests := registeredClusterTests zone
  let bad := fun e : QuarticStratumTest Key =>
    (fun x : (i : Fin 4) → ↥(U (e.2 i)) => fun i => (x i).val) ⁻¹'
      registeredQuarticFailure Θ tensor basis rows ratio freq wave fast ord tol e
        (fun a => toMeasurable (μ a) (spectralFailure (ratio a) ord))
  have within : ∀ e ∈ tests, ∀ j k, e.2 k ∈ zone (e.2 j) :=
    fun e he j k => (Finset.mem_filter.mp he).2.1 j k
  let one : ℝ≥0 := ⟨(ordinary:ℝ)*h^(par.η-par.β),
    mul_nonneg ordinary.property (Real.rpow_nonneg hp.le _)⟩
  let two : ℝ≥0 := ⟨(mixed:ℝ)*h^(c*par.η-2*(dv:ℝ)*par.β),
    mul_nonneg mixed.property (Real.rpow_nonneg hp.le _)⟩
  have prices := registered_quartic_test_prices Θ μ U (fun a => (cell a).1) reserve positive
    floor tensor basis rows ratio freq wave fast ord tol zone readable one two single paired
  obtain ⟨raw,avoid⟩ := quartic_stratum_joint_avoidance (fun a => ↥(U a)) law tests zone within cap
    count bad (fun e _ => prices.1 e) _ prices.2 numeric
  let draw := fun a => (raw a).val
  refine ⟨draw,fun a => (raw a).property,?_,?_⟩
  · intro a self fail
    let e : QuarticStratumTest Key := (none,fun _ => a)
    have tested : e ∈ tests := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,fun _ _ => self,fun _ => rfl⟩
    exact avoid e tested (subset_toMeasurable (μ a) _ fail)
  · intro m multiple mass nearby
    obtain ⟨s,l,tested,eqn,kept⟩ := registeredClusterTests_complete zone m multiple mass nearby
    refine ⟨s,l,?_⟩
    intro e
    refine ⟨tested,eqn,kept,lt_of_not_ge ?_⟩
    intro fail
    apply avoid e tested
    apply (registeredQuarticFailure_word Θ tensor basis rows ratio freq wave fast ord tol s l draw).mpr
    exact ⟨by rw [eqn]; exact multiple,by rw [eqn]; exact fail⟩

#print axioms history_layer_draw

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
