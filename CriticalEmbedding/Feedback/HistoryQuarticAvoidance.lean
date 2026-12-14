import CriticalEmbedding.CompactParametrix.FiniteLocalLemmaIncidence
import Mathlib.Probability.Independence.Basic

/-! # One independent draw for all registered quartic events

The event uses the distinct raw labels of its original four slots.
Repeated occurrences therefore do not introduce extra independent samples.
The original local incidence bound pays for the entire event family.
-/

noncomputable section
open Set Function MeasureTheory
open scoped BigOperators Classical ENNReal NNReal
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

/-- All signs through quartic weight, including a repeated or a deleted leaf.
The `none` tag is the one-label ordinary test. -/
abbrev QuarticStratumTest (Key : Type*) := Option (Fin 4 → Fin 3) × (Fin 4 → Key)

private def quarticStratumLeaves {Key : Type*} (e : QuarticStratumTest Key) : Finset Key :=
  Finset.univ.image e.2

/-- The deterministic reference and the allowed cluster only restrict which tests
are needed. After fixing one leaf, every other leaf lies in its original local menu. -/
private theorem incident_quartic_stratum_tests {Key : Type*} [Fintype Key]
    (tests : Finset (QuarticStratumTest Key)) (zone : Key → Finset Key)
    (within : ∀ e ∈ tests, ∀ j k, e.2 k ∈ zone (e.2 j)) (a : Key) :
    (tests.filter (fun e => a ∈ quarticStratumLeaves e)).card ≤
      Fintype.card (Option (Fin 4 → Fin 3)) * (zone a).card ^ 4 := by
  classical
  let hits := tests.filter (fun e => a ∈ quarticStratumLeaves e)
  have localLeaf (e : ↥hits) (k : Fin 4) : e.val.2 k ∈ zone a := by
    have he := Finset.mem_filter.mp e.property
    obtain ⟨j, _, eqn⟩ := Finset.mem_image.mp he.2
    exact eqn ▸ within e.val he.1 j k
  let encode (e : ↥hits) : Option (Fin 4 → Fin 3) × (Fin 4 → ↥(zone a)) :=
    (e.val.1, fun k => ⟨e.val.2 k, localLeaf e k⟩)
  have inj : Function.Injective encode := by
    intro e f eqn
    apply Subtype.ext
    have first := congrArg
      (fun v : Option (Fin 4 → Fin 3) × (Fin 4 → ↥(zone a)) => v.1) eqn
    refine Prod.ext first ?_
    funext k
    exact congrArg (fun v : Option (Fin 4 → Fin 3) × (Fin 4 → ↥(zone a)) => (v.2 k).val) eqn
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective encode inj

/-- Joint avoidance on the independent raw strata. A test may read the same raw point
more than once. Only its distinct labels enter the dependency graph. -/
theorem quartic_stratum_joint_avoidance {Key : Type*} [Fintype Key]
    (Θ : Key → Type*) [∀ a, MeasurableSpace (Θ a)]
    (law : ∀ a, Measure (Θ a)) [∀ a, IsProbabilityMeasure (law a)]
    (tests : Finset (QuarticStratumTest Key)) (zone : Key → Finset Key)
    (within : ∀ e ∈ tests, ∀ j k, e.2 k ∈ zone (e.2 j))
    (m : ℕ) (localCount : ∀ a, (zone a).card ≤ m)
    (bad : (e : QuarticStratumTest Key) → Set ((j : Fin 4) → Θ (e.2 j)))
    (meas : ∀ e ∈ tests, MeasurableSet (bad e)) (p : ℝ)
    (marginal : ∀ e ∈ tests, (Measure.pi law).real
      {ω | (fun j => ω (e.2 j)) ∈ bad e} ≤ p)
    (small : Real.exp 1 * p *
      ((4 * (Fintype.card (Option (Fin 4 → Fin 3)) * m^4) : ℕ) + 1 : ℝ) < 1) :
    ∃ ω : (a : Key) → Θ a, ∀ e ∈ tests, (fun j => ω (e.2 j)) ∉ bad e := by
  classical
  let Ω := (a : Key) → Θ a
  let mu := Measure.pi law
  let source (a : Key) : MeasurableSpace Ω :=
    MeasurableSpace.comap (fun ω : Ω => ω a) inferInstance
  let leaves := @quarticStratumLeaves Key
  let hits (a : Key) := tests.filter (fun e => a ∈ leaves e)
  let A (e : QuarticStratumTest Key) : Set Ω := {ω | (fun j => ω (e.2 j)) ∈ bad e}
  have sourceMeas (a : Key) : source a ≤ (inferInstance : MeasurableSpace Ω) :=
    (measurable_iff_comap_le.mp (measurable_pi_apply a))
  have independent : ProbabilityTheory.iIndep source mu :=
    (ProbabilityTheory.iIndepFun_iff_iIndep _ _ _).mp
      (ProbabilityTheory.iIndepFun_pi (μ:=law) (X:=fun a => (id : Θ a → Θ a))
        (fun _ => measurable_id.aemeasurable))
  have readable (e : QuarticStratumTest Key) (he : e ∈ tests) :
      MeasurableSet[⨆ a ∈ (leaves e : Set Key), source a] (A e) := by
    let Z := ⨆ a ∈ (leaves e : Set Key), source a
    have single (a : Key) (ha : a ∈ leaves e) :
        @Measurable Ω (Θ a) Z inferInstance (fun ω => ω a) :=
      measurable_iff_comap_le.mpr (le_iSup₂_of_le a ha le_rfl)
    have tuple : @Measurable Ω ((j : Fin 4) → Θ (e.2 j)) Z inferInstance
        (fun ω j => ω (e.2 j)) :=
      measurable_pi_iff.mpr (fun j => single _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    exact tuple (meas e he)
  have bounded (e : QuarticStratumTest Key) : (leaves e).card ≤ 4 := by
    change (Finset.univ.image e.2).card ≤ 4
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (Finset.card_image_le (s := (Finset.univ : Finset (Fin 4))) (f := e.2))
  let c := Fintype.card (Option (Fin 4 → Fin 3)) * m^4
  have incidence (e : QuarticStratumTest Key) (he : e ∈ tests) (a : Key) (ha : a ∈ leaves e) :
      e ∈ hits a ∧ (hits a).card ≤ c + 1 := by
    refine ⟨Finset.mem_filter.mpr ⟨he,ha⟩,?_⟩
    exact (incident_quartic_stratum_tests tests zone within a).trans
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (localCount a) _)).trans (Nat.le_succ c))
  have mass := CompactParametrix.finite_local_lemma_avoidance_of_coordinate_incidence
    mu source sourceMeas independent tests A leaves hits 4 c p readable
    (fun e _ => bounded e) incidence marginal small
  have nz : mu (⋂ e ∈ tests, (A e)ᶜ) ≠ 0 := by
    intro zero
    rw [MeasureTheory.measureReal_def, zero, ENNReal.toReal_zero] at mass
    exact (not_le_of_gt (Real.exp_pos _)) mass
  obtain ⟨ω, good⟩ := nonempty_of_measure_ne_zero nz
  exact ⟨ω, fun e he => (Set.mem_iInter₂.mp good) e he⟩

#print axioms quartic_stratum_joint_avoidance

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
