import CriticalEmbedding.Feedback.SpatialBookPrefix

/-!
# Select an obstruction after paying the initial mean

The executing book has a unit reserve for its actual zeroth second
component. Only stage zero restricts an offer. The failure test may
still read the whole book, including all later entries. A safe prefix
and its first unavoidable stage are selected before the offer at that
stage, so this reserve does not require a later change of installation.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open CriticalEmbedding.Convergence
open scoped NNReal

/-- The actual second component at the first stage has its unit fee. -/
def SpatialGridPriceBook.InitialMeanPaid (plan : SpatialGridPriceBook) : Prop :=
  1 ≤ ((plan.seed 0).meanError 0 : ℝ)

private def initialMeanWitness : SpatialGridPriceBook :=
  let rate := ForcingSeedRate.fixed 1
  let unit : {t : ℝ // 0 < t} := ⟨1, zero_lt_one⟩
  ⟨fun _ => 1, fun _ => 1, fun _ _ => ⟨1,1,1,1,1,1,1,unit,1⟩,
    fun _ _ => ⟨1,1,1⟩, fun _ => ⟨fun _ => rate,rate,rate,fun _ => rate,
      fun _ => 1,fun _ => unit,fun _ => 1,fun _ => 1⟩⟩

private theorem initialMeanWitness_paid : initialMeanWitness.InitialMeanPaid := by
  change (1 : ℝ) ≤ 1
  exact le_rfl

/-- This is a local condition on the zero-th quoted slot. -/
def SpatialGridPriceBook.InitialMeanTariff (r : ℕ) (plan : SpatialGridPriceBook) : Prop :=
  r = 0 → plan.InitialMeanPaid

theorem SpatialGridPriceBook.initialMeanTariff_local :
    SpatialGridPriceBook.LocalTariff SpatialGridPriceBook.InitialMeanTariff := by
  intro r a b same allowed zero
  subst r
  have paid : a.InitialMeanPaid := allowed rfl
  change 1 ≤ ((b.seed 0).meanError 0 : ℝ)
  rw [← same.2.2.2.2]
  exact paid

/-- The diagonal argument needs failure only for books that already
fund the first component. A later offer is entirely unrestricted. -/
theorem funded_initial_safe_prefix (bad : SpatialGridPriceBook → ℕ → Prop)
    (every : ∀ plan : SpatialGridPriceBook, plan.InitialMeanPaid → ∃ r, bad plan r) :
    ∃ r : ℕ, ∃ past : SpatialGridPriceBook, past.InitialMeanPaid ∧
      (∀ i < r, ∀ plan : SpatialGridPriceBook, plan.InitialMeanPaid →
        (∀ k ≤ i, plan.AgreesAt past k) → ¬ bad plan i) ∧
      ∀ offer : SpatialGridPriceBook, (r = 0 → offer.InitialMeanPaid) →
        ∃ plan : SpatialGridPriceBook, plan.InitialMeanPaid ∧
          (∀ k < r, plan.AgreesAt past k) ∧ plan.AgreesAt offer r ∧ bad plan r := by
  obtain ⟨r,past,admissible,safe,quotes⟩ := funded_first_blocked_prefix
    SpatialGridPriceBook.InitialMeanTariff SpatialGridPriceBook.initialMeanTariff_local
    (fun _ => ⟨initialMeanWitness,fun _ => initialMeanWitness_paid⟩)
    bad (fun plan allowed => every plan (allowed 0 rfl))
  refine ⟨r,past,admissible 0 rfl,?_,?_⟩
  · intro i before plan paid through
    exact safe i before plan (fun _ _ => paid) through
  · intro offer paid
    obtain ⟨plan,allowed,prior,same,hit⟩ := quotes offer paid
    exact ⟨plan,allowed 0 rfl,prior,same,hit⟩

/-- The quoted zeroth fee and every earlier entry belong to the same
executing book; no positivity requirement is imposed at later slots. -/
theorem funded_initial_blocked_prefix (bad : SpatialGridPriceBook → ℕ → Prop)
    (every : ∀ plan : SpatialGridPriceBook, plan.InitialMeanPaid → ∃ r, bad plan r) :
    ∃ r : ℕ, ∃ past : SpatialGridPriceBook, past.InitialMeanPaid ∧
      ∀ offer : SpatialGridPriceBook, (r = 0 → offer.InitialMeanPaid) →
        ∃ plan : SpatialGridPriceBook, plan.InitialMeanPaid ∧
          (∀ k < r, plan.AgreesAt past k) ∧ plan.AgreesAt offer r ∧ bad plan r := by
  obtain ⟨r,past,paid,_,quotes⟩ := funded_initial_safe_prefix bad every
  exact ⟨r,past,paid,quotes⟩

#print axioms SpatialGridPriceBook.initialMeanTariff_local
#print axioms funded_initial_safe_prefix
#print axioms funded_initial_blocked_prefix

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
