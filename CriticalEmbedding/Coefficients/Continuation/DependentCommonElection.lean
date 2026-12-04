module

public import CriticalEmbedding.Coefficients.Continuation.CommonElection

/-! The common-old-parameter order of quantifiers for a countable menu with
entry-dependent supplementary parameter spaces. This addresses the dimension
issue in applying Fubini after a variable-length layout library, manuscript
1232–1248; it does not identify different supplementary spaces with one another. -/

@[expose] public section

namespace CriticalEmbedding.Coefficients.Continuation

open MeasureTheory Set

/-- Take each entry's product section, then intersect in the common old space.
The supplementary spaces and measures may depend on the menu entry. -/
theorem aeDependentMenuSections {R K : Type*} [MeasurableSpace R] [Countable K]
    {D : K → Type*} [∀ k, MeasurableSpace (D k)]
    {μ : Measure R} {ν : ∀ k, Measure (D k)} [∀ k, SFinite (ν k)]
    (good : ∀ k, R → D k → Prop)
    (hjoint : ∀ k, ∀ᵐ z ∂μ.prod (ν k), good k z.1 z.2) :
    ∀ᵐ r ∂μ, ∀ k, ∀ᵐ d ∂ν k, good k r d := by
  apply ae_all_iff.mpr
  intro k
  exact Measure.ae_ae_of_ae_prod (p := fun z => good k z.1 z.2) (hjoint k)

/-- One old tuple is chosen before the fitting menu entry, before that entry's
supplementary feasible set, and before its supplementary parameters. Entry
dependent dimensions require no choice of a new old tuple. -/
theorem existsCommonOldForDependentMenus {R K I : Type*}
    [MeasurableSpace R] [Countable K] [Countable I]
    {D : K → Type*} [∀ k, MeasurableSpace (D k)]
    {μ : Measure R} {ν : ∀ k, Measure (D k)} [∀ k, SFinite (ν k)]
    (U : Set R) (hU : 0 < μ U)
    (rawGood : I → R → Prop) (hraw : ∀ i, ∀ᵐ r ∂μ, rawGood i r)
    (fits : K → R → Prop) (good : ∀ k, R → D k → Prop)
    (hjoint : ∀ k, ∀ᵐ z ∂μ.prod (ν k), fits k z.1 → good k z.1 z.2) :
    ∃ r ∈ U, (∀ i, rawGood i r) ∧
      (∀ k, ∀ᵐ d ∂ν k, fits k r → good k r d) ∧
      ∀ k, fits k r → ∀ V : Set (D k), 0 < ν k V → ∃ d ∈ V, good k r d := by
  have hrawAll : ∀ᵐ r ∂μ, ∀ i, rawGood i r := ae_all_iff.mpr hraw
  have hsections := aeDependentMenuSections (fun k r d => fits k r → good k r d) hjoint
  obtain ⟨r, hrU, hrRaw, hrSection⟩ :=
    ((frequently_ae_mem_iff.mpr hU.ne').and_eventually (hrawAll.and hsections)).exists
  refine ⟨r, hrU, hrRaw, hrSection, ?_⟩
  intro k hk V hV
  have hgood : ∀ᵐ d ∂ν k, good k r d := (hrSection k).mono fun _ h => h hk
  exact ((frequently_ae_mem_iff.mpr hV.ne').and_eventually hgood).exists

#print axioms aeDependentMenuSections
#print axioms existsCommonOldForDependentMenus

end CriticalEmbedding.Coefficients.Continuation
