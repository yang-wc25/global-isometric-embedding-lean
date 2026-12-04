module

public import Mathlib.MeasureTheory.Measure.Prod

/-!
# A common choice of parameters

For the countable layout library in manuscript lines 1232–1248, take sections of
the joint null incidences before choosing a layout. The numerical class in the
last theorem is supplied by the preceding numerical election.
-/

@[expose] public section

namespace CriticalEmbedding.Coefficients.Continuation

open MeasureTheory Set

/-- Select one point in a positive-measure set satisfying an entire countable family. -/
theorem existsCommonInPositive {X I : Type*} [MeasurableSpace X] [Countable I]
    {μ : Measure X} (U : Set X) (hU : 0 < μ U) (good : I → X → Prop)
    (hg : ∀ i, ∀ᵐ x ∂μ, good i x) :
    ∃ x ∈ U, ∀ i, good i x := by
  have hgood : ∀ᵐ x ∂μ, ∀ i, good i x := ae_all_iff.mpr hg
  exact ((frequently_ae_mem_iff.mpr hU.ne').and_eventually hgood).exists

/-- In particular one point avoids every null bad set, including in a prescribed region. -/
theorem existsAvoidingCountableNull {X I : Type*} [MeasurableSpace X] [Countable I]
    {μ : Measure X} (U : Set X) (hU : 0 < μ U) (bad : I → Set X)
    (hbad : ∀ i, μ (bad i) = 0) :
    ∃ x ∈ U, ∀ i, x ∉ bad i :=
  existsCommonInPositive U hU (fun i x => x ∉ bad i)
    (fun i => measure_eq_zero_iff_ae_notMem.mp (hbad i))

/-- An almost-everywhere set of raw parameters has one common conull detector
section for all countably many tests. Only the second measure needs s-finiteness. -/
theorem aeCommonDetectorSections {R D I : Type*} [MeasurableSpace R] [MeasurableSpace D]
    {μ : Measure R} {ν : Measure D} [SFinite ν] [Countable I]
    (good : I → R → D → Prop)
    (h : ∀ i, ∀ᵐ z ∂μ.prod ν, good i z.1 z.2) :
    ∀ᵐ r ∂μ, ∀ᵐ d ∂ν, ∀ i, good i r d :=
  Measure.ae_ae_of_ae_prod (p := fun z => ∀ i, good i z.1 z.2) (ae_all_iff.mpr h)

/-- When the numerical parameters themselves carry a measure, twice taking
sections gives nested conull numerical, raw and detector choices. -/
theorem aeNumericalRawDetectorSections {N R D I : Type*}
    [MeasurableSpace N] [MeasurableSpace R] [MeasurableSpace D]
    {σ : Measure N} {μ : Measure R} {ν : Measure D} [SFinite μ] [SFinite ν] [Countable I]
    (good : I → N → R → D → Prop)
    (h : ∀ i, ∀ᵐ z ∂σ.prod (μ.prod ν), good i z.1 z.2.1 z.2.2) :
    ∀ᵐ n ∂σ, ∀ᵐ r ∂μ, ∀ᵐ d ∂ν, ∀ i, good i n r d := by
  have hnr : ∀ᵐ n ∂σ, ∀ᵐ z ∂μ.prod ν, ∀ i, good i n z.1 z.2 :=
    aeCommonDetectorSections (fun i n (z : R × D) => good i n z.1 z.2) h
  exact hnr.mono fun n hn =>
    Measure.ae_ae_of_ae_prod (p := fun z => ∀ i, good i n z.1 z.2) hn

/-- For a fixed numerical choice, elect a single raw tuple. Its detector
section is conull and meets every later positive-measure feasible set. -/
theorem existsRawWithCommonDetectorSections {R D I J : Type*}
    [MeasurableSpace R] [MeasurableSpace D] {μ : Measure R} {ν : Measure D}
    [SFinite ν] [Countable I] [Countable J]
    (U : Set R) (hU : 0 < μ U)
    (rawGood : I → R → Prop) (hraw : ∀ i, ∀ᵐ r ∂μ, rawGood i r)
    (good : J → R → D → Prop) (hjoint : ∀ j, ∀ᵐ z ∂μ.prod ν, good j z.1 z.2) :
    ∃ r ∈ U, (∀ i, rawGood i r) ∧ (∀ᵐ d ∂ν, ∀ j, good j r d) ∧
      ∀ V : Set D, 0 < ν V → ∃ d ∈ V, ∀ j, good j r d := by
  have hrawAll : ∀ᵐ r ∂μ, ∀ i, rawGood i r := ae_all_iff.mpr hraw
  have hsecs := aeCommonDetectorSections good hjoint
  obtain ⟨r, hrU, hrg, hrs⟩ :=
    ((frequently_ae_mem_iff.mpr hU.ne').and_eventually (hrawAll.and hsecs)).exists
  refine ⟨r, hrU, hrg, hrs, ?_⟩
  intro V hV
  exact ((frequently_ae_mem_iff.mpr hV.ne').and_eventually hrs).exists

/-- Every elected numerical tuple supports the same order of choices. A layout
may be selected after observing the raw fields. The detector works for every
fitting layout; its feasible set can depend on the raw tuple and selected layout. -/
theorem commonElectionAtNumerical {N R D I J : Type*}
    [MeasurableSpace R] [MeasurableSpace D] {μ : Measure R} {ν : Measure D}
    [SFinite ν] [Countable I] [Countable J]
    (numerical : Set N) (rawRegion : N → Set R)
    (rawGood : N → I → R → Prop) (fits : N → J → R → Prop)
    (detectorGood : N → J → R → D → Prop)
    (hregion : ∀ n ∈ numerical, 0 < μ (rawRegion n))
    (hraw : ∀ n ∈ numerical, ∀ i, ∀ᵐ r ∂μ, rawGood n i r)
    (hjoint : ∀ n ∈ numerical, ∀ j, ∀ᵐ z ∂μ.prod ν,
      fits n j z.1 → detectorGood n j z.1 z.2) :
    ∀ n ∈ numerical, ∃ r ∈ rawRegion n, (∀ i, rawGood n i r) ∧
      (∀ᵐ d ∂ν, ∀ j, fits n j r → detectorGood n j r d) ∧
      ∀ V : Set D, 0 < ν V →
        ∃ d ∈ V, ∀ j, fits n j r → detectorGood n j r d := by
  intro n hn
  exact existsRawWithCommonDetectorSections (rawRegion n) (hregion n hn)
    (rawGood n) (hraw n hn) (fun j r d => fits n j r → detectorGood n j r d)
    (hjoint n hn)

#print axioms existsCommonInPositive
#print axioms existsAvoidingCountableNull
#print axioms aeCommonDetectorSections
#print axioms aeNumericalRawDetectorSections
#print axioms existsRawWithCommonDetectorSections
#print axioms commonElectionAtNumerical

end CriticalEmbedding.Coefficients.Continuation
