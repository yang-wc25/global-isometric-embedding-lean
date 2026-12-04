module

public import CriticalEmbedding.Coefficients.Continuation.JointCoordinateElection
public import CriticalEmbedding.Coefficients.Continuation.DependentCommonElection

/-! A fixed old parameter can be used with a countable library whose
supplementary coordinate dimension is determined only by the chosen entry. -/

@[expose] public section

namespace CriticalEmbedding.Coefficients.Continuation

open Set MeasureTheory

/-- Convert actual null exceptional sets in the separately concatenated
Euclidean spaces into conull sections for one common old coordinate space.
Only failures for a fitting layout must be covered, with no measurability
assumption on the predicate that tests whether a layout fits. -/
theorem aeDependentJointCoordinateSections {r : ℕ} {K : Type*} [Countable K] (d : K → ℕ)
    (fits : K → (Fin r → ℝ) → Prop)
    (good : ∀ k, (Fin r → ℝ) → (Fin (d k) → ℝ) → Prop)
    (bad : ∀ k, Set (Fin (r + d k) → ℝ)) (hbad : ∀ k, volume (bad k) = 0)
    (hcover : ∀ k x y, fits k x → ¬good k x y → jointParameterCoordinates r (d k) (x,y) ∈ bad k) :
    ∀ᵐ x ∂(volume : Measure (Fin r → ℝ)), ∀ k, ∀ᵐ y ∂(volume : Measure (Fin (d k) → ℝ)),
      fits k x → good k x y := by
  apply aeDependentMenuSections (good := fun k x y => fits k x → good k x y)
  intro k
  have h := measurePreserving_jointParameterCoordinates r (d k)
  have havoid := h.quasiMeasurePreserving.ae (measure_eq_zero_iff_ae_notMem.mp (hbad k))
  filter_upwards [havoid] with z hz hfit
  by_contra hfail
  exact hz (hcover k z.1 z.2 hfit hfail)

/-- All old tests and all layout-dependent conull sections use the same old
tuple. Each fitting entry then permits selection in its own later feasible
region of strictly positive measure. -/
theorem dependentJointCoordinateElection {r : ℕ} {K I : Type*} [Countable K] [Countable I]
    (d : K → ℕ) (rawRegion : Set (Fin r → ℝ)) (hregion : 0 < volume rawRegion)
    (rawGood : I → (Fin r → ℝ) → Prop) (hraw : ∀ i, ∀ᵐ x ∂volume, rawGood i x)
    (fits : K → (Fin r → ℝ) → Prop)
    (good : ∀ k, (Fin r → ℝ) → (Fin (d k) → ℝ) → Prop)
    (bad : ∀ k, Set (Fin (r + d k) → ℝ)) (hbad : ∀ k, volume (bad k) = 0)
    (hcover : ∀ k x y, fits k x → ¬good k x y → jointParameterCoordinates r (d k) (x,y) ∈ bad k) :
    ∃ x ∈ rawRegion, (∀ i, rawGood i x) ∧
      (∀ k, ∀ᵐ y ∂(volume : Measure (Fin (d k) → ℝ)), fits k x → good k x y) ∧
      ∀ k, fits k x → ∀ V : Set (Fin (d k) → ℝ), 0 < volume V → ∃ y ∈ V, good k x y := by
  have sections := aeDependentJointCoordinateSections d fits good bad hbad hcover
  have old : ∀ᵐ x ∂(volume : Measure (Fin r → ℝ)), ∀ i, rawGood i x := ae_all_iff.mpr hraw
  obtain ⟨x, hx, hgood, hsections⟩ :=
    ((frequently_ae_mem_iff.mpr hregion.ne').and_eventually (old.and sections)).exists
  refine ⟨x, hx, hgood, hsections, ?_⟩
  intro k hk V hV
  exact ((frequently_ae_mem_iff.mpr hV.ne').and_eventually
    ((hsections k).mono (fun _ h => h hk))).exists

#print axioms aeDependentJointCoordinateSections
#print axioms dependentJointCoordinateElection

end CriticalEmbedding.Coefficients.Continuation
