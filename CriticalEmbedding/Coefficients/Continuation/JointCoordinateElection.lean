module

public import CriticalEmbedding.Coefficients.Continuation.CommonElection
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

/-! Convert a null set in the joint Euclidean coordinates used by the
incidence calculation into sections in the actual raw and detector blocks. -/

@[expose] public section

namespace CriticalEmbedding.Coefficients.Continuation

open Set MeasureTheory

/-- Concatenate the actual raw coordinates and detector coordinates in their
ordinary finite-index order. -/
noncomputable def jointParameterCoordinates (r d : ℕ) :
    ((Fin r → ℝ) × (Fin d → ℝ)) ≃ᵐ (Fin (r + d) → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin r ⊕ Fin d => ℝ)).symm.trans
    (MeasurableEquiv.arrowCongr' finSumFinEquiv (MeasurableEquiv.refl ℝ))

theorem jointParameterCoordinates_apply {r d : ℕ} (x : Fin r → ℝ) (y : Fin d → ℝ)
    (k : Fin r ⊕ Fin d) :
    jointParameterCoordinates r d (x, y) (finSumFinEquiv k) = Sum.elim x y k := by
  change Sum.rec (motive := fun _ : Fin r ⊕ Fin d => ℝ) x y (finSumFinEquiv.symm (finSumFinEquiv k)) = Sum.elim x y k
  rw [Equiv.symm_apply_apply]
  cases k <;> rfl

/-- The coordinate identification preserves product Lebesgue measure,
including when either parameter block is zero-dimensional. -/
theorem measurePreserving_jointParameterCoordinates (r d : ℕ) :
    MeasurePreserving (jointParameterCoordinates r d)
      ((volume : Measure (Fin r → ℝ)).prod (volume : Measure (Fin d → ℝ)))
      (volume : Measure (Fin (r+d) → ℝ)) := by
  have hsplit := volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin r ⊕ Fin d => ℝ)
  have hren := volume_preserving_arrowCongr'
    (finSumFinEquiv : Fin r ⊕ Fin d ≃ Fin (r + d)) (MeasurableEquiv.refl ℝ)
    (MeasurePreserving.id (volume : Measure ℝ))
  exact hren.comp hsplit

/-- An actual outer-null exceptional set in concatenated coordinates for each
candidate supplies a single raw tuple satisfying its old tests, and one common
conull detector slice across all candidates. Nonempty open detector regions
may be prescribed after that raw tuple is chosen. -/
theorem jointCoordinateRawDetectorElection {r d : ℕ} {K I : Type*} [Countable K] [Countable I]
    (rawRegion : Set (Fin r → ℝ)) (hregion : IsOpen rawRegion) (hne : rawRegion.Nonempty)
    (rawGood : I → (Fin r → ℝ) → Prop) (hraw : ∀ i, ∀ᵐ x ∂volume, rawGood i x)
    (bad : K → Set (Fin (r+d) → ℝ)) (hbad : ∀ k, volume (bad k) = 0) :
    ∃ x ∈ rawRegion, (∀ i, rawGood i x) ∧
      (∀ᵐ y ∂volume, ∀ k, jointParameterCoordinates r d (x,y) ∉ bad k) ∧
      ∀ V : Set (Fin d → ℝ), IsOpen V → V.Nonempty →
        ∃ y ∈ V, ∀ k, jointParameterCoordinates r d (x,y) ∉ bad k := by
  have h := measurePreserving_jointParameterCoordinates r d
  have hjoint (k : K) : ∀ᵐ z ∂((volume : Measure (Fin r → ℝ)).prod (volume : Measure (Fin d → ℝ))),
      jointParameterCoordinates r d z ∉ bad k :=
    h.quasiMeasurePreserving.ae (measure_eq_zero_iff_ae_notMem.mp (hbad k))
  obtain ⟨x, hx, hold, hsec, helect⟩ := existsRawWithCommonDetectorSections rawRegion
    (hregion.measure_pos volume hne) rawGood hraw
    (fun k x y => jointParameterCoordinates r d (x,y) ∉ bad k) hjoint
  exact ⟨x, hx, hold, hsec, fun V hV hVne => helect V (hV.measure_pos volume hVne)⟩

#print axioms jointParameterCoordinates_apply
#print axioms measurePreserving_jointParameterCoordinates
#print axioms jointCoordinateRawDetectorElection

end CriticalEmbedding.Coefficients.Continuation
