import CriticalEmbedding.Endpoint.SpatialMaterialRows
import CriticalEmbedding.SignedPencils.P04.CompactNativeJetSampling

/-!
# A common lower bound for the original angular laws

Each center keeps its own Haar law, support and arity. Only the finite
set of elected centers enters the lower bound.
-/

noncomputable section

open Set MeasureTheory
open scoped Classical ENNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open _root_.CriticalEmbedding.Endpoint CriticalEmbedding.SignedPencils.P04

/-- The compact restriction retains the original positive Haar mass. -/
theorem original_body_mass {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z] (ν : Measure Z)
    [ν.IsAddHaarMeasure] (L : Set Z) (hc : IsCompact L) (pos : 0 < ν L) :
    0 < compactMaterialHaar L ν univ := by
  have same := congrArg (fun m : Measure Z => m univ) (compactMaterialHaar_spec L ν hc).2
  have mass : compactMaterialHaar L ν univ = ν L := by
    simpa [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
      Measure.restrict_apply MeasurableSet.univ] using same
  exact pos.trans_eq mass.symm

/-- The positive minimum depends on the original centers alone, including
when the finite collection of centers is empty. -/
theorem original_body_mass_floor {I : Type*} [Fintype I] (r : ℕ) (arity : I → ℕ)
    (law : ∀ i, Measure (NativeMarkSource r (arity i)))
    (body : ∀ i, Set (NativeMarkSource r (arity i)))
    (haar : ∀ i, (law i).IsAddHaarMeasure) (compact : ∀ i, IsCompact (body i))
    (mass : ∀ i, 0 < law i (body i)) :
    ∃ m > 0, ∀ i, m ≤ (compactMaterialHaar (body i) (law i)).real univ := by
  let size := fun i ↦ (compactMaterialHaar (body i) (law i)).real univ
  have pos (i : I) : 0 < size i := by
    letI : (law i).IsAddHaarMeasure := haar i
    letI : IsFiniteMeasure (compactMaterialHaar (body i) (law i)) :=
      (compactMaterialHaar_spec _ _ (compact i)).1
    exact ENNReal.toReal_pos
      (original_body_mass (law i) (body i) (compact i) (mass i)).ne' (measure_ne_top _ _)
  obtain ⟨m,hm,lower⟩ := positive_floor_on_finset size pos Finset.univ
  exact ⟨m,hm,fun i ↦ lower i (Finset.mem_univ i)⟩

#print axioms original_body_mass
#print axioms original_body_mass_floor

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
