import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Topology.Bases

/-! Preserve a material constraint when the second conull test depends on the first point. -/

open MeasureTheory Set Filter
open scoped MeasureTheory

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

section Persistent

open TopologicalSpace

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [SecondCountableTopology X] (ν : Measure X)

/-- Every open neighborhood of this point contains a subset of positive outer
measure satisfying the same material requirements. -/
def PersistentMaterialPoint (keep : X → Prop) (p : X) : Prop :=
  ∀ V : Set X,IsOpen V → p∈V → ν (V ∩ {x | keep x})≠0

/-- Countability of the original parameter topology suffices for arbitrary
predicates on the full material data. -/
theorem ae_persistent_material_point (keep : X → Prop) :
    ∀ᵐ p ∂ν,keep p → PersistentMaterialPoint ν keep p := by
  classical
  let A := {x | keep x}
  let J := ↥(countableBasis X)
  letI : Countable J := (countable_countableBasis X).to_subtype
  have each (j : J) : ∀ᵐ p ∂ν,p∈A → p∈j.val → ν (j.val ∩ A)≠0 := by
    by_cases hz : ν (j.val ∩ A)=0
    · filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with p avoid
      exact fun ha hj => (avoid ⟨hj,ha⟩).elim
    · exact Filter.Eventually.of_forall fun _ _ _ => hz
  filter_upwards [ae_all_iff.mpr each] with p every
  intro hp V opened memV zero
  obtain ⟨U,basis,member,sub⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open memV opened
  have inside : U ∩ A ⊆ V ∩ A := fun _ h => ⟨sub h.1,h.2⟩
  exact every ⟨U,basis⟩ hp member (measure_mono_null inside zero)

/-- A later conull test can be specified on the particular window selected
after the material point. Its witnesses retain the initial requirements. -/
theorem PersistentMaterialPoint.choose_inside {keep : X → Prop} {p : X}
    (persistent : PersistentMaterialPoint ν keep p) (V : Set X) (op : IsOpen V) (memV : p∈V)
    (late : X → Prop) (pass : ∀ᵐ x ∂ν,x∈V → late x) : ∃ x∈V,keep x ∧ late x := by
  by_contra empty
  apply persistent V op memV
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [pass] with x hx
  exact fun mem => empty ⟨x,mem.1,mem.2,hx mem.1⟩

/-- The first physical selector need only accept windows centered at the
origin. The second window may be centered at the actual first rotation. -/
theorem elect_persistent_material_point {keep early : X → Prop} {U : Set X}
    (first : ∀ test : X → Prop,(∀ᵐ p ∂ν,test p) → ∃ p∈U,test p ∧ keep p)
    (he : ∀ᵐ p ∂ν,early p) :
    ∃ p∈U,early p ∧ keep p ∧ PersistentMaterialPoint ν (fun x => x∈U ∧ early x ∧ keep x) p := by
  let joint (x : X) := x∈U ∧ early x ∧ keep x
  obtain ⟨p,hp,ok,accepted⟩ := first
    (fun p => early p ∧ (joint p → PersistentMaterialPoint ν joint p))
    (he.and (ae_persistent_material_point ν joint))
  exact ⟨p,hp,ok.1,accepted,ok.2 ⟨hp,ok.1,accepted⟩⟩

end Persistent

#print axioms ae_persistent_material_point
#print axioms PersistentMaterialPoint.choose_inside
#print axioms elect_persistent_material_point

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
