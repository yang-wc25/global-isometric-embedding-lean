module

public import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-! Identifying two predicate-defined strata over an open portion of the same ambient space. -/

@[expose] public noncomputable section

namespace CriticalEmbedding.NewBatch01

open Set Filter Topology

variable {E : Type*} [TopologicalSpace E]

/-- On the open set, change the predicate certificate and preserve the ambient point.
The given point of the patch extends the two underlying functions to their full types. -/
def localPredicateChart (p q : E → Prop) (U : Set E) (hU : IsOpen U)
    (hiff : ∀ x ∈ U, p x ↔ q x) (a : E) (haU : a ∈ U) (hap : p a) :
    OpenPartialHomeomorph {x // p x} {x // q x} := by
  classical
  let f (x : Subtype p) : Subtype q :=
    if hx : x.val ∈ U then ⟨x.val, (hiff x.val hx).mp x.property⟩
    else ⟨a, (hiff a haU).mp hap⟩
  let g (y : Subtype q) : Subtype p :=
    if hy : y.val ∈ U then ⟨y.val, (hiff y.val hy).mpr y.property⟩ else ⟨a, hap⟩
  have hf (x : Subtype p) (hx : x.val ∈ U) : (f x).val = x.val := by simp [f, hx]
  have hg (y : Subtype q) (hy : y.val ∈ U) : (g y).val = y.val := by simp [g, hy]
  exact {
    toFun := f
    invFun := g
    source := {x | x.val ∈ U}
    target := {y | y.val ∈ U}
    map_source' := fun x hx => show (f x).val ∈ U from (hf x hx).symm ▸ hx
    map_target' := fun y hy => show (g y).val ∈ U from (hg y hy).symm ▸ hy
    left_inv' := fun x hx => Subtype.ext ((hg (f x) ((hf x hx).symm ▸ hx)).trans (hf x hx))
    right_inv' := fun y hy => Subtype.ext ((hf (g y) ((hg y hy).symm ▸ hy)).trans (hg y hy))
    open_source := hU.preimage continuous_subtype_val
    open_target := hU.preimage continuous_subtype_val
    continuousOn_toFun := Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
      (continuous_subtype_val.continuousOn.congr hf)
    continuousOn_invFun := Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
      (continuous_subtype_val.continuousOn.congr hg) }

variable (p q : E → Prop) (U : Set E) (hU : IsOpen U)
    (hiff : ∀ x ∈ U, p x ↔ q x) (a : E) (haU : a ∈ U) (hap : p a)

theorem localPredicateChart_source :
    (localPredicateChart p q U hU hiff a haU hap).source = {x | x.val ∈ U} := rfl

theorem localPredicateChart_target :
    (localPredicateChart p q U hU hiff a haU hap).target = {y | y.val ∈ U} := rfl

theorem localPredicateChart_apply_val (x : Subtype p) (hx : x.val ∈ U) :
    ((localPredicateChart p q U hU hiff a haU hap) x).val = x.val := by
  classical
  change (if hx' : x.val ∈ U then (⟨x.val, (hiff x.val hx').mp x.property⟩ : Subtype q)
    else ⟨a, (hiff a haU).mp hap⟩).val = x.val
  simp [hx]

theorem localPredicateChart_symm_apply_val (y : Subtype q) (hy : y.val ∈ U) :
    ((localPredicateChart p q U hU hiff a haU hap).symm y).val = y.val := by
  classical
  change (if hy' : y.val ∈ U then (⟨y.val, (hiff y.val hy').mpr y.property⟩ : Subtype p)
    else ⟨a, hap⟩).val = y.val
  simp [hy]

/-- After any continuous parametrization the two ambient readings agree on a neighborhood. -/
theorem localPredicateChart_comp_val_eventuallyEq {Z : Type*} [TopologicalSpace Z]
    (σ : Z → Subtype p) {z : Z} (hσ : ContinuousAt σ z) (hz : (σ z).val ∈ U) :
    (fun w => ((localPredicateChart p q U hU hiff a haU hap) (σ w)).val)
      =ᶠ[𝓝 z] fun w => (σ w).val := by
  have hf : ContinuousAt (fun w => (σ w).val) z := continuous_subtype_val.continuousAt.comp hσ
  filter_upwards [hf.tendsto (hU.mem_nhds hz)] with w hw
  exact localPredicateChart_apply_val p q U hU hiff a haU hap (σ w) hw

end CriticalEmbedding.NewBatch01
