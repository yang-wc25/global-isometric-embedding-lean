import CriticalEmbedding.Coefficients.OrientationCoverNaturality

/-!
# The actual pullback topology of the primitive orientation cover

Pulling the chart reads back along a continuous map gives the same
topology as taking the fiber product with the topological cover. The
homeomorphism follows from common sheet coordinates in each chart
and commutes with the two deck involutions.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.IntegralOrientationCover.Atlas

open Function Set Filter Bundle
open scoped Classical Topology

variable {X B I : Type*} [TopologicalSpace X] [TopologicalSpace B]
  {L : X → Type*} [∀ x,AddCommGroup (L x)] (S : Atlas (ι := I) L)
  (f : B → X) (co : Continuous f)

abbrev PullbackTotal := {p : B×S.Total // f p.1=S.proj p.2}

local notation "P" => PullbackTotal S f

def baseChangeLift (a : (S.pulled f co).Total) : S.Total := ⟨f a.proj,a.snd⟩

theorem continuous_baseChangeLift : Continuous (baseChangeLift S f co) := by
  rw [continuous_iff_continuousAt]
  intro a
  let i := S.atPoint (f a.proj)
  let s := S.core.localTriv i
  let h := (S.pulled f co).core.localTriv i
  have ha : a∈h.source := h.mem_source.mpr (S.contains _)
  have near : (baseChangeLift S f co) ⁻¹' s.source∈𝓝 a := by
    filter_upwards [h.open_source.mem_nhds ha] with b hb
    exact s.mem_source.mpr (h.mem_source.mp hb)
  apply (s.toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left near).mpr
  have c : ContinuousAt h a := h.continuousOn.continuousAt (h.open_source.mem_nhds ha)
  exact ((co.comp (S.pulled f co).isCoveringMap.continuous).continuousAt.prodMk c.snd)

def baseChangeMap (a : (S.pulled f co).Total) : P := ⟨(a.proj,baseChangeLift S f co a),rfl⟩

def baseChangeInverse (a : P) : (S.pulled f co).Total := ⟨a.val.1,a.val.2.snd⟩

theorem inverse_chart (i : I) (a : P) :
    ((S.pulled f co).core.localTriv i (baseChangeInverse S f co a)).2=(S.core.localTriv i a.val.2).2 := by
  rcases a with ⟨⟨b,⟨x,s⟩⟩,h⟩
  change f b=x at h
  subst x
  rfl

theorem continuous_baseChangeInverse : Continuous (baseChangeInverse S f co) := by
  rw [continuous_iff_continuousAt]
  intro a
  let i := S.atPoint (f a.val.1)
  let s := S.core.localTriv i
  let h := (S.pulled f co).core.localTriv i
  let fst : P → B := fun q => q.val.1
  let snd : P → S.Total := fun q => q.val.2
  have c₁ : Continuous fst := continuous_fst.comp continuous_subtype_val
  have c₂ : Continuous snd := continuous_snd.comp continuous_subtype_val
  have ha : snd a∈s.source := by
    apply s.mem_source.mpr
    change S.proj a.val.2 ∈ S.domain i
    rw [← a.property]
    exact S.contains _
  have near : (baseChangeInverse S f co) ⁻¹' h.source∈𝓝 a := by
    filter_upwards [c₂.continuousAt.preimage_mem_nhds (s.open_source.mem_nhds ha)] with q hq
    apply h.mem_source.mpr
    change f q.val.1∈S.domain i
    rw [q.property]
    exact s.mem_source.mp hq
  apply (h.toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left near).mpr
  have cs := (s.continuousOn.continuousAt (s.open_source.mem_nhds ha)).comp c₂.continuousAt
  exact (c₁.continuousAt.prodMk cs.snd).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q => Prod.ext rfl (inverse_chart S f co i q))

def pullbackHomeomorph : (S.pulled f co).Total ≃ₜ P where
  toFun := baseChangeMap S f co
  invFun := baseChangeInverse S f co
  left_inv a := by cases a; rfl
  right_inv := by
    rintro ⟨⟨b,⟨x,s⟩⟩,h⟩
    change f b=x at h
    subst x
    rfl
  continuous_toFun := ((S.pulled f co).isCoveringMap.continuous.prodMk (continuous_baseChangeLift S f co)).subtype_mk _
  continuous_invFun := continuous_baseChangeInverse S f co

def pullbackNeg (p : P) : P := ⟨(p.val.1,S.deck p.val.2),p.property⟩

theorem pullback_deck_square (a : P) : pullbackNeg S f (pullbackNeg S f a)=a :=
  Subtype.ext (Prod.ext rfl (S.deck_square _))

theorem pullback_deck_commutes (a : (S.pulled f co).Total) :
    pullbackHomeomorph S f co ((S.pulled f co).deck a)=pullbackNeg S f (pullbackHomeomorph S f co a) := rfl

#print axioms pullbackHomeomorph
#print axioms pullback_deck_commutes

end CriticalEmbedding.Coefficients.IntegralOrientationCover.Atlas
