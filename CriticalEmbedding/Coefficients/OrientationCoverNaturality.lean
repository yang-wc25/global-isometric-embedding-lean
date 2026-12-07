import CriticalEmbedding.Coefficients.IntegralOrientationCover

/-!
# Continuity and descent of orientation-cover comparisons

A fiber isomorphism between integral local systems induces the
homeomorphism of their primitive-generator covers as soon as its
actual integer read is constant locally in a pair of charts. The
result preserves the underlying base points, carries each primitive
vector to its stated image, and intertwines negation.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.IntegralOrientationCover.Atlas

open Set Function Filter Bundle
open scoped Classical Topology

variable {X I J : Type*} [TopologicalSpace X]
  {L R : X → Type*} [∀ x,AddCommGroup (L x)] [∀ x,AddCommGroup (R x)]
  (S : Atlas (ι := I) L) (T : Atlas (ι := J) R)
  (h : ∀ x,L x ≃+ R x)

def comparisonRead (i : I) (j : J) (x : X) : ℤ ≃+ ℤ :=
  (S.read i x).symm.trans ((h x).trans (T.read j x))

def comparison (a : S.Total) : T.Total :=
  ⟨a.proj,action (comparisonRead S T h (S.atPoint a.proj) (T.atPoint a.proj) a.proj) a.snd⟩

theorem comparison_sheet (a : S.Total) :
    (T.primitive (comparison S T h a)).val=h a.proj (S.primitive a).val :=
  (T.read (T.atPoint a.proj) a.proj).symm_apply_apply _

theorem comparison_chart (i : I) (j : J) (a : S.Total) :
    (T.core.localTriv j (comparison S T h a)).2=
      action (comparisonRead S T h i j a.proj) (S.core.localTriv i a).2 := by
  apply Subtype.ext
  rcases a with ⟨b,sheet⟩
  let u : L b := (S.read (S.atPoint b) b).symm sheet.val
  change T.read j b ((T.read (T.atPoint b) b).symm (T.read (T.atPoint b) b (h b u)))=
    T.read j b (h b ((S.read i b).symm (S.read i b u)))
  exact (congrArg (T.read j b) ((T.read (T.atPoint b) b).symm_apply_apply (h b u))).trans
    (congrArg (fun v : L b => T.read j b (h b v)) ((S.read i b).symm_apply_apply u)).symm

theorem comparison_deck (a : S.Total) :
    comparison S T h (S.deck a)=T.deck (comparison S T h a) :=
  congrArg (fun u : Sheet => (⟨a.proj,u⟩ : T.Total)) (action_flip _ _)

def Compatible : Prop := ∀ b,∃ i j,b∈S.domain i ∧ b∈T.domain j ∧
  ∀ᶠ x in 𝓝 b,comparisonRead S T h i j x=comparisonRead S T h i j b

theorem continuous_comparison (compatible : Compatible S T h) : Continuous (comparison S T h) := by
  rw [continuous_iff_continuousAt]
  intro a
  obtain ⟨i,j,ai,aj,stable⟩ := compatible a.proj
  let t := T.core.localTriv j
  let s := S.core.localTriv i
  have ha : a∈s.source := s.mem_source.mpr ai
  have source : comparison S T h ⁻¹' t.source∈𝓝 a := by
    filter_upwards [S.isCoveringMap.continuous.continuousAt.preimage_mem_nhds ((T.opens j).mem_nhds aj)] with p hp
    exact t.mem_source.mpr hp
  apply (t.toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left source).mpr
  let act := action (comparisonRead S T h i j a.proj)
  have fixed : Continuous act := continuous_of_discreteTopology
  have cs : ContinuousAt s a := s.continuousOn.continuousAt (s.open_source.mem_nhds ha)
  apply (S.isCoveringMap.continuous.continuousAt.prodMk (fixed.continuousAt.comp cs.snd)).congr_of_eventuallyEq
  filter_upwards [S.isCoveringMap.continuous.continuousAt.preimage_mem_nhds stable] with p eq
  refine Prod.ext ?_ ?_
  · rfl
  · exact (comparison_chart S T h i j p).trans
      (congrArg (fun f : ℤ ≃+ ℤ => action f (s p).2) eq)

theorem inverse_read (i : I) (j : J) (x : X) :
    comparisonRead T S (fun x => (h x).symm) j i x=(comparisonRead S T h i j x).symm := rfl

theorem compatible_inverse (compatible : Compatible S T h) : Compatible T S (fun x => (h x).symm) := by
  intro b
  obtain ⟨i,j,hi,hj,near⟩ := compatible b
  refine ⟨j,i,hj,hi,?_⟩
  filter_upwards [near] with x hx
  rw [inverse_read,inverse_read,hx]

theorem comparison_inverse (a : S.Total) :
    comparison T S (fun x => (h x).symm) (comparison S T h a)=a := by
  rcases a with ⟨b,s⟩
  apply congrArg (fun u : Sheet => (⟨b,u⟩ : S.Total))
  apply Subtype.ext
  change S.read (S.atPoint b) b ((h b).symm ((T.read (T.atPoint b) b).symm
    (T.read (T.atPoint b) b (h b ((S.read (S.atPoint b) b).symm s.val)))))=s.val
  rw [AddEquiv.symm_apply_apply,AddEquiv.symm_apply_apply,AddEquiv.apply_symm_apply]

def comparisonHomeomorph (compatible : Compatible S T h) : S.Total ≃ₜ T.Total where
  toFun := comparison S T h
  invFun := comparison T S (fun x => (h x).symm)
  left_inv := comparison_inverse S T h
  right_inv := comparison_inverse T S (fun x => (h x).symm)
  continuous_toFun := continuous_comparison S T h compatible
  continuous_invFun := continuous_comparison T S _ (compatible_inverse S T h compatible)

variable {B : Type*} [TopologicalSpace B]

def pulled (f : B → X) (co : Continuous f) : Atlas (ι := I) (fun b => L (f b)) where
  domain i := f ⁻¹' S.domain i
  opens i := (S.opens i).preimage co
  atPoint b := S.atPoint (f b)
  contains b := S.contains (f b)
  read i b := S.read i (f b)
  overlap := by
    intro i j b hb
    obtain ⟨U,op,mem,h⟩ := S.overlap i j (f b) hb
    exact ⟨f ⁻¹' U,op.preimage co,mem,fun v hv hdom => h (f v) hv hdom⟩

#print axioms continuous_comparison
#print axioms comparisonHomeomorph
#print axioms comparison_deck
#print axioms pulled

end CriticalEmbedding.Coefficients.IntegralOrientationCover.Atlas
