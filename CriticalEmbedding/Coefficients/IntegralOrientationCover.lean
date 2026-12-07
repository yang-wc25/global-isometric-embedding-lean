import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Instances.Int
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Tactic

/-!
# The double cover of generators of a locally trivial integral group

Coordinates on a rank-one group identify its primitive generators with
the two units of the integers. The coordinate changes between two
readings are additive automorphisms of the integers. Local constancy
of those changes constructs the topology of the cover. Its deck
involution is negation in the original group in every fiber.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.IntegralOrientationCover

open Set Function Filter Bundle
open scoped Topology Classical

abbrev Sheet := {z : ℤ // z=1 ∨ z= -1}

def flip (s : Sheet) : Sheet :=
  ⟨-s.val,by rcases s.property with h|h <;> simp [h]⟩

theorem flip_flip (s : Sheet) : flip (flip s)=s := by
  apply Subtype.ext
  exact neg_neg _

theorem flip_ne (s : Sheet) : flip s≠s := by
  intro h
  have opposite : -s.val=s.val := congrArg Subtype.val h
  rcases s.property with h|h <;> omega

def twoSheets : Bool ≃ Sheet where
  toFun b := if b then ⟨-1,Or.inr rfl⟩ else ⟨1,Or.inl rfl⟩
  invFun z := decide (z.val= -1)
  left_inv := by intro b; cases b <;> decide
  right_inv := by
    intro z
    apply Subtype.ext
    rcases z.property with h|h <;> simp [h]

def minus : ℤ ≃+ ℤ where
  toFun := Neg.neg
  invFun := Neg.neg
  left_inv := neg_neg
  right_inv := neg_neg
  map_add' x y := by abel

theorem integer_automorphism (g : ℤ ≃+ ℤ) (z : ℤ) : g z=z*g 1 := by
  calc
    g z=g (z • (1:ℤ)) := by simp [zsmul_eq_mul]
    _=z • g 1 := by simp only [map_zsmul]
    _=z*g 1 := by simp [zsmul_eq_mul]

theorem unit_reading (g : ℤ ≃+ ℤ) : g 1=1 ∨ g 1= -1 := by
  have h : g.symm 1*g 1=1 := (integer_automorphism g (g.symm 1)).symm.trans (g.apply_symm_apply 1)
  exact (Int.mul_eq_one_iff_eq_one_or_neg_one.mp h).imp And.right And.right

def action (g : ℤ ≃+ ℤ) (s : Sheet) : Sheet :=
  ⟨g s.val,by
    rcases s.property with hs|hs
    · simpa [hs] using unit_reading g
    · rcases unit_reading g with h|h <;> simp [hs,h]⟩

theorem action_flip (g : ℤ ≃+ ℤ) (s : Sheet) : action g (flip s)=flip (action g s) :=
  Subtype.ext (map_neg g s.val)

variable (A : Type*) [AddCommGroup A]

/-- Primitive integral classes in an infinite cyclic group, defined
without privileging any trivialization or either sign. -/
def Primitive := {x : A // ∃ e : A ≃+ ℤ,e x=1}

variable {A}

def primEquiv (e : A ≃+ ℤ) : Primitive A ≃ Sheet where
  toFun x := ⟨e x.val,by
    obtain ⟨h,gen⟩ := x.property
    have u := unit_reading (h.symm.trans e)
    have eq : h.symm 1=x.val := (congrArg h.symm gen.symm).trans (h.symm_apply_apply x.val)
    change e (h.symm 1)=1 ∨ e (h.symm 1)= -1 at u
    rwa [eq] at u⟩
  invFun s := ⟨e.symm s.val,by
    rcases s.property with hs|hs
    · exact ⟨e,(e.apply_symm_apply _).trans hs⟩
    · refine ⟨e.trans minus,?_⟩
      change -e (e.symm s.val)=1
      simp [hs]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply _)
  right_inv s := Subtype.ext (e.apply_symm_apply _)

variable {B ι : Type*} [TopologicalSpace B] (L : B → Type*) [∀ b,AddCommGroup (L b)]

/-- Only the read on an open chart is used for its topology. A default
reading outside that chart makes the coordinate changes ordinary
functions. -/
structure Atlas where
  domain : ι → Set B
  opens : ∀ i,IsOpen (domain i)
  atPoint : B → ι
  contains : ∀ b,b∈domain (atPoint b)
  read : ∀ i b,L b ≃+ ℤ
  overlap : ∀ i j b,b∈domain i∩domain j →
    ∃ U : Set B,IsOpen U ∧ b∈U ∧ ∀ p∈U,p∈domain i∩domain j →
      ((read i p).symm.trans (read j p))=((read i b).symm.trans (read j b))

namespace Atlas

variable {L} (T : Atlas (ι := ι) L)

def change (i j : ι) (b : B) (s : Sheet) : Sheet :=
  action ((T.read i b).symm.trans (T.read j b)) s

theorem change_self (i : ι) (b : B) (s : Sheet) : T.change i i b s=s :=
  Subtype.ext ((T.read i b).apply_symm_apply s.val)

theorem change_comp (i j k : ι) (b : B) (s : Sheet) : T.change j k b (T.change i j b s)=T.change i k b s := by
  apply Subtype.ext
  change (T.read k b) ((T.read j b).symm ((T.read j b) ((T.read i b).symm s.val)))=(T.read k b) ((T.read i b).symm s.val)
  rw [AddEquiv.symm_apply_apply]

theorem continuous_change (i j : ι) :
    ContinuousOn (fun q : B×Sheet => T.change i j q.1 q.2) ((T.domain i∩T.domain j) ×ˢ univ) := by
  intro q hq
  obtain ⟨U,op,inside,stable⟩ := T.overlap i j q.1 hq.1
  have near : ∀ᶠ v : B×Sheet in 𝓝 q,v.1∈U := (op.preimage continuous_fst).mem_nhds inside
  have fixed : Continuous (fun s : Sheet => T.change i j q.1 s) := continuous_of_discreteTopology
  refine (fixed.comp continuous_snd).continuousWithinAt.congr_of_eventuallyEq ?_ rfl
  filter_upwards [mem_nhdsWithin_of_mem_nhds near,self_mem_nhdsWithin] with v hv hdom
  exact congrArg (fun u : ℤ ≃+ ℤ => action u v.2) (stable v.1 hv hdom.1)

def core : FiberBundleCore ι B Sheet where
  baseSet := T.domain
  isOpen_baseSet := T.opens
  indexAt := T.atPoint
  mem_baseSet_at := T.contains
  coordChange := T.change
  coordChange_self := fun i b _ s => T.change_self i b s
  continuousOn_coordChange := T.continuous_change
  coordChange_comp := fun i j k b _ s => T.change_comp i j k b s

abbrev Total := T.core.TotalSpace

def proj : T.Total → B := T.core.proj

theorem isCoveringMap : IsCoveringMap T.proj :=
  IsCoveringMap.mk T.proj (fun _ => Sheet) T.core.localTrivAt T.core.mem_localTrivAt_baseSet

def primitive (x : T.Total) : Primitive (L (T.proj x)) :=
  (primEquiv (T.read (T.atPoint x.proj) x.proj)).symm x.snd

def fiberEquiv (b : B) : {x : T.Total // T.proj x=b} ≃ Primitive (L b) where
  toFun x := (primEquiv (T.read (T.atPoint b) b)).symm x.val.snd
  invFun v := ⟨⟨b,primEquiv (T.read (T.atPoint b) b) v⟩,rfl⟩
  left_inv := by
    rintro ⟨⟨b',s⟩,h⟩
    change b'=b at h
    subst b'
    apply Subtype.ext
    change Bundle.TotalSpace.mk b _=Bundle.TotalSpace.mk b s
    exact congrArg (fun u : Sheet => (⟨b,u⟩ : T.Total)) ((primEquiv (T.read (T.atPoint b) b)).apply_symm_apply s)
  right_inv v := (primEquiv (T.read (T.atPoint b) b)).symm_apply_apply v

theorem chart_reads (i : ι) (x : T.Total) :
    (T.core.localTriv i x).2.val=T.read i x.proj (T.primitive x).val := rfl

def deck (x : T.Total) : T.Total := ⟨x.proj,flip x.snd⟩

theorem deck_square (x : T.Total) : T.deck (T.deck x)=x := by
  rcases x with ⟨b,s⟩
  exact congrArg (fun t : Sheet => (⟨b,t⟩ : T.Total)) (flip_flip s)

theorem deck_primitive (x : T.Total) : (T.primitive (T.deck x)).val= -(T.primitive x).val :=
  map_neg (T.read (T.atPoint x.proj) x.proj).symm _

theorem deck_free (x : T.Total) : T.deck x≠x := by
  intro eq
  exact flip_ne x.snd (congrArg (fun p : T.Total => (p.snd : Sheet)) eq)

theorem chart_deck (i : ι) (x : T.Total) :
    (T.core.localTriv i (T.deck x)).2=flip (T.core.localTriv i x).2 :=
  action_flip _ _

theorem continuous_deck : Continuous T.deck := by
  rw [continuous_iff_continuousAt]
  intro x
  let t := T.core.localTriv (T.atPoint x.proj)
  have hx : x∈t.source := t.mem_source.mpr (T.contains x.proj)
  have near : T.deck ⁻¹' t.source ∈𝓝 x := by
    filter_upwards [t.open_source.mem_nhds hx] with y hy
    exact t.mem_source.mpr (t.mem_source.mp hy)
  apply (t.toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left near).mpr
  have ht : ContinuousAt t x := t.continuousOn.continuousAt (t.open_source.mem_nhds hx)
  have cf : Continuous flip := continuous_of_discreteTopology
  exact (T.isCoveringMap.continuous.continuousAt.prodMk (cf.continuousAt.comp ht.snd)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => Prod.ext rfl (T.chart_deck (T.atPoint x.proj) y))

def involution : T.Total ≃ₜ T.Total where
  toFun := T.deck
  invFun := T.deck
  left_inv := T.deck_square
  right_inv := T.deck_square
  continuous_toFun := T.continuous_deck
  continuous_invFun := T.continuous_deck

/-- There are exactly two topological sheets over every point, even
when the base is disconnected. -/
def twoPointFiber (b : B) : {x : T.Total // T.proj x=b} ≃ Bool :=
  (T.fiberEquiv b).trans ((primEquiv (T.read (T.atPoint b) b)).trans twoSheets.symm)

#print axioms isCoveringMap
#print axioms chart_reads
#print axioms continuous_deck
#print axioms deck_primitive
#print axioms twoPointFiber

end Atlas
end CriticalEmbedding.Coefficients.IntegralOrientationCover
