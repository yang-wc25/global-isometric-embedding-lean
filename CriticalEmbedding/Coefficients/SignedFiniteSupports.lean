import CriticalEmbedding.Coefficients.FiniteRelativeSupports
import CriticalEmbedding.Coefficients.SignedCoverHomology

/-!
# Finite original supports for integral orientation homology

Every class in the original signed complex has a representative in a
finite union of the prescribed open sets. A supported class killed in
the original space is already killed after a finite enlargement. Both
claims use the actual signed subdivision and its descended prism.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.SignedFiniteSupports

open CategoryTheory CategoryTheory.Limits HomologicalComplex Function Set
open SingularChainComparison IntegralHomologyComparison RelativeExcision
open SingularSubdivision.Realization SignedSingular SignedExcision SignedSubspaceChains
open FiniteRelativeSupports
open scoped Classical

section ChainClasses

abbrev Cut (K : ChainComplex SingularChainComparison.IntMod ℕ) (k : ℕ) := K.sc' (k+1) k (k-1)
abbrev Cycle (K : ChainComplex SingularChainComparison.IntMod ℕ) (k : ℕ) := (Cut K k).g.hom.ker

def classOf (K : ChainComplex SingularChainComparison.IntMod ℕ) (k : ℕ) (z : Cycle K k) : K.homology k :=
  (ShortComplex.homologyMapIso (chainAt K k)).inv (represented (Cut K k) z)

theorem classOf_read (K : ChainComplex SingularChainComparison.IntMod ℕ) (k : ℕ) (z : Cycle K k) :
    (ShortComplex.homologyMapIso (chainAt K k)).hom (classOf K k z)=represented (Cut K k) z :=
  congrArg (fun f : (Cut K k).homology ⟶ (Cut K k).homology => f (represented (Cut K k) z))
    (ShortComplex.homologyMapIso (chainAt K k)).inv_hom_id

theorem classOf_surjective (K : ChainComplex SingularChainComparison.IntMod ℕ) (k : ℕ) : Surjective (classOf K k) := by
  intro x
  let e := ShortComplex.homologyMapIso (chainAt K k)
  obtain ⟨z,hz⟩ := represented_surjective (Cut K k) (e.hom x)
  refine ⟨z,?_⟩
  change e.inv (represented (Cut K k) z)=x
  rw [hz]
  exact congrArg (fun f : K.homology k ⟶ K.homology k => f x) e.hom_inv_id

theorem classOf_eq (K : ChainComplex SingularChainComparison.IntMod ℕ) (k : ℕ) (x y : Cycle K k) :
    classOf K k x=classOf K k y ↔ ∃ a : K.X (k+1),K.d (k+1) k a=x.val-y.val := by
  have inj : Injective (ShortComplex.homologyMapIso (chainAt K k)).inv :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  change (ShortComplex.homologyMapIso (chainAt K k)).inv (represented (Cut K k) x)=
    (ShortComplex.homologyMapIso (chainAt K k)).inv (represented (Cut K k) y) ↔ _
  rw [inj.eq_iff]
  exact represented_eq (Cut K k) x y

theorem classOf_zero (K : ChainComplex SingularChainComparison.IntMod ℕ) (k : ℕ) : classOf K k 0=0 := by
  rw [classOf,represented_zero,map_zero]
  rfl

theorem classOf_eq_zero (K : ChainComplex SingularChainComparison.IntMod ℕ) (k : ℕ) (x : Cycle K k) :
    classOf K k x=0 ↔ ∃ a : K.X (k+1),K.d (k+1) k a=x.val := by
  rw [← classOf_zero K k,classOf_eq]
  simp only [ZeroMemClass.coe_zero,sub_zero]

theorem classOf_map {K L : ChainComplex SingularChainComparison.IntMod ℕ} (f : K ⟶ L) (k : ℕ) (z : Cycle K k) :
    homologyMap f k (classOf K k z)=classOf L k (movedCycle (chainArrow f k) z) := by
  let e := ShortComplex.homologyMapIso (chainAt L k)
  apply (ModuleCat.mono_iff_injective e.hom).mp inferInstance
  rw [classOf_read]
  have sq := congrArg (fun F : K.homology k ⟶ (Cut L k).homology => F (classOf K k z))
    (chain_natural f k)
  change e.hom (homologyMap f k (classOf K k z))=
    ShortComplex.homologyMap (chainArrow f k)
      ((ShortComplex.homologyMapIso (chainAt K k)).hom (classOf K k z)) at sq
  rw [classOf_read,represented_move] at sq
  exact sq

end ChainClasses

variable {X : TopCat.{0}} {J : Type*} {k : ℕ} (τ : X ⟶ X) (U : J → Set X)

theorem finiteUnion_invariant (iU : ∀ j,Invariant τ (U j)) (F : Finset J) :
    Invariant τ (finiteUnion U F) := by
  intro x
  change (∃ j∈F,τ x∈U j) ↔ ∃ j∈F,x∈U j
  constructor
  · rintro ⟨j,hj,hx⟩
    exact ⟨j,hj,(iU j x).mp hx⟩
  · rintro ⟨j,hj,hx⟩
    exact ⟨j,hj,(iU j x).mpr hx⟩

theorem small_finite_support (q : ChainGroup τ k) (hq : q∈smallGroup τ U k) :
    ∃ F : Finset J,q∈inside τ (finiteUnion U F) k := by
  obtain ⟨a,ha,rfl⟩ := (small_representative τ U q).mp hq
  obtain ⟨F,hF⟩ := FiniteRelativeSupports.small_finite_support U a ha
  exact ⟨F,a,hF,rfl⟩

variable (oU : ∀ j,IsOpen (U j)) (cover : ∀ x : X,∃ j,x∈U j)

include oU cover in
/-- The actual signed cycle is changed only by the boundary of its
original subdivision prism. No ordinary cycle lift is assumed. -/
theorem finite_representative (q : ChainGroup τ k) (closed : outgoing τ k q=0) :
    ∃ F : Finset J,∃ s∈inside τ (finiteUnion U F) k,outgoing τ k s=0 ∧
      ∃ b : ChainGroup τ (k+1),boundary τ k b=q-s := by
  have rep : ∃ s∈smallGroup τ U k,outgoing τ k s=0 ∧
      ∃ b : ChainGroup τ (k+1),boundary τ k b=q-s := by
    cases k with
    | zero =>
      obtain ⟨s,hs,b,hb⟩ := small_zero_representative τ U oU cover q
      exact ⟨s,hs,rfl,b,hb⟩
    | succ k => exact small_cycle_representative τ U oU cover q closed
  obtain ⟨s,hs,ds,b,hb⟩ := rep
  obtain ⟨F,hF⟩ := small_finite_support τ U s hs
  exact ⟨F,s,hF,ds,b,hb⟩

include oU cover in
/-- Keep the old finite support and add the finite support of a
subdivided original filling. The correcting prism stays in the old union. -/
theorem finite_filling (F : Finset J) (q : ChainGroup τ k) (hq : q∈inside τ (finiteUnion U F) k)
    (b : ChainGroup τ (k+1)) (db : boundary τ k b=q) :
    ∃ G : Finset J,F⊆G ∧ ∃ a∈inside τ (finiteUnion U G) (k+1),boundary τ k a=q := by
  obtain ⟨N,hN⟩ := small_at_common_depth τ U oU cover b
  obtain ⟨T,hT⟩ := small_finite_support τ U (SignedSingular.refine τ N (k+1) b) (hN N le_rfl)
  let G := F∪T
  have old : F⊆G := Finset.subset_union_left
  have new : T⊆G := Finset.subset_union_right
  have first : SignedSingular.refine τ N (k+1) b∈inside τ (finiteUnion U G) (k+1) :=
    inside_mono τ (finiteUnion_mono U new) hT
  have correction : SignedSingular.deformation τ N k q∈inside τ (finiteUnion U G) (k+1) :=
    inside_mono τ (finiteUnion_mono U old) (deformation_inside τ N hq)
  have prism : boundary τ k (SignedSingular.deformation τ N k q)=q-SignedSingular.refine τ N k q := by
    rw [← db]
    cases k with
    | zero => exact deformation_zero τ N _
    | succ k => simpa only [SignedSingular.boundary_squared,map_zero,add_zero] using
        deformation_succ τ N k (boundary τ (k+1) b)
  refine ⟨G,old,SignedSingular.refine τ N (k+1) b+SignedSingular.deformation τ N k q,
    (inside τ (finiteUnion U G) (k+1)).add_mem first correction,?_⟩
  rw [map_add,refine_boundary,db,prism]
  abel

def ambient (V : Set X) : subComplex τ V ⟶ SignedChainComplex.complex τ :=
  ChainComplex.ofHom (fun k => ModuleCat.ofHom (inside τ V k).subtype) (fun k => by
    rw [subComplex_d,SignedChainComplex.complex_d]
    rfl)

theorem sub_outgoing (V : Set X) (k : ℕ) (q : inside τ V k) :
    ((subComplex τ V).d k (k-1) q).val=outgoing τ k q.val := by
  cases k with
  | zero =>
    rw [(subComplex τ V).shape 0 0 (by decide)]
    rfl
  | succ k =>
    change (((subComplex τ V).d (k+1) k).hom q).val=boundary τ k q.val
    exact congrArg (fun f : (subComplex τ V).X (k+1) ⟶ (subComplex τ V).X k => (f q).val)
      (subComplex_d τ V k)

def supportedCycle (V : Set X) (k : ℕ) (q : ChainGroup τ k) (hq : q∈inside τ V k)
    (closed : outgoing τ k q=0) : Cycle (subComplex τ V) k :=
  ⟨⟨q,hq⟩,by
    change (subComplex τ V).d k (k-1) ⟨q,hq⟩=0
    apply Subtype.ext
    rw [sub_outgoing]
    exact closed⟩

abbrev FiniteGroup (F : Finset J) (k : ℕ) := (subComplex τ (finiteUnion U F)).homology k

def includeClass (F : Finset J) (k : ℕ) : FiniteGroup τ U F k ⟶ (SignedChainComplex.complex τ).homology k :=
  homologyMap (ambient τ (finiteUnion U F)) k

def transition {F G : Finset J} (h : F⊆G) (k : ℕ) : FiniteGroup τ U F k ⟶ FiniteGroup τ U G k :=
  homologyMap (inclusionComplex τ (finiteUnion_mono U h)) k

theorem include_transition {F G : Finset J} (h : F⊆G) (k : ℕ) :
    transition τ U h k ≫ includeClass τ U G k=includeClass τ U F k := by
  unfold transition includeClass
  rw [← homologyMap_comp]
  congr 1

theorem transition_refl (F : Finset J) (k : ℕ) : transition τ U (show F⊆F from le_rfl) k=𝟙 _ := by
  have eq : inclusionComplex τ (finiteUnion_mono U (show F⊆F from le_rfl))=𝟙 _ := by
    apply HomologicalComplex.hom_ext
    intro j
    rfl
  rw [transition,eq,homologyMap_id]

theorem transition_comp {F G H : Finset J} (a : F⊆G) (b : G⊆H) (k : ℕ) :
    transition τ U a k ≫ transition τ U b k=transition τ U (a.trans b) k := by
  unfold transition
  rw [← homologyMap_comp]
  congr 1

include oU cover in
/-- Surjectivity onto the original integral orientation homology from
finite unions of the given open cover, including degree zero. -/
theorem classes_finite_support (k : ℕ) (x : (SignedChainComplex.complex τ).homology k) :
    ∃ F : Finset J,∃ z : FiniteGroup τ U F k,includeClass τ U F k z=x := by
  obtain ⟨y,rfl⟩ := classOf_surjective (SignedChainComplex.complex τ) k x
  let y₀ : ChainGroup τ k := y.val
  have closed : outgoing τ k y₀=0 :=
    (SignedCoverHomology.large_d_outgoing τ k y₀).symm.trans y.property
  obtain ⟨F,q,hq,dq,b,hb⟩ := finite_representative τ U oU cover y₀ closed
  let z := supportedCycle τ (finiteUnion U F) k q hq dq
  refine ⟨F,classOf (subComplex τ (finiteUnion U F)) k z,?_⟩
  change homologyMap (ambient τ (finiteUnion U F)) k (classOf _ k z)=classOf _ k y
  rw [classOf_map]
  symm
  apply (classOf_eq _ _ _ _).mpr
  refine ⟨b,?_⟩
  change (SignedChainComplex.complex τ).d (k+1) k b=y₀-q
  exact (SignedCoverHomology.large_d_apply τ k b).trans hb

include oU cover in
/-- A relation in the original homology has a genuine filling in one
finite enlargement; no compactness of the whole base is required. -/
theorem zero_after_finite_enlargement (F : Finset J) (k : ℕ) (z : FiniteGroup τ U F k)
    (zero : includeClass τ U F k z=0) :
    ∃ G : Finset J,∃ h : F⊆G,transition τ U h k z=0 := by
  obtain ⟨y,rfl⟩ := classOf_surjective (subComplex τ (finiteUnion U F)) k z
  change homologyMap (ambient τ (finiteUnion U F)) k (classOf _ k y)=0 at zero
  rw [classOf_map,classOf_eq_zero] at zero
  obtain ⟨b,hb⟩ := zero
  change (SignedChainComplex.complex τ).d (k+1) k b=y.val.val at hb
  rw [SignedChainComplex.complex_d] at hb
  obtain ⟨G,h,a,ha,da⟩ := finite_filling τ U oU cover F y.val.val y.val.property b hb
  refine ⟨G,h,?_⟩
  change homologyMap (inclusionComplex τ (finiteUnion_mono U h)) k (classOf _ k y)=0
  rw [classOf_map,classOf_eq_zero]
  refine ⟨⟨a,ha⟩,?_⟩
  change (subComplex τ (finiteUnion U G)).d (k+1) k ⟨a,ha⟩=
    subIncl τ (finiteUnion_mono U h) k y.val
  rw [subComplex_d]
  exact Subtype.ext da

#print axioms finite_representative
#print axioms finite_filling
#print axioms classes_finite_support
#print axioms zero_after_finite_enlargement

end CriticalEmbedding.Coefficients.SignedFiniteSupports
