import CriticalEmbedding.Coefficients.NestedCarrierSubdivision
import CriticalEmbedding.Coefficients.RelativeMapNaturality

/-!
# Original relative chains with nested ambient carriers

The flag generators are the existing original singular simplices. The
only new relation kills those lying in the original good subspace. Both
flag faces and singular faces preserve this relation. The augmentation
forgets the carrier and takes the actual relative quotient of that same
simplex in the original ambient space.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.RelativeCarrierResolution

open CategoryTheory CategoryTheory.Limits HomologicalComplex Function Set
open SingularSubdivision.Realization SingularSubdivision.SmallChains
open SingularChainComparison NestedNormalFlags
open TwoOpenExcision (inside)
open scoped Classical BigOperators

variable {M : TopCat.{0}} (G : Set M) {I : Type} [Preorder I] (room : I →o Set M)
  {r k : ℕ}

def nodes : I →o Carrier (𝟙 M) M where
  toFun i := ⟨(room i,room i),fun _ => Iff.rfl⟩
  monotone' _ _ ij := ⟨room.monotone ij,room.monotone ij⟩

local notation "Γ" => nodes room

abbrev Atom (r k : ℕ) := NestedCarrierResolution.Atom (𝟙 M) Γ r k
abbrev Raw (r k : ℕ) := NestedCarrierResolution.Raw (𝟙 M) Γ r k

def Good (s : Atom room r k) : Prop := range (TopCat.toSSetObjEquiv M _ s.simplex)⊆G

def dropped (r k : ℕ) : Submodule ℤ (Raw room r k) :=
  Finsupp.supported ℤ ℤ {s | Good G room s}

abbrev Group (r k : ℕ) := Raw room r k ⧸ dropped G room r k

def project (r k : ℕ) : Raw room r k →ₗ[ℤ] Group G room r k := (dropped G room r k).mkQ

theorem project_surjective (r k : ℕ) : Surjective (project G room r k) :=
  (dropped G room r k).mkQ_surjective

theorem gen_good (s : Atom room r k) (good : Good G room s) :
    NestedCarrierResolution.gen (𝟙 M) Γ s∈dropped G room r k :=
  Finsupp.single_mem_supported ℤ 1 good

theorem drop_good (s : Atom room (r+1) k) (good : Good G room s) (i : Fin (r+2)) :
    Good G room (NestedCarrierResolution.drop (𝟙 M) Γ s i) := good

theorem facet_good (s : Atom room r (k+1)) (good : Good G room s) (i : Fin (k+2)) :
    Good G room (NestedCarrierResolution.facet (𝟙 M) Γ s i) := by
  rintro _ ⟨u,rfl⟩
  change TopCat.toSSetObjEquiv M _ ((TopCat.toSSet.obj M).δ i s.simplex) u ∈ G
  rw [singular_coface]
  exact good (mem_range_self _)

theorem horizontal_preserves (r k : ℕ) (z : Raw room (r+1) k) (hz : z∈dropped G room (r+1) k) :
    NestedCarrierResolution.horizontal (𝟙 M) Γ r k z∈dropped G room r k := by
  refine map_supported {s : Atom room (r+1) k | Good G room s} (dropped G room r k)
    (NestedCarrierResolution.horizontal (𝟙 M) Γ r k) ?_ z hz
  intro s hs
  change NestedCarrierResolution.horizontal (𝟙 M) Γ r k (NestedCarrierResolution.gen (𝟙 M) Γ s) ∈ dropped G room r k
  rw [NestedCarrierResolution.horizontal_gen]
  apply (dropped G room r k).sum_mem
  intro i _
  exact (dropped G room r k).smul_mem _ (gen_good G room _ (drop_good G room s hs i))

theorem vertical_preserves (r k : ℕ) (z : Raw room r (k+1)) (hz : z∈dropped G room r (k+1)) :
    NestedCarrierResolution.vertical (𝟙 M) Γ r k z∈dropped G room r k := by
  refine map_supported {s : Atom room r (k+1) | Good G room s} (dropped G room r k)
    (NestedCarrierResolution.vertical (𝟙 M) Γ r k) ?_ z hz
  intro s hs
  change NestedCarrierResolution.vertical (𝟙 M) Γ r k (NestedCarrierResolution.gen (𝟙 M) Γ s) ∈ dropped G room r k
  rw [NestedCarrierResolution.vertical_gen]
  apply (dropped G room r k).sum_mem
  intro i _
  exact (dropped G room r k).smul_mem _ (gen_good G room _ (facet_good G room s hs i))

def horizontal (r k : ℕ) : Group G room (r+1) k →ₗ[ℤ] Group G room r k :=
  (dropped G room (r+1) k).mapQ (dropped G room r k)
    (NestedCarrierResolution.horizontal (𝟙 M) Γ r k) (horizontal_preserves G room r k)

def vertical (r k : ℕ) : Group G room r (k+1) →ₗ[ℤ] Group G room r k :=
  (dropped G room r (k+1)).mapQ (dropped G room r k)
    (NestedCarrierResolution.vertical (𝟙 M) Γ r k) (vertical_preserves G room r k)

theorem horizontal_project (r k : ℕ) (z : Raw room (r+1) k) :
    horizontal G room r k (project G room (r+1) k z)=
      project G room r k (NestedCarrierResolution.horizontal (𝟙 M) Γ r k z) := rfl

theorem vertical_project (r k : ℕ) (z : Raw room r (k+1)) :
    vertical G room r k (project G room r (k+1) z)=
      project G room r k (NestedCarrierResolution.vertical (𝟙 M) Γ r k z) := rfl

theorem horizontal_squared (r k : ℕ) (q : Group G room (r+2) k) :
    horizontal G room r k (horizontal G room (r+1) k q)=0 := by
  obtain ⟨z,rfl⟩ := project_surjective G room (r+2) k q
  change project G room r k (((NestedCarrierResolution.horizontal (𝟙 M) Γ r k).comp
    (NestedCarrierResolution.horizontal (𝟙 M) Γ (r+1) k)) z)=0
  rw [NestedCarrierResolution.horizontal_squared,LinearMap.zero_apply,map_zero]

theorem vertical_squared (r k : ℕ) (q : Group G room r (k+2)) :
    vertical G room r k (vertical G room r (k+1) q)=0 := by
  obtain ⟨z,rfl⟩ := project_surjective G room r (k+2) q
  change project G room r k (((NestedCarrierResolution.vertical (𝟙 M) Γ r k).comp
    (NestedCarrierResolution.vertical (𝟙 M) Γ r (k+1))) z)=0
  rw [NestedCarrierResolution.vertical_squared,LinearMap.zero_apply,map_zero]

theorem commute (r k : ℕ) (q : Group G room (r+1) (k+1)) :
    horizontal G room r k (vertical G room (r+1) k q)=
      vertical G room r k (horizontal G room r (k+1) q) := by
  obtain ⟨z,rfl⟩ := project_surjective G room (r+1) (k+1) q
  exact congrArg (project G room r k) (DFunLike.congr_fun (NestedCarrierResolution.commute (𝟙 M) Γ r k) z)

def diagonal (n : ℕ) : Submodule ℤ ((r k : ℕ) → Group G room r k) where
  carrier := {z | ∀ r k,r+k≠n → z r k=0}
  zero_mem' _ _ _ := rfl
  add_mem' ha hb r k h := by
    simp only [Pi.add_apply, ha r k h, hb r k h, add_zero]
  smul_mem' a _ ha r k h := by
    simp only [Pi.smul_apply, ha r k h, smul_zero]

def boundary (n : ℕ) : diagonal G room (n+1) →ₗ[ℤ] diagonal G room n where
  toFun z := ⟨fun r k => horizontal G room r k (z.val (r+1) k)+
      ((-1:ℤ)^r) • vertical G room r k (z.val r (k+1)),by
    intro r k ne
    change horizontal G room r k (z.val (r+1) k) +
      ((-1:ℤ)^r) • vertical G room r k (z.val r (k+1)) = 0
    rw [z.property (r+1) k (by omega),z.property r (k+1) (by omega),map_zero,map_zero,smul_zero,add_zero]⟩
  map_add' z w := by
    apply Subtype.ext
    funext r k
    change horizontal G room r k (_+_)+((-1:ℤ)^r) • vertical G room r k (_+_)= _
    rw [map_add,map_add,smul_add]
    exact add_add_add_comm _ _ _ _
  map_smul' a z := by
    apply Subtype.ext
    funext r k
    change horizontal G room r k (a • _)+((-1:ℤ)^r) • vertical G room r k (a • _)=a • (_+_)
    rw [map_smul,map_smul,smul_add,smul_comm a]

theorem boundary_squared (n : ℕ) (z : diagonal G room (n+2)) :
    boundary G room n (boundary G room (n+1) z)=0 := by
  apply Subtype.ext
  funext r k
  change horizontal G room r k (horizontal G room (r+1) k (z.val (r+2) k)+
      ((-1:ℤ)^(r+1)) • vertical G room (r+1) k (z.val (r+1) (k+1)))+
    ((-1:ℤ)^r) • vertical G room r k (horizontal G room r (k+1) (z.val (r+1) (k+1))+
      ((-1:ℤ)^r) • vertical G room r (k+1) (z.val r (k+2)))=0
  rw [map_add,map_smul,horizontal_squared,zero_add,map_add,map_smul,vertical_squared,
    smul_zero,add_zero,commute,pow_succ,mul_neg_one,neg_smul,neg_add_cancel]

def total : ChainComplex IntMod ℕ :=
  ChainComplex.of (fun n : ℕ => ModuleCat.of ℤ (diagonal G room n))
    (fun n : ℕ => ModuleCat.ofHom (boundary G room n))
    (fun n => ModuleCat.hom_ext (LinearMap.ext (boundary_squared G room n)))

theorem total_d (n : ℕ) : (total G room).d (n+1) n=ModuleCat.ofHom (boundary G room n) :=
  by
    unfold total
    exact ChainComplex.of_d (fun j : ℕ => ModuleCat.of ℤ (diagonal G room j))
      (fun j : ℕ => ModuleCat.ofHom (boundary G room j)) n

theorem forget_preserves (k : ℕ) (z : Raw room 0 k) (hz : z∈dropped G room 0 k) :
    NestedCarrierResolution.forgetRaw (𝟙 M) Γ k z∈inside M G k := by
  refine map_supported {s : Atom room 0 k | Good G room s} (inside M G k)
    (NestedCarrierResolution.forgetRaw (𝟙 M) Γ k) ?_ z hz
  intro s hs
  change NestedCarrierResolution.forgetRaw (𝟙 M) Γ k (NestedCarrierResolution.gen (𝟙 M) Γ s) ∈ inside M G k
  rw [NestedCarrierResolution.forgetRaw_gen]
  exact Finsupp.single_mem_supported ℤ 1 hs

def forget (k : ℕ) : Group G room 0 k →ₗ[ℤ] RelativeSmallChains.FullGroup G k :=
  (dropped G room 0 k).liftQ
    ((RelativeSmallChains.fullProjection G k).comp (NestedCarrierResolution.forgetRaw (𝟙 M) Γ k)) (by
      intro z hz
      change RelativeSmallChains.fullProjection G k (NestedCarrierResolution.forgetRaw (𝟙 M) Γ k z)=0
      exact (Submodule.Quotient.mk_eq_zero (inside M G k)).mpr (forget_preserves G room k z hz))

theorem forget_project (k : ℕ) (z : Raw room 0 k) :
    forget G room k (project G room 0 k z)=
      RelativeSmallChains.fullProjection G k (NestedCarrierResolution.forgetRaw (𝟙 M) Γ k z) := rfl

theorem forget_horizontal (k : ℕ) (q : Group G room 1 k) : forget G room k (horizontal G room 0 k q)=0 := by
  obtain ⟨z,rfl⟩ := project_surjective G room 1 k q
  change RelativeSmallChains.fullProjection G k
    (((NestedCarrierResolution.forgetRaw (𝟙 M) Γ k).comp (NestedCarrierResolution.horizontal (𝟙 M) Γ 0 k)) z)=0
  rw [NestedCarrierResolution.forgetRaw_horizontal,LinearMap.zero_apply,map_zero]

theorem forget_vertical (k : ℕ) (q : Group G room 0 (k+1)) :
    forget G room k (vertical G room 0 k q)=RelativeSmallChains.fullBoundary G k (forget G room (k+1) q) := by
  obtain ⟨z,rfl⟩ := project_surjective G room 0 (k+1) q
  exact congrArg (RelativeSmallChains.fullProjection G k)
    (DFunLike.congr_fun (NestedCarrierResolution.forgetRaw_vertical (𝟙 M) Γ k) z)

def augmentAt (n : ℕ) : diagonal G room n →ₗ[ℤ] RelativeSmallChains.FullGroup G n :=
  (forget G room n).comp (((LinearMap.proj n).comp (LinearMap.proj 0)).comp (diagonal G room n).subtype)

/-- The augmentation goes directly to the same quotient by chains in G. -/
def augmentation : total G room ⟶ RelativeSmallChains.fullComplex G :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (augmentAt G room n)) (fun k => by
    rw [total_d,RelativeSmallChains.fullComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change RelativeSmallChains.fullBoundary G k (forget G room (k+1) (z.val 0 (k+1)))=
      forget G room k (horizontal G room 0 k (z.val 1 k)+((-1:ℤ)^0) • vertical G room 0 k (z.val 0 (k+1)))
    rw [pow_zero,one_smul,map_add,forget_horizontal,zero_add,forget_vertical])

/-- The final codomain is the library singular relative complex of the
original ambient pair, without choosing a new homology module. -/
def nativeAugmentation : total G room ⟶ nativeRelative (TopPair.ofSubset G) :=
  augmentation G room ≫ (RelativeSmallChains.nativeIso G).inv

section LocalInsertions

/-- The first room carries its actual good subspace. -/
abbrev RoomAt (v : Flag I r) := TopCat.of (room (v 0))

def localGood (v : Flag I r) : Set (RoomAt room v) := {x | x.val∈G}

theorem attach_preserves (v : Flag I r) (z : SingularChain (RoomAt room v) k)
    (hz : z∈inside (RoomAt room v) (localGood G room v) k) :
    NestedCarrierResolution.attach (𝟙 M) Γ v k z∈dropped G room r k := by
  refine map_supported {s : Simplex (RoomAt room v) k |
      range (TopCat.toSSetObjEquiv (RoomAt room v) _ s)⊆localGood G room v}
    (dropped G room r k) (NestedCarrierResolution.attach (𝟙 M) Γ v k) ?_ z hz
  intro σ hσ
  refine Eq.mpr (congrArg (fun x : Raw room r k => x ∈ dropped G room r k)
    (NestedCarrierResolution.attach_atom (𝟙 M) Γ v σ)) ?_
  refine gen_good G room (NestedCarrierResolution.labelAtom (𝟙 M) Γ v σ) ?_
  rintro _ ⟨u,rfl⟩
  change TopCat.toSSetObjEquiv M _ (SignedSingular.post (SupportedSingular.embed (room (v 0))) σ) u ∈ G
  rw [SignedSingular.post_map]
  exact hσ (mem_range_self u)

/-- Inserting a local relative chain retains its whole original flag. -/
def localInsert (v : Flag I r) (k : ℕ) :
    RelativeSmallChains.FullGroup (localGood G room v) k →ₗ[ℤ] Group G room r k :=
  (inside (RoomAt room v) (localGood G room v) k).mapQ (dropped G room r k)
    (NestedCarrierResolution.attach (𝟙 M) Γ v k) (attach_preserves G room v)

theorem localInsert_project (v : Flag I r) (z : SingularChain (RoomAt room v) k) :
    localInsert G room v k (RelativeSmallChains.fullProjection (localGood G room v) k z)=
      project G room r k (NestedCarrierResolution.attach (𝟙 M) Γ v k z) := rfl

theorem localInsert_vertical (v : Flag I r)
    (z : RelativeSmallChains.FullGroup (localGood G room v) (k+1)) :
    vertical G room r k (localInsert G room v (k+1) z)=
      localInsert G room v k (RelativeSmallChains.fullBoundary (localGood G room v) k z) := by
  obtain ⟨a,rfl⟩ := (inside (RoomAt room v) (localGood G room v) (k+1)).mkQ_surjective z
  change project G room r k
      (NestedCarrierResolution.vertical (𝟙 M) Γ r k (NestedCarrierResolution.attach (𝟙 M) Γ v (k+1) a))=
    project G room r k
      (NestedCarrierResolution.attach (𝟙 M) Γ v k (differential (RoomAt room v) k a))
  exact congrArg (project G room r k) (NestedCarrierResolution.attach_vertical (𝟙 M) Γ v a)

/-- A local ambient inclusion preserves exactly the original good relation. -/
theorem localPush_preserves (v : Flag I r) (z : SingularChain (RoomAt room v) k)
    (hz : z∈inside (RoomAt room v) (localGood G room v) k) :
    SignedSingular.push (SupportedSingular.embed (room (v 0))) k z∈inside M G k := by
  exact SignedCoverNaturality.ordinary_push_inside (SupportedSingular.embed (room (v 0)))
    (localGood G room v) G (fun _ hx => hx) z hz

def localPush (v : Flag I r) (k : ℕ) :
    RelativeSmallChains.FullGroup (localGood G room v) k →ₗ[ℤ] RelativeSmallChains.FullGroup G k :=
  (inside (RoomAt room v) (localGood G room v) k).mapQ (inside M G k)
    (SignedSingular.push (SupportedSingular.embed (room (v 0))) k) (localPush_preserves G room v)

theorem localPush_project (v : Flag I r) (z : SingularChain (RoomAt room v) k) :
    localPush G room v k (RelativeSmallChains.fullProjection (localGood G room v) k z)=
      RelativeSmallChains.fullProjection G k
        (SignedSingular.push (SupportedSingular.embed (room (v 0))) k z) := rfl

theorem localPush_vertical (v : Flag I r)
    (z : RelativeSmallChains.FullGroup (localGood G room v) (k+1)) :
    RelativeSmallChains.fullBoundary G k (localPush G room v (k+1) z)=
      localPush G room v k (RelativeSmallChains.fullBoundary (localGood G room v) k z) := by
  obtain ⟨a,rfl⟩ := (inside (RoomAt room v) (localGood G room v) (k+1)).mkQ_surjective z
  exact congrArg (RelativeSmallChains.fullProjection G k)
    (SignedSingular.push_differential (SupportedSingular.embed (room (v 0))) a).symm

def localInclude (v : Flag I r) :
    RelativeSmallChains.fullComplex (localGood G room v) ⟶ RelativeSmallChains.fullComplex G :=
  ChainComplex.ofHom (fun k => ModuleCat.ofHom (localPush G room v k)) (fun k => by
    rw [RelativeSmallChains.fullComplex_d,RelativeSmallChains.fullComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact localPush_vertical G room v)

theorem forget_localInsert (v : Flag I 0) (z : RelativeSmallChains.FullGroup (localGood G room v) k) :
    forget G room k (localInsert G room v k z)=localPush G room v k z := by
  obtain ⟨a,rfl⟩ := (inside (RoomAt room v) (localGood G room v) k).mkQ_surjective z
  exact congrArg (RelativeSmallChains.fullProjection G k)
    (NestedCarrierResolution.attach_forget (𝟙 M) Γ v a)

/-- The original relative complex of each first room is identified
with its literal quotient before it enters a flagged target chain. -/
def localRelativeIso (v : Flag I r) :
    relative (TopPair.ofSubset (localGood G room v)) ≅ RelativeSmallChains.fullComplex (localGood G room v) :=
  relativeIso (TopPair.ofSubset (localGood G room v)) ≪≫ RelativeSmallChains.nativeIso (localGood G room v)

def relativeInsert (v : Flag I r) (k : ℕ) :
    (relative (TopPair.ofSubset (localGood G room v))).X k →ₗ[ℤ] Group G room r k :=
  (localInsert G room v k).comp (((localRelativeIso G room v).hom.f k).hom)

def localPairMap (v : Flag I r) :
    TopPair.ofSubset (localGood G room v) ⟶ TopPair.ofSubset G :=
  RelativeMapNaturality.pairMap (SupportedSingular.embed (room (v 0)))
    (localGood G room v) G (fun _ hx => hx)

/-- The local insertion uses the actual original pair inclusion after
the two canonical quotient identifications. -/
theorem localInclude_natural (v : Flag I r) :
    relativeMap (localPairMap G room v) ≫
        (relativeIso (TopPair.ofSubset G) ≪≫ RelativeSmallChains.nativeIso G).hom=
      (localRelativeIso G room v).hom ≫ localInclude G room v := by
  have hnative : nativeMap (localPairMap G room v) ≫ (RelativeSmallChains.nativeIso G).hom=
      (RelativeSmallChains.nativeIso (localGood G room v)).hom ≫ localInclude G room v :=
    RelativeMapNaturality.original_natural (SupportedSingular.embed (room (v 0)))
      (localGood G room v) G (fun _ hx => hx)
  change relativeMap (localPairMap G room v) ≫ (relativeIso (TopPair.ofSubset G)).hom ≫
      (RelativeSmallChains.nativeIso G).hom=
    ((relativeIso (TopPair.ofSubset (localGood G room v))).hom ≫
      (RelativeSmallChains.nativeIso (localGood G room v)).hom) ≫ localInclude G room v
  rw [← Category.assoc,relative_natural,Category.assoc,hnative,Category.assoc]

theorem forget_relativeInsert (v : Flag I 0)
    (z : (relative (TopPair.ofSubset (localGood G room v))).X k) :
    forget G room k (relativeInsert G room v k z)=
      ((relativeIso (TopPair.ofSubset G) ≪≫ RelativeSmallChains.nativeIso G).hom.f k)
        ((relativeMap (localPairMap G room v)).f k z) := by
  apply (forget_localInsert G room v _).trans
  exact (congrArg (fun f : relative (TopPair.ofSubset (localGood G room v)) ⟶
    RelativeSmallChains.fullComplex G => f.f k z) (localInclude_natural G room v)).symm

theorem relativeInsert_vertical (v : Flag I r)
    (z : (relative (TopPair.ofSubset (localGood G room v))).X (k+1)) :
    vertical G room r k (relativeInsert G room v (k+1) z)=
      relativeInsert G room v k ((relative (TopPair.ofSubset (localGood G room v))).d (k+1) k z) := by
  apply (localInsert_vertical G room v _).trans
  apply congrArg (localInsert G room v k)
  exact (RelativeSmallChains.full_d_apply (localGood G room v) k _).symm.trans
    (congrArg (fun f : (relative (TopPair.ofSubset (localGood G room v))).X (k+1) ⟶
      (RelativeSmallChains.fullComplex (localGood G room v)).X k => f z)
      ((localRelativeIso G room v).hom.comm (k+1) k))

end LocalInsertions

#print axioms horizontal_squared
#print axioms vertical_squared
#print axioms augmentation
#print axioms nativeAugmentation
#print axioms relativeInsert_vertical
#print axioms forget_localInsert
#print axioms localInclude_natural

end CriticalEmbedding.Coefficients.RelativeCarrierResolution
