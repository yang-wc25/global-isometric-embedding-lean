import CriticalEmbedding.Coefficients.RelativeSmallChains
import CriticalEmbedding.Coefficients.SignedSupportExcision
import Mathlib.Algebra.Homology.HomologySequence

/-!
# The relative two-open gluing sequence on original chains

For an arbitrary subspace A, the supported relative groups for U, V and
their intersection form the actual short exact sequence of complexes.
Exactness in the middle is proved by cutting singular generators before
passing to the quotient; quotient exactness is not assumed. The resulting
connecting map is transported to the original topological relative pairs.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.RelativeCoverSequence

open CategoryTheory CategoryTheory.Limits HomologicalComplex Function Set
open SingularSubdivision.Realization SingularSubdivision.SmallChains TwoOpenExcision
open SingularChainComparison SupportedSingular

variable {X : TopCat.{0}} {k : ℕ}

def patchMap {U V : Set X} (h : U⊆V) (A : Set X) (k : ℕ) :
    RelativeGroup U A k →ₗ[ℤ] RelativeGroup V A k :=
  (dropped U A k).mapQ _ (subIncl h k) (fun _ hc => hc)

theorem patchMap_project {U V : Set X} (h : U⊆V) (A : Set X) (k : ℕ) (c : inside X U k) :
    patchMap h A k ((dropped U A k).mkQ c)=(dropped V A k).mkQ (subIncl h k c) := rfl

theorem patchMap_injective {U V : Set X} (h : U⊆V) (A : Set X) (k : ℕ) :
    Injective (patchMap h A k) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro q hq
  obtain ⟨c,rfl⟩ := (dropped U A k).mkQ_surjective q
  change (dropped V A k).mkQ (subIncl h k c)=0 at hq
  have hc' : subIncl h k c∈dropped V A k :=
    (Submodule.Quotient.mk_eq_zero (dropped V A k)).mp hq
  have hc : c∈dropped U A k := hc'
  exact (Submodule.mem_bot ℤ).mpr ((Submodule.Quotient.mk_eq_zero (dropped U A k)).mpr hc)

def patchInclusion {U V : Set X} (h : U⊆V) (A : Set X) :
    quotientComplex U A ⟶ quotientComplex V A :=
  ChainComplex.ofHom (fun k => ModuleCat.ofHom (patchMap h A k)) (fun k => by
    rw [quotientComplex_d,quotientComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    change ∀ q : RelativeGroup U A (k+1), _
    intro q
    obtain ⟨c,rfl⟩ := (dropped U A (k+1)).mkQ_surjective q
    rfl)

theorem patchBoundary_squared (U A : Set X) (k : ℕ) (q : RelativeGroup U A (k+2)) :
    diffQ U A k (diffQ U A (k+1) q)=0 := by
  obtain ⟨c,rfl⟩ := (dropped U A (k+2)).mkQ_surjective q
  rw [diffQ_mk,diffQ_mk]
  have h : subD U k (subD U (k+1) c)=0 := Subtype.ext (differential_squared X k c.val)
  rw [h,map_zero]

variable (U V A : Set X)

abbrev DoubleGroup (k : ℕ) := RelativeGroup U A k × RelativeGroup V A k

def doubleBoundary (k : ℕ) : DoubleGroup U V A (k+1) →ₗ[ℤ] DoubleGroup U V A k where
  toFun q := (diffQ U A k q.1,diffQ V A k q.2)
  map_add' q r := Prod.ext ((diffQ U A k).map_add q.1 r.1) ((diffQ V A k).map_add q.2 r.2)
  map_smul' z q := Prod.ext ((diffQ U A k).map_smul z q.1) ((diffQ V A k).map_smul z q.2)

def doubleComplex : ChainComplex IntMod ℕ :=
  ChainComplex.of (fun k => ModuleCat.of ℤ (DoubleGroup U V A k))
    (fun k => ModuleCat.ofHom (doubleBoundary U V A k)) (fun k => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      change ∀ q : DoubleGroup U V A (k+2), _
      intro q
      exact Prod.ext (patchBoundary_squared U A k q.1) (patchBoundary_squared V A k q.2))

theorem doubleComplex_d (k : ℕ) :
    (doubleComplex U V A).d (k+1) k=ModuleCat.ofHom (doubleBoundary U V A k) :=
  ChainComplex.of_d (fun j : ℕ => ModuleCat.of ℤ (DoubleGroup U V A j))
    (fun j : ℕ => ModuleCat.ofHom (doubleBoundary U V A j)) k

def overlapMap (k : ℕ) : RelativeGroup (U∩V) A k →ₗ[ℤ] DoubleGroup U V A k :=
  (patchMap (inter_subset_left : U∩V⊆U) A k).prod
    (-patchMap (inter_subset_right : U∩V⊆V) A k)

def leftIntoSmall (k : ℕ) : inside X U k →ₗ[ℤ] small X (pairCover U V) k :=
  Submodule.inclusion (by rw [TwoOpenExcision.small_pair]; exact le_sup_left)

def rightIntoSmall (k : ℕ) : inside X V k →ₗ[ℤ] small X (pairCover U V) k :=
  Submodule.inclusion (by rw [TwoOpenExcision.small_pair]; exact le_sup_right)

def leftMap (k : ℕ) : RelativeGroup U A k →ₗ[ℤ] RelativeSmallChains.SmallGroup (pairCover U V) A k :=
  (dropped U A k).mapQ _ (leftIntoSmall U V k) (fun _ h => h)

def rightMap (k : ℕ) : RelativeGroup V A k →ₗ[ℤ] RelativeSmallChains.SmallGroup (pairCover U V) A k :=
  (dropped V A k).mapQ _ (rightIntoSmall U V k) (fun _ h => h)

def additionMap (k : ℕ) : DoubleGroup U V A k →ₗ[ℤ] RelativeSmallChains.SmallGroup (pairCover U V) A k :=
  (leftMap U V A k).comp (LinearMap.fst ℤ _ _) +
    (rightMap U V A k).comp (LinearMap.snd ℤ _ _)

def addedChain (k : ℕ) (a : inside X U k) (b : inside X V k) : small X (pairCover U V) k :=
  leftIntoSmall U V k a+rightIntoSmall U V k b

theorem additionMap_project (k : ℕ) (a : inside X U k) (b : inside X V k) :
    additionMap U V A k ((dropped U A k).mkQ a,(dropped V A k).mkQ b)=
      RelativeSmallChains.smallProjection (pairCover U V) A k (addedChain U V k a b) := by
  change RelativeSmallChains.smallProjection (pairCover U V) A k (leftIntoSmall U V k a)+
      RelativeSmallChains.smallProjection (pairCover U V) A k (rightIntoSmall U V k b)=_
  exact (map_add (RelativeSmallChains.smallProjection (pairCover U V) A k) _ _).symm

theorem addition_overlap (k : ℕ) (q : RelativeGroup (U∩V) A k) :
    additionMap U V A k (overlapMap U V A k q)=0 := by
  obtain ⟨c,rfl⟩ := (dropped (U∩V) A k).mkQ_surjective q
  change RelativeSmallChains.smallProjection (pairCover U V) A k
      (leftIntoSmall U V k (subIncl inter_subset_left k c))+
    rightMap U V A k (-((dropped V A k).mkQ (subIncl inter_subset_right k c)))=0
  rw [map_neg]
  exact add_neg_cancel _

theorem overlap_injective (k : ℕ) : Injective (overlapMap U V A k) := by
  intro a b h
  exact patchMap_injective (inter_subset_left : U∩V⊆U) A k (congrArg Prod.fst h)

theorem addition_surjective (k : ℕ) : Surjective (additionMap U V A k) := by
  intro q
  obtain ⟨c,rfl⟩ := (RelativeSmallChains.dropped (pairCover U V) A k).mkQ_surjective q
  let z : SingularChain X k := c.val
  have hc : z∈small X (pairCover U V) k := c.property
  rw [TwoOpenExcision.small_pair] at hc
  obtain ⟨a,ha,b,hb,eq⟩ := Submodule.mem_sup.mp hc
  refine ⟨((dropped U A k).mkQ ⟨a,ha⟩,(dropped V A k).mkQ ⟨b,hb⟩),?_⟩
  rw [additionMap_project]
  exact congrArg (RelativeSmallChains.smallProjection (pairCover U V) A k) (Subtype.ext eq)

/-- The representative in the overlap is minus the first-open-set cut
of the second representative. The two errors are cuts of the same chain
in A. This works for arbitrary A and without openness assumptions. -/
theorem relative_exact (k : ℕ) : Function.Exact (overlapMap U V A k) (additionMap U V A k) := by
  rintro ⟨qa,qb⟩
  obtain ⟨a,rfl⟩ := (dropped U A k).mkQ_surjective qa
  obtain ⟨b,rfl⟩ := (dropped V A k).mkQ_surjective qb
  constructor
  · intro hz
    rw [additionMap_project] at hz
    have hab' : addedChain U V k a b∈RelativeSmallChains.dropped (pairCover U V) A k :=
      (Submodule.Quotient.mk_eq_zero (RelativeSmallChains.dropped (pairCover U V) A k)).mp hz
    have hab : a.val+b.val∈inside X A k := hab'
    have hcut : SignedExcision.cut U k (a.val+b.val)∈inside X A k :=
      in_mono inter_subset_right (SignedExcision.cut_inter U A _ hab)
    let c : inside X (U∩V) k := ⟨-SignedExcision.cut U k b.val,
      (inside X (U∩V) k).neg_mem (SignedExcision.cut_inter U V b.val b.property)⟩
    refine ⟨(dropped (U∩V) A k).mkQ c,Prod.ext ?_ ?_⟩
    · change (dropped U A k).mkQ (subIncl inter_subset_left k c)=(dropped U A k).mkQ a
      apply (Submodule.Quotient.eq _).mpr
      change c.val-a.val∈inside X A k
      have he : c.val-a.val= -SignedExcision.cut U k (a.val+b.val) := by
        dsimp [c]
        rw [map_add,SignedExcision.cut_fixed U a.val a.property]
        abel
      rw [he]
      exact (inside X A k).neg_mem hcut
    · change -((dropped V A k).mkQ (subIncl inter_subset_right k c))=(dropped V A k).mkQ b
      rw [← map_neg]
      apply (Submodule.Quotient.eq _).mpr
      change -c.val-b.val∈inside X A k
      have he : -c.val-b.val=SignedExcision.cut U k (a.val+b.val)-(a.val+b.val) := by
        dsimp [c]
        rw [map_add,SignedExcision.cut_fixed U a.val a.property]
        abel
      rw [he]
      exact (inside X A k).sub_mem hcut hab
  · rintro ⟨c,hc⟩
    rw [← hc]
    exact addition_overlap U V A k c

def overlapComplex : quotientComplex (U∩V) A ⟶ doubleComplex U V A :=
  ChainComplex.ofHom (fun k => ModuleCat.ofHom (overlapMap U V A k)) (fun k => by
    rw [quotientComplex_d,doubleComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    change ∀ q : RelativeGroup (U∩V) A (k+1), _
    intro q
    obtain ⟨c,rfl⟩ := (dropped (U∩V) A (k+1)).mkQ_surjective q
    apply Prod.ext
    · rfl
    · change diffQ V A k (-((dropped V A (k+1)).mkQ (subIncl inter_subset_right (k+1) c)))=
        -((dropped V A k).mkQ (subIncl inter_subset_right k (subD (U∩V) k c)))
      rw [map_neg,diffQ_mk]
      rfl)

def additionComplex : doubleComplex U V A ⟶ RelativeSmallChains.smallComplex (pairCover U V) A :=
  ChainComplex.ofHom (fun k => ModuleCat.ofHom (additionMap U V A k)) (fun k => by
    rw [doubleComplex_d,RelativeSmallChains.smallComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    change ∀ q : DoubleGroup U V A (k+1), _
    rintro ⟨qa,qb⟩
    obtain ⟨a,rfl⟩ := (dropped U A (k+1)).mkQ_surjective qa
    obtain ⟨b,rfl⟩ := (dropped V A (k+1)).mkQ_surjective qb
    change RelativeSmallChains.smallBoundary (pairCover U V) A k
        (additionMap U V A (k+1) ((dropped U A (k+1)).mkQ a,(dropped V A (k+1)).mkQ b))=
      additionMap U V A k (diffQ U A k ((dropped U A (k+1)).mkQ a),
        diffQ V A k ((dropped V A (k+1)).mkQ b))
    rw [additionMap_project,RelativeSmallChains.smallBoundary_project,diffQ_mk,diffQ_mk,additionMap_project]
    apply congrArg (RelativeSmallChains.smallProjection (pairCover U V) A k)
    apply Subtype.ext
    exact (differential X k).map_add a.val b.val)

theorem overlap_addition : overlapComplex U V A ≫ additionComplex U V A=0 := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  exact LinearMap.ext (addition_overlap U V A k)

def sequence : ShortComplex (ChainComplex IntMod ℕ) :=
  ShortComplex.mk (overlapComplex U V A) (additionComplex U V A) (overlap_addition U V A)

theorem sequence_shortExact : (sequence U V A).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro k
  exact ModuleCat.shortComplex_shortExact _ (relative_exact U V A k)
    (overlap_injective U V A k) (addition_surjective U V A k)

def connecting (k : ℕ) :
    (RelativeSmallChains.smallComplex (pairCover U V) A).homology (k+1) ⟶
      (quotientComplex (U∩V) A).homology k :=
  (sequence_shortExact U V A).δ (k+1) k rfl

theorem connecting_overlap (k : ℕ) :
    connecting U V A k ≫ homologyMap (overlapComplex U V A) k=0 :=
  (sequence_shortExact U V A).δ_comp (k+1) k rfl

theorem addition_connecting (k : ℕ) :
    homologyMap (additionComplex U V A) (k+1) ≫ connecting U V A k=0 :=
  (sequence_shortExact U V A).comp_δ (k+1) k rfl

theorem exact_intersection (k : ℕ) :
    (ShortComplex.mk (connecting U V A k) (homologyMap (overlapComplex U V A) k)
      (connecting_overlap U V A k)).Exact :=
  (sequence_shortExact U V A).homology_exact₁ (k+1) k rfl

theorem exact_double (k : ℕ) :
    (ShortComplex.mk (homologyMap (overlapComplex U V A) k) (homologyMap (additionComplex U V A) k)
      (by rw [← homologyMap_comp,overlap_addition,homologyMap_zero])).Exact :=
  (sequence_shortExact U V A).homology_exact₂ k

theorem exact_cover (k : ℕ) :
    (ShortComplex.mk (homologyMap (additionComplex U V A) (k+1)) (connecting U V A k)
      (addition_connecting U V A k)).Exact :=
  (sequence_shortExact U V A).homology_exact₃ (k+1) k rfl

omit V in
def patchDegreeEquiv (k : ℕ) : RelativeGroup U (U∩A) k ≃ₗ[ℤ] RelativeGroup U A k where
  toLinearMap := (dropped U (U∩A) k).mapQ _ LinearMap.id
    (fun _ h => in_mono inter_subset_right h)
  invFun := (dropped U A k).mapQ _ LinearMap.id (fun c hc => by
    change c.val∈inside X (U∩A) k
    rw [in_inter]
    exact ⟨c.property,hc⟩)
  left_inv q := by obtain ⟨c,rfl⟩ := (dropped U (U∩A) k).mkQ_surjective q; rfl
  right_inv q := by obtain ⟨c,rfl⟩ := (dropped U A k).mkQ_surjective q; rfl

omit V in
def patchComplexIso : quotientComplex U (U∩A) ≅ quotientComplex U A :=
  HomologicalComplex.Hom.isoOfComponents (fun k => (patchDegreeEquiv U A k).toModuleIso) (by
    intro i j h
    obtain rfl : j+1=i := h
    rw [quotientComplex_d,quotientComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    change ∀ q : RelativeGroup U (U∩A) (j+1), _
    intro q
    obtain ⟨c,rfl⟩ := (dropped U (U∩A) (j+1)).mkQ_surjective q
    rfl)

omit V in
def originalPatchIso : nativeRelative (actualPair (inter_subset_left : U∩A⊆U)) ≅ quotientComplex U A :=
  actualRelativeIso inter_subset_left ≪≫ patchComplexIso U A

omit V in
def originalPatchHomologyIso (k : ℕ) :
    (LocalRelativeHomology.integral k).obj (actualPair (inter_subset_left : U∩A⊆U)) ≅
      (quotientComplex U A).homology k :=
  (HomologicalComplex.homologyFunctor IntMod _ k).mapIso (originalPatchIso U A)

theorem pair_open (hU : IsOpen U) (hV : IsOpen V) : ∀ j,IsOpen (pairCover U V j) := by
  rintro (_|_) <;> assumption

theorem pair_cover (cover : U∪V=univ) : ∀ x : X,∃ j,x∈pairCover U V j := by
  intro x
  have h : x∈U∪V := cover.symm ▸ mem_univ x
  rcases h with h|h
  · exact ⟨false,h⟩
  · exact ⟨true,h⟩

/-- The connecting map has the original pair (X,A) as source and the
actual pair in U∩V as target. It is induced by the proved relative
short exact sequence, not an independently chosen map. -/
def originalConnecting (hU : IsOpen U) (hV : IsOpen V) (cover : U∪V=univ) (k : ℕ) :
    (LocalRelativeHomology.integral (k+1)).obj (TopPair.ofSubset A) ⟶
      (LocalRelativeHomology.integral k).obj
        (actualPair (inter_subset_left : (U∩V)∩A⊆U∩V)) :=
  (RelativeSmallChains.originalSmallHomologyIso (pairCover U V) A
    (pair_open U V hU hV) (pair_cover U V cover) (k+1)).inv ≫
      connecting U V A k ≫ (originalPatchHomologyIso (U∩V) A k).inv

theorem originalConnecting_square (hU : IsOpen U) (hV : IsOpen V) (cover : U∪V=univ) (k : ℕ) :
    (RelativeSmallChains.originalSmallHomologyIso (pairCover U V) A
      (pair_open U V hU hV) (pair_cover U V cover) (k+1)).hom ≫
        originalConnecting U V A hU hV cover k ≫ (originalPatchHomologyIso (U∩V) A k).hom=
      connecting U V A k := by
  simp [originalConnecting,Category.assoc]

#print axioms patchMap_injective
#print axioms relative_exact
#print axioms sequence_shortExact
#print axioms exact_cover
#print axioms originalPatchIso
#print axioms originalConnecting_square

end CriticalEmbedding.Coefficients.RelativeCoverSequence
