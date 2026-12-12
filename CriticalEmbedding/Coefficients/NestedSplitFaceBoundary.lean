import CriticalEmbedding.Coefficients.NestedFlagCuts
import CriticalEmbedding.Coefficients.RelativeFlagFaces

/-! The ordered cut identities in the original relative carrier groups.
Every shortened head is evaluated after inclusion from the original
sheet. Every shortened tail receives the original relative chain in its
own first room. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.NestedSplitBoundary

open CategoryTheory HomologicalComplex Set Function
open NestedNormalFlags NestedCarrierResolution NestedThomTargetLifts NestedFlagCuts
open SingularSubdivision.Realization SignedSingular SignedSubspaceChains SingularChainComparison
open scoped Classical BigOperators

variable {I : Type} [Preorder I] {X M : TopCat.{0}} (τ : X ⟶ X) («G» : Set M)
  (N : I →o Carrier τ M) {a b r k m j : ℕ}

local notation "R" => rooms τ N

private theorem agreeOnCutLabels {B : Type*} [AddCommGroup B] [Module ℤ B] (f g : Raw τ N r k →ₗ[ℤ] B)
    (h : ∀ (v : Flag I r) (z : SingularChain (SheetAt τ N v) k),
      f (attach τ N v k z)=g (attach τ N v k z)) : f=g := by
  apply Finsupp.lhom_ext
  intro s a
  have ha : Finsupp.single s a=a • gen τ N s := by simp [gen,Finsupp.smul_single]
  rw [ha,map_zsmul,map_zsmul,← attach_lift τ N s,h]

private theorem hom_sum_apply {U V : SingularChainComparison.IntMod} {L : Type*}
    (S : Finset L) (f : L → (U ⟶ V)) (x : U) :
    (∑ i∈S,f i) x=∑ i∈S,f i x := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S ni ih =>
    rw [Finset.sum_insert ni,Finset.sum_insert ni]
    change f i x+(∑ j∈S,f j) x=_
    rw [ih]

private def evaluateThen {U V : SingularChainComparison.IntMod} {W : Type*}
    [AddCommGroup W] [Module ℤ W] (g : V →ₗ[ℤ] W) (x : U) : (U ⟶ V) →+ W where
  toFun f := g (f x)
  map_zero' := g.map_zero
  map_add' f h := g.map_add (f x) (h x)

def read (A : NestedNormalFlags.Array τ «G» N a k m) (i : I) (x : (source τ (N i)).X k)
    (p : Flag I a) (t : Flag I b) : RelativeCarrierResolution.Group «G» R b m :=
  RelativeCarrierResolution.relativeInsert «G» R t m ((readIn τ «G» N A i (t 0) p) x)

theorem read_prefix_faces (A : NestedNormalFlags.Array τ «G» N a k m) (i : I) (x : (source τ (N i)).X k)
    (p : Flag I (a+1)) (t : Flag I b) (lo : i≤p 0) (hi : p (Fin.last (a+1))≤t 0) :
    read τ «G» N (coboundary τ «G» N A) i x p t=
      ∑ j : Fin (a+2),((-1:ℤ)^j.val) • read τ «G» N A i x («omit» p j) t := by
  unfold read
  rw [readIn_coboundary τ «G» N A (a := i) (b := t 0) p lo hi]
  change RelativeCarrierResolution.relativeInsert «G» R t m ((∑ j : Fin (a+2),((-1:ℤ)^j.val) • readIn τ «G» N A i (t 0) («omit» p j)) x)=_
  rw [hom_sum_apply,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  let e := evaluateThen (U := (source τ (N i)).X k)
    (V := (relative (region τ «G» (N (t 0)))).X m)
    (RelativeCarrierResolution.relativeInsert «G» R t m) x
  exact map_zsmul e ((-1:ℤ)^j.val) (readIn τ «G» N A i (t 0) («omit» p j))

theorem readIn_right (A : NestedNormalFlags.Array τ «G» N a k m) (i d e : I) (p : Flag I a)
    (lo : i≤p 0) (hi : p (Fin.last a)≤d) (de : d≤e) (x : (source τ (N i)).X k) :
    (relativeMap (regionMap τ «G» (N.monotone de))).f m ((readIn τ «G» N A i d p) x)=
      (readIn τ «G» N A i e p) x := by
  rw [readIn_of_bounds τ «G» N A p lo hi,readIn_of_bounds τ «G» N A p lo (hi.trans de)]
  change (relativeMap (regionMap τ «G» (N.monotone de))).f m
      ((relativeMap (regionMap τ «G» (N.monotone hi))).f m
        (A p ((sourceMap τ (N.monotone lo)).f k x)))=_
  rw [←NormalChains.relative_comp_apply,← region_comp τ «G» (N.monotone hi) (N.monotone de)] <;> rfl

theorem readIn_left (A : NestedNormalFlags.Array τ «G» N a k m) (i l e : I) (p : Flag I a)
    (il : i≤l) (lo : l≤p 0) (hi : p (Fin.last a)≤e) (x : (source τ (N i)).X k) :
    (readIn τ «G» N A l e p) ((sourceMap τ (N.monotone il)).f k x)=
      (readIn τ «G» N A i e p) x := by
  rw [readIn_of_bounds τ «G» N A p lo hi,readIn_of_bounds τ «G» N A p (il.trans lo) hi]
  change (relativeMap (regionMap τ «G» (N.monotone hi))).f m
      (A p ((sourceMap τ (N.monotone lo)).f k ((sourceMap τ (N.monotone il)).f k x)))=_
  have eq := congrArg (fun f : source τ (N i) ⟶ source τ (N (p 0)) => f.f k x)
    (source_comp τ (N.monotone il) (N.monotone lo))
  exact congrArg (fun y => (relativeMap (regionMap τ «G» (N.monotone hi))).f m (A p y)) eq.symm

theorem facetPair_actual (t : Flag I (b+1)) (j : Fin (b+2)) :
    RelativeCarrierResolution.facetPairMap «G» R t j=
      regionMap τ «G» (N.monotone (first_le_omit t j)) := by
  apply MorphismProperty.Arrow.Hom.ext <;> apply TopCat.ext <;> intro z <;> rfl

theorem read_tail_faces (A : NestedNormalFlags.Array τ «G» N a k m) (i : I) (x : (source τ (N i)).X k)
    (p : Flag I a) (t : Flag I (b+1)) (lo : i≤p 0) (hi : p (Fin.last a)≤t 0) :
    RelativeCarrierResolution.horizontal «G» R b m (read τ «G» N A i x p t)=
      ∑ j : Fin (b+2),((-1:ℤ)^j.val) • read τ «G» N A i x p («omit» t j) := by
  unfold read
  rw [RelativeCarrierResolution.relativeInsert_horizontal]
  apply Finset.sum_congr rfl
  intro j _
  rw [facetPair_actual τ «G» N t j]
  exact congrArg (fun u => ((-1:ℤ)^j.val) •
    RelativeCarrierResolution.relativeInsert «G» R («omit» t j) m u)
      (readIn_right τ «G» N A i (t 0) ((«omit» t j) 0) p lo hi (first_le_omit t j) x)

theorem cut_at_label (A : NestedNormalFlags.Array τ «G» N a k m) (v : Flag I (a+b))
    (z : SingularChain (SheetAt τ N v) k) :
    read τ «G» N A (v 0) (projection (sideDeck τ N v) k z) (front a b v) (tailFlag a b v)=
      splitAt τ «G» N A v z := by
  have e := (readIn_of_bounds τ «G» N A (front a b v) (le_refl _) (le_refl _)).trans
    (include_identity τ «G» (A (front a b v)))
  exact congrArg (fun f : Entry τ «G» k m (N (front a b v 0)) (N (front a b v (Fin.last a))) =>
    RelativeCarrierResolution.relativeInsert «G» R (tailFlag a b v) m
      (f (projection (sideDeck τ N v) k z))) e

private theorem block_start (v : Flag I r) (s l : ℕ) (h : s+l≤r) :
    block v s l h 0=v ⟨s,by omega⟩ := rfl

private theorem block_end (v : Flag I r) (s l : ℕ) (h : s+l≤r) :
    block v s l h (Fin.last l)=v ⟨s+l,by omega⟩ := rfl

/-- Equality on the actual first sheet, with its original transition
map at the first face and the map of pairs at every changed last room.
No naturality of the chosen higher normal operators is required. -/
theorem labelled_cut_boundary (A : NestedNormalFlags.Array τ «G» N a k m) (v : Flag I (a+b+1))
    (x : (source τ (N (v 0))).X k) :
    (cutSign (a+1) b * (-1)^b) •
      read τ «G» N (coboundary τ «G» N A) (v 0) x
        (block v 0 (a+1) (by omega)) (block v (a+1) b (by omega))+
    cutSign a (b+1) • RelativeCarrierResolution.horizontal «G» R b m (read τ «G» N A (v 0) x
        (block v 0 a (by omega)) (block v a (b+1) (by omega)))=
    cutSign a b • (∑ i : Fin (a+b+2),((-1:ℤ)^i.val) •
      read τ «G» N A (v 0) x (front a b («omit» v i)) (tailFlag a b («omit» v i))) := by
  rw [read_prefix_faces τ «G» N A (v 0) x _ _ (by rw [block_start]; rfl)
    (by rw [block_end,block_start]; apply v.monotone; change 0+(a+1)≤a+1; omega),
    read_tail_faces τ «G» N A (v 0) x _ _ (by rw [block_start]; rfl)
      (by rw [block_end,block_start]; apply v.monotone; change 0+a≤a; omega)]
  exact flag_cut_boundary a b v (read τ «G» N A (v 0) x)

theorem face_read (A : NestedNormalFlags.Array τ «G» N a k m) (v : Flag I (a+b+1)) (i : Fin (a+b+2))
    (z : SingularChain (SheetAt τ N v) k) :
    read τ «G» N A (v 0) (projection (sideDeck τ N v) k z)
        (front a b («omit» v i)) (tailFlag a b («omit» v i))=
      splitAt τ «G» N A («omit» v i) (push (facetMap τ N v i) k z) := by
  let w := «omit» v i
  let x := projection (sideDeck τ N v) k z
  have move : (sourceMap τ (N.monotone (first_le_omit v i))).f k x=
      projection (sideDeck τ N w) k (push (facetMap τ N v i) k z) := rfl
  have eq := readIn_left τ «G» N A (v 0) (w 0) (tailFlag a b w 0) (front a b w)
    (first_le_omit v i) (le_refl _) (le_refl _) x
  refine Eq.trans ?_ (cut_at_label τ «G» N A w (push (facetMap τ N v i) k z))
  rw [move] at eq
  exact congrArg (RelativeCarrierResolution.relativeInsert «G» R (tailFlag a b w) m) eq.symm

theorem labelled_horizontal (A : NestedNormalFlags.Array τ «G» N a k m) (v : Flag I (a+b+1))
    (z : SingularChain (SheetAt τ N v) k) :
    (cutSign (a+1) b * (-1)^b) •
      read τ «G» N (coboundary τ «G» N A) (v 0) (projection (sideDeck τ N v) k z)
        (block v 0 (a+1) (by omega)) (block v (a+1) b (by omega))+
    cutSign a (b+1) • RelativeCarrierResolution.horizontal «G» R b m (splitAt τ «G» N (b := b+1) A v z)=
    cutSign a b • splitSigned τ «G» N (b := b) A
      (horizontalD τ N (a+b) k (project τ N (a+b+1) k (attach τ N v k z))) := by
  have eq := labelled_cut_boundary τ «G» N A v (projection (sideDeck τ N v) k z)
  rw [block_front a (b+1) v,block_tail a (b+1) v] at eq
  refine Eq.trans ?_ (eq.trans ?_)
  · exact congrArg₂ (fun u w : RelativeCarrierResolution.Group «G» R b m => u+w) rfl
      (congrArg (fun w : RelativeCarrierResolution.Group «G» R (b+1) m =>
          cutSign a (b+1) • RelativeCarrierResolution.horizontal «G» R b m w)
        (cut_at_label τ «G» N (a := a) (b := b+1) A v z).symm)
  apply congrArg (fun u : RelativeCarrierResolution.Group «G» R b m => cutSign a b • u)
  refine Eq.trans ?_ (congrArg (splitRaw τ «G» N (b := b) A)
    (NestedCarrierResolution.attach_horizontal τ N v z)).symm
  simp only [sideSum,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun u : RelativeCarrierResolution.Group «G» R b m => ((-1:ℤ)^i.val) • u)
    ((face_read τ «G» N A v i z).trans
      (splitRaw_attach τ «G» N (b := b) A («omit» v i) (push (facetMap τ N v i) k z)).symm)


theorem cast_split_label (h : r=a+b) (A : NestedNormalFlags.Array τ «G» N a k m)
    (v : Flag I r) (z : SingularChain (SheetAt τ N v) k) :
    splitSigned τ «G» N A (castSource τ N h k (project τ N r k (attach τ N v k z)))=
      read τ «G» N A (v 0) (projection (sideDeck τ N v) k z)
        (block v 0 a (by omega)) (block v a b (by omega)) := by
  subst r
  rw [castSource_refl,splitSigned_flag,block_front,block_tail,cut_at_label]

/-- On the signed quotient the shared face cancels before taking
homology. The two endpoint inclusions are the indicated original
relative and signed chain maps. -/
theorem split_horizontal (A : NestedNormalFlags.Array τ «G» N a k m) (q : Signed τ N (a+b+1) k) :
    (cutSign (a+1) b * (-1)^b) • splitSigned τ «G» N (b := b) (coboundary τ «G» N A)
      (castSource τ N (show a+b+1=(a+1)+b by omega) k q)+
    cutSign a (b+1) • RelativeCarrierResolution.horizontal «G» R b m (splitSigned τ «G» N (b := b+1) A q)=
    cutSign a b • splitSigned τ «G» N (b := b) A (horizontalD τ N (a+b) k q) := by
  let U := (cutSign (a+1) b * (-1)^b) • ((splitSigned τ «G» N (b := b) (coboundary τ «G» N A)).comp
      (castSource τ N (show a+b+1=(a+1)+b by omega) k))+
    cutSign a (b+1) • ((RelativeCarrierResolution.horizontal «G» R b m).comp (splitSigned τ «G» N (b := b+1) A))
  let V := cutSign a b • ((splitSigned τ «G» N (b := b) A).comp (horizontalD τ N (a+b) k))
  have eq : U.comp (project τ N (a+b+1) k)=V.comp (project τ N (a+b+1) k) := by
    apply agreeOnCutLabels
    intro v z
    simp only [U,V,LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,cast_split_label]
    refine Eq.trans ?_ (labelled_horizontal τ «G» N A v z)
    exact congrArg₂ (fun u w : RelativeCarrierResolution.Group «G» R b m => u+w) rfl
      (congrArg (fun w : RelativeCarrierResolution.Group «G» R (b+1) m =>
          cutSign a (b+1) • RelativeCarrierResolution.horizontal «G» R b m w)
        (splitSigned_flag τ «G» N (a := a) (b := b+1) A v z))
  obtain ⟨z,rfl⟩ := SignedCoinvariant.project_surjective _ q
  exact DFunLike.congr_fun eq z

theorem split_target (A : NestedNormalFlags.Array τ «G» N a k (m+1)) (q : Signed τ N (a+b) k) :
    RelativeCarrierResolution.vertical «G» R b m (splitSigned τ «G» N A q)=splitSigned τ «G» N (targetBoundary τ «G» N m A) q := by
  have eq : (RelativeCarrierResolution.vertical «G» R b m).comp (splitRaw τ «G» N (b := b) A)=splitRaw τ «G» N (b := b) (targetBoundary τ «G» N m A) := by
    apply agreeOnCutLabels
    intro v z
    simp only [LinearMap.comp_apply,splitRaw_attach,splitAt]
    exact RelativeCarrierResolution.relativeInsert_vertical «G» R (tailFlag a b v) _
  obtain ⟨z,rfl⟩ := SignedCoinvariant.project_surjective _ q
  exact DFunLike.congr_fun eq z

theorem split_source (A : NestedNormalFlags.Array τ «G» N a k m) (q : Signed τ N (a+b) (k+1)) :
    splitSigned τ «G» N (b := b) (sourceBoundary τ «G» N (k+1) A) q=
      splitSigned τ «G» N (b := b) A (verticalD τ N (a+b) k q) := by
  have eq : splitRaw τ «G» N (b := b) (sourceBoundary τ «G» N (k+1) A)=
      (splitRaw τ «G» N (b := b) A).comp (NestedCarrierResolution.vertical τ N (a+b) k) := by
    apply agreeOnCutLabels
    intro v z
    simp only [LinearMap.comp_apply,attach_vertical,splitRaw_attach,splitAt]
    apply congrArg (RelativeCarrierResolution.relativeInsert «G» R (tailFlag a b v) m)
    apply congrArg (A (front a b v))
    change (source τ (N (v 0))).d (k+1) k (projection (sideDeck τ N v) (k+1) z)=_
    rw [SignedChainComplex.complex_d]
    rfl
  obtain ⟨z,rfl⟩ := SignedCoinvariant.project_surjective _ q
  exact DFunLike.congr_fun eq z

theorem split_add_scale (A B : NestedNormalFlags.Array τ «G» N a k m) (s : ℤ) (q : Signed τ N (a+b) k) :
    splitSigned τ «G» N (b := b) (A+s • B) q=
      splitSigned τ «G» N (b := b) A q+s • splitSigned τ «G» N (b := b) B q := by
  have eq : splitRaw τ «G» N (b := b) (A+s • B)=
      splitRaw τ «G» N (b := b) A+s • splitRaw τ «G» N (b := b) B := by
    apply agreeOnCutLabels
    intro v z
    simp only [LinearMap.add_apply,LinearMap.smul_apply,splitRaw_attach,splitAt,LinearMap.comp_apply]
    let e := evaluateThen (U := (source τ (N (front a b v 0))).X k)
      (V := (relative (region τ «G» (N (front a b v (Fin.last a))))).X m)
      (RelativeCarrierResolution.relativeInsert «G» R (tailFlag a b v) m)
      (projection (sideDeck τ N v) k z)
    exact (map_add e (A (front a b v)) (s • B (front a b v))).trans
      (congrArg (fun u => e (A (front a b v)) + u) (map_zsmul e s (B (front a b v))))
  obtain ⟨z,rfl⟩ := SignedCoinvariant.project_surjective _ q
  exact DFunLike.congr_fun eq z

#print axioms read
#print axioms read_prefix_faces
#print axioms readIn_right
#print axioms readIn_left
#print axioms facetPair_actual
#print axioms read_tail_faces
#print axioms cut_at_label
#print axioms labelled_cut_boundary
#print axioms face_read
#print axioms labelled_horizontal
#print axioms cast_split_label
#print axioms split_horizontal
#print axioms split_target
#print axioms split_source
#print axioms split_add_scale

end CriticalEmbedding.Coefficients.NestedSplitBoundary
