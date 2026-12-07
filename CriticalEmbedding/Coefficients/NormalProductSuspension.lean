import CriticalEmbedding.Coefficients.NormalLineGenerator

/-!
# Successive normal dimensions by two-open excision

In the punctured product E × ℝ, the lower and upper sets both
contain every point with nonzero E-coordinate. On the vertical
axis they contain, respectively, the negative and positive rays.
Their intersection therefore has nonzero E-coordinate. Each side
is contractible. The lower side, relative to the intersection,
deforms as a pair to the slice of height -1, keeping the
E-coordinate fixed at every time.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.NormalProductSuspension

open CategoryTheory CategoryTheory.Limits Function Set NormalDisk LocalRelativeHomology
open SupportedSingular SingularChainComparison RelativeExcision
open scoped Classical Topology

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Space := TopCat.of (Deleted (E × ℝ))

def side (b : ℝ) : Set (Space E) := {x | x.val.1≠0 ∨ 0 < b*x.val.2}
abbrev lower := side E (-1)
abbrev upper := side E 1
abbrev both := lower E ∩ upper E

theorem side_open (b : ℝ) : IsOpen (side E b) := by
  change IsOpen ({x : Space E | x.val.1≠0} ∪ {x : Space E | 0 < b*x.val.2})
  exact ((isClosed_singleton.preimage (continuous_fst.comp continuous_subtype_val)).isOpen_compl).union
    (isOpen_lt continuous_const (continuous_const.mul (continuous_snd.comp continuous_subtype_val)))

theorem cover : lower E∪upper E=univ := by
  apply eq_univ_iff_forall.mpr
  intro x
  by_cases v : x.val.1=0
  · have t : x.val.2≠0 := fun e => x.property (Prod.ext v e)
    rcases lt_or_gt_of_ne t with ht|ht
    · exact Or.inl (Or.inr (by change 0 < (-1:ℝ)*x.val.2; linarith))
    · exact Or.inr (Or.inr (by change 0 < (1:ℝ)*x.val.2; simpa using ht))
  · exact Or.inl (Or.inl v)

theorem both_iff (p : Space E) : p∈both E ↔ p.val.1≠0 := by
  constructor
  · rintro ⟨hv|hl,hv'|hu⟩
    · exact hv
    · exact hv
    · exact hv'
    · change 0 < (-1:ℝ)*p.val.2 at hl
      change 0 < (1:ℝ)*p.val.2 at hu
      linarith
  · exact fun h => ⟨Or.inl h,Or.inl h⟩

private def valid (b : ℝ) (v : E) (s : ℝ) (h : v≠0 ∨ 0 < b*s) : Space E :=
  ⟨(v,s),fun hz => h.elim (fun hv => hv (congrArg Prod.fst hz)) (fun ht => by
    have hs : s=0 := congrArg Prod.snd hz
    rw [hs,mul_zero] at ht
    exact (lt_irrefl _ ht))⟩

def onSide (b : ℝ) (v : E) (s : ℝ) (h : v≠0 ∨ 0 < b*s) : side E b := ⟨valid E b v s h,h⟩

def sectionAt (b : ℝ) (hb : b≠0) (v : E) : side E b :=
  onSide E b v b (Or.inr (mul_self_pos.mpr hb))

def coordinate (b : ℝ) : C(side E b,E) :=
  ⟨fun x => x.val.val.1,continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)⟩

def slice (b : ℝ) (hb : b≠0) : C(E,side E b) :=
  ⟨sectionAt E b hb,by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_id.prodMk continuous_const⟩

/-- Height deformation from the fixed slice to the original point. -/
def height (b : ℝ) (s : unitInterval) (t : ℝ) : ℝ := (s:ℝ)*t+(1-(s:ℝ))*b

theorem height_inside (b : ℝ) (hb : b≠0) (s : unitInterval) (t : ℝ) (ht : 0 < b*t) :
    0 < b*height b s t := by
  have eq : b*height b s t=(s:ℝ)*(b*t)+(1-(s:ℝ))*(b*b) := by dsimp [height]; ring
  rw [eq]
  by_cases hs : (s:ℝ)=1
  · simpa [hs] using ht
  have lt : (s:ℝ)<1 := lt_of_le_of_ne s.property.2 hs
  exact add_pos_of_nonneg_of_pos (mul_nonneg s.property.1 ht.le)
    (mul_pos (sub_pos.mpr lt) (mul_self_pos.mpr hb))

def shift (b : ℝ) (hb : b≠0) (s : unitInterval) (x : side E b) : side E b :=
  onSide E b x.val.val.1 (height b s x.val.val.2)
    (x.property.imp id (height_inside b hb s x.val.val.2))

theorem continuous_shift (b : ℝ) (hb : b≠0) :
    Continuous (fun p : unitInterval × side E b => shift E b hb p.1 p.2) := by
  let val : unitInterval × side E b → E × ℝ := fun p => p.2.val.val
  have hv : Continuous val := continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
  have hs : Continuous (fun p : unitInterval × side E b => (p.1:ℝ)) := continuous_subtype_val.comp continuous_fst
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact (continuous_fst.comp hv).prodMk
    ((hs.mul (continuous_snd.comp hv)).add ((continuous_const.sub hs).mul continuous_const))

@[simp] theorem shift_zero (b : ℝ) (hb : b≠0) (x : side E b) :
    shift E b hb 0 x=sectionAt E b hb x.val.val.1 := by
  apply Subtype.ext
  apply Subtype.ext
  change (x.val.val.1,height b 0 x.val.val.2)=(x.val.val.1,b)
  apply Prod.ext
  · rfl
  · change (0:ℝ)*x.val.val.2+(1-0)*b=b
    ring

@[simp] theorem shift_one (b : ℝ) (hb : b≠0) (x : side E b) : shift E b hb 1 x=x := by
  apply Subtype.ext
  apply Subtype.ext
  change (x.val.val.1,height b 1 x.val.val.2)=x.val.val
  apply Prod.ext
  · rfl
  · change (1:ℝ)*x.val.val.2+(1-1)*b=x.val.val.2
    ring

def sideRetraction (b : ℝ) (hb : b≠0) :
    ((slice E b hb).comp (coordinate E b)).Homotopy (ContinuousMap.id (side E b)) where
  toFun p := shift E b hb p.1 p.2
  continuous_toFun := continuous_shift E b hb
  map_zero_left := shift_zero E b hb
  map_one_left := shift_one E b hb

def sliceContraction (b : ℝ) (hb : b≠0) :
    (ContinuousMap.const (side E b) (sectionAt E b hb 0)).Homotopy ((slice E b hb).comp (coordinate E b)) where
  toFun p := sectionAt E b hb ((p.1:ℝ) • p.2.val.val.1)
  continuous_toFun := (slice E b hb).continuous.comp ((continuous_subtype_val.comp continuous_fst).smul
      ((coordinate E b).continuous.comp continuous_snd))
  map_zero_left x := by change sectionAt E b hb ((0:ℝ) • x.val.val.1)=_; rw [zero_smul] <;> rfl
  map_one_left x := by change sectionAt E b hb ((1:ℝ) • x.val.val.1)=_; rw [one_smul] <;> rfl

def contraction (b : ℝ) (hb : b≠0) :
    TopCat.Homotopy (TopCat.ofHom (ContinuousMap.const (side E b) (sectionAt E b hb 0))) (𝟙 (TopCat.of (side E b))) :=
  (sliceContraction E b hb).trans (sideRetraction E b hb)

def lowerPair := actualPair (inter_subset_left : both E⊆lower E)

def projectDeleted : C(both E,Deleted E) :=
  ⟨fun x => ⟨x.val.val.1,(both_iff E x.val).mp x.property⟩,
    (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _⟩

def projectPair : lowerPair E ⟶ normalPair E :=
  TopPair.ofHom (TopCat.ofHom (coordinate E (-1))) (TopCat.ofHom (projectDeleted E)) rfl

def deletedSlice (v : Deleted E) : both E :=
  ⟨(sectionAt E (-1) (by norm_num) v.val).val,(both_iff E _).mpr v.property⟩

def slicePair : normalPair E ⟶ lowerPair E :=
  TopPair.ofHom (TopCat.ofHom (slice E (-1) (by norm_num))) (TopCat.ofHom
    ⟨deletedSlice E,by
      apply Continuous.subtype_mk
      apply Continuous.subtype_mk
      exact continuous_subtype_val.prodMk continuous_const⟩) rfl

theorem slice_project : slicePair E ≫ projectPair E=𝟙 (normalPair E) := by
  apply MorphismProperty.Arrow.Hom.ext <;> apply TopCat.ext <;> intro x <;> rfl

def shiftDeleted (s : unitInterval) (x : both E) : both E :=
  ⟨(shift E (-1) (by norm_num) s (nested (inter_subset_left : both E⊆lower E) x)).val,
    (both_iff E _).mpr ((both_iff E x.val).mp x.property)⟩

theorem deletedShift_continuous :
    Continuous (fun p : unitInterval × both E => shiftDeleted E p.1 p.2) := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.comp ((continuous_shift E (-1) (by norm_num)).comp
    (continuous_fst.prodMk ((nested (inter_subset_left : both E⊆lower E)).hom.continuous.comp continuous_snd)))

def pairRetraction : TopPair.Homotopy (projectPair E ≫ slicePair E) (𝟙 (lowerPair E)) where
  fst := sideRetraction E (-1) (by norm_num)
  snd := {
    toFun := fun p => shiftDeleted E p.1 p.2
    continuous_toFun := deletedShift_continuous E
    map_zero_left x := by
      apply Subtype.ext
      change (shift E (-1) (by norm_num) 0 (nested (inter_subset_left : both E⊆lower E) x)).val=_
      exact congrArg (fun v : side E (-1) => v.val)
        (shift_zero E (-1) (by norm_num) (nested (inter_subset_left : both E⊆lower E) x))
    map_one_left x := by
      apply Subtype.ext
      change (shift E (-1) (by norm_num) 1 (nested (inter_subset_left : both E⊆lower E) x)).val=_
      exact congrArg (fun v : side E (-1) => v.val)
        (shift_one E (-1) (by norm_num) (nested (inter_subset_left : both E⊆lower E) x)) }
  w := rfl

theorem side_acyclic (b : ℝ) (hb : b≠0) (k : ℕ) :
    IsZero ((TopCat.toSSet.obj (TopCat.of (side E b))).homology IntObject (k+1)) :=
  isZero_of_contraction _ _ (contraction E b hb) IntObject k

/-- The deformation at fixed E-coordinate is the identity on
relative homology of the actual lower pair in all degrees. -/
def lowerPairIso (k : ℕ) : (integral k).obj (lowerPair E) ≅ (integral k).obj (normalPair E) where
  hom := (integral k).map (projectPair E)
  inv := (integral k).map (slicePair E)
  hom_inv_id := by
    rw [← Functor.map_comp,← (integral k).map_id]
    cases k with
    | zero => exact eq_zero_degree_of_ambient_homotopy _ _ IntObject (pairRetraction E).fst
    | succ n => exact eq_of_subspace_homotopy _ _ IntObject n (pairRetraction E).snd (side_acyclic E (-1) (by norm_num) n)
  inv_hom_id := by rw [← (integral k).map_comp,slice_project,(integral k).map_id]

/-- The inclusion of the upper side is split on absolute homology in every
degree. The constant map back to its slice point is a retraction on
homology by the explicit contraction of the upper side. -/
theorem upper_inclusion_mono (k : ℕ) :
    Mono (SSet.homologyMap (singularPair (TopPair.ofSubset (upper E))).hom IntObject k) := by
  let inc : TopCat.of (upper E) ⟶ Space E := SupportedSingular.embed (upper E)
  let H := (AlgebraicTopology.singularHomologyFunctor IntMod k).obj IntObject
  let point : upper E := sectionAt E 1 one_ne_zero 0
  let back : Space E ⟶ TopCat.of (upper E) := TopCat.ofHom (ContinuousMap.const (Space E) point)
  have hom : TopCat.Homotopy (inc ≫ back) (𝟙 (TopCat.of (upper E))) := contraction E 1 one_ne_zero
  have split : H.map inc ≫ H.map back=𝟙 (H.obj (TopCat.of (upper E))) := calc
    H.map inc ≫ H.map back=H.map (inc ≫ back) := (H.map_comp inc back).symm
    _=H.map (𝟙 (TopCat.of (upper E))) := hom.congr_homologyMap_singularChainComplexFunctor IntObject k
    _=_ := H.map_id _
  change Mono (H.map inc)
  constructor
  intro Z f g eq
  have same := congrArg (fun u : Z ⟶ H.obj (Space E) => u ≫ H.map back) eq
  simpa only [Category.assoc,split,Category.comp_id] using same

/-- For a punctured product relative to its upper side the quotient map
from absolute homology is invertible in all positive degrees, including
degree one when the intersection may be disconnected. -/
theorem upper_projection_isIso (k : ℕ) :
    IsIso ((singularPair (TopPair.ofSubset (upper E))).homologyπ IntObject (k+1)) := by
  let Q := singularPair (TopPair.ofSubset (upper E))
  letI : Mono (SSet.homologyMap Q.hom IntObject k) := upper_inclusion_mono E k
  have hδ : Q.homologyδ IntObject (k+1) k=0 := by
    apply (cancel_mono (SSet.homologyMap Q.hom IntObject k)).mp
    rw [Q.homologyδ_comp IntObject (k+1) k rfl,zero_comp]
  have old : SSet.homologyMap Q.hom IntObject (k+1)=0 :=
    (side_acyclic E 1 one_ne_zero k).eq_of_src _ _
  letI : Mono (Q.homologyπ IntObject (k+1)) := (Q.homology_exact₂ IntObject (k+1)).mono_g old
  letI : Epi (Q.homologyπ IntObject (k+1)) := (Q.homology_exact₃ IntObject (k+1) k).epi_f hδ
  exact isIso_of_mono_of_epi (Q.homologyπ IntObject (k+1))

/-- Integral suspension of the actual normal pair, obtained from the
relative boundary in the product, upper-side quotient, open excision
and the lower-side deformation. -/
def suspensionIso (k : ℕ) :
    (integral (k+2)).obj (normalPair (E×ℝ)) ≅ (integral (k+1)).obj (normalPair E) := by
  let π := (singularPair (TopPair.ofSubset (upper E))).homologyπ IntObject (k+1)
  let j := (integral (k+1)).map (openPairInclusion (lower E) (upper E))
  let e := @asIso _ _ _ _ π (upper_projection_isIso E k)
  let v := @asIso _ _ _ _ j (open_excision (lower E) (upper E)
    (side_open E (-1)) (side_open E 1) (cover E) (k+1))
  exact normal_boundary_iso (F := E×ℝ) IntObject k ≪≫ e ≪≫ v.symm ≪≫ lowerPairIso E (k+1)

/-- Append one normal line, keeping the first coordinate separate
and all remaining coordinates in their relative order. -/
def coordinateSplit (n : ℕ) : (Fin (n+1) → ℝ) ≃L[ℝ] ((Fin n → ℝ)×ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => (Fin.tail v,v 0)
      invFun := fun h => Fin.cons (α := fun _ => ℝ) h.2 h.1
      left_inv := fun v => Fin.cons_self_tail v
      right_inv := by
        intro h
        change (Fin.tail (Fin.cons (α := fun _ => ℝ) h.2 h.1),Fin.cons (α := fun _ => ℝ) h.2 h.1 0)=h
        apply Prod.ext
        · exact Fin.tail_cons (α := fun _ => ℝ) h.2 h.1
        · rfl
      map_add' := fun v w => rfl
      map_smul' := fun a v => rfl }

def oneCoordinate : (Fin 1 → ℝ) ≃L[ℝ] ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => v 0
      invFun := fun a _ => a
      left_inv := fun v => funext fun i => congrArg v (Subsingleton.elim 0 i)
      right_inv := fun a => rfl
      map_add' := fun v w => rfl
      map_smul' := fun a v => rfl }

/-- An integral generator in every positive coordinate dimension,
starting with the edge from -1 to 1 and applying the genuine relative
suspension and the indicated coordinate order. -/
def coordinateGenerator : (n : ℕ) →
    (integral (n+1)).obj (normalPair (Fin (n+1) → ℝ)) ≅ IntObject
  | 0 => (integral 1).mapIso (normalLinearIso oneCoordinate) ≪≫ NormalLineGenerator.normalLineIntegral
  | n+1 => (integral (n+2)).mapIso (normalLinearIso (coordinateSplit (n+1))) ≪≫
    suspensionIso (Fin (n+1) → ℝ) n ≪≫ coordinateGenerator n

/-- A basis gives an explicit identification of the top local group
of any actual positive-dimensional real normal space with ℤ. -/
def basisGenerator [FiniteDimensional ℝ E] (n : ℕ) (b : Module.Basis (Fin (n+1)) ℝ E) :
    (integral (n+1)).obj (normalPair E) ≅ IntObject :=
  (integral (n+1)).mapIso (normalLinearIso b.equivFun.toContinuousLinearEquiv) ≪≫ coordinateGenerator n

def spaceGenerator [FiniteDimensional ℝ E] (n : ℕ) (dim : Module.finrank ℝ E=n+1) :
    (integral (n+1)).obj (normalPair E) ≅ IntObject :=
  basisGenerator E n ((Module.finBasis ℝ E).reindex (finCongr dim))

/-- The disk class for every positive radius is obtained using the
actual inclusion of the punctured disk into the punctured space. -/
def diskGenerator [FiniteDimensional ℝ E] (n : ℕ) (dim : Module.finrank ℝ E=n+1)
    (r : ℝ) (hr : 0 < r) : (integral (n+1)).obj (diskPair E r) ≅ IntObject :=
  diskInclusionIso E r hr IntObject (n+1) ≪≫ spaceGenerator E n dim

#print axioms upper_inclusion_mono
#print axioms upper_projection_isIso
#print axioms suspensionIso
#print axioms coordinateGenerator
#print axioms spaceGenerator
#print axioms diskGenerator

#print axioms cover
#print axioms contraction
#print axioms pairRetraction
#print axioms lowerPairIso

end CriticalEmbedding.Coefficients.NormalProductSuspension
