import CriticalEmbedding.Coefficients.NormalProductHomology
import CriticalEmbedding.Coefficients.OriginalNormalProductComparison

/-!
# Degree-shifted normal operators as chain maps

At the bottom degree the target consists of cycles in the original
normal degree. Every higher target is the original relative chain
module. A comparison of product operators gives a genuine homotopy
into this same complex.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2300] Submodule.module

namespace CriticalEmbedding.Coefficients.NormalCycleTruncation

open CategoryTheory CategoryTheory.Limits Function HomologicalComplex
open SingularChainComparison IntegralHomologyComparison NormalChains SignedNormalChainComparison
open NormalProductHomology SignedSingular
open scoped Classical

variable (P : TopPair.{0}) (c : ℕ)

def space : ℕ → IntMod
  | 0 => ModuleCat.of ℤ (Cycle P c)
  | k+1 => (relative P).X (c+k+1)

def inclusion : (k : ℕ) → space P c k ⟶ (relative P).X (c+k)
  | 0 => ModuleCat.ofHom ((Cut P c).g.hom.ker.subtype)
  | _+1 => 𝟙 _

theorem inclusion_injective (k : ℕ) : Injective (inclusion P c k) := by
  cases k with
  | zero => exact Subtype.val_injective
  | succ j => exact injective_id

def boundary : (k : ℕ) → space P c (k+1) ⟶ space P c k
  | 0 => ModuleCat.ofHom (((relative P).d (c+1) c).hom.codRestrict (Cut P c).g.hom.ker (fun z =>
      congrArg (fun F : (relative P).X (c+1) ⟶ (relative P).X (c-1) => F z) ((relative P).d_comp_d (c+1) c (c-1))))
  | j+1 => (relative P).d (c+j+2) (c+j+1)

theorem boundary_read (k : ℕ) (z : space P c (k+1)) :
    inclusion P c k (boundary P c k z)=(relative P).d (c+k+1) (c+k) z := by cases k <;> rfl

def complex : ChainComplex IntMod ℕ :=
  ChainComplex.of (space P c) (boundary P c) (fun k => by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply inclusion_injective P c k
    change inclusion P c k (boundary P c k (boundary P c (k+1) z))=inclusion P c k 0
    rw [boundary_read,map_zero]
    change (relative P).d (c+k+1) (c+k) (inclusion P c (k+1) (boundary P c (k+1) z))=0
    rw [boundary_read]
    exact congrArg (fun F : (relative P).X (c+k+2) ⟶ (relative P).X (c+k) => F z)
      ((relative P).d_comp_d (c+k+2) (c+k+1) (c+k)))

theorem complex_d (k : ℕ) : (complex P c).d (k+1) k=boundary P c k :=
  ChainComplex.of_d (space P c) (boundary P c) k

abbrev LocalCut (k : ℕ) := (complex P c).sc' (k+1) k (k-1)

private def right : (k : ℕ) → (complex P c).X (k-1) ⟶ (relative P).X (c+k-1)
  | 0 => 0
  | j+1 => inclusion P c j

def cutArrow (k : ℕ) : LocalCut P c k ⟶ Cut P (c+k) where
  τ₁ := inclusion P c (k+1)
  τ₂ := inclusion P c k
  τ₃ := right P c k
  comm₁₂ := by
    change _=(complex P c).d (k+1) k ≫ _
    rw [complex_d]
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun z => (boundary_read P c k z).symm
  comm₂₃ := by
    cases k with
    | zero =>
      change _=_ ≫ (0 : (complex P c).X 0 ⟶ (relative P).X (c-1))
      rw [comp_zero]
      apply ModuleCat.hom_ext
      exact LinearMap.ext fun z => z.property
    | succ j =>
      change _=(complex P c).d (j+1) j ≫ _
      rw [complex_d]
      apply ModuleCat.hom_ext
      exact LinearMap.ext fun z => (boundary_read P c j z).symm

def liftCycle : (k : ℕ) → Cycle P (c+k) → (LocalCut P c k).g.hom.ker
  | 0,z => ⟨z,by
      change (complex P c).d 0 0 z=0
      rw [(complex P c).shape 0 0 (by decide)]
      rfl⟩
  | j+1,z => ⟨z.val,by
      change (complex P c).d (j+1) j z.val=0
      rw [complex_d]
      apply inclusion_injective P c j
      erw [boundary_read P c j z.val,map_zero]
      exact z.property⟩

theorem liftCycle_val (k : ℕ) (z : Cycle P (c+k)) :
    inclusion P c k (liftCycle P c k z).val=z.val := by cases k <;> rfl

theorem cutArrow_isIso (k : ℕ) : IsIso (ShortComplex.homologyMap (cutArrow P c k)) := by
  apply isIso_of_representatives_and_fillings
  · intro z
    refine ⟨liftCycle P c k z,0,?_⟩
    change (relative P).d (c+k+1) (c+k) 0=
      (fun u v : (relative P).X (c+k) => u-v) z.val (inclusion P c k (liftCycle P c k z).val)
    dsimp only
    rw [map_zero,liftCycle_val,sub_self]
  · rintro z ⟨w,hw⟩
    refine ⟨w,?_⟩
    change (complex P c).d (k+1) k w=z.val
    rw [complex_d]
    apply inclusion_injective P c k
    erw [boundary_read P c k w]
    exact hw

def homologyIso (k : ℕ) : (complex P c).homology k ≅ Group P (c+k) :=
  letI := cutArrow_isIso P c k
  ShortComplex.homologyMapIso (chainAt (complex P c) k) ≪≫ asIso (ShortComplex.homologyMap (cutArrow P c k)) ≪≫
    readIso P (c+k)

variable {P c} {X : TopCat.{0}} {τ : X ⟶ X}

def value (A : Operator τ c P) : (k : ℕ) → (SignedChainComplex.complex τ).X k ⟶ space P c k
  | 0 => ModuleCat.ofHom ((A.value 0).codRestrict (Cut P c).g.hom.ker A.zero_cycle)
  | j+1 => ModuleCat.ofHom (A.value (j+1))

theorem value_read (A : Operator τ c P) (k : ℕ) (q : ChainGroup τ k) :
    inclusion P c k (value A k q)=A.value k q := by cases k <;> rfl

def chainMap (A : Operator τ c P) : SignedChainComplex.complex τ ⟶ complex P c :=
  ChainComplex.ofHom (value A) (fun k => by
    rw [SignedChainComplex.complex_d,complex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply inclusion_injective P c k
    change inclusion P c k (boundary P c k (value A (k+1) x))=
      inclusion P c k (value A k (SignedSingular.boundary τ k x))
    rw [boundary_read,value_read]
    exact A.boundary k x)

theorem chainMap_component (A : Operator τ c P) (k : ℕ) : (chainMap A).f k=value A k := rfl

theorem chainMap_homology (A : Operator τ c P) (k : ℕ) :
    homologyMap (chainMap A) k ≫ (homologyIso P c k).hom=induced A k := by
  let E := ShortComplex.homologyMapIso (chainAt (complex P c) k)
  let S := ShortComplex.homologyMapIso (chainAt (SignedChainComplex.complex τ) k)
  let v := chainArrow (chainMap A) k
  have sq : homologyMap (chainMap A) k ≫ E.hom=S.hom ≫ ShortComplex.homologyMap v := chain_natural _ _
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨z,hz⟩ := represented_surjective (SourceCut τ k) (S.hom x)
  have ev := congrArg (fun m : (SignedChainComplex.complex τ).homology k ⟶ (LocalCut P c k).homology => m x) sq
  change E.hom (homologyMap (chainMap A) k x)=ShortComplex.homologyMap v (S.hom x) at ev
  change (readIso P (c+k)).hom (ShortComplex.homologyMap (cutArrow P c k) (E.hom (homologyMap (chainMap A) k x)))=
    (readIso P (c+k)).hom (ShortComplex.homologyMap (NormalProductHomology.arrow A k) (S.hom x))
  rw [ev,← hz,represented_move,represented_move,represented_move]
  apply congrArg (fun q => (readIso P (c+k)).hom (RelativeExcision.represented (Cut P (c+k)) q))
  exact Subtype.ext (value_read A k z.val)

private def homComponent {A D : Operator τ c P} (H : Comparison A D) (i j : ℕ) :
    (SignedChainComplex.complex τ).X i ⟶ (complex P c).X j :=
  if e : i+1=j then by subst j; exact ModuleCat.ofHom (H.hom i) else 0

private theorem homComponent_next {A D : Operator τ c P} (H : Comparison A D) (k : ℕ) :
    homComponent H k (k+1)=ModuleCat.ofHom (H.hom k) := by
  unfold homComponent
  rw [dif_pos rfl] <;> rfl

/-- This is a homotopy of chain maps with one fixed target complex,
suitable for mapping-cone gluing. -/
def chainHomotopy {A D : Operator τ c P} (H : Comparison A D) : _root_.Homotopy (chainMap A) (chainMap D) where
  hom := homComponent H
  zero i j hij := by
    change ¬ i+1=j at hij
    simp [homComponent,hij]
  comm k := by
    cases k with
    | zero =>
      rw [_root_.Homotopy.dNext_zero_chainComplex,_root_.Homotopy.prevD_chainComplex,
        zero_add,homComponent_next,complex_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro q
      apply inclusion_injective P c 0
      change A.value 0 q=inclusion P c 0 (boundary P c 0 (H.hom 0 q)+(value D 0 q))
      rw [map_add,boundary_read,value_read]
      exact ((congrArg (fun z : (relative P).X c => z + D.value 0 q) (H.at_zero q)).trans
        (sub_add_cancel _ _)).symm
    | succ j =>
      rw [_root_.Homotopy.dNext_succ_chainComplex,_root_.Homotopy.prevD_chainComplex,
        homComponent_next,homComponent_next,SignedChainComplex.complex_d,complex_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro q
      change A.value (j+1) q=H.hom j (SignedSingular.boundary τ j q)+
        (relative P).d (c+j+2) (c+j+1) (H.hom (j+1) q)+D.value (j+1) q
      rw [H.at_succ]
      abel

variable {Q R : TopPair.{0}}

def pairComponent (f : P ⟶ Q) : (k : ℕ) → space P c k ⟶ space Q c k
  | 0 => ModuleCat.ofHom ((((relativeMap f).f c).hom.comp ((Cut P c).g.hom.ker.subtype)).codRestrict _
      (fun z => (send f c z).property))
  | j+1 => (relativeMap f).f (c+j+1)

theorem pairComponent_read (f : P ⟶ Q) (k : ℕ) (z : space P c k) :
    inclusion Q c k (pairComponent (c := c) f k z)=(relativeMap f).f (c+k) (inclusion P c k z) := by cases k <;> rfl

def pairMap (f : P ⟶ Q) : complex P c ⟶ complex Q c :=
  ChainComplex.ofHom (pairComponent f) (fun k => by
    rw [complex_d,complex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply inclusion_injective Q c k
    change inclusion Q c k (boundary Q c k (pairComponent f (k+1) z))=
      inclusion Q c k (pairComponent f k (boundary P c k z))
    erw [boundary_read Q c k, pairComponent_read (c := c) f k, boundary_read P c k z]
    exact relative_boundary f (c+k) z)

theorem move_chainMap (f : P ⟶ Q) (A : Operator τ c P) :
    chainMap (OriginalNormalProductComparison.move f A)=chainMap A ≫ pairMap f := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply inclusion_injective Q c k
  change inclusion Q c k (value _ k z)=inclusion Q c k (pairComponent f k (value A k z))
  erw [value_read (OriginalNormalProductComparison.move f A) k z, pairComponent_read (c := c) f k, value_read A k z]
  rfl

theorem pairMap_homology (f : P ⟶ Q) (k : ℕ) :
    homologyMap (pairMap (c := c) f) k ≫ (homologyIso Q c k).hom=
      (homologyIso P c k).hom ≫ (LocalRelativeHomology.integral (c+k)).map f := by
  let F := pairMap (c := c) f
  let a := ShortComplex.homologyMapIso (chainAt (complex P c) k)
  let b := ShortComplex.homologyMapIso (chainAt (complex Q c) k)
  let u := chainArrow F k
  have sq : homologyMap F k ≫ b.hom=a.hom ≫ ShortComplex.homologyMap u := chain_natural F k
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have ev := congrArg (fun m : (complex P c).homology k ⟶ (LocalCut Q c k).homology => m x) sq
  change b.hom (homologyMap F k x)=ShortComplex.homologyMap u (a.hom x) at ev
  obtain ⟨z,hz⟩ := represented_surjective (LocalCut P c k) (a.hom x)
  change (readIso Q (c+k)).hom (ShortComplex.homologyMap (cutArrow Q c k) (b.hom (homologyMap F k x)))=
    (LocalRelativeHomology.integral (c+k)).map f
      ((readIso P (c+k)).hom (ShortComplex.homologyMap (cutArrow P c k) (a.hom x)))
  rw [ev,← hz,represented_move,represented_move,represented_move]
  change classOf Q (c+k) (movedCycle (cutArrow Q c k) (movedCycle u z))=
    (LocalRelativeHomology.integral (c+k)).map f (classOf P (c+k) (movedCycle (cutArrow P c k) z))
  rw [← classOf_send]
  apply congrArg (classOf Q (c+k))
  exact Subtype.ext (pairComponent_read f k z.val)

theorem pairMap_id (P : TopPair.{0}) (c : ℕ) : pairMap (c := c) (𝟙 P)=𝟙 (complex P c) := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply inclusion_injective P c k
  change inclusion P c k (pairComponent _ k x)=inclusion P c k x
  erw [pairComponent_read (c := c) (𝟙 P) k x,relativeMap_id]
  rfl

theorem pairMap_comp (f : P ⟶ Q) (g : Q ⟶ R) : pairMap (c := c) (f ≫ g)=pairMap f ≫ pairMap g := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply inclusion_injective R c k
  change inclusion R c k (pairComponent (f ≫ g) k x)=inclusion R c k (pairComponent g k (pairComponent f k x))
  erw [pairComponent_read (c := c) (f ≫ g) k x, pairComponent_read (c := c) g k, pairComponent_read (c := c) f k x,relative_comp_apply]

theorem chainMap_isIso (A : Operator τ c P) (k : ℕ) (h : IsIso (induced A k)) :
    IsIso (homologyMap (chainMap A) k) := by
  letI := h
  let e := homologyIso P c k
  have eq : homologyMap (chainMap A) k=induced A k ≫ e.inv := by
    rw [← chainMap_homology,Category.assoc,e.hom_inv_id,Category.comp_id]
  rw [eq]
  infer_instance

end CriticalEmbedding.Coefficients.NormalCycleTruncation
