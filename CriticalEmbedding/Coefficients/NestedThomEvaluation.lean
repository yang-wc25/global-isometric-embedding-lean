import CriticalEmbedding.Coefficients.NestedCarrierSubdivision
import CriticalEmbedding.Coefficients.NestedNormalFlagFiltration
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# Evaluation of nested normal carriers in the original relative pair

Each flag is evaluated on its first actual sheet domain and then included
from its last actual rectangle into the original ambient pair. The signed
quotient retains the deck relation. All degrees are placed in the graded
module before summing a diagonal, so the normal shift never changes the
underlying singular chain or the original map of pairs.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.NestedThomEvaluation

open CategoryTheory CategoryTheory.Limits HomologicalComplex Set Function
open SingularSubdivision.Realization SignedSingular SignedSubspaceChains
open SingularChainComparison NormalChains SignedNormalChainComparison NestedNormalFlags
open NestedCarrierResolution
open OriginalNormalProductComparison NormalProductHomology
open scoped Classical BigOperators

variable {X M : TopCat.{0}} (τ : X ⟶ X) («G» : Set M)
  {I : Type} [Preorder I] (nodes : I →o Carrier τ M) {r k m j : ℕ}

local notation "P" => TopPair.ofSubset «G»

/-- This is the inclusion of the actual last rectangle, including its
actual good subspace, into the original ambient pair. -/
def regionInto (a : Carrier τ M) : region τ «G» a ⟶ P :=
  TopPair.ofHom (SupportedSingular.embed a.val.2)
    (TopCat.ofHom ⟨fun x => ⟨x.val.val,x.property⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩) rfl

theorem regionInto_comp {a b : Carrier τ M} (h : a≤b) :
    regionMap τ «G» h ≫ regionInto τ «G» b=regionInto τ «G» a := by
  apply MorphismProperty.Arrow.Hom.ext <;> apply TopCat.ext <;> intro x <;> rfl

def atFlag (A : NestedNormalFlags.Array τ «G» nodes r k m) (v : Flag I r) :
    SingularChain (SheetAt τ nodes v) k →ₗ[ℤ] (relative P).X m :=
  ((relativeMap (regionInto τ «G» (nodes (v (Fin.last r))))).f m).hom.comp
    ((A v).hom.comp (projection (sideDeck τ nodes v) k))

def raw (A : NestedNormalFlags.Array τ «G» nodes r k m) : Raw τ nodes r k →ₗ[ℤ] (relative P).X m :=
  Finsupp.linearCombination ℤ fun s => atFlag τ «G» nodes A s.labels (atom (liftAtom τ nodes s))

private theorem onModuleAtoms {Y : TopCat.{0}} {M : Type*} [AddCommGroup M] [Module ℤ M]
    (f g : SingularChain Y k →ₗ[ℤ] M) (h : ∀ σ,f (atom σ)=g (atom σ)) (c : SingularChain Y k) : f c=g c := by
  have e : f=g := by
    apply Finsupp.lhom_ext
    intro σ a
    have ha : Finsupp.single σ a=a • atom σ := by simp [atom,Finsupp.smul_single]
    rw [ha,map_zsmul,map_zsmul,h]
  exact DFunLike.congr_fun e c

private theorem equalModuleLabels {B : Type*} [AddCommGroup B] [Module ℤ B] (f g : Raw τ nodes r k →ₗ[ℤ] B)
    (h : ∀ (v : Flag I r) (z : SingularChain (SheetAt τ nodes v) k),
      f (attach τ nodes v k z)=g (attach τ nodes v k z)) : f=g := by
  apply Finsupp.lhom_ext
  intro s a
  have ha : Finsupp.single s a=a • gen τ nodes s := by simp [gen,Finsupp.smul_single]
  rw [ha,map_zsmul,map_zsmul,← attach_lift τ nodes s,h]

theorem raw_attach (A : NestedNormalFlags.Array τ «G» nodes r k m) (v : Flag I r)
    (z : SingularChain (SheetAt τ nodes v) k) :
    raw τ «G» nodes A (attach τ nodes v k z)=atFlag τ «G» nodes A v z := by
  refine onModuleAtoms ((raw τ «G» nodes A).comp (attach τ nodes v k)) (atFlag τ «G» nodes A v) ?_ z
  intro σ
  rw [LinearMap.comp_apply,attach_atom]
  simp only [raw,gen,Finsupp.linearCombination_single,one_smul,lift_label]
  rfl

theorem raw_flip (A : NestedNormalFlags.Array τ «G» nodes r k m) (z : Raw τ nodes r k) :
    raw τ «G» nodes A (NestedCarrierResolution.flip τ nodes r k z)= -raw τ «G» nodes A z := by
  have eq : (raw τ «G» nodes A).comp (NestedCarrierResolution.flip τ nodes r k)= -raw τ «G» nodes A := by
    apply equalModuleLabels
    intro v q
    simp only [LinearMap.comp_apply,attach_flip,raw_attach,LinearMap.neg_apply]
    change (relativeMap (regionInto τ «G» (nodes (v (Fin.last r))))).f m
      ((A v) (projection (sideDeck τ nodes v) k (push (sideDeck τ nodes v) k q)))= -_
    rw [deck_changes_sign,map_neg,map_neg]
    rfl
  exact DFunLike.congr_fun eq z

/-- The evaluation is defined on the integral signed quotient itself. -/
def evaluate (A : NestedNormalFlags.Array τ «G» nodes r k m) : Signed τ nodes r k →ₗ[ℤ] (relative P).X m :=
  (SignedCoinvariant.relation (NestedCarrierResolution.flip τ nodes r k)).liftQ (raw τ «G» nodes A) (by
    rintro _ ⟨z,rfl⟩
    change raw τ «G» nodes A (NestedCarrierResolution.flip τ nodes r k z+z)=0
    rw [map_add,raw_flip,neg_add_cancel])

theorem evaluate_project (A : NestedNormalFlags.Array τ «G» nodes r k m) (z : Raw τ nodes r k) :
    evaluate τ «G» nodes A (project τ nodes r k z)=raw τ «G» nodes A z := rfl

theorem evaluate_on_flag (A : NestedNormalFlags.Array τ «G» nodes r k m) (v : Flag I r)
    (z : SingularChain (SheetAt τ nodes v) k) :
    evaluate τ «G» nodes A (project τ nodes r k (attach τ nodes v k z))=atFlag τ «G» nodes A v z :=
  raw_attach τ «G» nodes A v z

theorem evaluate_zero (q : Signed τ nodes r k) :
    evaluate τ «G» nodes (0 : NestedNormalFlags.Array τ «G» nodes r k m) q=0 := by
  have eq : raw τ «G» nodes (0 : NestedNormalFlags.Array τ «G» nodes r k m)=0 := by
    apply equalModuleLabels
    intro v z
    rw [raw_attach]
    change (relativeMap (regionInto τ «G» (nodes (v (Fin.last r))))).f m (0 : (relative (region τ «G» (nodes (v (Fin.last r))))).X m)=0
    exact map_zero _
  obtain ⟨z,rfl⟩ := SignedCoinvariant.project_surjective _ q
  rw [evaluate_project,eq,LinearMap.zero_apply]

theorem evaluate_add (A B : NestedNormalFlags.Array τ «G» nodes r k m) (q : Signed τ nodes r k) :
    evaluate τ «G» nodes (A+B) q=evaluate τ «G» nodes A q+evaluate τ «G» nodes B q := by
  have eq : raw τ «G» nodes (A+B)=raw τ «G» nodes A+raw τ «G» nodes B := by
    apply equalModuleLabels
    intro v z
    simp only [LinearMap.add_apply,raw_attach]
    change (relativeMap (regionInto τ «G» (nodes (v (Fin.last r))))).f m
      (A v (projection (sideDeck τ nodes v) k z)+B v (projection (sideDeck τ nodes v) k z))= _
    exact map_add _ _ _
  obtain ⟨z,rfl⟩ := SignedCoinvariant.project_surjective _ q
  simp only [evaluate_project,eq,LinearMap.add_apply]

theorem evaluate_scale (a : ℤ) (A : NestedNormalFlags.Array τ «G» nodes r k m) (q : Signed τ nodes r k) :
    evaluate τ «G» nodes (a • A) q=a • evaluate τ «G» nodes A q := by
  have eq : raw τ «G» nodes (a • A)=a • raw τ «G» nodes A := by
    apply equalModuleLabels
    intro v z
    rw [raw_attach]
    change _ = a • raw τ «G» nodes A (attach τ nodes v k z)
    rw [raw_attach]
    change (relativeMap (regionInto τ «G» (nodes (v (Fin.last r))))).f m
      (a • A v (projection (sideDeck τ nodes v) k z))= _
    exact map_zsmul _ _ _
  obtain ⟨z,rfl⟩ := SignedCoinvariant.project_surjective _ q
  rw [evaluate_project,eq,evaluate_project]
  rfl

theorem evaluate_target (A : NestedNormalFlags.Array τ «G» nodes r k m) (q : Signed τ nodes r k) :
    (relative P).d m j (evaluate τ «G» nodes A q)=evaluate τ «G» nodes (targetBoundary τ «G» nodes j A) q := by
  have eq : ((relative P).d m j).hom.comp (raw τ «G» nodes A)=
      raw τ «G» nodes (targetBoundary τ «G» nodes j A) := by
    apply equalModuleLabels
    intro v z
    simp only [LinearMap.comp_apply,raw_attach]
    exact congrArg (fun f : (relative (region τ «G» (nodes (v (Fin.last r))))).X m ⟶ (relative P).X j =>
      f (A v (projection (sideDeck τ nodes v) k z)))
      ((relativeMap (regionInto τ «G» (nodes (v (Fin.last r))))).comm m j)
  obtain ⟨z,rfl⟩ := SignedCoinvariant.project_surjective _ q
  exact DFunLike.congr_fun eq z

theorem evaluate_source (A : NestedNormalFlags.Array τ «G» nodes r k m) (q : Signed τ nodes r (k+1)) :
    evaluate τ «G» nodes (sourceBoundary τ «G» nodes (k+1) A) q=
      evaluate τ «G» nodes A (verticalD τ nodes r k q) := by
  have eq : raw τ «G» nodes (sourceBoundary τ «G» nodes (k+1) A)=
      (raw τ «G» nodes A).comp (vertical τ nodes r k) := by
    apply equalModuleLabels
    intro v z
    simp only [LinearMap.comp_apply,attach_vertical,raw_attach]
    change (relativeMap (regionInto τ «G» (nodes (v (Fin.last r))))).f m
      (A v ((source τ (nodes (v 0))).d (k+1) k (projection (sideDeck τ nodes v) (k+1) z)))= _
    simp only [source, SignedChainComplex.complex_d]
    rfl
  obtain ⟨z,rfl⟩ := SignedCoinvariant.project_surjective _ q
  exact DFunLike.congr_fun eq z

/-- The first face uses the original sheet inclusion; the last face
uses the original rectangle inclusion. Both give the same ambient chain. -/
theorem evaluate_faces (A : NestedNormalFlags.Array τ «G» nodes r k m) (q : Signed τ nodes (r+1) k) :
    evaluate τ «G» nodes (coboundary τ «G» nodes A) q=
      evaluate τ «G» nodes A (horizontalD τ nodes r k q) := by
  have eq : raw τ «G» nodes (coboundary τ «G» nodes A)=
      (raw τ «G» nodes A).comp (horizontal τ nodes r k) := by
    apply equalModuleLabels
    intro v z
    simp only [LinearMap.comp_apply,attach_horizontal,sideSum,LinearMap.sum_apply,
      LinearMap.smul_apply,map_sum,map_zsmul,raw_attach]
    simp only [atFlag, LinearMap.comp_apply, coboundary, ModuleCat.hom_sum,
      ModuleCat.hom_zsmul, LinearMap.sum_apply, LinearMap.smul_apply]
    change (relativeMap (regionInto τ «G» (nodes (v (Fin.last (r+1)))))).f m
      (∑ i : Fin (r+2),((-1:ℤ)^i.val) •
        (relativeMap (regionMap τ «G» (nodes.monotone (omit_le_last v i)))).f m
          (A («omit» v i) ((sourceMap τ (nodes.monotone (first_le_omit v i))).f k
            (projection (sideDeck τ nodes v) k z))))= _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul,← relative_comp_apply,regionInto_comp]
    rfl
  obtain ⟨z,rfl⟩ := SignedCoinvariant.project_surjective _ q
  exact DFunLike.congr_fun eq z

abbrev Graded (Q : TopPair.{0}) := (j : ℕ) → (relative Q).X j

local instance gradedModule (Q : TopPair.{0}) : Module ℤ (Graded Q) :=
  Pi.module ℕ (fun i => (relative Q).X i) ℤ

def put (Q : TopPair.{0}) (j : ℕ) : (relative Q).X j →ₗ[ℤ] Graded Q :=
  LinearMap.single ℤ (fun i => (relative Q).X i) j

def gradedD (Q : TopPair.{0}) : Graded Q →ₗ[ℤ] Graded Q :=
  LinearMap.pi fun j => ((relative Q).d (j+1) j).hom.comp (LinearMap.proj (j+1))

theorem gradedD_put_succ (Q : TopPair.{0}) (j : ℕ) (z : (relative Q).X (j+1)) :
    gradedD Q (put Q (j+1) z)=put Q j ((relative Q).d (j+1) j z) := by
  funext l
  by_cases h : l=j
  · subst l
    simp [gradedD,put]
  · have hs : l+1≠j+1 := by omega
    simp [gradedD,put,h,hs]

theorem gradedD_put_zero (Q : TopPair.{0}) (z : (relative Q).X 0) :
    gradedD Q (put Q 0 z)=0 := by
  funext l
  simp [gradedD,put]

theorem gradedD_put_cycle (Q : TopPair.{0}) (j : ℕ) (z : (relative Q).X j)
    (cycle : (relative Q).d j (j-1) z=0) : gradedD Q (put Q j z)=0 := by
  cases j with
  | zero => exact gradedD_put_zero Q z
  | succ j =>
    rw [gradedD_put_succ]
    change (relative Q).d (j+1) j z = 0 at cycle
    rw [cycle,map_zero]

/-- A homogeneous term is kept in its actual relative degree. -/
def graded (A : NestedNormalFlags.Array τ «G» nodes r k m) : Signed τ nodes r k →ₗ[ℤ] Graded P :=
  (put P m).comp (evaluate τ «G» nodes A)

theorem graded_cast (h : m=j) (A : NestedNormalFlags.Array τ «G» nodes r k m) :
    graded τ «G» nodes (m := j) (h ▸ A)=graded τ «G» nodes A := by cases h; rfl

theorem graded_zero (q : Signed τ nodes r k) :
    graded τ «G» nodes (0 : NestedNormalFlags.Array τ «G» nodes r k m) q=0 := by
  change put P m (evaluate τ «G» nodes (0 : NestedNormalFlags.Array τ «G» nodes r k m) q)=0
  rw [evaluate_zero,map_zero]

theorem graded_add (A B : NestedNormalFlags.Array τ «G» nodes r k m) (q : Signed τ nodes r k) :
    graded τ «G» nodes (A+B) q=graded τ «G» nodes A q+graded τ «G» nodes B q := by
  change put P m (evaluate τ «G» nodes (A+B) q)=_
  rw [evaluate_add,map_add]
  rfl

theorem graded_scale (a : ℤ) (A : NestedNormalFlags.Array τ «G» nodes r k m) (q : Signed τ nodes r k) :
    graded τ «G» nodes (a • A) q=a • graded τ «G» nodes A q := by
  change put P m (evaluate τ «G» nodes (a • A) q)=_
  rw [evaluate_scale,map_zsmul]
  rfl

theorem graded_target_succ (A : NestedNormalFlags.Array τ «G» nodes r k (m+1)) (q : Signed τ nodes r k) :
    gradedD P (graded τ «G» nodes A q)=graded τ «G» nodes (targetBoundary τ «G» nodes m A) q := by
  change gradedD P (put P (m+1) (evaluate τ «G» nodes A q))=_
  rw [gradedD_put_succ,evaluate_target]
  rfl

theorem graded_source (A : NestedNormalFlags.Array τ «G» nodes r k m) (q : Signed τ nodes r (k+1)) :
    graded τ «G» nodes (sourceBoundary τ «G» nodes (k+1) A) q=
      graded τ «G» nodes A (verticalD τ nodes r k q) :=
  congrArg (put P m) (evaluate_source τ «G» nodes A q)

theorem graded_faces (A : NestedNormalFlags.Array τ «G» nodes r k m) (q : Signed τ nodes (r+1) k) :
    graded τ «G» nodes (coboundary τ «G» nodes A) q=
      graded τ «G» nodes A (horizontalD τ nodes r k q) :=
  congrArg (put P m) (evaluate_faces τ «G» nodes A q)

theorem parity_pow (r : ℕ) : parity r=(-1:ℤ)^r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [parity,ih,pow_succ,mul_neg_one]

private theorem advance_lower_succ {d : ℕ} {sign : ℤ} (A : Stage τ «G» nodes r d sign)
    (f : ∀ v : Flag I (r+1),HigherNormalChainFillings.Filling (obstruction τ «G» nodes A v)) (k : ℕ) :
    graded τ «G» nodes ((advance τ «G» nodes A f).lowerSucc k)=
      graded τ «G» nodes (coboundary τ «G» nodes (A.term (k+1))) := by
  exact graded_cast τ «G» nodes ((Nat.succ_add d k).symm) _

def signedAttach (v : Flag I r) (k : ℕ) :
    ChainGroup (sideDeck τ nodes v) k →ₗ[ℤ] Signed τ nodes r k :=
  SignedCoinvariant.descend (push (sideDeck τ nodes v) k) (NestedCarrierResolution.flip τ nodes r k)
    (attach τ nodes v k) (fun z => (attach_flip τ nodes v z).symm)

theorem signedAttach_project (v : Flag I r) (k : ℕ) (z : SingularChain (SheetAt τ nodes v) k) :
    signedAttach τ nodes v k (projection (sideDeck τ nodes v) k z)=
      project τ nodes r k (attach τ nodes v k z) := rfl

theorem signedAttach_boundary (v : Flag I r) (k : ℕ) (q : ChainGroup (sideDeck τ nodes v) (k+1)) :
    verticalD τ nodes r k (signedAttach τ nodes v (k+1) q)=
      signedAttach τ nodes v k (SignedSingular.boundary (sideDeck τ nodes v) k q) := by
  obtain ⟨z,rfl⟩ := projection_surjective _ _ q
  exact congrArg (project τ nodes r k) (attach_vertical τ nodes v z)

def vertexFlag (i : I) : Flag I 0 where
  toFun _ := i
  monotone' _ _ _ := le_rfl

def putVertex (k : ℕ) : Signed τ nodes 0 k →ₗ[ℤ] diagonal τ nodes k :=
  (((LinearMap.single ℤ (fun r => (l : ℕ) → Signed τ nodes r l) 0).comp
    (LinearMap.single ℤ (fun l => Signed τ nodes 0 l) k))).codRestrict (diagonal τ nodes k) (by
      intro q r l off
      change (Pi.single 0 (Pi.single k q) : (a b : ℕ) → Signed τ nodes a b) r l=0
      by_cases hr : r=0
      · subst r
        rw [Pi.single_eq_same]
        have hl : l≠k := by omega
        exact Pi.single_eq_of_ne hl q
      · simp only [Pi.single_eq_of_ne hr,Pi.zero_apply])

theorem putVertex_at (k : ℕ) (q : Signed τ nodes 0 k) : (putVertex τ nodes k q).val 0 k=q := by
  change (Pi.single 0 (Pi.single k q) : (a b : ℕ) → Signed τ nodes a b) 0 k=q
  rw [Pi.single_eq_same,Pi.single_eq_same]

theorem putVertex_off (k r l : ℕ) (q : Signed τ nodes 0 k) (off : (r,l)≠(0,k)) :
    (putVertex τ nodes k q).val r l=0 := by
  change (Pi.single 0 (Pi.single k q) : (a b : ℕ) → Signed τ nodes a b) r l=0
  by_cases hr : r=0
  · subst r
    rw [Pi.single_eq_same]
    have hl : l≠k := fun eq => off (Prod.ext rfl eq)
    exact Pi.single_eq_of_ne hl q
  · simp only [Pi.single_eq_of_ne hr,Pi.zero_apply]

theorem putVertex_boundary (k : ℕ) (q : Signed τ nodes 0 (k+1)) :
    totalD τ nodes k (putVertex τ nodes (k+1) q)=
      putVertex τ nodes k (verticalD τ nodes 0 k q) := by
  apply Subtype.ext
  funext r l
  change horizontalD τ nodes r l ((putVertex τ nodes (k+1) q).val (r+1) l)+
    ((-1:ℤ)^r) • verticalD τ nodes r l ((putVertex τ nodes (k+1) q).val r (l+1))= _
  rw [putVertex_off τ nodes (k+1) (r+1) l q (by intro h; have := congrArg Prod.fst h; omega),map_zero,zero_add]
  by_cases hr : r=0
  · subst r
    by_cases hl : l=k
    · subst l
      rw [putVertex_at,putVertex_at,pow_zero,one_smul]
    · have bad : (0,l+1)≠(0,k+1) := by intro h; have := congrArg Prod.snd h; omega
      rw [putVertex_off τ nodes (k+1) 0 (l+1) q bad,map_zero,smul_zero]
      exact (putVertex_off τ nodes k 0 l _ (by intro h; exact hl (congrArg Prod.snd h))).symm
  · rw [putVertex_off τ nodes (k+1) r (l+1) q (by intro h; exact hr (congrArg Prod.fst h)),map_zero,smul_zero]
    exact (putVertex_off τ nodes k r l _ (by intro h; exact hr (congrArg Prod.fst h))).symm

/-- A single original sheet chart enters the total resolution at its
own constant flag, using the actual signed simplex inclusion. -/
def vertexInclude (i : I) : source τ (nodes i) ⟶ total τ nodes :=
  ChainComplex.ofHom (fun k => ModuleCat.ofHom
    ((putVertex τ nodes k).comp (signedAttach τ nodes (vertexFlag i) k))) (fun k => by
      simp only [source, SignedChainComplex.complex_d,total_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro q
      change totalD τ nodes k (putVertex τ nodes (k+1) (signedAttach τ nodes (vertexFlag i) (k+1) q))= _
      rw [putVertex_boundary,signedAttach_boundary]
      rfl)

section Chosen

variable {c : ℕ} (square : ∀ x,τ (τ x)=x) (free : ∀ x,τ x≠x)
  (entry : ∀ i : I,Operator (deck τ (nodes i).val.1 (nodes i).property) c (region τ «G» (nodes i)))
  (edge : ∀ (i j : I) (h : i≤j),Comparison
    (upperEdge τ «G» nodes entry h) (lowerEdge τ «G» nodes entry h))
  (off : ∀ i : I,∀ j,c<j → IsZero (Group (region τ «G» (nodes i)) j))

local notation "F" => filtration τ «G» nodes square free entry edge off

theorem lower_zero (r : ℕ) :
    graded τ «G» nodes ((F (r+1)).lowerZero)=
      graded τ «G» nodes (coboundary τ «G» nodes ((F r).term 0)) := by
  cases r <;> rfl

theorem lower_succ (r k : ℕ) :
    graded τ «G» nodes ((F (r+1)).lowerSucc k)=
      graded τ «G» nodes (coboundary τ «G» nodes ((F r).term (k+1))) := by
  cases r <;> exact advance_lower_succ τ «G» nodes _ _ k

def term (r k : ℕ) : Signed τ nodes r k →ₗ[ℤ] Graded P :=
  graded τ «G» nodes ((F r).term k)

local notation "ev" => term τ «G» nodes square free entry edge off

theorem term_zero_cycle (q : Signed τ nodes 0 0) : gradedD P (ev 0 0 q)=0 := by
  change gradedD P (put P c (evaluate τ «G» nodes ((F 0).term 0) q))=0
  apply gradedD_put_cycle
  have e := evaluate_target τ «G» nodes (j := (c+0)-1) ((F 0).term 0) q
  refine e.trans ?_
  refine (congrArg (fun A : NestedNormalFlags.Array τ «G» nodes 0 0 ((c+0)-1) =>
    evaluate τ «G» nodes A q) (F 0).zero_eq).trans ?_
  exact evaluate_zero τ «G» nodes q

def horizontalValue : (r k : ℕ) → Signed τ nodes r k →ₗ[ℤ] Graded P
  | 0,_ => 0
  | r+1,k => (ev r k).comp (horizontalD τ nodes r k)

def verticalValue (r : ℕ) : (k : ℕ) → Signed τ nodes r k →ₗ[ℤ] Graded P
  | 0 => 0
  | k+1 => ((-1:ℤ)^r) • ((ev r k).comp (verticalD τ nodes r k))

local notation "hval" => horizontalValue τ «G» nodes square free entry edge off
local notation "vval" => verticalValue τ «G» nodes square free entry edge off

/-- The chosen normal filtration has precisely the horizontal plus
signed vertical boundary of the actual carrier double complex. -/
theorem term_boundary (r k : ℕ) (q : Signed τ nodes r k) :
    gradedD P (ev r k q)=hval r k q+vval r k q := by
  cases r with
  | zero =>
    cases k with
    | zero => exact (term_zero_cycle τ «G» nodes square free entry edge off q).trans (zero_add 0).symm
    | succ k =>
      change gradedD P (graded τ «G» nodes ((F 0).term (k+1)) q)=
        0+((-1:ℤ)^0) • graded τ «G» nodes ((F 0).term k) (verticalD τ nodes 0 k q)
      refine Eq.trans ?_ (zero_add _).symm
      rw [pow_zero,one_smul]
      refine (graded_target_succ τ «G» nodes (m := (c+0)+k) ((F 0).term (k+1)) q).trans ?_
      refine (congrArg (fun A : NestedNormalFlags.Array τ «G» nodes 0 (k+1) ((c+0)+k) =>
        graded τ «G» nodes A q) ((F 0).succ_eq k)).trans ?_
      rw [graded_add]
      change graded τ «G» nodes (0 : NestedNormalFlags.Array τ «G» nodes 0 (k+1) (c+k)) q+
        graded τ «G» nodes (1 • sourceBoundary τ «G» nodes (k+1) ((F 0).term k)) q= _
      rw [graded_zero,zero_add,graded_scale,one_smul,graded_source]
  | succ r =>
    cases k with
    | zero =>
      change gradedD P (graded τ «G» nodes ((F (r+1)).term 0) q)=
        graded τ «G» nodes ((F r).term 0) (horizontalD τ nodes r 0 q)+0
      refine Eq.trans ?_ (add_zero _).symm
      refine (graded_target_succ τ «G» nodes (m := c+r) ((F (r+1)).term 0) q).trans ?_
      refine (congrArg (fun A : NestedNormalFlags.Array τ «G» nodes (r+1) 0 ((c+(r+1))-1) =>
        graded τ «G» nodes A q) (F (r+1)).zero_eq).trans ?_
      rw [lower_zero,graded_faces]
    | succ k =>
      change gradedD P (graded τ «G» nodes ((F (r+1)).term (k+1)) q)=
        graded τ «G» nodes ((F r).term (k+1)) (horizontalD τ nodes r (k+1) q)+
        ((-1:ℤ)^(r+1)) • graded τ «G» nodes ((F (r+1)).term k) (verticalD τ nodes (r+1) k q)
      refine (graded_target_succ τ «G» nodes (m := (c+(r+1))+k) ((F (r+1)).term (k+1)) q).trans ?_
      refine (congrArg (fun A : NestedNormalFlags.Array τ «G» nodes (r+1) (k+1) ((c+(r+1))+k) =>
        graded τ «G» nodes A q) ((F (r+1)).succ_eq k)).trans ?_
      rw [graded_add,graded_scale,
        lower_succ,graded_faces,graded_source]
      exact congrArg (fun t : ℤ =>
        graded τ «G» nodes ((F r).term (k+1)) (horizontalD τ nodes r (k+1) q) +
        t • graded τ «G» nodes ((F (r+1)).term k) (verticalD τ nodes (r+1) k q)) (parity_pow (r+1))

/-- A diagonal is finite even when the original rectangle family and
covering space have arbitrarily many components. -/
def totalGraded (n : ℕ) : diagonal τ nodes n →ₗ[ℤ] Graded P where
  toFun z := ∑ p∈Finset.antidiagonal n,ev p.1 p.2 (z.val p.1 p.2)
  map_add' z w := by
    change (∑ p∈Finset.antidiagonal n,ev p.1 p.2 (z.val p.1 p.2+w.val p.1 p.2))= _
    simp only [map_add,Finset.sum_add_distrib]
  map_smul' a z := by
    change (∑ p∈Finset.antidiagonal n,ev p.1 p.2 (a • z.val p.1 p.2))= _
    simp only [Finset.smul_sum,RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro p _
    exact (ev p.1 p.2).map_smul a (z.val p.1 p.2)

local notation "E" => totalGraded τ «G» nodes square free entry edge off

theorem totalGraded_boundary (n : ℕ) (z : diagonal τ nodes (n+1)) :
    gradedD P (E (n+1) z)=E n (totalD τ nodes n z) := by
  change gradedD P (∑ p∈Finset.antidiagonal (n+1),ev p.1 p.2 (z.val p.1 p.2))= _
  rw [map_sum]
  simp_rw [term_boundary]
  rw [Finset.sum_add_distrib,
    Finset.Nat.sum_antidiagonal_succ (f := fun p : ℕ × ℕ => hval p.1 p.2 (z.val p.1 p.2)),
    Finset.Nat.sum_antidiagonal_succ' (f := fun p : ℕ × ℕ => vval p.1 p.2 (z.val p.1 p.2))]
  simp only [horizontalValue,verticalValue,LinearMap.zero_apply,zero_add,LinearMap.comp_apply,LinearMap.smul_apply]
  rw [← Finset.sum_add_distrib]
  change (∑ p∈Finset.antidiagonal n,_)=∑ p∈Finset.antidiagonal n,_
  apply Finset.sum_congr rfl
  intro p _
  change ev p.1 p.2 (horizontalD τ nodes p.1 p.2 (z.val (p.1+1) p.2))+
    ((-1:ℤ)^p.1) • ev p.1 p.2 (verticalD τ nodes p.1 p.2 (z.val p.1 (p.2+1)))=
    ev p.1 p.2 (horizontalD τ nodes p.1 p.2 (z.val (p.1+1) p.2)+
      ((-1:ℤ)^p.1) • verticalD τ nodes p.1 p.2 (z.val p.1 (p.2+1)))
  rw [map_add,map_zsmul]

theorem totalGraded_zero_cycle (z : diagonal τ nodes 0) : gradedD P (E 0 z)=0 := by
  change gradedD P (∑ p∈Finset.antidiagonal (0 : ℕ),ev p.1 p.2 (z.val p.1 p.2)) = 0
  rw [Finset.Nat.antidiagonal_zero,Finset.sum_singleton]
  exact term_zero_cycle τ «G» nodes square free entry edge off (z.val 0 0)

theorem totalGraded_supported (n j : ℕ) (z : diagonal τ nodes n) (hj : j≠c+n) : E n z j=0 := by
  change (∑ p∈Finset.antidiagonal n,ev p.1 p.2 (z.val p.1 p.2)) j=0
  rw [Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro p hp
  have sum : p.1+p.2=n := Finset.mem_antidiagonal.mp hp
  have different : j≠(c+p.1)+p.2 := by omega
  change put P ((c+p.1)+p.2) (evaluate τ «G» nodes ((F p.1).term p.2) (z.val p.1 p.2)) j=0
  simp only [put,LinearMap.single_apply,Pi.single_eq_of_ne different]

def component (n : ℕ) : diagonal τ nodes n →ₗ[ℤ] (relative P).X (c+n) :=
  (LinearMap.proj (c+n)).comp (E n)

local notation "cmp" => component τ «G» nodes square free entry edge off

theorem component_boundary (n : ℕ) (z : diagonal τ nodes (n+1)) :
    (relative P).d (c+n+1) (c+n) (cmp (n+1) z)=cmp n (totalD τ nodes n z) :=
  congrArg (fun u : Graded P => u (c+n)) (totalGraded_boundary τ «G» nodes square free entry edge off n z)

theorem component_zero_cycle (z : diagonal τ nodes 0) : (relative P).d c (c-1) (cmp 0 z)=0 := by
  cases c with
  | zero =>
    rw [(relative P).shape 0 0 (by decide)]
    rfl
  | succ c =>
    exact congrArg (fun u : Graded P => u c) (totalGraded_zero_cycle τ «G» nodes square free entry edge off z)

attribute [local instance 2300] Submodule.module in
/-- Degree zero lands in the actual normal-degree cycles. Every positive
degree keeps the actual relative chain in degree c+n. -/
def value : (n : ℕ) → (total τ nodes).X n ⟶ NormalCycleTruncation.space P c n
  | 0 => ModuleCat.ofHom ((cmp 0).codRestrict (Cut P c).g.hom.ker
      (component_zero_cycle τ «G» nodes square free entry edge off))
  | n+1 => ModuleCat.ofHom (cmp (n+1))

theorem value_read (n : ℕ) (z : diagonal τ nodes n) :
    NormalCycleTruncation.inclusion P c n (value τ «G» nodes square free entry edge off n z)=cmp n z := by
  cases n <;> rfl

/-- Evaluation of the chosen original flag operators is a genuine chain
map into the normal truncation of the same original relative pair. -/
def chainMap : total τ nodes ⟶ NormalCycleTruncation.complex P c :=
  ChainComplex.ofHom (value τ «G» nodes square free entry edge off) (fun n => by
    rw [total_d,NormalCycleTruncation.complex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply NormalCycleTruncation.inclusion_injective P c n
    change NormalCycleTruncation.inclusion P c n
      (NormalCycleTruncation.boundary P c n (value τ «G» nodes square free entry edge off (n+1) z))=
      NormalCycleTruncation.inclusion P c n
        (value τ «G» nodes square free entry edge off n (totalD τ nodes n z))
    rw [NormalCycleTruncation.boundary_read,value_read]
    exact component_boundary τ «G» nodes square free entry edge off n z)

/-- The codomain is the library integral homology of the original pair,
with the original normal-degree shift. -/
def homology (n : ℕ) : (total τ nodes).homology n ⟶ (LocalRelativeHomology.integral (c+n)).obj P :=
  homologyMap (chainMap τ «G» nodes square free entry edge off) n ≫
    (NormalCycleTruncation.homologyIso P c n).hom

theorem totalGraded_vertex (i : I) (n : ℕ)
    (q : ChainGroup (deck τ (nodes i).val.1 (nodes i).property) n) :
    E n (putVertex τ nodes n (signedAttach τ nodes (vertexFlag i) n q))=
      put P (c+n) ((relativeMap (regionInto τ «G» (nodes i))).f (c+n) ((entry i).value n q)) := by
  let q₀ := signedAttach τ nodes (vertexFlag i) n q
  have sum : E n (putVertex τ nodes n q₀)=ev 0 n q₀ := by
    change (∑ p∈Finset.antidiagonal n,ev p.1 p.2 ((putVertex τ nodes n q₀).val p.1 p.2))= _
    rw [Finset.sum_eq_single (0,n)]
    · rw [putVertex_at]
    · intro p _ ne
      rw [putVertex_off τ nodes n p.1 p.2 q₀ ne,map_zero]
    · intro absent
      exact False.elim (absent (Finset.mem_antidiagonal.mpr (zero_add n)))
  rw [sum]
  obtain ⟨z,rfl⟩ := projection_surjective (deck τ (nodes i).val.1 (nodes i).property) n q
  change put P (c+n) (evaluate τ «G» nodes ((F 0).term n)
    (project τ nodes 0 n (attach τ nodes (vertexFlag i) n z)))= _
  rw [evaluate_on_flag]
  rfl

theorem component_vertex (i : I) (n : ℕ)
    (q : ChainGroup (deck τ (nodes i).val.1 (nodes i).property) n) :
    cmp n (putVertex τ nodes n (signedAttach τ nodes (vertexFlag i) n q))=
      (relativeMap (regionInto τ «G» (nodes i))).f (c+n) ((entry i).value n q) := by
  have eq := congrArg (fun u : Graded P => u (c+n))
    (totalGraded_vertex τ «G» nodes square free entry edge off i n q)
  simp only [put,LinearMap.single_apply,Pi.single_eq_same] at eq
  exact eq

/-- Restricting the total evaluation to a single actual carrier gives
the originally chosen product operator followed by that carrier's
actual inclusion of pairs. -/
theorem chainMap_vertex (i : I) :
    vertexInclude τ nodes i ≫ chainMap τ «G» nodes square free entry edge off=
      NormalCycleTruncation.chainMap (entry i) ≫ NormalCycleTruncation.pairMap (regionInto τ «G» (nodes i)) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  change ∀ q : ChainGroup (deck τ (nodes i).val.1 (nodes i).property) n,_
  intro q
  apply NormalCycleTruncation.inclusion_injective P c n
  change NormalCycleTruncation.inclusion P c n
    (value τ «G» nodes square free entry edge off n (putVertex τ nodes n (signedAttach τ nodes (vertexFlag i) n q)))=
    NormalCycleTruncation.inclusion P c n
      (NormalCycleTruncation.pairComponent (regionInto τ «G» (nodes i)) n (NormalCycleTruncation.value (entry i) n q))
  rw [value_read,NormalCycleTruncation.pairComponent_read,NormalCycleTruncation.value_read]
  exact component_vertex τ «G» nodes square free entry edge off i n q

theorem homology_vertex (i : I) (n : ℕ) :
    homologyMap (vertexInclude τ nodes i) n ≫ homology τ «G» nodes square free entry edge off n=
      induced (OriginalNormalProductComparison.move (regionInto τ «G» (nodes i)) (entry i)) n := by
  rw [homology,← Category.assoc,← homologyMap_comp,chainMap_vertex,
    ← NormalCycleTruncation.move_chainMap,NormalCycleTruncation.chainMap_homology]

end Chosen

#print axioms evaluate_faces
#print axioms term_boundary
#print axioms chainMap
#print axioms homology
#print axioms chainMap_vertex
#print axioms homology_vertex

#print axioms regionInto_comp
#print axioms raw_attach
#print axioms raw_flip
#print axioms evaluate_project
#print axioms evaluate_on_flag
#print axioms evaluate_zero
#print axioms evaluate_add
#print axioms evaluate_scale
#print axioms evaluate_target
#print axioms evaluate_source
#print axioms gradedD_put_succ
#print axioms gradedD_put_zero
#print axioms gradedD_put_cycle
#print axioms graded_cast
#print axioms graded_zero
#print axioms graded_add
#print axioms graded_scale
#print axioms graded_target_succ
#print axioms graded_source
#print axioms graded_faces
#print axioms parity_pow
#print axioms signedAttach_project
#print axioms signedAttach_boundary
#print axioms putVertex_at
#print axioms putVertex_off
#print axioms putVertex_boundary
#print axioms lower_zero
#print axioms lower_succ
#print axioms term_zero_cycle
#print axioms totalGraded_boundary
#print axioms totalGraded_zero_cycle
#print axioms totalGraded_supported
#print axioms component_boundary
#print axioms component_zero_cycle
#print axioms value_read
#print axioms totalGraded_vertex
#print axioms component_vertex

end CriticalEmbedding.Coefficients.NestedThomEvaluation
