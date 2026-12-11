import CriticalEmbedding.Coefficients.SignedSubspaceChains
import CriticalEmbedding.Coefficients.HigherNormalChainFillings
import CriticalEmbedding.Coefficients.SingularSubdivisionChains
import Mathlib.Order.Fin.Basic

/-!
# Nested physical carriers for normal chain comparisons

Each flag records inclusions of both the lifted base and the parameter
rectangle. A face is evaluated on the original first domain and pushed
to the original final pair. The alternating boundary of those faces
squares to zero before any homology class is taken.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.NestedNormalFlags

open Set Function CategoryTheory CategoryTheory.Limits HomologicalComplex
open SingularSubdivision.Realization SignedSingular SignedSubspaceChains SignedExcision
open SingularChainComparison NormalChains SignedNormalChainComparison
open scoped Classical BigOperators Topology

section Flags

variable {I : Type*} [Preorder I] {B : Type*} [AddCommGroup B] {n : ℕ}

abbrev Flag (I : Type*) [Preorder I] (n : ℕ) := Fin (n+1) →o I

def «omit» (v : Flag I (n+1)) (i : Fin (n+2)) : Flag I n :=
  ⟨fun j => v (i.succAbove j),v.monotone.comp (Fin.strictMono_succAbove i).monotone⟩

theorem first_le_omit (v : Flag I (n+1)) (i : Fin (n+2)) : v 0≤«omit» v i 0 :=
  v.monotone (Fin.zero_le _)

theorem omit_le_last (v : Flag I (n+1)) (i : Fin (n+2)) : «omit» v i (Fin.last n)≤v (Fin.last (n+1)) :=
  v.monotone (Fin.le_last _)

def alternation (g : Flag I n → B) (v : Flag I (n+1)) : B :=
  ∑ i : Fin (n+2),((-1:ℤ)^i.val) • g («omit» v i)

theorem alternating_square (g : Flag I n → B) (v : Flag I (n+2)) :
    alternation (alternation g) v=0 := by
  let read (t : Fin (n+1) → I) : B := if h : Monotone t then g ⟨t,h⟩ else 0
  have hit (w : Flag I n) : read w=g w := by simp only [read,dif_pos w.monotone] <;> rfl
  have twice := congrArg (SingularSubdivision.AffineChains.extend read)
    (SingularSubdivision.AffineChains.boundary_boundary (n+1) (SingularSubdivision.AffineChains.generator (v : Fin (n+3) → I)))
  simp only [SingularSubdivision.AffineChains.boundary_generator,map_sum,map_smul,
    SingularSubdivision.AffineChains.extend_generator,map_zero] at twice
  change (∑ i : Fin (n+3),((-1:ℤ)^i.val) •
    (∑ j : Fin (n+2),((-1:ℤ)^j.val) • read («omit» («omit» v i) j)))=0 at twice
  simpa only [hit,alternation] using twice

end Flags

variable {X M : TopCat.{0}} (τ : X ⟶ X) («G» : Set M)

/-- The left support is invariant under the actual deck transformation;
the right support is an ordinary region of the physical parameter space. -/
abbrev Carrier (τ : X ⟶ X) (M : TopCat.{0}) :=
  {p : Set X × Set M // Invariant τ p.1}

abbrev source (a : Carrier τ M) := SignedChainComplex.complex (deck τ a.val.1 a.property)

def region (a : Carrier τ M) : TopPair.{0} := TopPair.ofSubset (X := TopCat.of a.val.2) {x | x.val∈«G»}

def regionMap {a b : Carrier τ M} (h : a≤b) : region τ «G» a ⟶ region τ «G» b :=
  TopPair.ofHom (SupportedSingular.nested h.2)
    (TopCat.ofHom ⟨fun x => ⟨Set.inclusion h.2 x.val,x.property⟩,
      ((continuous_subtype_val.subtype_mk _).comp continuous_subtype_val).subtype_mk _⟩) rfl

def sourceMap {a b : Carrier τ M} (h : a≤b) : source τ a ⟶ source τ b :=
  originalInclusion τ h.1 a.property b.property

theorem source_comp {a b d : Carrier τ M} (h : a≤b) (l : b≤d) :
    sourceMap τ (h.trans l)=sourceMap τ h ≫ sourceMap τ l := by
  exact SignedChainComplex.mapComplex_comp
    (deck τ a.val.1 a.property) (deck τ b.val.1 b.property) (deck τ d.val.1 d.property)
    (SupportedSingular.nested h.1) (SupportedSingular.nested l.1)
    (deck_nested τ h.1 a.property b.property) (deck_nested τ l.1 b.property d.property)
    (deck_nested τ (h.trans l).1 a.property d.property)

theorem source_id (a : Carrier τ M) : sourceMap τ (le_refl a)=𝟙 (source τ a) := by
  exact SignedChainComplex.mapComplex_id (deck τ a.val.1 a.property)
    (deck_nested τ (le_refl a).1 a.property a.property)

theorem region_comp {a b d : Carrier τ M} (h : a≤b) (l : b≤d) :
    regionMap τ «G» (h.trans l)=regionMap τ «G» h ≫ regionMap τ «G» l := by
  apply MorphismProperty.Arrow.Hom.ext <;> apply TopCat.ext <;> intro x <;> rfl

theorem region_id (a : Carrier τ M) : regionMap τ «G» (le_refl a)=𝟙 (region τ «G» a) := by
  apply MorphismProperty.Arrow.Hom.ext <;> apply TopCat.ext <;> intro x <;> rfl

abbrev Entry (k m : ℕ) (a b : Carrier τ M) := (source τ a).X k ⟶ (relative (region τ «G» b)).X m

def includeEntry {k m : ℕ} {a b d e : Carrier τ M} (h : a≤b) (l : d≤e)
    (z : Entry τ «G» k m b d) : Entry τ «G» k m a e :=
  (sourceMap τ h).f k ≫ z ≫ (relativeMap (regionMap τ «G» l)).f m

theorem include_identity {k m : ℕ} {a b : Carrier τ M} (z : Entry τ «G» k m a b) :
    includeEntry τ «G» (le_refl a) (le_refl b) z=z := by
  simp only [includeEntry,source_id,region_id,relativeMap_id,HomologicalComplex.id_f,
    Category.id_comp,Category.comp_id]

theorem include_twice {k m : ℕ} {a b d e f g : Carrier τ M} (hab : a≤b) (hbd : b≤d)
    (hef : e≤f) (hfg : f≤g) (z : Entry τ «G» k m d e) :
    includeEntry τ «G» hab hfg (includeEntry τ «G» hbd hef z)=
      includeEntry τ «G» (hab.trans hbd) (hef.trans hfg) z := by
  simp only [includeEntry,source_comp τ hab hbd,region_comp τ «G» hef hfg,relativeMap_comp,
    HomologicalComplex.comp_f,Category.assoc]

variable {I : Type*} [Preorder I] (nodes : I →o Carrier τ M) {n k m : ℕ}

abbrev Array (n k m : ℕ) := (v : Flag I n) →
  Entry τ «G» k m (nodes (v 0)) (nodes (v (Fin.last n)))

def faceEntry (A : Array τ «G» nodes n k m) (v : Flag I (n+1)) (i : Fin (n+2)) :=
  includeEntry τ «G» (nodes.monotone (first_le_omit v i)) (nodes.monotone (omit_le_last v i)) (A («omit» v i))

def coboundary (A : Array τ «G» nodes n k m) : Array τ «G» nodes (n+1) k m := fun v =>
  ∑ i : Fin (n+2),((-1:ℤ)^i.val) • faceEntry τ «G» nodes A v i

/-- Evaluation with fixed external endpoints permits the ordinary
double-face cancellation, including the first and last faces whose
own endpoints differ. -/
def readIn (A : Array τ «G» nodes n k m) (a b : I) (v : Flag I n) : Entry τ «G» k m (nodes a) (nodes b) :=
  if h : a≤v 0 ∧ v (Fin.last n)≤b then includeEntry τ «G» (nodes.monotone h.1) (nodes.monotone h.2) (A v) else 0

theorem readIn_of_bounds (A : Array τ «G» nodes n k m) {a b : I} (v : Flag I n)
    (lo : a≤v 0) (hi : v (Fin.last n)≤b) :
    readIn τ «G» nodes A a b v=includeEntry τ «G» (nodes.monotone lo) (nodes.monotone hi) (A v) := dif_pos ⟨lo,hi⟩

theorem readIn_coboundary (A : Array τ «G» nodes n k m) {a b : I} (v : Flag I (n+1))
    (lo : a≤v 0) (hi : v (Fin.last (n+1))≤b) :
    readIn τ «G» nodes (coboundary τ «G» nodes A) a b v=alternation (readIn τ «G» nodes A a b) v := by
  rw [readIn_of_bounds τ «G» nodes _ v lo hi]
  change _ ≫ (∑ i : Fin (n+2),((-1:ℤ)^i.val) • faceEntry τ «G» nodes A v i) ≫ _=_
  simp only [Preadditive.sum_comp,Preadditive.comp_sum,Preadditive.zsmul_comp,Preadditive.comp_zsmul,alternation]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun q : Entry τ «G» k m (nodes a) (nodes b) => ((-1:ℤ)^i.val) • q)
  rw [readIn_of_bounds τ «G» nodes A («omit» v i) (lo.trans (first_le_omit v i)) ((omit_le_last v i).trans hi)]
  exact include_twice τ «G» (nodes.monotone lo) (nodes.monotone (first_le_omit v i))
    (nodes.monotone (omit_le_last v i)) (nodes.monotone hi) _

theorem coboundary_squared (A : Array τ «G» nodes n k m) (v : Flag I (n+2)) :
    coboundary τ «G» nodes (coboundary τ «G» nodes A) v=0 := by
  let a := v 0
  let b := v (Fin.last (n+2))
  let read := readIn τ «G» nodes A a b
  have h := readIn_coboundary τ «G» nodes (coboundary τ «G» nodes A) v (le_refl a) (le_refl b)
  rw [readIn_of_bounds τ «G» nodes _ v (le_refl a) (le_refl b),include_identity] at h
  rw [h,← alternating_square read v]
  unfold alternation
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun q : Entry τ «G» k m (nodes a) (nodes b) => ((-1:ℤ)^i.val) • q)
    (readIn_coboundary τ «G» nodes A («omit» v i) (first_le_omit v i) (omit_le_last v i))

def targetBoundary (j : ℕ) (A : Array τ «G» nodes n k m) : Array τ «G» nodes n k j := fun v =>
  A v ≫ (relative (region τ «G» (nodes (v (Fin.last n))))).d m j

def sourceBoundary (j : ℕ) (A : Array τ «G» nodes n k m) : Array τ «G» nodes n j m := fun v =>
  (source τ (nodes (v 0))).d j k ≫ A v

theorem coboundary_zero :
    coboundary τ «G» nodes (0 : Array τ «G» nodes n k m)=0 := by
  funext v
  simp [coboundary,faceEntry,includeEntry]

theorem coboundary_add (A B : Array τ «G» nodes n k m) :
    coboundary τ «G» nodes (A+B)=coboundary τ «G» nodes A+coboundary τ «G» nodes B := by
  funext v
  simp only [coboundary,faceEntry,includeEntry,Pi.add_apply,Preadditive.add_comp,Preadditive.comp_add,
    smul_add,Finset.sum_add_distrib]

theorem coboundary_scale (z : ℤ) (A : Array τ «G» nodes n k m) :
    coboundary τ «G» nodes (z • A)=z • coboundary τ «G» nodes A := by
  funext v
  simp only [coboundary,faceEntry,includeEntry,Pi.smul_apply,Preadditive.zsmul_comp,
    Preadditive.comp_zsmul,Finset.smul_sum,smul_comm z]

theorem target_coboundary (j : ℕ) (A : Array τ «G» nodes n k m) :
    targetBoundary τ «G» nodes j (coboundary τ «G» nodes A)=coboundary τ «G» nodes (targetBoundary τ «G» nodes j A) := by
  funext v
  simp only [targetBoundary,coboundary,faceEntry,includeEntry,Preadditive.sum_comp,Preadditive.zsmul_comp]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun q : Entry τ «G» k j (nodes (v 0)) (nodes (v (Fin.last (n+1)))) => ((-1:ℤ)^i.val) • q)
  simp only [Category.assoc,HomologicalComplex.Hom.comm]

theorem source_coboundary (j : ℕ) (A : Array τ «G» nodes n k m) :
    sourceBoundary τ «G» nodes j (coboundary τ «G» nodes A)=coboundary τ «G» nodes (sourceBoundary τ «G» nodes j A) := by
  funext v
  simp only [sourceBoundary,coboundary,faceEntry,includeEntry,Preadditive.comp_sum,Preadditive.comp_zsmul]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun q : Entry τ «G» j m (nodes (v 0)) (nodes (v (Fin.last (n+1)))) => ((-1:ℤ)^i.val) • q)
  let map := sourceMap τ (nodes.monotone (first_le_omit v i))
  change _ ≫ map.f k ≫ _ ≫ _=map.f j ≫ (_ ≫ _) ≫ _
  simp only [Category.assoc]
  rw [← Category.assoc,← map.comm j k,Category.assoc]

/-- The lower arrays are the already prescribed faces at the preceding
flag dimension. Their alternating sum vanishes in the outermost actual
pair. The sign belongs to the differential in the signed base variable. -/
structure Stage (n d : ℕ) (sign : ℤ) where
  term : (k : ℕ) → Array τ «G» nodes n k (d+k)
  lowerZero : Array τ «G» nodes n 0 (d-1)
  lowerSucc : (k : ℕ) → Array τ «G» nodes n (k+1) (d+k)
  zero_eq : targetBoundary τ «G» nodes (d-1) (term 0)=lowerZero
  succ_eq : ∀ k,targetBoundary τ «G» nodes (d+k) (term (k+1))=
    lowerSucc k+sign • sourceBoundary τ «G» nodes (k+1) (term k)
  lowerZero_cancel : coboundary τ «G» nodes lowerZero=0
  lowerSucc_cancel : ∀ k,coboundary τ «G» nodes (lowerSucc k)=0

variable {d : ℕ} {sign : ℤ}

theorem next_zero (A : Stage τ «G» nodes n d sign) :
    targetBoundary τ «G» nodes (d-1) (coboundary τ «G» nodes (A.term 0))=0 := by
  rw [target_coboundary,A.zero_eq,A.lowerZero_cancel]

theorem next_succ (A : Stage τ «G» nodes n d sign) (k : ℕ) :
    targetBoundary τ «G» nodes (d+k) (coboundary τ «G» nodes (A.term (k+1)))=
      sign • sourceBoundary τ «G» nodes (k+1) (coboundary τ «G» nodes (A.term k)) := by
  rw [target_coboundary,A.succ_eq,coboundary_add,coboundary_scale,A.lowerSucc_cancel,zero_add,source_coboundary]

/-- All faces of the next flag define a single closed family of the
required dimension in its last rectangle, on its first restricted cover. -/
def obstruction (A : Stage τ «G» nodes n d sign) (v : Flag I (n+1)) :
    HigherNormalChainFillings.ClosedFamily (deck τ (nodes (v 0)).val.1 (nodes (v 0)).property)
      (region τ «G» (nodes (v (Fin.last (n+1))))) d sign where
  value k := (coboundary τ «G» nodes (A.term k) v).hom
  at_zero x := by
    exact congrArg (fun e : Array τ «G» nodes (n+1) 0 (d-1) => e v x) (next_zero τ «G» nodes A)
  at_succ k x := by
    have eq := congrArg (fun e : Array τ «G» nodes (n+1) (k+1) (d+k) => e v x) (next_succ τ «G» nodes A k)
    change _=sign • (coboundary τ «G» nodes (A.term k) v) ((source τ (nodes (v 0))).d (k+1) k x) at eq
    simp only [source,SignedChainComplex.complex_d] at eq
    exact eq

def fillFlag (A : Stage τ «G» nodes n d sign) (v : Flag I (n+1)) (square : ∀ x,τ (τ x)=x)
    (free : ∀ x,τ x≠x)
    (vanish : ∀ k,IsZero (Group (region τ «G» (nodes (v (Fin.last (n+1))))) (d+k))) :
    HigherNormalChainFillings.Filling (obstruction τ «G» nodes A v) := by
  let a := nodes (v 0)
  have sq : deck τ a.val.1 a.property ≫ deck τ a.val.1 a.property=𝟙 _ :=
    TopCat.ext fun z => Subtype.ext (square z.val)
  have fr (z : a.val.1) : deck τ a.val.1 a.property z≠z := fun eq => free z.val (congrArg Subtype.val eq)
  exact HigherNormalChainFillings.fill _ sq fr vanish

end CriticalEmbedding.Coefficients.NestedNormalFlags
