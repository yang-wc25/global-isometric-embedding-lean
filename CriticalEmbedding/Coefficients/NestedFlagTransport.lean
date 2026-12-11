import CriticalEmbedding.Coefficients.NestedFlagHomotopies

/-! Reading the two original rectangle filtrations on a common index.
The source map of covers precomposes signed chains. The ambient map
postcomposes relative chains. Both are maps on the given spaces and
commute with all face restrictions before homology. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.NestedFlagTransport

open CategoryTheory CategoryTheory.Limits HomologicalComplex Set Function
open NestedNormalFlags NestedFlagHomotopies NormalChains SignedNormalChainComparison
  SignedSubspaceChains SignedSingular SingularChainComparison
open scoped BigOperators Classical

variable {X M : TopCat.{0}} (τ : X ⟶ X) («G» : Set M) {I : Type*} [Preorder I]
  (N : I →o Carrier τ M) {c : ℕ}
local notation:max "Arr" r:arg k:arg t:arg => NestedNormalFlags.Array τ «G» N r k t
local notation "S" => NestedFlagHomotopies.System τ «G» N c

private def atDegree {r k p q : ℕ} (h : p=q) (A : Arr r k p) : Arr r k q := h ▸ A

private theorem degree_faces {r k p q : ℕ} (h : p=q) (A : Arr r k p) :
    coboundary τ «G» N (atDegree τ «G» N h A)=atDegree τ «G» N h (coboundary τ «G» N A) := by
  subst q
  rfl

variable (sq : ∀ x,τ (τ x)=x) (fr : ∀ x,τ x≠x)
  (entry : ∀ i : I,Operator (deck τ (N i).val.1 (N i).property) c (region τ «G» (N i)))
  (edge : ∀ (i j : I) (ij : i≤j),Comparison (upperEdge τ «G» N entry ij) (lowerEdge τ «G» N entry ij))
  (off : ∀ i : I, ∀ k : ℕ,c<k → IsZero (Group (region τ «G» (N i)) k))

local notation "F" => NestedNormalFlags.filtration τ «G» N sq fr entry edge off

private theorem lower_zero (r : ℕ) :
    (F (r+1)).lowerZero=coboundary τ «G» N ((F r).term 0) := by
  cases r <;> rfl

private theorem lower_succ (r k : ℕ) :
    (F (r+1)).lowerSucc k=
      atDegree τ «G» N (show c+r+(k+1)=c+(r+1)+k by omega) (coboundary τ «G» N ((F r).term (k+1))) := by
  cases r <;> rfl

/-- This is the actual elected filtration, with its specified initial
operators, edge comparisons and all subsequent chosen fillings. -/
def elected : S where
  value r k t eq := atDegree τ «G» N eq ((F r).term k)
  vertex_zero := (F 0).zero_eq
  vertex_succ k := by
    change targetBoundary τ «G» N (c+k) ((F 0).term (k+1))=sourceBoundary τ «G» N (k+1) ((F 0).term k)
    have eq := (F 0).succ_eq k
    change _=0+(1:ℤ) • sourceBoundary τ «G» N (k+1) ((F 0).term k) at eq
    simp only [zero_add,one_zsmul] at eq
    exact eq
  next_zero := by
    intro r t eq
    subst t
    change targetBoundary τ «G» N (c+r) ((F (r+1)).term 0)=coboundary τ «G» N ((F r).term 0)
    exact ((F (r+1)).zero_eq).trans (lower_zero τ «G» N sq fr entry edge off r)
  next_succ := by
    intro r k t eq
    subst t
    change targetBoundary τ «G» N (c+(r+1)+k) ((F (r+1)).term (k+1))=
      coboundary τ «G» N (atDegree τ «G» N (show c+r+(k+1)=c+(r+1)+k by omega) ((F r).term (k+1)))+
        parity (r+1) • sourceBoundary τ «G» N (k+1) ((F (r+1)).term k)
    rw [(F (r+1)).succ_eq,lower_succ,degree_faces]

theorem elected_vertex (k : ℕ) (v : Flag I 0) :
    (elected τ «G» N sq fr entry edge off).value 0 k (c+k) rfl v=ModuleCat.ofHom ((entry (v 0)).value k) := rfl

section Change

variable {Y P : TopCat.{0}} (υ : Y ⟶ Y) (U : Set P) {J : Type*} [Preorder J]
  (K : J →o Carrier υ P) (labels : I →o J)
  (φ : X ⟶ Y) (comm : τ ≫ φ=φ ≫ υ) (f : P ⟶ M) (good : MapsTo f U «G»)
  (sends : ∀ i,MapsTo φ (N i).val.1 (K (labels i)).val.1)
  (lands : ∀ i,MapsTo f (K (labels i)).val.2 (N i).val.2)

private def onSet {A B : TopCat.{0}} (p : A ⟶ B) {T : Set A} {V : Set B} (h : MapsTo p T V) :
    TopCat.of T ⟶ TopCat.of V :=
  TopCat.ofHom ⟨fun x => ⟨p x.val,h x.property⟩,(p.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

def onCover (i : I) : TopCat.of (N i).val.1 ⟶ TopCat.of (K (labels i)).val.1 := onSet φ (sends i)

local notation "φ₀" => onCover τ N υ K labels φ sends

include comm in
theorem onCover_deck (i : I) :
    deck τ (N i).val.1 (N i).property ≫ φ₀ i=φ₀ i ≫ deck υ (K (labels i)).val.1 (K (labels i)).property :=
  TopCat.ext fun x => Subtype.ext (congrArg (fun h : X ⟶ Y => h x.val) comm)

def sourceArrow (i : I) : source τ (N i) ⟶ source υ (K (labels i)) :=
  SignedChainComplex.mapComplex _ _ (φ₀ i) (onCover_deck τ N υ K labels φ comm sends i)

def parameterArrow (i : I) : region υ U (K (labels i)) ⟶ region τ «G» (N i) :=
  TopPair.ofHom (onSet f (lands i))
    (TopCat.ofHom ⟨fun x => ⟨onSet f (lands i) x.val,good x.property⟩,
      (((onSet f (lands i)).hom.continuous).comp continuous_subtype_val).subtype_mk _⟩) rfl

local notation "s₀" => sourceArrow τ N υ K labels φ comm sends
local notation "p₀" => parameterArrow τ «G» N υ U K labels f good lands

theorem source_natural {i j : I} (h : i≤j) :
    sourceMap τ (N.monotone h) ≫ s₀ j=s₀ i ≫ sourceMap υ (K.monotone (labels.monotone h)) := by
  let s := SupportedSingular.nested (N.monotone h).1
  let t := SupportedSingular.nested (K.monotone (labels.monotone h)).1
  have commutes : deck τ (N i).val.1 (N i).property ≫ (s ≫ φ₀ j) =
      (s ≫ φ₀ j) ≫ deck υ (K (labels j)).val.1 (K (labels j)).property :=
    TopCat.ext fun x => Subtype.ext (congrArg (fun a : X ⟶ Y => a x.val) comm)
  exact (SignedChainComplex.mapComplex_comp _ _ _ s (φ₀ j)
    (deck_nested τ (N.monotone h).1 (N i).property (N j).property)
    (onCover_deck τ N υ K labels φ comm sends j) commutes).symm.trans
    (SignedChainComplex.mapComplex_comp _ _ _ (φ₀ i) t
      (onCover_deck τ N υ K labels φ comm sends i)
      (deck_nested υ (K.monotone (labels.monotone h)).1 (K (labels i)).property
        (K (labels j)).property) commutes)

theorem parameter_natural {i j : I} (h : i≤j) :
    regionMap υ U (K.monotone (labels.monotone h)) ≫ p₀ j=p₀ i ≫ regionMap τ «G» (N.monotone h) := by
  apply MorphismProperty.Arrow.Hom.ext <;> apply TopCat.ext <;> intro x <;> rfl

local notation:max "Brr" r:arg k:arg t:arg => NestedNormalFlags.Array υ U K r k t

def read {r k t : ℕ} (A : Brr r k t) : Arr r k t := fun v =>
  (s₀ (v 0)).f k ≫ A (labels.comp v) ≫ (relativeMap (p₀ (v (Fin.last r)))).f t

local notation "lifted" => read τ «G» N υ U K labels φ comm f good sends lands

private theorem read_face {r k t : ℕ} (A : Brr r k t) (v : Flag I (r+1)) (i : Fin (r+2)) :
    faceEntry τ «G» N (lifted A) v i=
      (s₀ (v 0)).f k ≫ faceEntry υ U K A (labels.comp v) i ≫ (relativeMap (p₀ (v (Fin.last (r+1))))).f t := by
  let e := first_le_omit v i
  let l := omit_le_last v i
  have left := congrArg (fun g : source τ (N (v 0)) ⟶ source υ (K (labels («omit» v i 0))) => g.f k)
    (source_natural τ N υ K labels φ comm sends e)
  have right := congrArg (fun g : region υ U (K (labels («omit» v i (Fin.last r)))) ⟶
      region τ «G» (N (v (Fin.last (r+1)))) => (relativeMap g).f t)
    (parameter_natural τ «G» N υ U K labels f good lands l)
  simp only [HomologicalComplex.comp_f,relativeMap_comp] at left right
  let a₁ := (sourceMap τ (N.monotone e)).f k
  let a₂ := (s₀ («omit» v i 0)).f k
  let b₁ := (s₀ (v 0)).f k
  let b₂ := (sourceMap υ (K.monotone (labels.monotone e))).f k
  let t₁ := (relativeMap (p₀ («omit» v i (Fin.last r)))).f t
  let t₂ := (relativeMap (regionMap τ «G» (N.monotone l))).f t
  let u₁ := (relativeMap (regionMap υ U (K.monotone (labels.monotone l)))).f t
  let u₂ := (relativeMap (p₀ (v (Fin.last (r+1))))).f t
  let z := A (labels.comp («omit» v i))
  change a₁ ≫ (a₂ ≫ z ≫ t₁) ≫ t₂=b₁ ≫ (b₂ ≫ z ≫ u₁) ≫ u₂
  calc
    _=(a₁ ≫ a₂) ≫ z ≫ (t₁ ≫ t₂) := by simp only [Category.assoc]
    _=(b₁ ≫ b₂) ≫ z ≫ (u₁ ≫ u₂) := by
      change a₁ ≫ a₂=b₁ ≫ b₂ at left
      change u₁ ≫ u₂=t₁ ≫ t₂ at right
      rw [left,← right]
    _=_ := by simp only [Category.assoc]

theorem read_faces {r k t : ℕ} (A : Brr r k t) :
    coboundary τ «G» N (lifted A)=lifted (coboundary υ U K A) := by
  funext v
  change (∑ i : Fin (r+2),((-1:ℤ)^i.val) • faceEntry τ «G» N (lifted A) v i)=
    _ ≫ (∑ i : Fin (r+2),((-1:ℤ)^i.val) • faceEntry υ U K A (labels.comp v) i) ≫ _
  simp only [Preadditive.comp_sum,Preadditive.sum_comp,Preadditive.comp_zsmul,Preadditive.zsmul_comp,read_face]

theorem read_target {r k t : ℕ} (j : ℕ) (A : Brr r k t) :
    targetBoundary τ «G» N j (lifted A)=lifted (targetBoundary υ U K j A) := by
  funext v
  simp only [targetBoundary,read,Category.assoc,HomologicalComplex.Hom.comm] <;> rfl

theorem read_source {r k t : ℕ} (j : ℕ) (A : Brr r k t) :
    sourceBoundary τ «G» N j (lifted A)=lifted (sourceBoundary υ U K j A) := by
  funext v
  change _ ≫ _ ≫ _ ≫ _=_ ≫ (_ ≫ _) ≫ _
  simp only [Category.assoc]
  rw [← Category.assoc,← (s₀ (v 0)).comm j k,Category.assoc] <;> rfl

theorem read_add {r k t : ℕ} (A B : Brr r k t) :
    lifted (A+B)=lifted A+lifted B := by
  funext v
  simp only [read,Pi.add_apply,Preadditive.add_comp,Preadditive.comp_add]

theorem read_smul {r k t : ℕ} (z : ℤ) (A : Brr r k t) :
    lifted (z • A)=z • lifted A := by
  funext v
  simp only [read,Pi.smul_apply,Preadditive.zsmul_comp,Preadditive.comp_zsmul]

def along (A : NestedFlagHomotopies.System υ U K c) : S where
  value r k t eq := lifted (A.value r k t eq)
  vertex_zero := by rw [read_target,A.vertex_zero]; funext v; simp [read]
  vertex_succ k := by rw [read_target,A.vertex_succ,read_source]
  next_zero r t h := by rw [read_target,A.next_zero r t h,read_faces]
  next_succ r k t h := by rw [read_target,A.next_succ r k t h,read_add,read_smul,read_source,read_faces]

end Change

#print axioms elected
#print axioms along
end CriticalEmbedding.Coefficients.NestedFlagTransport
