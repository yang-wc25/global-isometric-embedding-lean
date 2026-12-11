import CriticalEmbedding.Coefficients.NormalThomCoverCone
import CriticalEmbedding.Coefficients.NestedNormalFlags

/-!
# Extending a normal comparison over an additional carrier

The normal degree increases by one each time a rectangle is added to
a flag. The new comparison has the prescribed faces. Its base boundary
has the opposite parity from the preceding comparison.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace CriticalEmbedding.Coefficients.NestedNormalFlags

open Set Function CategoryTheory CategoryTheory.Limits HomologicalComplex
open SingularSubdivision.Realization SignedSingular SignedSubspaceChains SignedExcision
open SingularChainComparison NormalChains SignedNormalChainComparison NormalThomCoverCone
open OriginalNormalProductComparison
open scoped Classical BigOperators Topology

variable {X M : TopCat.{0}} (τ : X ⟶ X) («G» : Set M) {I : Type*} [Preorder I] (nodes : I →o Carrier τ M)
  {n k m l d c : ℕ} {sign : ℤ}

private def transDegree {j : ℕ} (eq : m=j) (A : Array τ «G» nodes n k m) : Array τ «G» nodes n k j :=
  eq ▸ A

private theorem target_transDegree {i j t u : ℕ} (hi : i=j) (ht : t=u) (A : Array τ «G» nodes n k i) :
    targetBoundary τ «G» nodes u (transDegree τ «G» nodes hi A)=
      transDegree τ «G» nodes ht (targetBoundary τ «G» nodes t A) := by subst j; subst u; rfl

private theorem source_transDegree {i j : ℕ} (hi : i=j) (A : Array τ «G» nodes n k i) :
    sourceBoundary τ «G» nodes l (transDegree τ «G» nodes hi A)=
      transDegree τ «G» nodes hi (sourceBoundary τ «G» nodes l A) := by subst j; rfl

private theorem coboundary_transDegree {i j : ℕ} (hi : i=j) (A : Array τ «G» nodes n k i) :
    coboundary τ «G» nodes (transDegree τ «G» nodes hi A)=transDegree τ «G» nodes hi (coboundary τ «G» nodes A) := by subst j; rfl

private theorem transDegree_zero {i j : ℕ} (hi : i=j) :
    transDegree τ «G» nodes hi (0 : Array τ «G» nodes n k i)=0 := by subst j; rfl

private theorem transDegree_sum {i j : ℕ} (hi : i=j) (z : ℤ) (A B : Array τ «G» nodes n k i) :
    transDegree τ «G» nodes hi (A+z • B)=transDegree τ «G» nodes hi A+z • transDegree τ «G» nodes hi B := by subst j; rfl

variable (A : Stage τ «G» nodes n d sign)
  (f : ∀ v : Flag I (n+1),HigherNormalChainFillings.Filling (obstruction τ «G» nodes A v))

def filledTerm (k : ℕ) : Array τ «G» nodes (n+1) k (d+k+1) :=
  fun v => ModuleCat.ofHom ((f v).term k)

theorem filled_zero : targetBoundary τ «G» nodes d (filledTerm τ «G» nodes A f 0)=coboundary τ «G» nodes (A.term 0) := by
  funext v
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun x => (f v).at_zero x

theorem filled_succ (k : ℕ) :
    targetBoundary τ «G» nodes (d+k+1) (filledTerm τ «G» nodes A f (k+1))=
      coboundary τ «G» nodes (A.term (k+1))+(-sign) • sourceBoundary τ «G» nodes (k+1) (filledTerm τ «G» nodes A f k) := by
  funext v
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have eq := (f v).at_succ k x
  rw [sub_eq_add_neg,← neg_zsmul] at eq
  change _=(_+(-sign) • ((f v).term k ((source τ (nodes (v 0))).d (k+1) k x)))
  simp only [source,SignedChainComplex.complex_d]
  exact eq

/-- Both levels in the new stage have the actual signed boundary of the
already chosen faces. Double faces cancel exactly in the last carrier. -/
def advance : Stage τ «G» nodes (n+1) (d+1) (-sign) := by
  let sh (k : ℕ) : d+k+1=d+1+k := (Nat.succ_add d k).symm
  refine {
    term := fun k => transDegree τ «G» nodes (sh k) (filledTerm τ «G» nodes A f k)
    lowerZero := coboundary τ «G» nodes (A.term 0)
    lowerSucc := fun k => transDegree τ «G» nodes (sh k) (coboundary τ «G» nodes (A.term (k+1)))
    zero_eq := ?_
    succ_eq := ?_
    lowerZero_cancel := funext (coboundary_squared τ «G» nodes (A.term 0))
    lowerSucc_cancel := ?_ }
  · exact filled_zero τ «G» nodes A f
  · intro k
    rw [target_transDegree τ «G» nodes (sh (k+1)) (sh k),
      filled_succ,transDegree_sum,source_transDegree]
  · intro k
    rw [coboundary_transDegree,show coboundary τ «G» nodes (coboundary τ «G» nodes (A.term (k+1)))=0 from
      funext (coboundary_squared τ «G» nodes (A.term (k+1))),transDegree_zero]

variable (square : ∀ x,τ (τ x)=x) (free : ∀ x,τ x≠x)

def advanceAbove (off : ∀ i : I,∀ k,IsZero (Group (region τ «G» (nodes i)) (d+k))) :
    Stage τ «G» nodes (n+1) (d+1) (-sign) :=
  advance τ «G» nodes A (fun v => fillFlag τ «G» nodes A v square free (off _))

variable (entry : ∀ i : I,Operator (deck τ (nodes i).val.1 (nodes i).property) c (region τ «G» (nodes i)))

def vertexStage : Stage τ «G» nodes 0 c 1 where
  term k v := ModuleCat.ofHom ((entry (v 0)).value k)
  lowerZero := 0
  lowerSucc _ := 0
  zero_eq := by
    funext v
    apply ModuleCat.hom_ext
    exact LinearMap.ext (entry (v 0)).zero_cycle
  succ_eq k := by
    funext v
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let y := (entry (v 0)).value k ((source τ (nodes (v 0))).d (k+1) k x)
    change _ = 0 + (1:ℤ) • y
    refine Eq.trans ?_ ((one_zsmul y).symm.trans (zero_add _).symm)
    dsimp only [y]
    simp only [source,SignedChainComplex.complex_d]
    exact (entry (v 0)).boundary k x
  lowerZero_cancel := coboundary_zero τ «G» nodes
  lowerSucc_cancel _ := coboundary_zero τ «G» nodes

def upperEdge {i j : I} (h : i≤j) : Operator (deck τ (nodes i).val.1 (nodes i).property) c (region τ «G» (nodes j)) :=
  restricted τ (nodes.monotone h).1 (nodes i).property (nodes j).property (entry j)

def lowerEdge {i j : I} (h : i≤j) : Operator (deck τ (nodes i).val.1 (nodes i).property) c (region τ «G» (nodes j)) :=
  move (regionMap τ «G» (nodes.monotone h)) (entry i)

theorem edge_boundary (v : Flag I 1) (k : ℕ) (x : (source τ (nodes (v 0))).X k) :
    (coboundary τ «G» nodes ((vertexStage τ «G» nodes entry).term k) v) x=
      (upperEdge τ «G» nodes entry (v.monotone (Fin.zero_le (Fin.last 1)))).value k x-
        (lowerEdge τ «G» nodes entry (v.monotone (Fin.zero_le (Fin.last 1)))).value k x := by
  unfold coboundary
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,neg_zsmul,one_zsmul,sub_eq_add_neg]
  have first : faceEntry τ «G» nodes ((vertexStage τ «G» nodes entry).term k) v 0 x=
      (upperEdge τ «G» nodes entry (v.monotone (Fin.zero_le (Fin.last 1)))).value k x := by
    change (relativeMap (regionMap τ «G» (le_refl (nodes (v (Fin.last 1)))))).f (c+k)
      ((entry (v (Fin.last 1))).value k ((sourceMap τ (nodes.monotone (v.monotone (Fin.zero_le (Fin.last 1))))).f k x))=_
    rw [region_id,relativeMap_id] <;> rfl
  have last : faceEntry τ «G» nodes ((vertexStage τ «G» nodes entry).term k) v 1 x=
      (lowerEdge τ «G» nodes entry (v.monotone (Fin.zero_le (Fin.last 1)))).value k x := by
    change (relativeMap (regionMap τ «G» (nodes.monotone (v.monotone (Fin.zero_le (Fin.last 1)))))).f (c+k)
      ((entry (v 0)).value k ((sourceMap τ (le_refl (nodes (v 0)))).f k x))=_
    rw [source_id] <;> rfl
  change (faceEntry τ «G» nodes ((vertexStage τ «G» nodes entry).term k) v 0) x +
    - (faceEntry τ «G» nodes ((vertexStage τ «G» nodes entry).term k) v 1) x = _
  rw [first,last]

variable (edge : ∀ (i j : I) (h : i≤j),Comparison (upperEdge τ «G» nodes entry h) (lowerEdge τ «G» nodes entry h))

def edgeFilling (v : Flag I 1) : HigherNormalChainFillings.Filling
    (obstruction τ «G» nodes (vertexStage τ «G» nodes entry) v) where
  term := (edge (v 0) (v (Fin.last 1)) (v.monotone (Fin.zero_le _))).hom
  at_zero x := by
    change _=(coboundary τ «G» nodes ((vertexStage τ «G» nodes entry).term 0) v) x
    exact ((edge (v 0) (v (Fin.last 1)) (v.monotone (Fin.zero_le _))).at_zero x).trans
      (edge_boundary τ «G» nodes entry v 0 x).symm
  at_succ k x := by
    change _=(coboundary τ «G» nodes ((vertexStage τ «G» nodes entry).term (k+1)) v) x-(1:ℤ) • _
    refine ((edge (v 0) (v (Fin.last 1)) (v.monotone (Fin.zero_le _))).at_succ k x).trans ?_
    exact congrArg₂ (· - ·) (edge_boundary τ «G» nodes entry v (k+1) x).symm (one_zsmul _).symm

def edgeStage : Stage τ «G» nodes 1 (c+1) (-1) :=
  advance τ «G» nodes (vertexStage τ «G» nodes entry) (edgeFilling τ «G» nodes entry edge)

/-- The parity of a face boundary changes at every flag extension. -/
def parity : ℕ → ℤ
  | 0 => 1
  | r+1 => -parity r

variable (off : ∀ i : I,∀ j,c<j → IsZero (Group (region τ «G» (nodes i)) j))

/-- All flag dimensions use the same lower operators and the same edge
homotopies. The induction fills the next discrepancy inside the last
rectangle and retains the completed comparisons on all smaller flags. -/
def filtration : (r : ℕ) → Stage τ «G» nodes r (c+r) (parity r)
  | 0 => vertexStage τ «G» nodes entry
  | 1 => edgeStage τ «G» nodes entry edge
  | r+2 => advanceAbove τ «G» nodes (filtration (r+1)) square free fun i k => off i (c+(r+1)+k) (by omega)

theorem filtration_boundary (r k : ℕ) (v : Flag I (r+2)) :
    (filtration τ «G» nodes square free entry edge off (r+2)).lowerSucc k v=
      transDegree τ «G» nodes ((Nat.succ_add (c+(r+1)) k).symm)
        (coboundary τ «G» nodes ((filtration τ «G» nodes square free entry edge off (r+1)).term (k+1))) v := rfl

private def filtrationOfClasses
    (agree : ∀ (i j : I) (ij : i ≤ j) (σ : Simplex (TopCat.of (nodes i).val.1) 0),
      classOf (region τ «G» (nodes j)) c (atVertex (upperEdge τ «G» nodes entry ij) σ) =
        classOf (region τ «G» (nodes j)) c (atVertex (lowerEdge τ «G» nodes entry ij) σ)) :
    (r : ℕ) → Stage τ «G» nodes r (c+r) (parity r) := by
  refine filtration τ «G» nodes square free entry ?_ off
  intro i j ij
  let a := nodes i
  have sq : deck τ a.val.1 a.property ≫ deck τ a.val.1 a.property = 𝟙 _ :=
    TopCat.ext fun z => Subtype.ext (square z.val)
  have fr (z : a.val.1) : deck τ a.val.1 a.property z ≠ z :=
    fun eq => free z.val (congrArg Subtype.val eq)
  exact of_classes (upperEdge τ «G» nodes entry ij) (lowerEdge τ «G» nodes entry ij)
    sq fr (agree i j ij) (fun k => off j (c+k+1) (by omega))

section Geometry

open ResidualHomologyPatch ResidualPatchOrientation FlagStarRows.ClosedIncidence IntegralOrientationCover

variable {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- An actual normal rectangle in one ambient parameter coordinate
domain. The chart may change with the label. -/
structure OriginalRectangle (E Z : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] (good : Set E) where
  atPoint : E
  residual : E → Z
  domain : Set E
  coordinates : ResidualCoordinates residual atPoint domain
  sign_domain : ∀ y∈coordinates.chart.source,y∈good ↔ (coordinates.chart y).2≠0
  s : ℝ
  r : ℝ
  hs : 0<s
  hr : 0<r
  box : Box coordinates s r

variable (good : Set E) («π» : X ⟶ TopCat.of E) (same : ∀ x,«π» (τ x)=«π» x)

abbrev room (R : OriginalRectangle E Z good) := patch R.coordinates R.s R.r

instance : Preorder (OriginalRectangle E Z good) := Preorder.lift (room good)

def actualNodes : OriginalRectangle E Z good →o Carrier τ (TopCat.of E) where
  toFun R := ⟨(«π» ⁻¹' room good R,room good R),invariant_preimage τ «π» same (room good R)⟩
  monotone' _ _ h := ⟨preimage_mono h,h⟩

local notation "Γ" => actualNodes (Z := Z) τ good «π» same

def tangentBase (R : OriginalRectangle E Z good) :
    TopCat.of (Γ R).val.1 ⟶ TopCat.of (Base (F := R.residual) (a := R.atPoint) R.s) := by
  let u : TopCat.of (Γ R).val.1 → E := fun x => «π» x.val
  have cont : Continuous u := «π».hom.continuous.comp continuous_subtype_val
  have ranges (x : TopCat.of (Γ R).val.1) : u x∈R.coordinates.chart.source := x.property.1
  exact TopCat.ofHom ⟨fun x => ⟨(R.coordinates.chart (u x)).1,x.property.2.1⟩,
    (continuous_fst.comp (R.coordinates.chart.continuousOn.comp_continuous cont ranges)).subtype_mk _⟩

theorem tangent_over (R : OriginalRectangle E Z good) (x : TopCat.of (Γ R).val.1) :
    tangentBase τ good «π» same R (deck τ (Γ R).val.1 (Γ R).property x)=tangentBase τ good «π» same R x :=
  Subtype.ext (congrArg (fun y => (R.coordinates.chart y).1) (same x.val))

variable (pos : 0<c) (dim : Module.finrank ℝ Z=c)
  (read : (R : OriginalRectangle E Z good) → C(TopCat.of (actualNodes (Z := Z) τ good «π» same R).val.1,Sheet))
  (anti : ∀ R x,read R (deck τ (actualNodes (Z := Z) τ good «π» same R).val.1 (actualNodes (Z := Z) τ good «π» same R).property x)=flip (read R x))
  (h : (R : OriginalRectangle E Z good) → Group (LocalRelativeHomology.normalPair Z) c)

def originalEntry (R : OriginalRectangle E Z good) :
    Operator (deck τ (Γ R).val.1 (Γ R).property) c (region τ good (Γ R)) :=
  original R.coordinates good R.sign_domain _ (tangentBase τ good «π» same R) (read R)
    (tangent_over τ good «π» same R) (anti R) c pos dim (h R) R.hr R.box

include pos dim in
theorem rectangle_off (R : OriginalRectangle E Z good) (j : ℕ) (high : c<j) :
    IsZero (Group (region τ good (Γ R)) j) :=
  IsZero.of_iso (NormalHomologyDegrees.original_off Z c pos dim j high.ne')
    (fullIso R.coordinates good R.sign_domain R.s R.r R.hs R.hr R.box j)

local notation "E₀" => originalEntry τ good «π» same pos dim read anti h

set_option diagnostics true in
set_option maxHeartbeats 2000000 in
/-- Only the equality of the two signed normal primitives on a nested
edge must be checked in the coordinate atlas. All higher edges, faces
and flags have their comparisons produced inside the original target. -/
def originalFiltration
    (agree : ∀ (i j : OriginalRectangle E Z good) (ij : i≤j)
      (σ : Simplex (TopCat.of (Γ i).val.1) 0),
      classOf (region τ good (Γ j)) c (atVertex (upperEdge τ good Γ E₀ ij) σ)=
        classOf (region τ good (Γ j)) c (atVertex (lowerEdge τ good Γ E₀ ij) σ)) :
    (r : ℕ) → Stage τ good Γ r (c+r) (parity r) := by
  have vanish (R : OriginalRectangle E Z good) (m : ℕ) (hm : c < m) :
      IsZero (Group (region τ good (Γ R)) m) :=
    rectangle_off (X := X) (E := E) (Z := Z) (c := c) τ good «π» same pos dim R m hm
  exact filtrationOfClasses (X := X) (M := TopCat.of E) (I := OriginalRectangle E Z good)
    (c := c) τ good Γ square free E₀ vanish agree

end Geometry

#print axioms filled_zero
#print axioms filled_succ
#print axioms advance
#print axioms vertexStage
#print axioms edge_boundary
#print axioms edgeFilling
#print axioms filtration
#print axioms filtration_boundary
#print axioms tangent_over
#print axioms rectangle_off
#print axioms originalFiltration

end CriticalEmbedding.Coefficients.NestedNormalFlags
