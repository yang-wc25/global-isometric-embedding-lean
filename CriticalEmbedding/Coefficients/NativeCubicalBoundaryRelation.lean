import CriticalEmbedding.Coefficients.NativeOrderedCubeFaces

/-! # The alternating relation among based cubical faces

Starting at the last axis, fold neighboring axes into their common
ordered face group. Each fold removes one full pair of faces while
preserving the signed product. When only the first pair remains, the
original intervening cell itself gives a homotopy relative to the
entire rim. The same formula then applies to each normalized singular
simplex by its ordered barycentric parametrization. -/

noncomputable section
open Set Function
open scoped Classical BigOperators Topology

namespace CriticalEmbedding.Coefficients.ColorCarrier.RelativeDisks.OrderedFaces

open SquareFold SingularCone

variable {X : Type*} [TopologicalSpace X] {b : X}

def signFactor {G : Type*} [CommGroup G] (j : ℕ) (lo hi : G) : G :=
  if j%2=0 then lo/hi else hi/lo

theorem factor_pair {G : Type*} [CommGroup G] (j : ℕ) (a b c d : G) :
    signFactor j (d*a) (b*c)*signFactor (j+1) (1:G) 1=
      signFactor j a b*signFactor (j+1) c d := by
  by_cases even : j%2=0
  · have odd : (j+1)%2≠0 := by omega
    simp only [signFactor,even,odd,if_true,if_false,div_one,mul_one,div_eq_mul_inv,mul_inv_rev,inv_one,one_mul]
    ac_rfl
  · have flip : (j+1)%2=0 := by omega
    simp only [signFactor,even,flip,if_true,if_false,div_one,mul_one,div_eq_mul_inv,mul_inv_rev,inv_one,one_mul]
    ac_rfl

theorem factors_same {G : Type*} [CommGroup G] (j : ℕ) (lo hi : G) (same : lo=hi) :
    signFactor j lo hi=1 := by simp [signFactor,same]

private def factor {n : ℕ} [Nontrivial (Fin n)] (f : C(Cubical (n+1),X)) (h : OrderedRidges f b)
    (j : Fin (n+1)) : HomotopyGroup (Fin n) X b :=
  signFactor j.val (faceClass f h j 0 (Or.inl rfl)) (faceClass f h j 1 (Or.inr rfl))

def faceProduct {n : ℕ} [Nontrivial (Fin n)] (f : C(Cubical (n+1),X)) (h : OrderedRidges f b) :
    HomotopyGroup (Fin n) X b := ∏ j,factor f h j

theorem split_prod {n : ℕ} {G : Type*} [CommMonoid G] (i : Fin (n+1)) (v : Fin (n+2) → G) :
    ∏ j,v j=(v i.castSucc*v i.succ)*∏ l : Fin n,v (passiveIndex i l) := by
  rw [Fin.prod_univ_succAbove v i.castSucc,
    Fin.prod_univ_succAbove (fun j => v (i.castSucc.succAbove j)) i,Fin.succAbove_castSucc_self]
  exact (mul_assoc _ _ _).symm

theorem fold_preserves_product {n : ℕ} [Nontrivial (Fin (n+1))] (i : Fin (n+1))
    (f : C(Cubical (n+2),X)) (h : OrderedRidges f b) :
    faceProduct (foldAxes i f) (foldAxes_ridges i f h)=faceProduct f h := by
  let g := foldAxes i f
  let regular := foldAxes_ridges i f h
  obtain ⟨left,right,lo,hi,others⟩ := ordered_fold_classes i f h
  change ∏ j,factor g regular j=∏ j,factor f h j
  rw [split_prod i (factor g regular),split_prod i (factor f h)]
  congr 1
  · exact (congrArg₂ (· * ·)
      (congrArg₂ (signFactor i.val) left right)
      (congrArg₂ (signFactor (i.val+1)) lo hi)).trans
        (factor_pair i.val (faceClass f h i.castSucc 0 (Or.inl rfl))
          (faceClass f h i.castSucc 1 (Or.inr rfl))
          (faceClass f h i.succ 0 (Or.inl rfl))
          (faceClass f h i.succ 1 (Or.inr rfl)))
  · exact Finset.prod_congr rfl (fun a _ => congrArg₂ (signFactor (passiveIndex i a).val)
      (others a 0 (Or.inl rfl)) (others a 1 (Or.inr rfl)))

def quietAfter {n : ℕ} (j : ℕ) (f : C(Cubical n,X)) (b : X) : Prop :=
  ∀ u, ∀ a : Fin n,j≤a.val → EndOf (u a) → f u=b

private theorem folded_last_axis {n : ℕ} (i : Fin (n+1)) (f : C(Cubical (n+2),X))
    (h : OrderedRidges f b) (u : Cubical (n+2)) (endpt : EndOf (u i.succ)) :
    foldAxes i f u=b := by
  let g := squareCell i f
  have ok := squareCell_ok i f h
  change g (square 1 (u i.castSucc,u i.succ),(separate i u).2)=b
  rcases endpt with eq|eq
  · rw [eq,square_one_bottom]
    exact ok.1 _ (Or.inl rfl) (Or.inl rfl) _
  · rw [eq,square_one_top]
    exact ok.1 _ (Or.inr rfl) (Or.inr rfl) _

private theorem retreat_quiet {n : ℕ} (i : Fin (n+1)) (f : C(Cubical (n+2),X))
    (h : OrderedRidges f b) (tail : quietAfter (i.val+2) f b) :
    quietAfter (i.val+1) (foldAxes i f) b := by
  intro u a behind atEnd
  rcases axis_cases i a with eq|eq|⟨j,eq⟩
  · subst a
    change i.val + 1 ≤ i.val at behind
    omega
  · subst a
    exact folded_last_axis i f h u atEnd
  · subst a
    have far : i.val+2≤(passiveIndex i j).val := by
      have ne : passiveIndex i j≠i.succ := by
        intro e
        exact (Fin.succAbove_ne i j) (Fin.succAbove_right_injective (e.trans (Fin.succAbove_castSucc_self i).symm))
      have distinct : (passiveIndex i j).val≠i.val+1 := fun h => ne (Fin.ext h)
      omega
    exact tail (moveAxes i 1 u) _ far ((passive_unchanged i j 1 u).symm ▸ atEnd)

/-- Repeated folds decrease the largest potentially nonconstant face. They
operate on continuous maps and preserve the complete signed group product. -/
private theorem fold_down {n : ℕ} [Nontrivial (Fin (n+1))] (j : ℕ) (room : j≤n+1)
    (f : C(Cubical (n+2),X)) (h : OrderedRidges f b) (tail : quietAfter (j+1) f b) :
    ∃ (g : C(Cubical (n+2),X)) (hg : OrderedRidges g b),
      quietAfter 1 g b ∧ faceProduct g hg=faceProduct f h := by
  induction j generalizing f with
  | zero => exact ⟨f,h,tail,rfl⟩
  | succ j ih =>
    let i : Fin (n+1) := ⟨j,by omega⟩
    obtain ⟨g,hg,off,eq⟩ := ih (by omega) (foldAxes i f) (foldAxes_ridges i f h) (retreat_quiet i f h tail)
    exact ⟨g,hg,off,eq.trans (fold_preserves_product i f h)⟩

private theorem constant_face_class {n : ℕ} [Nonempty (Fin n)] (f : C(Cubical (n+1),X))
    (h : OrderedRidges f b) (i : Fin (n+1)) (v : Ivl) (hv : EndOf v)
    (same : ∀ u, u i=v → f u=b) : faceClass f h i v hv=1 := by
  rw [HomotopyGroup.one_def]
  apply congrArg (fun p : GenLoop (Fin n) X b => (⟦p⟧ : HomotopyGroup (Fin n) X b))
  apply GenLoop.ext
  intro u
  exact same _ (Fin.insertNth_apply_same _ _ _)

private theorem first_faces_equal {n : ℕ} (f : C(Cubical (n+2),X)) (h : OrderedRidges f b) (tail : quietAfter 1 f b) :
    faceClass f h 0 0 (Or.inl rfl)=faceClass f h 0 1 (Or.inr rfl) := by
  apply Quotient.sound
  let run (p : Ivl × Cubical (n+1)) := faceVector 0 p.1 p.2
  refine ⟨{
    toContinuousMap := f.comp ⟨run,continuous_faceVector 0⟩
    map_zero_left := fun _ => rfl
    map_one_left := fun _ => rfl
    prop' := ?_ }⟩
  intro t u rim
  refine Eq.trans ?_ ((faceLoop f h 0 0 (Or.inl rfl)).property u rim).symm
  obtain ⟨j,ej⟩ := rim
  apply tail (run (t,u)) j.succ (Nat.succ_pos j.val)
  simpa only [run,faceVector,Fin.insertNth_zero',Fin.cons_succ,EndOf] using ej

/-- In every degree at least two, the unsigned cubical boundary maps to
the alternating product of its based face classes, which is the identity
whenever the original cube exists. -/
theorem signed_cube_boundary (n : ℕ) (f : C(Cubical (n+3),X)) (h : OrderedRidges f b) :
    faceProduct f h=1 := by
  have off : quietAfter (n+3) f b := by intro _ a high; omega
  obtain ⟨g,hg,tail,eq⟩ := fold_down (n+2) le_rfl f h off
  rw [← eq]
  apply Finset.prod_eq_one
  intro a _
  refine Fin.cases ?_ (fun j => ?_) a
  · exact factors_same _ _ _ (first_faces_equal g hg tail)
  · apply factors_same
    have one (v : Ivl) (hv : EndOf v) : faceClass g hg j.succ v hv=1 :=
      constant_face_class g hg j.succ v hv (fun u eq => tail u j.succ (Nat.succ_pos j.val) (eq.symm ▸ hv))
    exact (one 0 (Or.inl rfl)).trans (one 1 (Or.inr rfl)).symm

def SimplexRidges {m : ℕ} (f : C(Dom m,X)) (b : X) : Prop :=
  ∀ (x : Dom m) (i j : Fin m),i≠j → x.weights i=0 → x.weights j=0 → f x=b

theorem cube_two_zero {k : ℕ} (u : Cubical (k+1)) (i j : Fin (k+1)) (ne : i≠j)
    (hi : EndOf (u i)) (hj : EndOf (u j)) :
    ∃ a c : Fin (k+2), a≠c ∧ (orderedCube (k+1) u).weights a=0 ∧ (orderedCube (k+1) u).weights c=0 := by
  have low (p q : Fin (k+1)) (hpq : p≠q) (zp : u p=0) (endq : EndOf (u q)) :
      ∃ a c : Fin (k+2),a≠c ∧ (orderedCube (k+1) u).weights a=0 ∧ (orderedCube (k+1) u).weights c=0 := by
    obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq (Ne.symm hpq)
    let v := fun l : Fin k => u (p.succAbove l)
    have vrim : v∈Cube.boundary (Fin k) := ⟨l,by change EndOf (u (p.succAbove l)); rw [hl]; exact endq⟩
    obtain ⟨a,wa⟩ := (cube_rim_iff k v).mp vrim
    exact ⟨p.castSucc,p.castSucc.succAbove a,Fin.ne_succAbove _ _,
      by rw [orderedCube_lower k u p zp,faceMap_zero],
      by rw [orderedCube_lower k u p zp,faceMap_kept]; exact wa⟩
  rcases hi with hi|hi
  · exact low i j ne hi hj
  rcases hj with hj|hj
  · exact low j i (Ne.symm ne) hj (Or.inr hi)
  rcases lt_or_gt_of_ne ne with a|a
  · exact orderedCube_early_upper k u i hi (by have := j.isLt; omega)
  · exact orderedCube_early_upper k u j hj (by have := i.isLt; omega)

theorem cubical_ridges {k : ℕ} (f : C(Dom (k+2),X)) (h : SimplexRidges f b) :
    OrderedRidges (f.comp (orderedCube (k+1))) b := by
  intro u i j ij hi hj
  obtain ⟨p,q,pq,hp,hq⟩ := cube_two_zero u i j ij hi hj
  exact h _ p q pq hp hq

private theorem based_face {k : ℕ} (f : C(Dom (k+2),X)) (h : SimplexRidges f b) (i : Fin (k+2)) :
    ∀ x : Dom (k+1), (∃ j : Fin (k+1),x.weights j=0) → (f.comp (faceMap i)) x=b := by
  rintro x ⟨j,hj⟩
  exact h _ i (i.succAbove j) (Fin.ne_succAbove _ _) (faceMap_zero _ _) ((faceMap_kept i x j).trans hj)

def simplexFaceClass {k : ℕ} (f : C(Dom (k+2),X)) (h : SimplexRidges f b) (i : Fin (k+2)) :
    HomotopyGroup (Fin k) X b := cellClass (f.comp (faceMap i)) (based_face f h i)

private theorem lower_class {k : ℕ} (f : C(Dom (k+2),X)) (h : SimplexRidges f b) (i : Fin (k+1)) :
    faceClass (f.comp (orderedCube (k+1))) (cubical_ridges f h) i 0 (Or.inl rfl)=simplexFaceClass f h i.castSucc := by
  apply congrArg (fun a : GenLoop (Fin k) X b => (⟦a⟧ : HomotopyGroup (Fin k) X b))
  apply GenLoop.ext
  intro u
  have hc := orderedCube_lower k (faceVector i 0 u) i (Fin.insertNth_apply_same _ _ _)
  change f (orderedCube (k+1) (faceVector i 0 u)) =
    f (faceMap i.castSucc (orderedCube k u))
  simpa only [faceVector,Fin.insertNth_apply_succAbove] using congrArg f hc

private theorem upper_last_class {k : ℕ} (f : C(Dom (k+2),X)) (h : SimplexRidges f b) :
    faceClass (f.comp (orderedCube (k+1))) (cubical_ridges f h) (Fin.last k) 1 (Or.inr rfl)=
      simplexFaceClass f h (Fin.last (k+1)) := by
  apply congrArg (fun a : GenLoop (Fin k) X b => (⟦a⟧ : HomotopyGroup (Fin k) X b))
  apply GenLoop.ext
  intro u
  have hc := orderedCube_last_upper k (faceVector (Fin.last k) 1 u) (Fin.insertNth_apply_same _ _ _)
  have tail (j : Fin k) : faceVector (Fin.last k) 1 u j.castSucc=u j := by
    simpa only [Fin.succAbove_last_apply] using Fin.insertNth_apply_succAbove (α := fun _ => Ivl) (Fin.last k) 1 u j
  change f (orderedCube (k+1) (faceVector (Fin.last k) 1 u)) =
    f (faceMap (Fin.last (k+1)) (orderedCube k u))
  simpa only [tail] using congrArg f hc

private theorem upper_early_class {k : ℕ} [Nonempty (Fin k)] (f : C(Dom (k+2),X)) (h : SimplexRidges f b)
    (i : Fin (k+1)) (early : i.val<k) :
    faceClass (f.comp (orderedCube (k+1))) (cubical_ridges f h) i 1 (Or.inr rfl)=1 := by
  apply constant_face_class
  intro u full
  obtain ⟨a,c,ac,ha,hc⟩ := orderedCube_early_upper k u i full early
  exact h _ a c ac ha hc

def oriented {G : Type*} [Group G] (j : ℕ) (g : G) : G := if j%2=0 then g else g⁻¹

theorem factor_split {G : Type*} [CommGroup G] (j : ℕ) (a c : G) :
    signFactor j a c=oriented j a*oriented (j+1) c := by
  by_cases even : j%2=0
  · have odd : (j+1)%2≠0 := by omega
    simp [signFactor,oriented,even,odd,div_eq_mul_inv]
  · have flip : (j+1)%2=0 := by omega
    simp [signFactor,oriented,even,flip,div_eq_mul_inv,mul_comm]

/-- The genuine ordered boundary formula in the absolute homotopy
group. Only the codimension-two faces of this original simplex are
required to equal its basepoint. -/
theorem signed_simplex_boundary (n : ℕ) (f : C(Dom (n+4),X)) (h : SimplexRidges f b) :
    ∏ j,oriented j.val (simplexFaceClass f h j)=1 := by
  let k := n+2
  let g := f.comp (orderedCube (k+1))
  let hg := cubical_ridges f h
  let A := simplexFaceClass f h
  let v (j : Fin (k+2)) := oriented j.val (A j)
  change ∏ j,v j=1
  have eq (j : Fin (k+1)) : factor g hg j=
      v j.castSucc * (if j=Fin.last k then v (Fin.last (k+1)) else 1) := by
    change signFactor j.val _ _=_
    rw [factor_split,lower_class f h j]
    by_cases last : j=Fin.last k
    · subst j
      rw [if_pos rfl,upper_last_class f h]
      rfl
    · have early : j.val<k := by have d := j.isLt; have ne : j.val≠k := fun h => last (Fin.ext h); omega
      rw [if_neg last,upper_early_class f h j early]
      simp only [oriented,inv_one,ite_self,mul_one] <;> rfl
  have total : faceProduct g hg=(∏ i : Fin (k+1),v i.castSucc)*v (Fin.last (k+1)) := by
    change ∏ j,factor g hg j=_
    simp_rw [eq]
    rw [Finset.prod_mul_distrib]
    simp
  exact (Fin.prod_univ_castSucc v).trans (total.symm.trans (signed_cube_boundary n g hg))

#print axioms fold_preserves_product
#print axioms signed_cube_boundary
#print axioms signed_simplex_boundary

end CriticalEmbedding.Coefficients.ColorCarrier.RelativeDisks.OrderedFaces
