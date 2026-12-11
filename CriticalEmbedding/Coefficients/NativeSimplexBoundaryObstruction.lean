import CriticalEmbedding.Coefficients.NativeCubicalRimFilling

/-! # The obstruction of an ordered singular sphere

A sphere specified on the boundary of an ordered simplex has one based
absolute class per facet after its codimension-two skeleton has been
straightened to the basepoint. Their signed product vanishes exactly
when these given face values extend over the entire original simplex.
No continuous extension is used to define the product. -/

noncomputable section
open Set Function Convexity
open scoped Classical Topology BigOperators

namespace CriticalEmbedding.Coefficients.ColorCarrier.RelativeDisks.OrderedFaces

open SquareFold SingularCone

variable {X : Type*} [TopologicalSpace X] {b : X}

def BasedRim {k : ℕ} (f : C(Rim (k+2),X)) (b : X) :=
  ∀ u : Rim (k+2), ∀ i j,i≠j → u.val.weights i=0 → u.val.weights j=0 → f u=b

def rimFace {k : ℕ} (i : Fin (k+2)) : C(Dom (k+1),Rim (k+2)) :=
  ⟨fun p => ⟨faceMap i p,⟨i,faceMap_zero i p⟩⟩,(faceMap i).continuous.subtype_mk _⟩

theorem rimFace_based {k : ℕ} (f : C(Rim (k+2),X)) (h : BasedRim f b) (i : Fin (k+2)) :
    ∀ p : Dom (k+1), (∃ j : Fin (k+1),p.weights j=0) → (f.comp (rimFace i)) p=b := by
  rintro p ⟨j,hj⟩
  exact h _ i (i.succAbove j) (Fin.ne_succAbove _ _) (faceMap_zero _ _) ((faceMap_kept i p j).trans hj)

def sphereFaceClass {k : ℕ} (f : C(Rim (k+2),X)) (h : BasedRim f b) (i : Fin (k+2)) :
    HomotopyGroup (Fin k) X b := cellClass (f.comp (rimFace i)) (rimFace_based f h i)

def sphereProduct {k : ℕ} [Nontrivial (Fin k)] (f : C(Rim (k+2),X)) (h : BasedRim f b) :=
  ∏ i,oriented i.val (sphereFaceClass f h i)

def cubeBoundaryToSimplex (k : ℕ) : C(CubeRim k,Rim (k+1)) :=
  ⟨fun u => ⟨orderedCube k u.val,(cube_rim_iff k u.val).mp u.property⟩,
    ((orderedCube k).continuous.comp continuous_subtype_val).subtype_mk _⟩

private theorem pull_based {k : ℕ} (f : C(Rim (k+2),X)) (h : BasedRim f b) :
    RimRidges (f.comp (cubeBoundaryToSimplex (k+1))) b := by
  rintro u ⟨i,j,ne,hi,hj⟩
  obtain ⟨a,c,ac,ha,hc⟩ := cube_two_zero u.val i j ne hi hj
  exact h _ a c ac ha hc

private theorem pull_lower {k : ℕ} (f : C(Rim (k+2),X)) (h : BasedRim f b) (i : Fin (k+1)) :
    rimClass (f.comp (cubeBoundaryToSimplex (k+1))) (pull_based f h) i 0 (Or.inl rfl)=
      sphereFaceClass f h i.castSucc := by
  apply congrArg (fun p : GenLoop (Fin k) X b => (⟦p⟧ : HomotopyGroup (Fin k) X b))
  apply GenLoop.ext
  intro u
  apply congrArg f
  apply Subtype.ext
  have he := orderedCube_lower k (faceVector i 0 u) i (Fin.insertNth_apply_same _ _ _)
  change orderedCube (k+1) (faceVector i 0 u) = faceMap i.castSucc (orderedCube k u)
  simpa only [faceVector,Fin.insertNth_apply_succAbove] using he

private theorem pull_last {k : ℕ} (f : C(Rim (k+2),X)) (h : BasedRim f b) :
    rimClass (f.comp (cubeBoundaryToSimplex (k+1))) (pull_based f h) (Fin.last k) 1 (Or.inr rfl)=
      sphereFaceClass f h (Fin.last (k+1)) := by
  apply congrArg (fun p : GenLoop (Fin k) X b => (⟦p⟧ : HomotopyGroup (Fin k) X b))
  apply GenLoop.ext
  intro u
  apply congrArg f
  apply Subtype.ext
  have hcube := orderedCube_last_upper k (faceVector (Fin.last k) 1 u) (Fin.insertNth_apply_same _ _ _)
  have hu (j : Fin k) : faceVector (Fin.last k) 1 u j.castSucc=u j := by
    simpa only [Fin.succAbove_last_apply] using Fin.insertNth_apply_succAbove (α := fun _ => Ivl) (Fin.last k) 1 u j
  change orderedCube (k+1) (faceVector (Fin.last k) 1 u) = faceMap (Fin.last (k+1)) (orderedCube k u)
  simpa only [hu] using hcube

private theorem pull_early {k : ℕ} [Nonempty (Fin k)] (f : C(Rim (k+2),X)) (h : BasedRim f b)
    (i : Fin (k+1)) (early : i.val<k) :
    rimClass (f.comp (cubeBoundaryToSimplex (k+1))) (pull_based f h) i 1 (Or.inr rfl)=1 := by
  apply rim_constant_face
  intro u one
  obtain ⟨a,c,ne,ha,hc⟩ := orderedCube_early_upper k u.val i one early
  exact h _ a c ne ha hc

theorem rimProduct_eq_sphereProduct {k : ℕ} [Nontrivial (Fin k)] (f : C(Rim (k+2),X)) (h : BasedRim f b) :
    rimProduct (f.comp (cubeBoundaryToSimplex (k+1))) (pull_based f h)=sphereProduct f h := by
  let g := f.comp (cubeBoundaryToSimplex (k+1))
  let hg := pull_based f h
  let v := fun i : Fin (k+2) => oriented i.val (sphereFaceClass f h i)
  have component (i : Fin (k+1)) : rimFactor g hg i=v i.castSucc * (if i=Fin.last k then v (Fin.last (k+1)) else 1) := by
    change signFactor i.val _ _=_
    rw [factor_split,pull_lower f h i]
    by_cases last : i=Fin.last k
    · subst i
      rw [if_pos rfl,pull_last f h]
      rfl
    · have below : i.val<k := by have eq : i.val≠k := fun h => last (Fin.ext h); have bd := i.isLt; omega
      rw [if_neg last,pull_early f h i below]
      simp only [oriented,inv_one,ite_self,mul_one] <;> rfl
  change (∏ j,rimFactor g hg j)=∏ i,v i
  simp_rw [component]
  rw [Finset.prod_mul_distrib,Fin.prod_univ_castSucc v]
  simp

def FillsSimplexRim {k : ℕ} (f : C(Rim k,X)) := ∃ F : C(Dom k,X),∀ u : Rim k,F u.val=f u

/-- A filling with the pullback boundary data descends through the
ordered simplex parametrization. Interior fibers are singletons, and
on a boundary fiber every value is prescribed by the same original point. -/
theorem descend_cube_filling {k : ℕ} (f : C(Rim (k+1),X))
    (fill : ExtendsRim (f.comp (cubeBoundaryToSimplex k))) : FillsSimplexRim f := by
  obtain ⟨F,trace⟩ := fill
  letI : T2Space (Dom (k+1)) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (k+1))).t2Space
  have quot := Topology.IsQuotientMap.of_surjective_continuous (orderedCube_onto k) (orderedCube k).continuous
  have same (u v : Cubical k) (eq : orderedCube k u=orderedCube k v) : F u=F v := by
    by_cases ur : u∈Cube.boundary (Fin k)
    · have pr := (cube_rim_iff k u).mp ur
      rw [eq] at pr
      let p : CubeRim k := ⟨u,ur⟩
      let q : CubeRim k := ⟨v,(cube_rim_iff k v).mpr pr⟩
      exact (trace p).trans ((congrArg f (Subtype.ext eq : cubeBoundaryToSimplex k p=cubeBoundaryToSimplex k q)).trans
        (trace q).symm)
    · exact congrArg F (orderedCube_unique_interior k ur eq)
  let G (p : Dom (k+1)) := F ((orderedCube_onto k p).choose)
  have val (u) : G (orderedCube k u)=F u := same _ _ (orderedCube_onto k _).choose_spec
  have eq : G ∘ orderedCube k=F := funext val
  have continuous : Continuous G := quot.continuous_iff.mpr (eq.symm ▸ F.continuous)
  refine ⟨⟨G,continuous⟩,?_⟩
  intro p
  obtain ⟨u,hu⟩ := orderedCube_onto k p.val
  have rim : ∃ i,(orderedCube k u).weights i=0 := hu.symm ▸ p.property
  let w : CubeRim k := ⟨u,(cube_rim_iff k u).mpr rim⟩
  exact ((congrArg G hu).symm.trans (val u)).trans ((trace w).trans (congrArg f (Subtype.ext hu)))

theorem fillsSimplexRim_iff (n : ℕ) (f : C(Rim (n+4),X)) (h : BasedRim f b) :
    FillsSimplexRim f ↔ sphereProduct f h=1 := by
  constructor
  · rintro ⟨F,trace⟩
    have hF : SimplexRidges F b := fun p i j ne hi hj => (trace ⟨p,⟨i,hi⟩⟩).trans
      (h ⟨p,⟨i,hi⟩⟩ i j ne hi hj)
    have same (i : Fin (n+4)) : simplexFaceClass F hF i=sphereFaceClass f h i := by
      apply congrArg (fun q : GenLoop (Fin (n+2)) X b => (⟦q⟧ : HomotopyGroup (Fin (n+2)) X b))
      apply GenLoop.ext
      intro u
      exact trace (rimFace i (orderedCube _ u))
    change ∏ i,oriented i.val (sphereFaceClass f h i)=1
    simp_rw [← same]
    exact signed_simplex_boundary n F hF
  · intro neutral
    apply descend_cube_filling f
    exact fill_of_rimProduct_one n _ (pull_based f h) ((rimProduct_eq_sphereProduct f h).trans neutral)

#print axioms rimFace_based
#print axioms rimProduct_eq_sphereProduct
#print axioms descend_cube_filling
#print axioms fillsSimplexRim_iff

end CriticalEmbedding.Coefficients.ColorCarrier.RelativeDisks.OrderedFaces
