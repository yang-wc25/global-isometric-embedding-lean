import CriticalEmbedding.Coefficients.NativeSphereObstructionFilling

/-! # Cancellation for the actual relative bounding chain

A relative singular simplex has one obstruction in a single fixed
mapping-path fiber. On every simplex of the straightened bounding
chain all face routes come from a common map on the ridges, up to
homotopy in that very fiber. Its facet-sphere cycles add to zero on
the ridges themselves. This kills the evaluated boundary without
assuming any homotopy group of the original pair vanishes. -/

noncomputable section
open Set Function Convexity CategoryTheory
open scoped Classical Topology BigOperators Simplicial

namespace CriticalEmbedding.Coefficients.ColorCarrier.RelativeDisks.OrderedFaces

open SingularCone SingularSubdivision SingularSubdivision.Realization SingularSubdivision.SmallChains
  SignedSingular SupportedSingular TwoOpenExcision

variable {Y Z : TopCat.{0}}

/-- The oriented boundaries of all facets cancel *on their common
codimension-two skeleton*. Inclusion of the skeleton is injective
on singular chains, so this is an equality before any map to a path fiber. -/
theorem ridge_sum_zero (k : ℕ) :
    (∑ i : Fin (k+3),((-1:ℤ)^i.val) • push (TopCat.ofHom (faceRidge i)) k (sphereChain k))=0 := by
  let D := TopCat.of (Dom (k+3))
  let S : Set D := {p | ∃ i j,i≠j ∧ p.weights i=0 ∧ p.weights j=0}
  let V := TopCat.of (Dom (k+2))
  let E : Set V := {p | ∃ i,p.weights i=0}
  let t := ∑ i : Fin (k+3),((-1:ℤ)^i.val) • push (TopCat.ofHom (faceRidge i)) k (sphereChain k)
  have oneFace (i : Fin (k+3)) :
      push (embed S) k (push (TopCat.ofHom (faceRidge i)) k (sphereChain k))=
        differential D k (atom (native (faceMap i))) := by
    have commute : TopCat.ofHom (faceRidge i) ≫ embed S=embed E ≫ TopCat.ofHom (faceMap i) := by ext p; rfl
    rw [push_comp,commute,←push_comp,rimChain_push,push_differential,push_atom,OrderedFaces.post_native] <;> rfl
  have face (i : Fin (k+3)) : native (faceMap i) =
      (TopCat.toSSet.obj D).δ i (native (ContinuousMap.id D)) := by
    apply (TopCat.toSSetObjEquiv D _).injective
    apply ContinuousMap.ext
    intro p
    rw [singular_coface,native_read,native_read] <;> rfl
  have eq : push (embed S) k t = differential D k (differential D (k+1) (atom (native (ContinuousMap.id D)))) := by
    rw [differential_atom D (native (ContinuousMap.id D))]
    simp only [t,map_sum,map_smul,oneFace,face]
  rw [differential_squared] at eq
  change t=0
  rw [←retract_push S t,eq,map_zero]

variable {b : Y}

theorem ridge_obstruction_cancel (n : ℕ) (P : AdjacentTracks ({b} : Set Y) (n+2)) (based : Normalizes P.upper b)
    (F : C(ridges (n+5),Y)) :
    (∑ i : Fin (n+5),((-1:ℤ)^i.val) • sphereObstruction n P based (F.comp (faceRidge i)))=0 := by
  let G := TopCat.ofHom F
  have each (i : Fin (n+5)) : sphereObstruction n P based (F.comp (faceRidge i))=
      classCochain (n+2) P.upper based (push G (n+2) (push (TopCat.ofHom (faceRidge i)) (n+2) (sphereChain (n+2)))) := by
    rw [push_comp]
    rfl
  simp_rw [each]
  have eq := congrArg (fun c => classCochain (n+2) P.upper based (push G (n+2) c)) (ridge_sum_zero (n+2))
  simpa only [map_sum,map_smul,map_zero] using eq

variable (A : Set Z) (base : Z) [SimplyConnectedSpace Z]

private def chosenTail (x : Z) : Path x base := Classical.choice (PathConnectedSpace.joined x base)

private def vertex (k : ℕ) : Dom (k+1) := StdSimplex.single 0

def faceRoute {k : ℕ} (f : C(Dom (k+2),Z)) (clean : ∀ w : Rim (k+2),f w.val∈A) :
    C(Rim (k+2),PathFiber A base) :=
  cellRoute (joinSimplex _) join_zero join_one f (include_rim _) clean (vertex _) (chosenTail base (f (vertex _)))

theorem faceRoute_change_center {k : ℕ} (f : C(Dom (k+2),Z)) (clean : ∀ w : Rim (k+2),f w.val∈A)
    (c : Dom (k+2)) (p : Path (f c) base) :
    (faceRoute A base f clean).Homotopic (cellRoute (joinSimplex _) join_zero join_one f (include_rim _) clean c p) :=
  change_center (joinSimplex _) join_zero join_one f (include_rim _) clean _ c _ p

variable {A base} (q : PathFiber A base)
private abbrev Fiber (A : Set Z) (base : Z) := TopCat.of (PathFiber A base)

noncomputable def relativeValue (n : ℕ) (P : AdjacentTracks ({q} : Set (Fiber A base)) (n+2))
    (based : Normalizes P.upper q) (f : C(Dom (n+4),Z)) : Additive (HomotopyGroup (Fin (n+2)) (Fiber A base) q) :=
  if clean : ∀ w : Rim (n+4),f w.val∈A then sphereObstruction n P based (faceRoute A base f clean) else 0

def relativeCochain (n : ℕ) (P : AdjacentTracks ({q} : Set (Fiber A base)) (n+2)) (based : Normalizes P.upper q) :
    SingularChain Z (n+3) →ₗ[ℤ] Additive (HomotopyGroup (Fin (n+2)) (Fiber A base) q) :=
  Finsupp.linearCombination ℤ (fun σ => relativeValue q n P based (TopCat.toSSetObjEquiv Z _ σ))

theorem relativeCochain_atom (n : ℕ) (P : AdjacentTracks ({q} : Set (Fiber A base)) (n+2)) (based : Normalizes P.upper q)
    (f : C(Dom (n+4),Z)) (clean : ∀ w : Rim (n+4),f w.val∈A) :
    relativeCochain q n P based (atom (native f))=sphereObstruction n P based (faceRoute A base f clean) := by
  simp only [relativeCochain,atom,Finsupp.linearCombination_single,one_smul,native_read]
  rw [relativeValue,dif_pos clean]

theorem relativeCochain_inside (n : ℕ) (P : AdjacentTracks ({q} : Set (Fiber A base)) (n+2))
    (based : Normalizes P.upper q) (fixed : HoldsBased P.upper q) (c : SingularChain Z (n+3)) (inside : c∈TwoOpenExcision.inside Z A (n+3)) :
    relativeCochain q n P based c=0 := by
  apply (Submodule.mem_bot ℤ).mp
  refine map_supported (Set.ofPred fun σ : Simplex Z (n+3) => range (TopCat.toSSetObjEquiv Z _ σ) ⊆ A) ⊥
    (relativeCochain q n P based) ?_ c inside
  intro σ hσ
  change range (TopCat.toSSetObjEquiv Z _ σ) ⊆ A at hσ
  let f := TopCat.toSSetObjEquiv Z _ σ
  have clean (v : Dom (n+4)) : f v∈A := hσ ⟨v,rfl⟩
  let w := vertex (n+3)
  let p := chosenTail base (f w)
  let full := cellRoute (joinSimplex _) join_zero join_one f (ContinuousMap.id _) clean w p
  have rep : native f=σ := (TopCat.toSSetObjEquiv Z _).symm_apply_apply σ
  change relativeCochain q n P based (atom σ)∈(⊥ : Submodule ℤ _)
  rw [←rep,relativeCochain_atom q n P based f (fun u => clean u.val)]
  exact (obstruction_zero_iff_fills P based fixed _).mpr ⟨full,fun _ => rfl⟩

theorem relativeCochain_facet_sum (n : ℕ) (P : AdjacentTracks ({q} : Set (Fiber A base)) (n+2))
    (based : Normalizes P.upper q) (σ : Simplex Z (n+4))
    (clean : ∀ (i : Fin (n+5)) (j : Fin (n+4)) v,
      TopCat.toSSetObjEquiv Z _ ((TopCat.toSSet.obj Z).δ j ((TopCat.toSSet.obj Z).δ i σ)) v∈A) :
    relativeCochain q n P based (differential Z (n+3) (atom σ))=0 := by
  let f := TopCat.toSSetObjEquiv Z _ σ
  have faces (i : Fin (n+5)) (j : Fin (n+4)) v : f (faceMap i (faceMap j v))∈A := by
    have c := clean i j v
    simp only [singular_coface] at c
    exact c
  let ctr := vertex (n+4)
  obtain ⟨F,common⟩ := common_ridge_routes f faces ctr (chosenTail base (f ctr))
  have eq (i : Fin (n+5)) : relativeCochain q n P based (atom ((TopCat.toSSet.obj Z).δ i σ))=
      sphereObstruction n P based (F.comp (faceRidge i)) := by
    let sub := f.comp (faceMap i)
    have faceEq : native sub=(TopCat.toSSet.obj Z).δ i σ := by
      apply (TopCat.toSSetObjEquiv Z _).injective
      apply ContinuousMap.ext
      intro v
      rw [native_read,singular_coface]; rfl
    have good (v : Rim (n+4)) : sub v.val∈A := belongs_on_ridges f faces (faceRidge i v)
    rw [←faceEq,relativeCochain_atom q n P based sub good]
    exact sphereObstruction_homotopic n P based (common i (vertex _) (chosenTail base (sub (vertex _))))
  rw [differential_atom,map_sum]
  simpa only [map_smul,eq] using ridge_obstruction_cancel n P based F

/-- Evaluating the actual integral bounding equation annihilates the
obstruction of the original relative disk in the chosen path fiber. -/
theorem relative_bounds_zero (n : ℕ) (P : AdjacentTracks ({q} : Set (Fiber A base)) (n+2))
    (based : Normalizes P.upper q) (fixed : HoldsBased P.upper q)
    (f : C(Dom (n+4),Z)) (clean : ∀ w : Rim (n+4),f w.val∈A)
    (B : SingularChain Z (n+4)) (a : SingularChain Z (n+3)) (ha : a∈TwoOpenExcision.inside Z A (n+3))
    (eq : differential Z (n+3) B+a=atom (native f))
    (ridges : ∀ σ∈B.support,∀ (i : Fin (n+5)) (j : Fin (n+4)) v,
      TopCat.toSSetObjEquiv Z _ ((TopCat.toSSet.obj Z).δ j ((TopCat.toSSet.obj Z).δ i σ)) v∈A) :
    FillsSimplexRim (faceRoute A base f clean) := by
  let E := relativeCochain q n P based
  have onB : E (differential Z (n+3) B)=0 := by
    apply (Submodule.mem_bot ℤ).mp
    exact map_supported (↑B.support : Set (Simplex Z (n+4))) ⊥ (E.comp (differential Z (n+3)))
      (fun σ hs => relativeCochain_facet_sum q n P based σ (ridges σ hs)) B (Finsupp.mem_supported_support ℤ B)
  have signed := congrArg E eq
  rw [map_add,onB,show E a=0 from relativeCochain_inside q n P based fixed a ha,add_zero] at signed
  exact (obstruction_zero_iff_fills P based fixed _).mp ((relativeCochain_atom q n P based f clean).symm.trans signed.symm)

#print axioms ridge_sum_zero
#print axioms ridge_obstruction_cancel
#print axioms relativeCochain_facet_sum
#print axioms relative_bounds_zero

#print axioms faceRoute_change_center
#print axioms relativeCochain_atom
#print axioms relativeCochain_inside

end CriticalEmbedding.Coefficients.ColorCarrier.RelativeDisks.OrderedFaces
