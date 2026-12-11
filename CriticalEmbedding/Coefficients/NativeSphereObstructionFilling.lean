import CriticalEmbedding.Coefficients.NativeHomotopyClassCochain

/-! # The cochain obstruction and an arbitrary prescribed sphere

The barycentric faces of a boundary map are normalized simultaneously.
Their homotopies glue over the actual sphere, even though the map need
not initially send its lower skeleton to the basepoint. The resulting
integral cochain value vanishes exactly when the original sphere fills. -/

noncomputable section
open Set Function CategoryTheory Convexity
open scoped Classical BigOperators Simplicial Topology

namespace CriticalEmbedding.Coefficients.ColorCarrier.RelativeDisks.OrderedFaces

open SingularCone SingularSubdivision SingularSubdivision.Realization

variable {X : Type*} [TopologicalSpace X] {Y : TopCat.{0}} {b : Y}

theorem fills_homotopic {k : ℕ} {f g : C(Rim (k+2),X)} (h : f.Homotopic g) (fill : FillsSimplexRim f) :
    FillsSimplexRim g := by
  obtain ⟨F,trace⟩ := fill
  obtain ⟨H⟩ := h
  let move (i : Fin (k+2)) : C(unitInterval × Dom (k+1),X) := H.toContinuousMap.comp
    ⟨fun p => (p.1,rimFace i p.2),continuous_fst.prodMk ((rimFace i).continuous.comp continuous_snd)⟩
  obtain ⟨W,_,onFace⟩ := extend_simplex_face_tracks (k+1) F move (fun i p =>
    (H.apply_zero (rimFace i p)).trans (trace (rimFace i p)).symm) (by
    intro t p i j hi hj
    apply congrArg (fun w : Rim (k+2) => H (t,w))
    apply Subtype.ext
    exact (faceMap_omit i p hi).trans (faceMap_omit j p hj).symm)
  refine ⟨⟨fun z => W (1,z),W.continuous.comp (continuous_const.prodMk continuous_id)⟩,?_⟩
  intro p
  obtain ⟨i,hi⟩ := p.property
  let v := omitZero i p.val hi
  have eq : faceMap i v=p.val := faceMap_omit i p.val hi
  exact ((congrArg (fun x => W (1,x)) eq).symm.trans (onFace 1 i v)).trans
    ((H.apply_one (rimFace i v)).trans (congrArg g (Subtype.ext eq)))

def HoldsBased {k : ℕ} (U : Assignment Y (k+1)) (b : Y) :=
  ∀ f : C(Dom (k+1),Y), (∀ p : Dom (k+1), (∃ i : Fin (k+1),p.weights i=0) → f p=b) → ∀ t p,U f (t,p)=f p

private theorem agreement {k : ℕ} (P : AdjacentTracks ({b} : Set Y) k) (f : C(Rim (k+2),Y))
    (t : unitInterval) (p : Rim (k+2)) (i j : Fin (k+2)) (hi : p.val.weights i=0) (hj : p.val.weights j=0) :
    P.upper (f.comp (rimFace i)) (t,omitZero i p.val hi)=P.upper (f.comp (rimFace j)) (t,omitZero j p.val hj) := by
  by_cases eq : j=i
  · subst j
    rfl
  obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq eq
  let a := omitZero i p.val hi
  have hl : a.weights l=0 := (omitZero_apply _ _ _ _).trans hj
  let v := omitZero l a hl
  have left : faceMap l v=a := faceMap_omit _ _ _
  have right : faceMap (l.predAbove i) v=omitZero (i.succAbove l) p.val hj := by
    apply faceMap_injective (i.succAbove l)
    rw [← face_swap,left,faceMap_omit,faceMap_omit]
  have same : (f.comp (rimFace i)).comp (faceMap l)=(f.comp (rimFace (i.succAbove l))).comp (faceMap (l.predAbove i)) := by
    apply ContinuousMap.ext
    intro w
    apply congrArg f
    exact Subtype.ext (face_swap i l w)
  change P.upper (f.comp (rimFace i)) (t,a)=_
  rw [←left,←right,P.faces,P.faces,same]

/-- One continuous deformation of the entire sphere, compatible on
all repeated lower-dimensional faces. Its end map has based ridges. -/
theorem normalize_sphere {k : ℕ} (P : AdjacentTracks ({b} : Set Y) k) (based : Normalizes P.upper b)
    (f : C(Rim (k+2),Y)) : ∃ g : C(Rim (k+2),Y), f.Homotopic g ∧ BasedRim g b := by
  let U (i : Fin (k+2)) : Set (unitInterval × Rim (k+2)) := {p | p.2.val.weights i=0}
  have cl (i) : IsClosed (U i) := isClosed_eq
    ((StdSimplex.continuous_weights_apply ℝ i).comp (continuous_subtype_val.comp continuous_snd)) continuous_const
  let del (i : Fin (k+2)) (p : U i) := omitZero i p.val.2.val p.property
  have cd (i) : Continuous (del i) := by
    let incl : U i → Dom (k+2) := fun z => z.val.2.val
    have ci : Continuous incl := continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
    apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (k+1))).isInducing.continuous_iff.mpr
    apply continuous_pi
    intro j
    simp only [Function.comp_apply,del,omitZero_apply]
    exact (StdSimplex.continuous_weights_apply ℝ (i.succAbove j)).comp ci
  let part (i : Fin (k+2)) : C(U i,Y) := (P.upper (f.comp (rimFace i))).comp
    ⟨fun p => (p.val.1,del i p),(continuous_fst.comp continuous_subtype_val).prodMk (cd i)⟩
  obtain ⟨H,keep⟩ := paste_closed U cl (fun p => p.2.property) part (fun p i j hi hj => agreement P f p.1 p.2 i j hi hj)
  let g : C(Rim (k+2),Y) := ⟨fun p => H (1,p),H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have endpoint : ∀ p : Rim (k+2),H (0,p)=f p := by
    intro p
    obtain ⟨i,hi⟩ := p.property
    exact (keep (0,p) i hi).trans ((P.upper_start _ _).trans (congrArg f (Subtype.ext (faceMap_omit i p.val hi))))
  refine ⟨g,⟨{toContinuousMap := H,map_zero_left := endpoint,map_one_left := fun _ => rfl}⟩,?_⟩
  intro p i j ne hi hj
  obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq (Ne.symm ne)
  have zero : (omitZero i p.val hi).weights l=0 := by rw [omitZero_apply,hl]; exact hj
  exact (keep (1,p) i hi).trans (based _ _ ⟨l,zero⟩)

theorem obstruction_based {n : ℕ} (P : AdjacentTracks ({b} : Set Y) (n+2)) (based : Normalizes P.upper b)
    (fixed : HoldsBased P.upper b) (f : C(Rim (n+4),Y)) (h : BasedRim f b) :
    sphereObstruction n P based f=Additive.ofMul (sphereProduct f h) := by
  have equal (i : Fin (n+4)) : normalizedClass P.upper based (f.comp (rimFace i))=sphereFaceClass f h i := by
    apply congrArg (fun q : GenLoop (Fin (n+2)) Y b => (⟦q⟧ : HomotopyGroup (Fin (n+2)) Y b))
    apply GenLoop.ext
    exact fun u => fixed _ (rimFace_based f h i) 1 _
  rw [sphereObstruction_formula,sphereProduct,additive_prod]
  simp only [equal,additive_sign]

/-- This is a test on the actual original spherical map, including when
its lower skeleton was not initially fixed. -/
theorem obstruction_zero_iff_fills {n : ℕ} (P : AdjacentTracks ({b} : Set Y) (n+2))
    (based : Normalizes P.upper b) (fixed : HoldsBased P.upper b) (f : C(Rim (n+4),Y)) :
    sphereObstruction n P based f=0 ↔ FillsSimplexRim f := by
  obtain ⟨g,hom,bg⟩ := normalize_sphere P based f
  have equal := sphereObstruction_homotopic n P based hom
  rw [equal,obstruction_based P based fixed g bg]
  change sphereProduct g bg=1 ↔ FillsSimplexRim f
  constructor
  · intro one
    exact fills_homotopic hom.symm ((fillsSimplexRim_iff n g bg).mpr one)
  · intro fill
    exact (fillsSimplexRim_iff n g bg).mp (fills_homotopic hom fill)

#print axioms normalize_sphere
#print axioms obstruction_zero_iff_fills

#print axioms fills_homotopic
#print axioms obstruction_based

end CriticalEmbedding.Coefficients.ColorCarrier.RelativeDisks.OrderedFaces
