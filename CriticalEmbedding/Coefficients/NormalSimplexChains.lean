import CriticalEmbedding.Coefficients.NormalCycleRepresentatives
import CriticalEmbedding.Coefficients.SingularSubdivisionRealization

/-!
# Integral normal chains over the genuine standard simplex

Each model lies in the product with the original punctured normal pair.
Its boundary uses every coface with its simplicial sign. Postcomposition
by a singular simplex gives a chain in its actual product carrier.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.NormalChains

open CategoryTheory CategoryTheory.Limits Function Set Convexity
open SingularSubdivision SingularSubdivision.Realization SignedSingular SingularChainComparison
open NormalProductPatches
open scoped Classical BigOperators Topology Simplicial

abbrev Standard (k : ℕ) : TopCat.{0} := TopCat.of (StdSimplex ℝ (Fin (k+1)))

def modelSimplex (k : ℕ) : Simplex (Standard k) k :=
  (TopCat.toSSetObjEquiv (Standard k) _).symm (ContinuousMap.id _)

def simplexArrow {B : TopCat.{0}} {k : ℕ} (σ : Simplex B k) : Standard k ⟶ B :=
  TopCat.ofHom (TopCat.toSSetObjEquiv B _ σ)

theorem simplexArrow_post {B D : TopCat.{0}} (f : B ⟶ D) {k : ℕ} (σ : Simplex B k) :
    simplexArrow (post f σ)=simplexArrow σ ≫ f := by
  apply TopCat.ext
  intro x
  change TopCat.toSSetObjEquiv D _ (post f σ) x=_
  rw [post_map]
  rfl

theorem post_model {B : TopCat.{0}} {k : ℕ} (σ : Simplex B k) :
    post (simplexArrow σ) (modelSimplex k)=σ := by
  apply (TopCat.toSSetObjEquiv B _).injective
  rw [post_map]
  simp only [modelSimplex,Equiv.apply_symm_apply]
  rfl

private def standardPoint (k : ℕ) (w : Fin (k+1) → ℝ)
    (nn : ∀ i,0 ≤ w i) (total : ∑ i,w i = 1) : StdSimplex ℝ (Fin (k+1)) where
  weights := Finsupp.equivFunOnFinite.symm w
  nonneg i := by simpa using nn i
  total := by simpa [Finsupp.sum_fintype] using total

private theorem standardPoint_weights (k : ℕ) (w : Fin (k+1) → ℝ)
    (nn : ∀ i,0 ≤ w i) (total : ∑ i,w i = 1) (i : Fin (k+1)) :
    (standardPoint k w nn total).weights i=w i := by
  simp [standardPoint]

/-- The affine segment from the zeroth vertex to each point of the simplex. -/
private def vertexSegment (k : ℕ) :
    C(unitInterval × StdSimplex ℝ (Fin (k+1)), StdSimplex ℝ (Fin (k+1))) := by
  let v : StdSimplex ℝ (Fin (k+1)) := StdSimplex.single 0
  let w (p : unitInterval × StdSimplex ℝ (Fin (k+1))) (i : Fin (k+1)) :=
    (1-(p.1:ℝ))*v.weights i+(p.1:ℝ)*p.2.weights i
  have nn (p) (i) : 0 ≤ w p i :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr p.1.property.2) (v.weights_nonneg i))
      (mul_nonneg p.1.property.1 (p.2.weights_nonneg i))
  have total (p) : ∑ i,w p i = 1 := by
    simp only [w,Finset.sum_add_distrib,← Finset.mul_sum,v.total_of_fintype,p.2.total_of_fintype,mul_one]
    ring
  refine ⟨fun p => standardPoint k (w p) (nn p) (total p),?_⟩
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (k+1))).isInducing.continuous_iff.mpr
  apply continuous_pi
  intro i
  have t : Continuous (fun p : unitInterval × StdSimplex ℝ (Fin (k+1)) => (p.1:ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have one : Continuous (fun _ : unitInterval × StdSimplex ℝ (Fin (k+1)) => (1:ℝ)) := continuous_const
  have fixed : Continuous (fun _ : unitInterval × StdSimplex ℝ (Fin (k+1)) => v.weights i) := continuous_const
  simp only [Function.comp_apply,standardPoint_weights,w]
  exact ((one.sub t).mul fixed).add
      (t.mul ((StdSimplex.continuous_weights_apply ℝ i).comp continuous_snd))

private theorem vertexSegment_weights (k : ℕ) (t : unitInterval)
    (x : StdSimplex ℝ (Fin (k+1))) (i : Fin (k+1)) :
    (vertexSegment k (t,x)).weights i=
      (1-(t:ℝ))*(StdSimplex.single (0 : Fin (k+1)) : StdSimplex ℝ (Fin (k+1))).weights i+
        (t:ℝ)*x.weights i := by
  simp [vertexSegment,standardPoint_weights]

def standardContraction (k : ℕ) : TopCat.Homotopy
    (TopCat.ofHom (ContinuousMap.const (Standard k) (StdSimplex.single 0))) (𝟙 (Standard k)) where
  toFun := vertexSegment k
  continuous_toFun := (vertexSegment k).continuous
  map_zero_left x := by
    change vertexSegment k (0,x) = (StdSimplex.single 0 : StdSimplex ℝ (Fin (k+1)))
    apply StdSimplex.ext
    ext i
    rw [vertexSegment_weights]
    norm_num
  map_one_left x := by
    change vertexSegment k (1,x) = x
    apply StdSimplex.ext
    ext i
    rw [vertexSegment_weights]
    norm_num

variable (Y : Type) [NormedAddCommGroup Y]

abbrev deletedNormal : Set (TopCat.of Y) := {y | y≠0}
abbrev NormalTube (B : TopCat.{0}) := tube B (deletedNormal Y)
abbrev ModelChain (c k : ℕ) := (relative (NormalTube Y (Standard k))).X (c+k)

def tubeArrow {B D : TopCat.{0}} (f : B ⟶ D) : NormalTube Y B ⟶ NormalTube Y D :=
  family B (deletedNormal Y) (deletedNormal Y) f.hom ⟨Prod.snd,continuous_snd⟩ (fun _ _ h => h)

theorem tubeArrow_comp {B D G : TopCat.{0}} (f : B ⟶ D) (g : D ⟶ G) :
    tubeArrow Y (f ≫ g)=tubeArrow Y f ≫ tubeArrow Y g := by
  apply MorphismProperty.Arrow.Hom.ext <;> apply TopCat.ext <;> intro x <;> rfl

theorem tubeArrow_project {B D : TopCat.{0}} (f : B ⟶ D) :
    tubeArrow Y f ≫ projection D (deletedNormal Y)=projection B (deletedNormal Y) := by
  apply MorphismProperty.Arrow.Hom.ext <;> apply TopCat.ext <;> intro x <;> rfl

def standardProjectionIso (k j : ℕ) :
    Group (NormalTube Y (Standard k)) j ≅ Group (LocalRelativeHomology.normalPair Y) j :=
  tubeIso (Standard k) (deletedNormal Y) (StdSimplex.single 0) (standardContraction k) IntObject j

def lift (c k : ℕ) (t : ModelChain Y c k) (B : TopCat.{0}) :
    SingularChain B k →ₗ[ℤ] (relative (NormalTube Y B)).X (c+k) :=
  Finsupp.linearCombination ℤ (fun σ => (relativeMap (tubeArrow Y (simplexArrow σ))).f (c+k) t)

theorem lift_atom (c k : ℕ) (t : ModelChain Y c k) (B : TopCat.{0}) (σ : Simplex B k) :
    lift Y c k t B (atom σ)=(relativeMap (tubeArrow Y (simplexArrow σ))).f (c+k) t := by
  simp [lift,atom]
  exact ((relative (NormalTube Y B)).X (c+k)).isModule.toMulAction.one_smul _

theorem lift_natural (c k : ℕ) (t : ModelChain Y c k) {B D : TopCat.{0}} (f : B ⟶ D)
    (z : SingularChain B k) : lift Y c k t D (push f k z)=
      (relativeMap (tubeArrow Y f)).f (c+k) (lift Y c k t B z) := by
  refine on_integral_atoms ((lift Y c k t D).comp (push f k))
    (((relativeMap (tubeArrow Y f)).f (c+k)).hom.comp (lift Y c k t B)) ?_ z
  intro σ
  change lift Y c k t D (push f k (atom σ))=
    (relativeMap (tubeArrow Y f)).f (c+k) (lift Y c k t B (atom σ))
  rw [push_atom,lift_atom,lift_atom]
  rw [simplexArrow_post,tubeArrow_comp,relative_comp_apply]

def modelBoundary (c k : ℕ) (lower : ModelChain Y c k) :
    (relative (NormalTube Y (Standard (k+1)))).X (c+k) :=
  lift Y c k lower (Standard (k+1)) (differential _ k (atom (modelSimplex (k+1))))

theorem modelBoundary_faces (c k : ℕ) (t : ModelChain Y c k) :
    modelBoundary Y c k t=∑ i : Fin (k+2),((-1:ℤ)^i.val) •
      (relativeMap (tubeArrow Y (simplexArrow
        ((TopCat.toSSet.obj (Standard (k+1))).δ i (modelSimplex (k+1)))))).f (c+k) t := by
  simp only [modelBoundary,differential_atom,map_sum,map_zsmul,lift_atom]

/-- The boundary on the single standard model determines the boundary
of its image on every singular simplex, and hence on every chain. -/
theorem lift_boundary (c k : ℕ) (lower : ModelChain Y c k) (upper : ModelChain Y c (k+1))
    (faces : (relative (NormalTube Y (Standard (k+1)))).d (c+k+1) (c+k) upper=modelBoundary Y c k lower)
    (B : TopCat.{0}) (z : SingularChain B (k+1)) :
    (relative (NormalTube Y B)).d (c+k+1) (c+k) (lift Y c (k+1) upper B z)=
      lift Y c k lower B (differential B k z) := by
  refine on_integral_atoms (((relative (NormalTube Y B)).d (c+k+1) (c+k)).hom.comp
    (lift Y c (k+1) upper B)) ((lift Y c k lower B).comp (differential B k)) ?_ z
  intro σ
  let f := simplexArrow σ
  change (relative (NormalTube Y B)).d (c+k+1) (c+k) (lift Y c (k+1) upper B (atom σ))=
    lift Y c k lower B (differential B k (atom σ))
  rw [lift_atom]
  refine (relative_boundary (tubeArrow Y f) (c+k) upper).trans ?_
  rw [faces]
  change (relativeMap (tubeArrow Y f)).f (c+k) (lift Y c k lower _
    (differential _ k (atom (modelSimplex (k+1)))))=_
  rw [← lift_natural,push_differential,push_atom,post_model]

def firstCycle (c : ℕ) (h : Group (LocalRelativeHomology.normalPair Y) c) :
    Cycle (NormalTube Y (Standard 0)) c :=
  send (insertion (Standard 0) (deletedNormal Y) (StdSimplex.single 0)) c (representative h)

theorem project_first (c : ℕ) (h : Group (LocalRelativeHomology.normalPair Y) c)
    (B : TopCat.{0}) (σ : Simplex B 0) :
    (relativeMap (projection B (deletedNormal Y))).f c (lift Y c 0 (firstCycle Y c h).val B (atom σ))=
      (representative h).val := by
  rw [lift_atom]
  refine (relative_comp_apply (tubeArrow Y (simplexArrow σ))
    (projection B (deletedNormal Y)) c (firstCycle Y c h).val).symm.trans ?_
  rw [tubeArrow_project]
  change (relativeMap (projection (Standard 0) (deletedNormal Y))).f c
    ((relativeMap (insertion (Standard 0) (deletedNormal Y) (StdSimplex.single 0))).f c (representative h).val)=_
  refine (relative_comp_apply (insertion (Standard 0) (deletedNormal Y) (StdSimplex.single 0))
    (projection (Standard 0) (deletedNormal Y)) c (representative h).val).symm.trans ?_
  rw [insert_project,relativeMap_id]
  rfl

theorem first_closed (c : ℕ) (h : Group (LocalRelativeHomology.normalPair Y) c)
    (B : TopCat.{0}) (z : SingularChain B 0) :
    (relative (NormalTube Y B)).d c (c-1) (lift Y c 0 (firstCycle Y c h).val B z)=0 := by
  refine on_integral_atoms (((relative (NormalTube Y B)).d c (c-1)).hom.comp
    (lift Y c 0 (firstCycle Y c h).val B)) 0 ?_ z
  intro σ
  change (relative (NormalTube Y B)).d c (c-1) (lift Y c 0 (firstCycle Y c h).val B (atom σ))=0
  rw [lift_atom]
  let f := relativeMap (tubeArrow Y (simplexArrow σ))
  have sq := congrArg (fun F : (relative (NormalTube Y (Standard 0))).X c ⟶
    (relative (NormalTube Y B)).X (c-1) => F (firstCycle Y c h).val) (f.comm c (c-1))
  change (relative (NormalTube Y B)).d c (c-1) (f.f c (firstCycle Y c h).val)=_
  have hz : (relative (NormalTube Y (Standard 0))).d c (c-1) (firstCycle Y c h).val=0 :=
    (firstCycle Y c h).property
  exact sq.trans ((congrArg (f.f (c-1)) hz).trans (map_zero _))

private theorem opposite_coefficients {A : Type*} [AddCommGroup A] (x : A) :
    (1 : ℤ) • x + (-1 : ℤ) • x = 0 := by
  rw [one_zsmul,neg_one_zsmul,add_neg_cancel]

/-- The two endpoint inclusions have the same projected chain. -/
theorem first_filling (c : ℕ) (h : Group (LocalRelativeHomology.normalPair Y) c) :
    ∃ t : ModelChain Y c 1,(relative (NormalTube Y (Standard 1))).d (c+1) c t=
      modelBoundary Y c 0 (firstCycle Y c h).val := by
  let B := Standard 1
  let p := projection B (deletedNormal Y)
  let z : Cycle (NormalTube Y B) c :=
    ⟨modelBoundary Y c 0 (firstCycle Y c h).val,first_closed Y c h B _⟩
  have proj : (relativeMap p).f c z.val=0 := by
    change (relativeMap p).f c (lift Y c 0 (firstCycle Y c h).val B (differential B 0 (atom (modelSimplex 1))))=0
    rw [differential_atom,Fin.sum_univ_two]
    simp only [map_add,map_zsmul,p,project_first]
    norm_num
    change (1 : ℤ) • (representative h).val + (-1 : ℤ) • (representative h).val = 0
    exact opposite_coefficients (representative h).val
  have killed : send p c z=0 := Subtype.ext proj
  have inj : Injective ((LocalRelativeHomology.integral c).map p) :=
    (ModuleCat.mono_iff_injective (standardProjectionIso Y 1 c).hom).mp inferInstance
  apply (classOf_eq_zero _ _ z).mp
  apply inj
  rw [map_zero,← classOf_send,killed,map_zero]

structure Neighbors (c k : ℕ) where
  lower : ModelChain Y c k
  upper : ModelChain Y c (k+1)
  faces : (relative (NormalTube Y (Standard (k+1)))).d (c+k+1) (c+k) upper=modelBoundary Y c k lower

def initial (c : ℕ) (h : Group (LocalRelativeHomology.normalPair Y) c) : Neighbors Y c 0 where
  lower := (firstCycle Y c h).val
  upper := (first_filling Y c h).choose
  faces := (first_filling Y c h).choose_spec

variable [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

theorem higher_filling (c : ℕ) (pos : 0<c) (dim : Module.finrank ℝ Y=c) (k : ℕ) (a : Neighbors Y c k) :
    ∃ t : ModelChain Y c (k+2),(relative (NormalTube Y (Standard (k+2)))).d (c+k+2) (c+k+1) t=
      modelBoundary Y c (k+1) a.upper := by
  let B := Standard (k+2)
  let w := modelBoundary Y c (k+1) a.upper
  have closed : (relative (NormalTube Y B)).d (c+k+1) (c+k) w=0 := by
    change (relative (NormalTube Y B)).d (c+k+1) (c+k)
      (lift Y c (k+1) a.upper B (differential B (k+1) (atom (modelSimplex (k+2)))))=0
    rw [lift_boundary Y c k a.lower a.upper a.faces,differential_squared,map_zero]
  let z : Cycle (NormalTube Y B) (c+k+1) := ⟨w,closed⟩
  have vanish := NormalHomologyDegrees.original_off Y c pos dim (c+k+1) (by omega)
  exact fill_of_vanishing _ _ (IsZero.of_iso vanish (standardProjectionIso Y (k+2) (c+k+1))) z

def advance (c : ℕ) (pos : 0<c) (dim : Module.finrank ℝ Y=c) (k : ℕ) (a : Neighbors Y c k) :
    Neighbors Y c (k+1) where
  lower := a.upper
  upper := (higher_filling Y c pos dim k a).choose
  faces := (higher_filling Y c pos dim k a).choose_spec

def sequence (c : ℕ) (pos : 0<c) (dim : Module.finrank ℝ Y=c)
    (h : Group (LocalRelativeHomology.normalPair Y) c) : (k : ℕ) → Neighbors Y c k :=
  Nat.rec (motive := fun k => Neighbors Y c k) (initial Y c h) (advance Y c pos dim)

def fundamental (c : ℕ) (pos : 0<c) (dim : Module.finrank ℝ Y=c)
    (h : Group (LocalRelativeHomology.normalPair Y) c) (k : ℕ) : ModelChain Y c k :=
  (sequence Y c pos dim h k).lower

theorem fundamental_boundary (c : ℕ) (pos : 0<c) (dim : Module.finrank ℝ Y=c)
    (h : Group (LocalRelativeHomology.normalPair Y) c) (k : ℕ) :
    (relative (NormalTube Y (Standard (k+1)))).d (c+k+1) (c+k) (fundamental Y c pos dim h (k+1))=
      modelBoundary Y c k (fundamental Y c pos dim h k) :=
  (sequence Y c pos dim h k).faces

theorem fundamental_read (c : ℕ) (pos : 0<c) (dim : Module.finrank ℝ Y=c)
    (h : Group (LocalRelativeHomology.normalPair Y) c) :
    classOf (NormalTube Y (Standard 0)) c (firstCycle Y c h)=
      (LocalRelativeHomology.integral c).map
        (insertion (Standard 0) (deletedNormal Y) (StdSimplex.single 0)) h := by
  rw [firstCycle,classOf_send]
  exact congrArg ((LocalRelativeHomology.integral c).map
    (insertion (Standard 0) (deletedNormal Y) (StdSimplex.single 0))) (representative_read h)

theorem fundamental_zero (c : ℕ) (pos : 0<c) (dim : Module.finrank ℝ Y=c)
    (h : Group (LocalRelativeHomology.normalPair Y) c) : fundamental Y c pos dim h 0=(firstCycle Y c h).val := rfl

theorem product_chain_boundary (c : ℕ) (pos : 0<c) (dim : Module.finrank ℝ Y=c)
    (h : Group (LocalRelativeHomology.normalPair Y) c) (B : TopCat.{0}) (k : ℕ)
    (a : SingularChain B (k+1)) :
    (relative (NormalTube Y B)).d (c+k+1) (c+k)
      (lift Y c (k+1) (fundamental Y c pos dim h (k+1)) B a)=
      lift Y c k (fundamental Y c pos dim h k) B (differential B k a) :=
  lift_boundary Y c k _ _ (fundamental_boundary Y c pos dim h k) B a

end CriticalEmbedding.Coefficients.NormalChains
