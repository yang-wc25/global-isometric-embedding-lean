import CriticalEmbedding.Coefficients.SignedNormalSimplexChains
import CriticalEmbedding.Coefficients.SignedTopologicalHomotopy
import CriticalEmbedding.Coefficients.NativeReducedAmbientChains

/-!
# The local normal product on integral homology

The middle maps below are the original signed normal chain operators.
In degree zero the outgoing map is zero on the source, while each image
is a cycle in the actual normal degree. The construction retains that
condition when passing to the homology of the topological pair.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.NormalProductHomology

open CategoryTheory CategoryTheory.Limits Function Set HomologicalComplex
open SingularChainComparison IntegralHomologyComparison NormalChains SignedNormalChainComparison
open SingularSubdivision.Realization SignedSingular ColorCarrier.SingularCone
open scoped Classical Simplicial BigOperators Topology

variable {X : TopCat.{0}} {τ : X ⟶ X} {c : ℕ} {P : TopPair.{0}}

abbrev SourceCut (τ : X ⟶ X) (k : ℕ) := (SignedChainComplex.complex τ).sc' (k+1) k (k-1)

private def right (A : Operator τ c P) (k : ℕ) :
    (SignedChainComplex.complex τ).X (k-1) ⟶ (relative P).X (c+k-1) := by
  cases k with
  | zero => exact 0
  | succ j => exact ModuleCat.ofHom (A.value j)

def arrow (A : Operator τ c P) (k : ℕ) : SourceCut τ k ⟶ Cut P (c+k) where
  τ₁ := ModuleCat.ofHom (A.value (k+1))
  τ₂ := ModuleCat.ofHom (A.value k)
  τ₃ := right A k
  comm₁₂ := by
    change _=(SignedChainComplex.complex τ).d (k+1) k ≫ _
    rw [SignedChainComplex.complex_d]
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun x => A.boundary k x
  comm₂₃ := by
    cases k with
    | zero =>
      change _=_ ≫ (0 : (SignedChainComplex.complex τ).X 0 ⟶ (relative P).X (c-1))
      rw [comp_zero]
      apply ModuleCat.hom_ext
      exact LinearMap.ext A.zero_cycle
    | succ j =>
      change _=(SignedChainComplex.complex τ).d (j+1) j ≫ _
      rw [SignedChainComplex.complex_d]
      apply ModuleCat.hom_ext
      exact LinearMap.ext fun x => A.boundary j x

/-- The degree-c map to homology of the original topological pair. -/
def induced (A : Operator τ c P) (k : ℕ) : (SignedChainComplex.complex τ).homology k ⟶ Group P (c+k) :=
  (ShortComplex.homologyMapIso (chainAt _ k)).hom ≫ ShortComplex.homologyMap (arrow A k) ≫ (readIso P (c+k)).hom

def outputCycle (A : Operator τ c P) (k : ℕ) (z : (SourceCut τ k).g.hom.ker) : Cycle P (c+k) :=
  movedCycle (arrow A k) z

theorem output_val (A : Operator τ c P) (k : ℕ) (z : (SourceCut τ k).g.hom.ker) :
    (outputCycle A k z).val=A.value k z.val := rfl

theorem homotopic_induced {A D : Operator τ c P} (H : Comparison A D) (k : ℕ) :
    induced A k=induced D k := by
  have eq (z : (SourceCut τ k).g.hom.ker) :
      classOf P (c+k) (outputCycle A k z)=classOf P (c+k) (outputCycle D k z) := by
    apply (classOf_eq _ _ _ _).mpr
    refine ⟨H.hom k z.val,?_⟩
    cases k with
    | zero => exact H.at_zero z.val
    | succ j =>
      have hz := z.property
      change (SignedChainComplex.complex τ).d (j+1) j z.val=0 at hz
      rw [SignedChainComplex.complex_d] at hz
      exact compare_cycle A D H j z.val hz
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let e := ShortComplex.homologyMapIso (chainAt (SignedChainComplex.complex τ) k)
  obtain ⟨z,hz⟩ := represented_surjective (SourceCut τ k) (e.hom x)
  change (readIso P (c+k)).hom (ShortComplex.homologyMap (arrow A k) (e.hom x))=
    (readIso P (c+k)).hom (ShortComplex.homologyMap (arrow D k) (e.hom x))
  rw [← hz,represented_move,represented_move]
  exact eq z

theorem reduced_fill {B : TopCat.{0}} (b : B)
    (H : TopCat.Homotopy (TopCat.ofHom (ContinuousMap.const B b)) (𝟙 B))
    (a : SingularChain B 0) (zero : augment B a=0) : ∃ z,differential B 0 z=a := by
  let f := TopCat.ofHom (ContinuousMap.const B b)
  have constant : push f 0 a=anchored b a := by
    refine on_atoms (push f 0) (anchored b) ?_ a
    intro σ
    rw [push_atom]
    have one : post f σ=native (ContinuousMap.const _ b) := by
      apply (TopCat.toSSetObjEquiv B _).injective
      rw [post_map,native_read]
      rfl
    rw [one]
    simp [anchored,atom]
  have killed : push f 0 a=0 := by rw [constant,anchored_eq,zero,zero_smul]
  let K := EquivariantSingularHomotopy.integralHomotopy H.symm
  have hh := K.comm 0
  rw [_root_.Homotopy.dNext_zero_chainComplex,_root_.Homotopy.prevD_chainComplex,zero_add,complex_d] at hh
  have e := congrArg (fun F : (complex B).X 0 ⟶ (complex B).X 0 => F a) hh
  change push (𝟙 B) 0 a=differential B 0 ((K.hom 0 1) a)+push f 0 a at e
  rw [push_id,killed,add_zero] at e
  exact ⟨(K.hom 0 1) a,e.symm⟩

private structure ModelPresentation (A : TopCat.{0} ⥤ IntMod) where
  Label : Type
  dim : Label → ℕ
  generator : ∀ i, A.obj (Standard (dim i))
  descend : ∀ (G : TopCat.{0} ⥤ IntMod) (v : ∀ i, G.obj (Standard (dim i))),
    ∃ H : A ⟶ G, ∀ i, H.app (Standard (dim i)) (generator i)=v i
  detect : ∀ {G : TopCat.{0} ⥤ IntMod} (H K : A ⟶ G),
    (∀ i, H.app (Standard (dim i)) (generator i)=K.app (Standard (dim i)) (generator i)) → H=K

private abbrev atDegree (F : TopCat.{0} ⥤ ChainComplex IntMod ℕ) (n : ℕ) :=
  F ⋙ HomologicalComplex.eval IntMod (ComplexShape.down ℕ) n

private def tubeComplexes (Y : Type) [NormedAddCommGroup Y] : TopCat.{0} ⥤ ChainComplex IntMod ℕ where
  obj B := relative (NormalTube Y B)
  map f := relativeMap (tubeArrow Y f)
  map_id B := by
    have e : tubeArrow Y (𝟙 B)=𝟙 (NormalTube Y B) := by
      apply MorphismProperty.Arrow.Hom.ext <;> apply TopCat.ext <;> intro x <;> rfl
    rw [e,relativeMap_id]
  map_comp f g := by rw [tubeArrow_comp,relativeMap_comp]

section TubeModels

open RelativeNormalPrism

variable {Y : Type} [NormedAddCommGroup Y] {n : ℕ}

private abbrev tubeDegree (Y : Type) [NormedAddCommGroup Y] (n : ℕ) :=
  atDegree (tubeComplexes Y) n

private abbrev TubeSimplex (Y : Type) [NormedAddCommGroup Y] (B : TopCat.{0}) (n : ℕ) :=
  Simplex (NormalTube Y B).fst n

private def tubeBase {B : TopCat.{0}} (s : TubeSimplex Y B n) : Standard n ⟶ B :=
  let v := TopCat.toSSetObjEquiv (NormalTube Y B).fst _ s
  TopCat.ofHom ⟨fun t => (v t).1,continuous_fst.comp v.continuous⟩

private def tubeNormal {B : TopCat.{0}} (s : TubeSimplex Y B n) : C(Standard n,Y) :=
  let v := TopCat.toSSetObjEquiv (NormalTube Y B).fst _ s
  ⟨fun t => (v t).2,continuous_snd.comp v.continuous⟩

private def graphMap (η : C(Standard n,Y)) : C(Standard n,(NormalTube Y (Standard n)).fst) :=
  ⟨fun t => (t,η t),continuous_id.prodMk η.continuous⟩

private def tubeGraph (η : C(Standard n,Y)) : TubeSimplex Y (Standard n) n :=
  (TopCat.toSSetObjEquiv (NormalTube Y (Standard n)).fst (Opposite.op ⦋n⦌)).symm (graphMap η)

private theorem graphMap_read (η : C(Standard n,Y)) :
    TopCat.toSSetObjEquiv (NormalTube Y (Standard n)).fst (Opposite.op ⦋n⦌) (tubeGraph η) = graphMap η :=
  (TopCat.toSSetObjEquiv (NormalTube Y (Standard n)).fst (Opposite.op ⦋n⦌)).apply_symm_apply (graphMap η)

private theorem tubeBase_post {B D : TopCat.{0}} (f : B ⟶ D) (s : TubeSimplex Y B n) :
    tubeBase (post (TopPair.Hom.fst (tubeArrow Y f)) s)=tubeBase s ≫ f := by
  apply TopCat.ext
  intro t
  change ((TopCat.toSSetObjEquiv (NormalTube Y D).fst _ (post (TopPair.Hom.fst (tubeArrow Y f)) s)) t).1=_
  rw [post_map] <;> rfl

private theorem tubeNormal_post {B D : TopCat.{0}} (f : B ⟶ D) (s : TubeSimplex Y B n) :
    tubeNormal (post (TopPair.Hom.fst (tubeArrow Y f)) s)=tubeNormal s := by
  apply ContinuousMap.ext
  intro t
  change ((TopCat.toSSetObjEquiv (NormalTube Y D).fst _ (post (TopPair.Hom.fst (tubeArrow Y f)) s)) t).2=_
  rw [post_map] <;> rfl

private theorem tubeBase_graph (η : C(Standard n,Y)) : tubeBase (tubeGraph η)=𝟙 (Standard n) := by
  apply TopCat.ext
  intro t
  exact congrArg (fun g : C(Standard n,(NormalTube Y (Standard n)).fst) => (g t).1)
    (graphMap_read η)

private theorem tubeNormal_graph (η : C(Standard n,Y)) : tubeNormal (tubeGraph η)=η := by
  apply ContinuousMap.ext
  intro t
  exact congrArg (fun g : C(Standard n,(NormalTube Y (Standard n)).fst) => (g t).2)
    (graphMap_read η)

private theorem tubePost_graph {B : TopCat.{0}} (s : TubeSimplex Y B n) :
    post (TopPair.Hom.fst (tubeArrow Y (tubeBase s))) (tubeGraph (tubeNormal s))=s := by
  apply (TopCat.toSSetObjEquiv _ _).injective
  apply ContinuousMap.ext
  intro t
  rw [post_map,graphMap_read] <;> rfl

private abbrev TubeLabel (Y : Type) [NormedAddCommGroup Y] (n : ℕ) :=
  {η : C(Standard n,Y) // ¬ ∀ t, η t ≠ 0}

private def tubeAtom {B : TopCat.{0}} (s : TubeSimplex Y B n) : (tubeDegree Y n).obj B :=
  proj (NormalTube Y B) n (atom s)

private theorem tubeAtom_map {B D : TopCat.{0}} (f : B ⟶ D) (s : TubeSimplex Y B n) :
    (tubeDegree Y n).map f (tubeAtom s)=tubeAtom (post (TopPair.Hom.fst (tubeArrow Y f)) s) := by
  have e := congrArg (fun L : (complex (NormalTube Y B).fst).X n ⟶ (relative (NormalTube Y D)).X n => L (atom s))
    (proj_map (tubeArrow Y f) n)
  change _=proj (NormalTube Y D) n (push (TopPair.Hom.fst (tubeArrow Y f)) n (atom s)) at e
  rw [push_atom] at e
  exact e

private theorem tubeHom_ext {B : TopCat.{0}} {M : IntMod} (u v : (tubeDegree Y n).obj B ⟶ M)
    (h : ∀ s : TubeSimplex Y B n, u (tubeAtom s)=v (tubeAtom s)) : u=v := by
  letI := epi_proj (NormalTube Y B) n
  apply (cancel_epi (proj (NormalTube Y B) n)).mp
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact on_integral_atoms (u.hom.comp (proj (NormalTube Y B) n).hom)
    (v.hom.comp (proj (NormalTube Y B) n).hom) h x

private def modelVal (G : TopCat.{0} ⥤ IntMod) (v : TubeLabel Y n → G.obj (Standard n))
    (η : C(Standard n,Y)) : G.obj (Standard n) :=
  if h : ¬ ∀ t, η t ≠ 0 then v ⟨η,h⟩ else 0

private def tubeExtendAt (G : TopCat.{0} ⥤ IntMod) (v : TubeLabel Y n → G.obj (Standard n)) (B : TopCat.{0}) :
    {u : (tubeDegree Y n).obj B ⟶ G.obj B // ∀ s : TubeSimplex Y B n,
      u (tubeAtom s)=G.map (tubeBase s) (modelVal G v (tubeNormal s))} := by
  classical
  let P := NormalTube Y B
  let L : SingularChain P.fst n →ₗ[ℤ] G.obj B := Finsupp.linearCombination ℤ
    (fun s => G.map (tubeBase s) (modelVal G v (tubeNormal s)))
  have kills : (mapComplex P.map).f n ≫ ModuleCat.ofHom L=0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    refine on_integral_atoms (L.comp (push P.map n)) 0 ?_ x
    intro s
    change L (push P.map n (atom s))=0
    rw [push_atom]
    have dead : ∀ t, tubeNormal (Y := Y) (B := B) (post P.map s) t ≠ 0 := by
      intro t
      change ((TopCat.toSSetObjEquiv P.fst _ (post P.map s)) t).2 ≠ 0
      rw [post_map]
      exact ((TopCat.toSSetObjEquiv P.snd _ s) t).property
    simp [L,atom,modelVal,dead]
  obtain ⟨u,hu⟩ := CokernelCofork.IsColimit.desc' (degreeColimit P n) (ModuleCat.ofHom L) kills
  refine ⟨u,?_⟩
  intro s
  have eq := congrArg (fun l : (complex P.fst).X n ⟶ G.obj B => l (atom s)) hu
  change u (tubeAtom s)=L (atom s) at eq
  refine eq.trans ?_
  simp [L,atom]


private theorem tubeAtom_dead {B : TopCat.{0}} (s : TubeSimplex Y B n)
    (dead : ∀ t, tubeNormal s t ≠ 0) : tubeAtom s=0 := by
  let P := NormalTube Y B
  let read := TopCat.toSSetObjEquiv P.fst _ s
  let wMap : C(Standard n,P.snd) := ⟨fun t => ⟨read t,dead t⟩,read.continuous.subtype_mk _⟩
  let w : Simplex P.snd n := native wMap
  have postw : post P.map w=s := by
    apply (TopCat.toSSetObjEquiv _ _).injective
    rw [post_map,show TopCat.toSSetObjEquiv P.snd _ w=wMap from native_read wMap] <;> rfl
  have e := congrArg (fun l : (complex P.snd).X n ⟶ (relative P).X n => l (atom w)) (proj_condition P n)
  change proj P n (push P.map n (atom w))=0 at e
  rw [push_atom,postw] at e
  exact e

private def tubePresentation (Y : Type) [NormedAddCommGroup Y] (n : ℕ) : ModelPresentation (tubeDegree Y n) where
  Label := TubeLabel Y n
  dim _ := n
  generator i := tubeAtom (tubeGraph i.val)
  descend G v := by
    let H : tubeDegree Y n ⟶ G := {
      app := fun B => (tubeExtendAt G v B).val
      naturality := by
        intro B D f
        apply tubeHom_ext
        intro s
        change (tubeExtendAt G v D).val ((tubeDegree Y n).map f (tubeAtom s))=G.map f ((tubeExtendAt G v B).val (tubeAtom s))
        rw [tubeAtom_map,(tubeExtendAt G v D).property,(tubeExtendAt G v B).property,tubeBase_post,tubeNormal_post,G.map_comp] <;> rfl }
    refine ⟨H,?_⟩
    intro i
    change (tubeExtendAt G v (Standard n)).val (tubeAtom (tubeGraph i.val))=v i
    rw [(tubeExtendAt G v (Standard n)).property,tubeBase_graph,tubeNormal_graph,G.map_id]
    change modelVal G v i.val = v i
    unfold modelVal
    rw [dif_pos i.property]
  detect := by
    intro G H K agreed
    apply NatTrans.ext
    funext B
    apply tubeHom_ext
    intro s
    by_cases dead : ∀ t, tubeNormal s t ≠ 0
    · rw [tubeAtom_dead s dead,map_zero,map_zero]
    let i : TubeLabel Y n := ⟨tubeNormal s,dead⟩
    let f := tubeBase s
    let z := tubeAtom (tubeGraph i.val)
    have atomEq : (tubeDegree Y n).map f z=tubeAtom s :=
      (tubeAtom_map f (tubeGraph i.val)).trans (congrArg (fun t : TubeSimplex Y B n => tubeAtom t) (tubePost_graph s))
    have nat (L : tubeDegree Y n ⟶ G) : L.app B (tubeAtom s)=G.map f (L.app (Standard n) z) := by
      rw [← atomEq]
      exact congrArg (fun u : (tubeDegree Y n).obj (Standard n) ⟶ G.obj B => u z) (L.naturality f)
    have hi : H.app (Standard n) z=K.app (Standard n) z := agreed i
    rw [nat H,nat K,hi]

end TubeModels

private def ordinaryPresentation (n : ℕ) : ModelPresentation (atDegree complexes n) where
  Label := Unit
  dim _ := n
  generator _ := atom (modelSimplex n)
  descend G v := by
    let ℓ (D : TopCat.{0}) : SingularChain D n →ₗ[ℤ] G.obj D :=
      Finsupp.linearCombination ℤ (fun σ => G.map (simplexArrow σ) (v ()))
    have eval (D : TopCat.{0}) (σ : Simplex D n) : ℓ D (atom σ)=G.map (simplexArrow σ) (v ()) := by
      simp [ℓ,atom]

    let H : atDegree complexes n ⟶ G := {
      app D := ModuleCat.ofHom (ℓ D)
      naturality := by
        intro D E f
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro z
        refine on_integral_atoms ((ℓ E).comp (push f n)) ((G.map f).hom.comp (ℓ D)) ?_ z
        intro σ
        change ℓ E (push f n (atom σ))=G.map f (ℓ D (atom σ))
        rw [push_atom,eval,eval,simplexArrow_post,G.map_comp] <;> rfl }
    refine ⟨H,?_⟩
    rintro ⟨⟩
    change ℓ (Standard n) (atom (modelSimplex n))=v ()
    have modelId : simplexArrow (modelSimplex n)=𝟙 (Standard n) := by
      apply TopCat.ext
      intro x
      change (TopCat.toSSetObjEquiv (Standard n) _ (modelSimplex n)) x=x
      simp [modelSimplex]
    rw [eval,modelId,G.map_id] <;> rfl
  detect := by
    intro G H K h
    apply NatTrans.ext
    funext D
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    refine on_integral_atoms (H.app D).hom (K.app D).hom ?_ z
    intro σ
    have move (L : atDegree complexes n ⟶ G) :
        L.app D (atom σ)=G.map (simplexArrow σ) (L.app (Standard n) (atom (modelSimplex n))) := by
      have eq := congrArg (fun g : (atDegree complexes n).obj (Standard n) ⟶ G.obj D => g (atom (modelSimplex n)))
        (L.naturality (simplexArrow σ))
      change L.app D (push (simplexArrow σ) n (atom (modelSimplex n)))=_ at eq
      rwa [push_atom,post_model] at eq
    exact (move H).trans ((congrArg (G.map (simplexArrow σ)) (h ())).trans (move K).symm)

private abbrev Degree := TopCat.{0} ⥤ IntMod

private def dNat (F : TopCat.{0} ⥤ ChainComplex IntMod ℕ) (i j : ℕ) :
    atDegree F i ⟶ atDegree F j where
  app D := (F.obj D).d i j
  naturality _ _ f := (F.map f).comm i j

private abbrev LiftsCycles {A B C : Degree} (d : B ⟶ A) (e : C ⟶ B) : Prop :=
  ∃ H : B ⟶ C, ∀ (D : TopCat.{0}) (z : B.obj D), d.app D z=0 → e.app D (H.app D z)=z

private theorem lift_model_step {A B C : Degree} (P : ModelPresentation B)
    (d : B ⟶ A) (e : C ⟶ B) (prev : A ⟶ B)
    (correct : ∀ (D : TopCat.{0}) (z : B.obj D), d.app D (prev.app D (d.app D z))=d.app D z)
    (fill : ∀ (m : ℕ) (z : B.obj (Standard m)), d.app (Standard m) z=0 →
      ∃ w, e.app (Standard m) w=z) : LiftsCycles d e := by
  let r : B ⟶ B := 𝟙 _ - d ≫ prev
  have closed (D : TopCat.{0}) (z : B.obj D) : d.app D (r.app D z)=0 := by
    change d.app D (z-prev.app D (d.app D z))=0
    rw [map_sub,correct,sub_self]
  have value (i : P.Label) := fill (P.dim i) _ (closed _ (P.generator i))
  obtain ⟨H,hH⟩ := P.descend C (fun i => (value i).choose)
  have eq : H ≫ e=r := by
    apply P.detect
    intro i
    change e.app _ (H.app _ (P.generator i))=_
    rw [hH]
    exact (value i).choose_spec
  refine ⟨H,fun D z hz => ?_⟩
  have h := congrArg (fun f : B ⟶ B => f.app D z) eq
  change e.app D (H.app D z)=z-prev.app D (d.app D z) at h
  simpa only [hz,map_zero,sub_zero] using h

-- Use the product of the given module structures for the cone terms.
attribute [local instance 2300] Prod.instModule

private def pairDegree (A B : Degree) : Degree where
  obj D := by
    letI : Module ℤ (A.obj D × B.obj D) := Prod.instModule
    exact ModuleCat.of ℤ (A.obj D × B.obj D)
  map f := ModuleCat.ofHom ((A.map f).hom.prodMap (B.map f).hom)
  map_id D := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change (A.map (𝟙 D) z.1,B.map (𝟙 D) z.2)=z
    rw [A.map_id,B.map_id] <;> rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change (A.map (f ≫ g) z.1,B.map (f ≫ g) z.2)=_
    rw [A.map_comp,B.map_comp] <;> rfl

private def inLeft (A B : Degree) : A ⟶ pairDegree A B where
  app D := ModuleCat.ofHom (LinearMap.inl ℤ (A.obj D) (B.obj D))
  naturality D E f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change (A.map f z, (0 : B.obj E)) = (A.map f z,B.map f 0)
    rw [map_zero]

private def inRight (A B : Degree) : B ⟶ pairDegree A B where
  app D := ModuleCat.ofHom (LinearMap.inr ℤ (A.obj D) (B.obj D))
  naturality D E f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change ((0 : A.obj E),B.map f z) = (A.map f 0,B.map f z)
    rw [map_zero]

private def outLeft (A B : Degree) : pairDegree A B ⟶ A where
  app D := ModuleCat.ofHom (LinearMap.fst ℤ (A.obj D) (B.obj D))
  naturality _ _ _ := by apply ModuleCat.hom_ext; exact LinearMap.ext (fun _ => rfl)

private def outRight (A B : Degree) : pairDegree A B ⟶ B where
  app D := ModuleCat.ofHom (LinearMap.snd ℤ (A.obj D) (B.obj D))
  naturality _ _ _ := by apply ModuleCat.hom_ext; exact LinearMap.ext (fun _ => rfl)

private def pairMap {A B C : Degree} (l : C ⟶ A) (r : C ⟶ B) : C ⟶ pairDegree A B where
  app D := ModuleCat.ofHom ((l.app D).hom.prod (r.app D).hom)
  naturality D E f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Prod.ext (congrArg (fun g : C.obj D ⟶ A.obj E => g x) (l.naturality f))
      (congrArg (fun g : C.obj D ⟶ B.obj E => g x) (r.naturality f))

private theorem d_squared (K : ChainComplex IntMod ℕ) (i j k : ℕ) (v : K.X i) :
    K.d j k (K.d i j v)=0 :=
  congrArg (fun f : K.X i ⟶ K.X k => f v) (K.d_comp_d i j k)

private def pairPresentation {A B : Degree} (P : ModelPresentation A) (Q : ModelPresentation B) :
    ModelPresentation (pairDegree A B) where
  Label := P.Label ⊕ Q.Label
  dim := Sum.elim P.dim Q.dim
  generator
    | .inl i => (P.generator i,0)
    | .inr i => (0,Q.generator i)
  descend G v := by
    obtain ⟨L,hL⟩ := P.descend G (fun i => v (.inl i))
    obtain ⟨R,hR⟩ := Q.descend G (fun i => v (.inr i))
    let H : pairDegree A B ⟶ G := {
      app D := ModuleCat.ofHom ((L.app D).hom.coprod (R.app D).hom)
      naturality := by
        intro D E f
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro z
        change L.app E (A.map f z.1)+R.app E (B.map f z.2)=G.map f (L.app D z.1+R.app D z.2)
        rw [map_add]
        exact congrArg₂ (·+·) (congrArg (fun g : A.obj D ⟶ G.obj E => g z.1) (L.naturality f))
          (congrArg (fun g : B.obj D ⟶ G.obj E => g z.2) (R.naturality f)) }
    refine ⟨H,?_⟩
    rintro (i|i)
    · change L.app _ (P.generator i)+R.app _ 0=v (.inl i)
      rw [hL,map_zero,add_zero]
    · change L.app _ 0+R.app _ (Q.generator i)=v (.inr i)
      rw [hR,map_zero,zero_add]
  detect := by
    intro G H K h
    have left : inLeft A B ≫ H=inLeft A B ≫ K := P.detect _ _ (fun i => h (.inl i))
    have right : inRight A B ≫ H=inRight A B ≫ K := Q.detect _ _ (fun i => h (.inr i))
    apply NatTrans.ext
    funext D
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    have hl := congrArg (fun f : A ⟶ G => f.app D z.1) left
    have hr := congrArg (fun f : B ⟶ G => f.app D z.2) right
    change H.app D (z.1,0)=K.app D (z.1,0) at hl
    change H.app D (0,z.2)=K.app D (0,z.2) at hr
    have split : z=(z.1,0)+(0,z.2) := by
      apply Prod.ext
      · exact (add_zero z.1).symm
      · exact (zero_add z.2).symm
    change H.app D z = K.app D z
    rw [split,map_add,map_add,hl,hr]

section Chart

open SignedNormalCharts

variable {B : TopCat.{0}} {ι : Type} {L : B → Type} [∀ b,AddCommGroup (L b)]
variable (T : IntegralOrientationCover.Atlas (ι := ι) L) (i : ι)

def signedChartIso : SignedChainComplex.complex (deck T i) ≅ complex (Patch T i) :=
  HomologicalComplex.Hom.isoOfComponents (fun k => (chartEquiv T i k).toModuleIso) (by
    intro u j eq
    obtain rfl : j+1=u := eq
    rw [SignedChainComplex.complex_d,complex_d]
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun x => (read_boundary T i j x))

variable (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  (c : ℕ) (pos : 0<c) (a : Module.Basis (Fin c) ℝ Y)

private theorem projection_chains (D : TopCat.{0}) (h : Group (LocalRelativeHomology.normalPair Y) c)
    (q : SingularChain D 0) :
    (relativeMap (NormalProductPatches.projection D (deletedNormal Y))).f c
      (lift Y c 0 (firstCycle Y c h).val D q)=augment D q • (representative h).val := by
  let P := LocalRelativeHomology.normalPair Y
  let π₀ : NormalTube Y D ⟶ P := NormalProductPatches.projection D (deletedNormal Y)
  let A := (relative P).X c
  let x : A := (representative h).val
  let S : ℤ →ₗ[ℤ] A := LinearMap.toSpanSingleton ℤ A x
  calc
    _ = S (augment D q) := by
      refine on_integral_atoms (((relativeMap π₀).f c).hom.comp (lift Y c 0 (firstCycle Y c h).val D))
        (S.comp (augment D)) ?_ q
      intro σ
      change (relativeMap π₀).f c (lift Y c 0 (firstCycle Y c h).val D (atom σ))=S (augment D (atom σ))
      rw [augment_atom]
      refine (project_first Y c h D σ).trans ?_
      exact (A.isModule.toMulAction.one_smul x).symm
    _ = _ := by first | rfl | exact int_smul_eq_zsmul A.isModule (augment D q) x

private abbrev ordinaryProduct (D : TopCat.{0}) (k : ℕ) :=
  lift Y c k (fundamental Y c pos (by simpa using Module.finrank_eq_card_basis a)
    ((normalRead Y pos a).symm 1) k) D

private def ordinaryZeroCycle (D : TopCat.{0}) (q : SingularChain D 0) :
    Cycle (NormalTube Y D) c :=
  ⟨ordinaryProduct Y c pos a D 0 q,first_closed Y c _ D q⟩

private theorem ordinary_zero_read (D : TopCat.{0}) (q : SingularChain D 0) :
    normalRead Y pos a ((LocalRelativeHomology.integral c).map
      (NormalProductPatches.projection D (deletedNormal Y))
      (classOf _ c (ordinaryZeroCycle Y c pos a D q)))=augment D q := by
  let «π» : NormalTube Y D ⟶ LocalRelativeHomology.normalPair Y :=
    NormalProductPatches.projection D (deletedNormal Y)
  let h := (normalRead Y pos a).symm 1
  have eq : send «π» c (ordinaryZeroCycle Y c pos a D q)=augment D q • representative h := by
    apply Subtype.ext
    exact projection_chains Y c D h q
  change normalRead Y pos a ((LocalRelativeHomology.integral c).map «π» (classOf _ c _))=_
  rw [← classOf_send]
  change normalRead Y pos a (classOf (LocalRelativeHomology.normalPair Y) c
    (send «π» c (ordinaryZeroCycle Y c pos a D q)))=_
  rw [eq,signed_read,map_zsmul]
  simp only [h,AddEquiv.apply_symm_apply,zsmul_eq_mul,mul_one] <;> rfl

private theorem model_zero_representative (m : ℕ) (y : Cycle (NormalTube Y (Standard m)) c) :
    ∃ q : SingularChain (Standard m) 0, ∃ w : (relative (NormalTube Y (Standard m))).X (c+1),
      (relative (NormalTube Y (Standard m))).d (c+1) c w=
        (fun u v : (relative (NormalTube Y (Standard m))).X c => u-v)
          y.val (ordinaryProduct Y c pos a (Standard m) 0 q) := by
  let D := Standard m
  let e := standardProjectionIso Y m c
  let z := normalRead Y pos a (e.hom (classOf _ c y))
  let v : Simplex D 0 := native (ContinuousMap.const _ (Convexity.StdSimplex.single 0))
  let q : SingularChain D 0 := z • atom v
  refine ⟨q,(classOf_eq _ c y (ordinaryZeroCycle Y c pos a D q)).mp ?_⟩
  apply (ModuleCat.mono_iff_injective e.hom).mp inferInstance
  apply (normalRead Y pos a).injective
  change z=normalRead Y pos a ((LocalRelativeHomology.integral c).map
    (NormalProductPatches.projection D (deletedNormal Y)) (classOf _ c (ordinaryZeroCycle Y c pos a D q)))
  rw [ordinary_zero_read]
  simp [q]

private theorem model_zero_filling (m : ℕ) (q : SingularChain (Standard m) 0)
    (bound : ∃ w : (relative (NormalTube Y (Standard m))).X (c+1),
      (relative (NormalTube Y (Standard m))).d (c+1) c w=ordinaryProduct Y c pos a (Standard m) 0 q) :
    ∃ v, differential (Standard m) 0 v=q := by
  apply reduced_fill (Convexity.StdSimplex.single 0) (standardContraction m) q
  have hz := (classOf_eq_zero _ c (ordinaryZeroCycle Y c pos a (Standard m) q)).mpr bound
  rw [← ordinary_zero_read Y c pos a (Standard m) q,hz,map_zero]
  exact (normalRead Y pos a).map_zero

include pos a in
private theorem model_off_filling (m j : ℕ) (hj : j ≠ c) (y : Cycle (NormalTube Y (Standard m)) j) :
    ∃ w : (relative (NormalTube Y (Standard m))).X (j+1),
      (relative (NormalTube Y (Standard m))).d (j+1) j w=y.val := by
  have dim : Module.finrank ℝ Y=c := by simpa using Module.finrank_eq_card_basis a
  exact fill_of_vanishing _ j
    (IsZero.of_iso (NormalHomologyDegrees.original_off Y c pos dim j hj) (standardProjectionIso Y m j)) y

private theorem model_positive_filling (m k : ℕ) (q : SingularChain (Standard m) (k+1))
    (closed : differential (Standard m) k q=0) : ∃ v,differential (Standard m) (k+1) v=q := by
  let D := Standard m
  let K := complex D
  have vanish : IsZero (K.homology (k+1)) :=
    IsZero.of_iso (LocalRelativeHomology.isZero_of_contraction D (Convexity.StdSimplex.single 0) (standardContraction m) IntObject k)
      ((homologyFunctor IntMod _ (k+1)).mapIso (chainIso D))
  have exactAt := (K.exactAt_iff_isZero_homology _).mpr vanish
  have exactCut := (K.exactAt_iff' (k+2) (k+1) k (ChainComplex.prev ℕ (k+1)) (ChainComplex.next_nat_succ k)).mp exactAt
  have hq : (K.sc' (k+2) (k+1) k).g q=0 := by
    change (complex D).d (k+1) k q=0
    rw [complex_d]
    exact closed
  obtain ⟨v,hv⟩ := (K.sc' (k+2) (k+1) k).moduleCat_exact_iff.mp exactCut q hq
  refine ⟨v,?_⟩
  change (complex D).d (k+2) (k+1) v=q at hv
  rw [complex_d] at hv
  exact hv

private theorem model_cone_filling (m k : ℕ) (q : SingularChain (Standard m) k)
    (closed : (complex (Standard m)).d k (k-1) q=0)
    (y : (relative (NormalTube Y (Standard m))).X (c+k+1))
    (boundary : (relative (NormalTube Y (Standard m))).d (c+k+1) (c+k) y=
      ordinaryProduct Y c pos a (Standard m) k q) :
    ∃ v : SingularChain (Standard m) (k+1), differential (Standard m) k v=q ∧
      ∃ w : (relative (NormalTube Y (Standard m))).X (c+k+2),
        (relative (NormalTube Y (Standard m))).d (c+k+2) (c+k+1) w=
          y-ordinaryProduct Y c pos a (Standard m) (k+1) v := by
  have source : ∃ v,differential (Standard m) k v=q := by
    cases k with
    | zero => exact model_zero_filling Y c pos a m q ⟨y,boundary⟩
    | succ j =>
      apply model_positive_filling m j q
      change (complex (Standard m)).d (j+1) j q=0 at closed
      rw [complex_d] at closed
      exact closed
  obtain ⟨v,hv⟩ := source
  refine ⟨v,hv,?_⟩
  let z := y-ordinaryProduct Y c pos a (Standard m) (k+1) v
  have hz : (relative (NormalTube Y (Standard m))).d (c+k+1) (c+k) z=0 := by
    change (relative (NormalTube Y (Standard m))).d (c+k+1) (c+k)
      (y-lift Y c (k+1) _ (Standard m) v)=0
    rw [map_sub,boundary,product_chain_boundary,hv,sub_self]
  let cycle : Cycle (NormalTube Y (Standard m)) (c+k+1) := ⟨z,by
    change (relative (NormalTube Y (Standard m))).d (c+k+1) (c+k+1-1) z=0
    exact hz⟩
  exact model_off_filling Y c pos a m (c+k+1) (by omega) cycle

private def ordinaryNat (k : ℕ) : atDegree complexes k ⟶ tubeDegree Y (c+k) where
  app D := ModuleCat.ofHom (ordinaryProduct Y c pos a D k)
  naturality D E f := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun z => lift_natural Y c k _ f z

private abbrev positiveDegree (k : ℕ) :=
  pairDegree (tubeDegree Y (c+k+1)) (atDegree complexes k)

private def middleBoundary : positiveDegree Y c 0 ⟶ tubeDegree Y c :=
  (outLeft _ _ ≫ dNat (tubeComplexes Y) (c+1) c) + (outRight _ _ ≫ ordinaryNat Y c pos a 0)

private def upperBoundary (k : ℕ) : positiveDegree Y c (k+1) ⟶ positiveDegree Y c k :=
  pairMap ((outLeft _ _ ≫ dNat (tubeComplexes Y) (c+k+2) (c+k+1)) + (outRight _ _ ≫ ordinaryNat Y c pos a (k+1)))
    (-(outRight _ _ ≫ dNat complexes (k+1) k))

private abbrev beforePositive (k : ℕ) : Degree :=
  match k with
  | 0 => tubeDegree Y c
  | j+1 => positiveDegree Y c j

private def positiveBoundary (k : ℕ) : positiveDegree Y c k ⟶ beforePositive Y c k := by
  cases k with
  | zero => exact middleBoundary Y c pos a
  | succ j => exact upperBoundary Y c pos a j

private theorem middle_closed (D : TopCat.{0}) (z : (positiveDegree Y c 0).obj D) :
    (relative (NormalTube Y D)).d c (c-1) ((middleBoundary Y c pos a).app D z)=0 := by
  change (relative (NormalTube Y D)).d c (c-1)
    ((relative (NormalTube Y D)).d (c+1) c z.1+ordinaryProduct Y c pos a D 0 z.2)=0
  rw [map_add,d_squared,zero_add]
  exact (ordinaryZeroCycle Y c pos a D z.2).property

private theorem positive_closed (k : ℕ) (D : TopCat.{0}) (z : (positiveDegree Y c (k+1)).obj D) :
    (positiveBoundary Y c pos a k).app D ((upperBoundary Y c pos a k).app D z)=0 := by
  have first (j : ℕ) (p : (positiveDegree Y c (j+1)).obj D) :
      (relative (NormalTube Y D)).d (c+j+1) (c+j)
        ((relative (NormalTube Y D)).d (c+j+2) (c+j+1) p.1+ordinaryProduct Y c pos a D (j+1) p.2)
        +ordinaryProduct Y c pos a D j (-((complex D).d (j+1) j p.2))=0 := by
    simp only [map_add,d_squared,zero_add,ordinaryProduct,product_chain_boundary,complex_d,map_neg]
    exact add_neg_cancel _
  cases k with
  | zero => exact first 0 z
  | succ j =>
    apply Prod.ext
    · exact first (j+1) z
    · change -((complex D).d (j+1) j (-((complex D).d (j+2) (j+1) z.2)))=0
      rw [map_neg,d_squared,neg_zero,neg_zero]

private theorem model_positive_pair (k m : ℕ) (z : (positiveDegree Y c k).obj (Standard m))
    (closed : (positiveBoundary Y c pos a k).app (Standard m) z=0) :
    ∃ w, (upperBoundary Y c pos a k).app (Standard m) w=z := by
  let D := Standard m
  have both : (relative (NormalTube Y D)).d (c+k+1) (c+k) z.1+ordinaryProduct Y c pos a D k z.2=0 ∧
      (complex D).d k (k-1) z.2=0 := by
    cases k with
    | zero =>
      refine ⟨closed,?_⟩
      rw [(complex D).shape 0 0 (by decide)] <;> rfl
    | succ j =>
      refine ⟨congrArg Prod.fst closed,?_⟩
      have h := congrArg Prod.snd closed
      change -((complex D).d (j+1) j z.2)=0 at h
      exact neg_eq_zero.mp h
  have normal : (relative (NormalTube Y D)).d (c+k+1) (c+k) z.1=ordinaryProduct Y c pos a D k (-z.2) := by
    rw [map_neg]
    calc
      _ = ((relative (NormalTube Y D)).d (c+k+1) (c+k) z.1+ordinaryProduct Y c pos a D k z.2)
        -ordinaryProduct Y c pos a D k z.2 := by abel
      _ = _ := by rw [both.1,zero_sub]
  obtain ⟨v,hv,w,hw⟩ := model_cone_filling Y c pos a m k (-z.2) (by rw [map_neg,both.2,neg_zero]) z.1 normal
  refine ⟨(w,v),Prod.ext ?_ ?_⟩
  · change (relative (NormalTube Y D)).d (c+k+2) (c+k+1) w+ordinaryProduct Y c pos a D (k+1) v=z.1
    rw [hw,sub_add_cancel]
  · change -((complex D).d (k+1) k v)=z.2
    rw [complex_d]
    change -(differential D k v)=z.2
    rw [hv,neg_neg]

include pos a in
private theorem lower_lifts (n : ℕ) (hn : n<c) :
    LiftsCycles (dNat (tubeComplexes Y) n (n-1)) (dNat (tubeComplexes Y) (n+1) n) := by
  have model (j : ℕ) (hj : j<c) (m : ℕ) (z : (tubeDegree Y j).obj (Standard m))
      (hz : (relative (NormalTube Y (Standard m))).d j (j-1) z=0) :
      ∃ w, (relative (NormalTube Y (Standard m))).d (j+1) j w=z :=
    model_off_filling Y c pos a m j (Nat.ne_of_lt hj) ⟨z,hz⟩
  induction n with
  | zero =>
    apply lift_model_step (tubePresentation Y 0) _ _ 0 _ (model 0 hn)
    intro D z
    change (relative (NormalTube Y D)).d 0 0 _=(relative (NormalTube Y D)).d 0 0 _
    rw [(relative (NormalTube Y D)).shape 0 0 (by decide)] <;> rfl
  | succ j ih =>
    obtain ⟨prev,hprev⟩ := ih (by omega)
    apply lift_model_step (tubePresentation Y (j+1)) _ _ prev _ (model (j+1) hn)
    intro D z
    exact hprev D _ (d_squared _ (j+1) j (j-1) z)

private theorem middle_lifts :
    LiftsCycles (dNat (tubeComplexes Y) c (c-1)) (middleBoundary Y c pos a) := by
  cases c with
  | zero => omega
  | succ r =>
    obtain ⟨prev,hprev⟩ := lower_lifts Y (r+1) pos a r (by omega)
    apply lift_model_step (tubePresentation Y (r+1)) _ _ prev
    · intro D z
      exact hprev D _ (d_squared _ (r+1) r (r-1) z)
    · intro m z hz
      obtain ⟨q,w,hw⟩ := model_zero_representative Y (r+1) pos a m ⟨z,hz⟩
      refine ⟨(w,q),?_⟩
      change (relative (NormalTube Y (Standard m))).d ((r+1)+1) (r+1) w+
        ordinaryProduct Y (r+1) pos a (Standard m) 0 q=z
      rw [hw,sub_add_cancel]

private theorem upper_lifts (k : ℕ) :
    LiftsCycles (positiveBoundary Y c pos a k) (upperBoundary Y c pos a k) := by
  induction k with
  | zero =>
    obtain ⟨prev,hprev⟩ := middle_lifts Y c pos a
    refine lift_model_step (pairPresentation (tubePresentation Y (c+0+1)) (ordinaryPresentation 0)) _ _ prev
      (fun D z => hprev D _ (middle_closed Y c pos a D z)) (model_positive_pair Y c pos a 0)
  | succ j ih =>
    obtain ⟨prev,hprev⟩ := ih
    exact lift_model_step (pairPresentation (tubePresentation Y (c+(j+1)+1)) (ordinaryPresentation (j+1))) _ _ prev
      (fun D z => hprev D _ (positive_closed Y c pos a j D z)) (model_positive_pair Y c pos a (j+1))

private theorem ordinary_global_representative (D : TopCat.{0}) (k : ℕ) (y : Cycle (NormalTube Y D) (c+k)) :
    ∃ q : SingularChain D k, (complex D).d k (k-1) q=0 ∧ ∃ w : (relative (NormalTube Y D)).X (c+k+1),
      (relative (NormalTube Y D)).d (c+k+1) (c+k) w=
        (fun u v : (relative (NormalTube Y D)).X (c+k) => u-v)
          y.val (ordinaryProduct Y c pos a D k q) := by
  cases k with
  | zero =>
    obtain ⟨H,hH⟩ := middle_lifts Y c pos a
    let z := H.app D y.val
    have eq : (relative (NormalTube Y D)).d (c+1) c z.1+ordinaryProduct Y c pos a D 0 z.2=y.val :=
      hH D y.val y.property
    refine ⟨z.2,?_,z.1,eq_sub_of_add_eq eq⟩
    rw [(complex D).shape 0 0 (by decide)] <;> rfl
  | succ j =>
    obtain ⟨H,hH⟩ := upper_lifts Y c pos a j
    let z : (positiveDegree Y c j).obj D := (y.val,0)
    have hy : (relative (NormalTube Y D)).d (c+j+1) (c+j) y.val=0 := by
      exact y.property
    have hz : (positiveBoundary Y c pos a j).app D z=0 := by
      cases j with
      | zero =>
        change (relative (NormalTube Y D)).d (c+1) c y.val+ordinaryProduct Y c pos a D 0 0=0
        rw [map_zero,add_zero]
        exact hy
      | succ l =>
        apply Prod.ext
        · change (relative (NormalTube Y D)).d (c+(l+1)+1) (c+(l+1)) y.val+ordinaryProduct Y c pos a D (l+1) 0=0
          simpa only [map_zero,add_zero] using hy
        · change -((complex D).d (l+1) l 0)=0
          rw [map_zero,neg_zero]
    let x := H.app D z
    have h := hH D z hz
    have first : (relative (NormalTube Y D)).d (c+j+2) (c+j+1) x.1+ordinaryProduct Y c pos a D (j+1) x.2=y.val :=
      congrArg Prod.fst h
    have second : -((complex D).d (j+1) j x.2)=0 := congrArg Prod.snd h
    exact ⟨x.2,neg_eq_zero.mp second,x.1,eq_sub_of_add_eq first⟩

private theorem ordinary_global_filling (D : TopCat.{0}) (k : ℕ) (q : SingularChain D k)
    (hq : (complex D).d k (k-1) q=0)
    (bound : ∃ w : (relative (NormalTube Y D)).X (c+k+1),
      (relative (NormalTube Y D)).d (c+k+1) (c+k) w=ordinaryProduct Y c pos a D k q) :
    ∃ v,differential D k v=q := by
  obtain ⟨w,hw⟩ := bound
  let z : (positiveDegree Y c k).obj D := (w,-q)
  have hz : (positiveBoundary Y c pos a k).app D z=0 := by
    cases k with
    | zero =>
      change (relative (NormalTube Y D)).d (c+0+1) (c+0) w+ordinaryProduct Y c pos a D 0 (-q)=0
      rw [hw,map_neg,add_neg_cancel]
    | succ j =>
      apply Prod.ext
      · change (relative (NormalTube Y D)).d (c+(j+1)+1) (c+(j+1)) w+ordinaryProduct Y c pos a D (j+1) (-q)=0
        rw [hw,map_neg,add_neg_cancel]
      · change -((complex D).d (j+1) j (-q))=0
        rw [map_neg,neg_neg]
        exact hq
  obtain ⟨H,hH⟩ := upper_lifts Y c pos a k
  let x := H.app D z
  have h : -((complex D).d (k+1) k x.2)= -q := congrArg Prod.snd (hH D z hz)
  refine ⟨x.2,?_⟩
  have hx := neg_inj.mp h
  rw [complex_d] at hx
  exact hx

def zeroOutput (q : ChainGroup (deck T i) 0) : Cycle (NormalTube Y (Patch T i)) c :=
  ⟨(product T Y i c pos a).value 0 q,(product T Y i c pos a).zero_cycle q⟩

theorem projection_read (q : ChainGroup (deck T i) 0) :
    normalRead Y pos a ((LocalRelativeHomology.integral c).map
      (NormalProductPatches.projection (Patch T i) (deletedNormal Y))
      (classOf _ c (zeroOutput T i Y c pos a q)))=augment (Patch T i) (read T i 0 q) := by
  exact ordinary_zero_read Y c pos a (Patch T i) (read T i 0 q)

private theorem chart_read_d (p q : ℕ) (x : ChainGroup (deck T i) p) :
    (complex (Patch T i)).d p q (read T i p x)=
      read T i q ((SignedChainComplex.complex (deck T i)).d p q x) :=
  congrArg (fun f : (SignedChainComplex.complex (deck T i)).X p ⟶ (complex (Patch T i)).X q => f x)
    ((signedChartIso T i).hom.comm p q)

private theorem chart_product_isIso (k : ℕ) : IsIso (induced (product T Y i c pos a) k) := by
  let A := product T Y i c pos a
  let P := NormalTube Y (Patch T i)
  let τ := deck T i
  letI : IsIso (ShortComplex.homologyMap (arrow A k)) := by
    apply isIso_of_representatives_and_fillings
    · intro y
      obtain ⟨u,hu,w,hw⟩ := ordinary_global_representative Y c pos a (Patch T i) k y
      have closed : (SourceCut τ k).g (put T i k u)=0 := by
        apply (chartEquiv T i (k-1)).injective
        change read T i (k-1) ((SignedChainComplex.complex τ).d k (k-1) (put T i k u))=read T i (k-1) 0
        rw [← chart_read_d,read_put,hu,map_zero]
      refine ⟨⟨put T i k u,closed⟩,w,?_⟩
      change _=(fun b d : (relative (NormalTube Y (Patch T i))).X (c+k) => b-d)
        y.val (ordinaryProduct Y c pos a (Patch T i) k (read T i k (put T i k u)))
      rw [read_put]
      exact hw
    · intro x bound
      have closed : (complex (Patch T i)).d k (k-1) (read T i k x.val)=0 := by
        exact (chart_read_d T i k (k-1) x.val).trans
          ((congrArg (read T i (k-1)) x.property).trans (map_zero _))
      obtain ⟨v,hv⟩ := ordinary_global_filling Y c pos a (Patch T i) k (read T i k x.val) closed bound
      refine ⟨put T i (k+1) v,?_⟩
      apply (chartEquiv T i k).injective
      change read T i k ((SignedChainComplex.complex τ).d (k+1) k (put T i (k+1) v))=read T i k x.val
      rw [← chart_read_d,read_put,complex_d]
      exact hv
  change IsIso ((ShortComplex.homologyMapIso (chainAt _ k)).hom ≫
    ShortComplex.homologyMap (arrow A k) ≫ (readIso P (c+k)).hom)
  infer_instance

theorem zero_isIso :
    IsIso (induced (product T Y i c pos a) 0) :=
  chart_product_isIso T i Y c pos a 0

/-- The original signed normal product induces an isomorphism in every chart degree. -/
theorem product_isIso (k : ℕ) : IsIso (induced (product T Y i c pos a) k) :=
  chart_product_isIso T i Y c pos a k

end Chart

end CriticalEmbedding.Coefficients.NormalProductHomology

