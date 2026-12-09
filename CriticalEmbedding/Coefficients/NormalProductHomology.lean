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

namespace CriticalEmbedding.Coefficients.NormalProductHomology

open CategoryTheory CategoryTheory.Limits Function Set HomologicalComplex
open SingularChainComparison IntegralHomologyComparison NormalChains SignedNormalChainComparison
open SingularSubdivision.Realization SignedSingular ColorCarrier.SingularCone
open scoped Classical Simplicial BigOperators Topology

variable {X : TopCat.{0}} {τ : X ⟶ X} {c : ℕ} {P : TopPair.{0}}

abbrev SourceCut (τ : X ⟶ X) (k : ℕ) := (SignedChainComplex.complex τ).sc' (k+1) k (k-1)

private def right (A : Operator τ c P) : (k : ℕ) →
    (SignedChainComplex.complex τ).X (k-1) ⟶ (relative P).X (c+k-1)
  | 0 => 0
  | j+1 => ModuleCat.ofHom (A.value j)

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

private def tubeGraph (η : C(Standard n,Y)) : TubeSimplex Y (Standard n) n :=
  native (⟨fun t => (t,η t),continuous_id.prodMk η.continuous⟩ : C(Standard n, Standard n × Y))

private theorem tubeBase_post {B D : TopCat.{0}} (f : B ⟶ D) (s : TubeSimplex Y B n) :
    tubeBase (post (TopPair.Hom.fst (tubeArrow Y f)) s)=tubeBase s ≫ f := by
  apply TopCat.ext
  intro t
  change ((TopCat.toSSetObjEquiv _ _ (post _ s)) t).1=_
  rw [post_map] <;> rfl

private theorem tubeNormal_post {B D : TopCat.{0}} (f : B ⟶ D) (s : TubeSimplex Y B n) :
    tubeNormal (post (TopPair.Hom.fst (tubeArrow Y f)) s)=tubeNormal s := by
  apply ContinuousMap.ext
  intro t
  change ((TopCat.toSSetObjEquiv _ _ (post _ s)) t).2=_
  rw [post_map] <;> rfl

private theorem tubeBase_graph (η : C(Standard n,Y)) : tubeBase (tubeGraph η)=𝟙 (Standard n) := by
  apply TopCat.ext
  intro t
  change ((TopCat.toSSetObjEquiv _ _ (tubeGraph η)) t).1=t
  simp [tubeGraph,native_read]

private theorem tubeNormal_graph (η : C(Standard n,Y)) : tubeNormal (tubeGraph η)=η := by
  apply ContinuousMap.ext
  intro t
  change ((TopCat.toSSetObjEquiv _ _ (tubeGraph η)) t).2=η t
  simp [tubeGraph,native_read]

private theorem tubePost_graph {B : TopCat.{0}} (s : TubeSimplex Y B n) :
    post (TopPair.Hom.fst (tubeArrow Y (tubeBase s))) (tubeGraph (tubeNormal s))=s := by
  apply (TopCat.toSSetObjEquiv _ _).injective
  rw [post_map]
  apply ContinuousMap.ext
  intro t
  simp only [tubeGraph,native_read,ContinuousMap.comp_apply]
  change (((TopCat.toSSetObjEquiv _ _ s) t).1,((TopCat.toSSetObjEquiv _ _ s) t).2)=_
  rfl

private abbrev TubeLabel (Y : Type) [NormedAddCommGroup Y] (n : ℕ) :=
  {η : C(Standard n,Y) // ¬ ∀ t, η t ≠ 0}

private def tubeAtom {B : TopCat.{0}} (s : TubeSimplex Y B n) : (tubeDegree Y n).obj B :=
  proj (NormalTube Y B) n (atom s)

private theorem tubeAtom_map {B D : TopCat.{0}} (f : B ⟶ D) (s : TubeSimplex Y B n) :
    (tubeDegree Y n).map f (tubeAtom s)=tubeAtom (post (TopPair.Hom.fst (tubeArrow Y f)) s) := by
  have e := congrArg (fun L : (complex (NormalTube Y B).fst).X n ⟶ (relative (NormalTube Y D)).X n => L (atom s))
    (proj_map (tubeArrow Y f) n)
  change _=proj (NormalTube Y D) n (push (TopPair.Hom.fst (tubeArrow Y f)) n (atom s)) at e
  simpa only [tubeAtom,push_atom] using e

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
  simpa [L,atom] using eq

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
  simpa only [tubeAtom,push_atom,postw] using e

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
    simp [modelVal,i.property]
  detect := by
    intro G H K agreed
    ext B : 1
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
        rw [push_atom,eval,eval,simplexArrow_post,G.map_comp]
        rfl }
    refine ⟨H,?_⟩
    rintro ⟨⟩
    change ℓ (Standard n) (atom (modelSimplex n))=v ()
    have modelId : simplexArrow (modelSimplex n)=𝟙 (Standard n) := by
      apply TopCat.ext
      intro x
      change (TopCat.toSSetObjEquiv (Standard n) _ (modelSimplex n)) x=x
      simp [modelSimplex]
    rw [eval,modelId,G.map_id]
    rfl
  detect := by
    intro G H K h
    ext D : 1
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
    rw [move H,move K,h ()]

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

private def pairDegree (A B : Degree) : Degree where
  obj D := ModuleCat.of ℤ (A.obj D × B.obj D)
  map f := ModuleCat.ofHom ((A.map f).hom.prodMap (B.map f).hom)
  map_id D := by
    apply ModuleCat.hom_ext
    ext z
    simp
  map_comp f g := by
    apply ModuleCat.hom_ext
    ext z
    simp

private def inLeft (A B : Degree) : A ⟶ pairDegree A B where
  app _ := ModuleCat.ofHom (LinearMap.inl ℤ _ _)
  naturality _ _ f := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext (fun z => Prod.ext rfl (map_zero _).symm)

private def inRight (A B : Degree) : B ⟶ pairDegree A B where
  app _ := ModuleCat.ofHom (LinearMap.inr ℤ _ _)
  naturality _ _ f := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext (fun z => Prod.ext (map_zero _).symm rfl)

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
    ext D : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    have hl := congrArg (fun f : A ⟶ G => f.app D z.1) left
    have hr := congrArg (fun f : B ⟶ G => f.app D z.2) right
    change H.app D (z.1,0)=K.app D (z.1,0) at hl
    change H.app D (0,z.2)=K.app D (0,z.2) at hr
    have split : z=(z.1,0)+(0,z.2) := by ext <;> simp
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
  let π := relativeMap (NormalProductPatches.projection D (deletedNormal Y))
  let scale := (LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight (representative h).val
  refine on_integral_atoms ((π.f c).hom.comp (lift Y c 0 (firstCycle Y c h).val D))
    (scale.comp (augment D)) ?_ q
  intro σ
  change (π.f c) (lift Y c 0 _ _ (atom σ))=augment D (atom σ) • (representative h).val
  rw [augment_atom,one_smul]
  exact project_first Y c h D σ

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
  let π := NormalProductPatches.projection D (deletedNormal Y)
  let h := (normalRead Y pos a).symm 1
  have eq : send π c (ordinaryZeroCycle Y c pos a D q)=augment D q • representative h := by
    apply Subtype.ext
    exact projection_chains Y c D h q
  change normalRead Y pos a ((LocalRelativeHomology.integral c).map π (classOf _ c _))=_
  rw [← classOf_send,eq,signed_read,map_zsmul]
  simp only [h,AddEquiv.apply_symm_apply,zsmul_eq_mul,mul_one]

private theorem model_zero_representative (m : ℕ) (y : Cycle (NormalTube Y (Standard m)) c) :
    ∃ q : SingularChain (Standard m) 0, ∃ w : (relative (NormalTube Y (Standard m))).X (c+1),
      (relative (NormalTube Y (Standard m))).d (c+1) c w=y.val-ordinaryProduct Y c pos a (Standard m) 0 q := by
  let D := Standard m
  let e := standardProjectionIso Y m c
  let z := normalRead Y pos a (e.hom (classOf _ c y))
  let v : Simplex D 0 := native (ContinuousMap.const _ (StdSimplex.single 0))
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
  apply reduced_fill (StdSimplex.single 0) (standardContraction m) q
  have hz := (classOf_eq_zero _ c (ordinaryZeroCycle Y c pos a (Standard m) q)).mpr bound
  rw [← ordinary_zero_read Y c pos a (Standard m) q,hz,map_zero,map_zero]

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
    IsZero.of_iso (LocalRelativeHomology.isZero_of_contraction D (StdSimplex.single 0) (standardContraction m) IntObject k)
      ((homologyFunctor IntMod _ (k+1)).mapIso (chainIso D))
  have exactAt := (K.exactAt_iff_isZero_homology _).mpr vanish
  have exactCut := (K.exactAt_iff' (k+2) (k+1) k (ChainComplex.prev ℕ (k+1)) (ChainComplex.next_nat_succ k)).mp exactAt
  have hq : (K.sc' (k+2) (k+1) k).g q=0 := by
    change (complex D).d (k+1) k q=0
    simpa only [complex_d] using closed
  obtain ⟨v,hv⟩ := (K.sc' (k+2) (k+1) k).moduleCat_exact_iff.mp exactCut q hq
  refine ⟨v,?_⟩
  change (complex D).d (k+2) (k+1) v=q at hv
  simpa only [complex_d] using hv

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
      simpa only [Nat.add_sub_cancel,complex_d] using closed
  obtain ⟨v,hv⟩ := source
  refine ⟨v,hv,?_⟩
  let z := y-ordinaryProduct Y c pos a (Standard m) (k+1) v
  have hz : (relative (NormalTube Y (Standard m))).d (c+k+1) (c+k) z=0 := by
    change (relative (NormalTube Y (Standard m))).d (c+k+1) (c+k)
      (y-lift Y c (k+1) _ (Standard m) v)=0
    rw [map_sub,boundary,product_chain_boundary,hv,sub_self]
  let cycle : Cycle (NormalTube Y (Standard m)) (c+k+1) := ⟨z,by
    change (relative (NormalTube Y (Standard m))).d (c+k+1) (c+k+1-1) z=0
    simpa only [Nat.add_sub_cancel] using hz⟩
  exact model_off_filling Y c pos a m (c+k+1) (by omega) cycle

def zeroOutput (q : ChainGroup (deck T i) 0) : Cycle (NormalTube Y (Patch T i)) c :=
  ⟨(product T Y i c pos a).value 0 q,(product T Y i c pos a).zero_cycle q⟩

theorem projection_read (q : ChainGroup (deck T i) 0) :
    normalRead Y pos a ((LocalRelativeHomology.integral c).map
      (NormalProductPatches.projection (Patch T i) (deletedNormal Y))
      (classOf _ c (zeroOutput T i Y c pos a q)))=augment (Patch T i) (read T i 0 q) := by
  exact ordinary_zero_read Y c pos a (Patch T i) (read T i 0 q)

variable (b : Patch T i) (H : TopCat.Homotopy (TopCat.ofHom (ContinuousMap.const (Patch T i) b)) (𝟙 (Patch T i)))

private def patchIso (k : ℕ) : Group (NormalTube Y (Patch T i)) k ≅ Group (LocalRelativeHomology.normalPair Y) k :=
  NormalProductPatches.tubeIso (Patch T i) (deletedNormal Y) b H IntObject k

theorem zero_isIso :
    IsIso (induced (product T Y i c pos a) 0) := by
  let A := product T Y i c pos a
  let P := NormalTube Y (Patch T i)
  let τ := deck T i
  let e := patchIso T i Y b H c
  let coordinate := normalRead Y pos a
  have inj : Injective (fun h : Group P c => coordinate (e.hom h)) :=
    coordinate.injective.comp ((ModuleCat.mono_iff_injective e.hom).mp inferInstance)
  have eval (q : ChainGroup τ 0) : coordinate (e.hom (classOf P c (zeroOutput T i Y c pos a q)))=
      augment (Patch T i) (read T i 0 q) := projection_read T i Y c pos a q
  have representatives (y : (Cut P c).g.hom.ker) : ∃ x : (SourceCut τ 0).g.hom.ker,
      ∃ w : (relative P).X (c+1),(relative P).d (c+1) c w=y.val-A.value 0 x.val := by
    let m := coordinate (e.hom (classOf P c y))
    let vertex : Simplex (Patch T i) 0 := native (ContinuousMap.const _ b)
    let q : ChainGroup τ 0 := put T i 0 (m • atom vertex)
    let x : (SourceCut τ 0).g.hom.ker := ⟨q,by
      change (SignedChainComplex.complex τ).d 0 0 q=0
      rw [(SignedChainComplex.complex τ).shape 0 0 (by decide)]
      rfl⟩
    refine ⟨x,(classOf_eq P c y (zeroOutput T i Y c pos a q)).mp (inj ?_)⟩
    rw [eval]
    change m=augment (Patch T i) (read T i 0 (put T i 0 (m • atom vertex)))
    rw [read_put,map_smul,augment_atom]
    simp
  have fillings (x : (SourceCut τ 0).g.hom.ker)
      (bound : ∃ w : (relative P).X (c+1),(relative P).d (c+1) c w=A.value 0 x.val) :
      ∃ v : ChainGroup τ 1,SignedSingular.boundary τ 0 v=x.val := by
    have zero := (classOf_eq_zero P c (zeroOutput T i Y c pos a x.val)).mpr bound
    have ha : augment (Patch T i) (read T i 0 x.val)=0 := by
      rw [← eval,zero,map_zero,map_zero]
    obtain ⟨v,hv⟩ := reduced_fill b H _ ha
    refine ⟨put T i 1 v,(chartEquiv T i 0).injective ?_⟩
    change read T i 0 (SignedSingular.boundary τ 0 (put T i 1 v))=read T i 0 x.val
    rw [← read_boundary,read_put,hv]
  letI : IsIso (ShortComplex.homologyMap (arrow A 0)) := isIso_of_representatives_and_fillings _
    representatives (fun x hx => by
      obtain ⟨v,hv⟩ := fillings x hx
      refine ⟨v,?_⟩
      change (SignedChainComplex.complex τ).d 1 0 v=x.val
      simpa only [SignedChainComplex.complex_d] using hv)
  change IsIso ((ShortComplex.homologyMapIso (chainAt _ 0)).hom ≫
    ShortComplex.homologyMap (arrow A 0) ≫ (readIso P c).hom)
  infer_instance

/-- On every actual chart admitting a contraction, the induced map
of the signed chain product is an isomorphism in each degree. -/
theorem product_isIso (k : ℕ) : IsIso (induced (product T Y i c pos a) k) := by
  cases k with
  | zero => exact zero_isIso T i Y c pos a b H
  | succ j =>
    have source : IsZero ((SignedChainComplex.complex (deck T i)).homology (j+1)) :=
      IsZero.of_iso (LocalRelativeHomology.isZero_of_contraction (Patch T i) b H IntObject j)
        ((homologyFunctor IntMod _ (j+1)).mapIso (signedChartIso T i ≪≫ chainIso (Patch T i)))
    have dim : Module.finrank ℝ Y=c := by simpa using Module.finrank_eq_card_basis a
    have target : IsZero (Group (NormalTube Y (Patch T i)) (c+(j+1))) :=
      IsZero.of_iso (NormalHomologyDegrees.original_off Y c pos dim _ (by omega))
        (patchIso T i Y b H _)
    exact ⟨⟨0,source.eq_of_src _ _,target.eq_of_src _ _⟩⟩

end Chart

end CriticalEmbedding.Coefficients.NormalProductHomology

