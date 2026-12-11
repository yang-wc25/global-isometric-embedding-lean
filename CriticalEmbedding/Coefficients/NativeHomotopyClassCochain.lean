import CriticalEmbedding.Coefficients.NativeSimplexBoundaryObstruction
import CriticalEmbedding.Coefficients.DeletionStraighteningPrism

/-! # A homotopy-group-valued cochain on genuine singular chains

After one coherent normalization of the lower-dimensional faces, each
ordered singular simplex gives a based absolute homotopy class. The
ordered boundary relation makes their integer-linear extension a
cocycle. The ordinary singular prism then gives invariance under an
arbitrary homotopy of the map carrying a cycle. In particular the
choices of centers and connector paths in the common ridge construction
can be compared in one fixed path fiber. -/

noncomputable section
open Set Function CategoryTheory Convexity
open scoped Classical BigOperators Simplicial Topology

namespace CriticalEmbedding.Coefficients.ColorCarrier.RelativeDisks.OrderedFaces

open SingularCone SingularSubdivision SingularSubdivision.Realization SingularChainComparison
  SupportedSingular SignedSingular EquivariantSingularHomotopy

variable {X Y : TopCat.{0}} {b : Y}

def endpointMap {k : ℕ} (U : Assignment Y (k+1)) (f : C(Dom (k+1),Y)) : C(Dom (k+1),Y) :=
  ⟨fun p => U f (1,p),(U f).continuous.comp (continuous_const.prodMk continuous_id)⟩

def Normalizes {k : ℕ} (U : Assignment Y (k+1)) (b : Y) :=
  ∀ (f : C(Dom (k+1),Y)) (p : Dom (k+1)),(∃ i : Fin (k+1),p.weights i=0) → endpointMap U f p=b

def normalizedClass {k : ℕ} (U : Assignment Y (k+1)) (h : Normalizes U b) (f : C(Dom (k+1),Y)) :
    HomotopyGroup (Fin k) Y b := cellClass (endpointMap U f) (h f)

def classCochain (k : ℕ) [Nontrivial (Fin k)] (U : Assignment Y (k+1)) (h : Normalizes U b) :
    SingularChain Y k →ₗ[ℤ] Additive (HomotopyGroup (Fin k) Y b) :=
  Finsupp.linearCombination ℤ (fun σ => Additive.ofMul (normalizedClass U h (TopCat.toSSetObjEquiv Y _ σ)))

@[simp] theorem classCochain_atom {k : ℕ} [Nontrivial (Fin k)] (U : Assignment Y (k+1)) (h : Normalizes U b)
    (f : C(Dom (k+1),Y)) : classCochain k U h (atom (native f))=Additive.ofMul (normalizedClass U h f) := by
  simp [classCochain,atom,native_read]

theorem additive_sign {G : Type*} [CommGroup G] (k : ℕ) (a : G) :
    Additive.ofMul (oriented k a)=((-1:ℤ)^k) • Additive.ofMul a := by
  have pow2 (l : ℕ) : (-1:ℤ)^(2*l)=1 := by rw [pow_mul]; norm_num
  by_cases yes : k%2=0
  · have eq : k=2*(k/2) := by omega
    rw [oriented,if_pos yes,show (-1:ℤ)^k=1 from (congrArg (fun l : ℕ => (-1:ℤ)^l) eq).trans (pow2 _),one_smul]
  · have eq : k=2*(k/2)+1 := by omega
    have exp : (-1:ℤ)^k=(-1) := by rw [eq,pow_succ,pow2,one_mul]
    simp only [oriented,if_neg yes,exp,neg_one_zsmul] <;> rfl

theorem additive_prod {ι G : Type*} [CommGroup G] (v : ι → G) (s : Finset ι) :
    Additive.ofMul (∏ i ∈ s,v i)=∑ i ∈ s,Additive.ofMul (v i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,← ih]
    rfl

theorem classCochain_boundary (n : ℕ) (P : AdjacentTracks ({b} : Set Y) (n+2))
    (based : Normalizes P.upper b) (c : SingularChain Y (n+3)) :
    classCochain (n+2) P.upper based (differential Y (n+2) c)=0 := by
  let C := classCochain (n+2) P.upper based
  obtain ⟨T,low,_⟩ := extend_free P
  refine on_atoms (C.comp (differential Y (n+2))) 0 ?_ c
  intro σ
  let f := TopCat.toSSetObjEquiv Y _ σ
  let F := endpointMap T.upper f
  have face (i : Fin (n+4)) (z : Dom (n+3)) : F (faceMap i z)=endpointMap P.upper (f.comp (faceMap i)) z := by
    change T.upper f (1,faceMap i z)=_
    rw [T.faces,low]; rfl
  have hF : SimplexRidges F b := by
    intro p i j ij hi hj
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq (Ne.symm ij)
    let v := omitZero i p hi
    have hv : v.weights l=0 := (omitZero_apply _ _ _ _).trans hj
    exact (congrArg F (faceMap_omit i p hi)).symm.trans ((face i v).trans (based _ v ⟨l,hv⟩))
  have eqClass (i : Fin (n+4)) : simplexFaceClass F hF i=
      normalizedClass P.upper based (TopCat.toSSetObjEquiv Y _ ((TopCat.toSSet.obj Y).δ i σ)) := by
    have eqRead : f.comp (faceMap i)=TopCat.toSSetObjEquiv Y _ ((TopCat.toSSet.obj Y).δ i σ) :=
      ContinuousMap.ext (fun z => (singular_coface Y σ i z).symm)
    rw [←eqRead]
    apply congrArg (fun p : GenLoop (Fin (n+2)) Y b => (⟦p⟧ : HomotopyGroup (Fin (n+2)) Y b))
    apply GenLoop.ext
    exact fun u => face i _
  have signed := congrArg Additive.ofMul (signed_simplex_boundary n F hF)
  rw [additive_prod] at signed
  have unitEq : Additive.ofMul (1 : HomotopyGroup (Fin (n+2)) Y b) = 0 := rfl
  simp only [additive_sign,eqClass,unitEq] at signed
  change C (differential Y (n+2) (atom σ))=0
  rw [differential_atom,map_sum]
  simpa only [map_smul,C,classCochain,atom,Finsupp.linearCombination_single,one_smul] using signed

theorem cochain_homotopic_cycle (n : ℕ) (P : AdjacentTracks ({b} : Set Y) (n+2))
    (based : Normalizes P.upper b) (f g : C(X,Y)) (hom : f.Homotopic g)
    (c : SingularChain X (n+2)) (closed : differential X (n+1) c=0) :
    classCochain (n+2) P.upper based (push (TopCat.ofHom f) (n+2) c)=
      classCochain (n+2) P.upper based (push (TopCat.ofHom g) (n+2) c) := by
  obtain ⟨H⟩ := hom
  let T : TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g) := H
  let W := integralHomotopy T
  have square := W.comm (n+2)
  rw [_root_.Homotopy.dNext_succ_chainComplex,_root_.Homotopy.prevD_chainComplex,complex_d,complex_d] at square
  have eq := congrArg (fun B : (SingularChainComparison.complex X).X (n+2) ⟶
    (SingularChainComparison.complex Y).X (n+2) => B c) square
  let L : SingularChain X (n+1) →ₗ[ℤ] SingularChain Y (n+2) :=
    (W.hom (n+1) (n+2)).hom
  let R : SingularChain X (n+2) →ₗ[ℤ] SingularChain Y (n+3) :=
    (W.hom (n+2) (n+3)).hom
  change push (TopCat.ofHom f) (n+2) c=L (differential X (n+1) c)+
    differential Y (n+2) (R c)+push (TopCat.ofHom g) (n+2) c at eq
  rw [closed,map_zero,zero_add] at eq
  rw [eq,map_add]
  exact (congrArg (fun x => x + classCochain (n+2) P.upper based (push (TopCat.ofHom g) (n+2) c))
    (classCochain_boundary (Y := Y) n P based (R c))).trans (zero_add _)

/-- The concrete oriented sphere cycle, with every simplex mapped
to its original facet as a point of the full simplex boundary. -/
def sphereChain (k : ℕ) : SingularChain (TopCat.of (Rim (k+2))) k :=
  ∑ i : Fin (k+2),((-1:ℤ)^i.val) • atom (native (rimFace i))

theorem post_native (f : X ⟶ Y) {k : ℕ} (g : C(Dom (k+1),X)) :
    post f (native g)=native (f.hom.comp g) := by
  apply (TopCat.toSSetObjEquiv Y _).injective
  simp only [SignedSingular.post_map,SingularCone.native_read]

theorem rimChain_push (k : ℕ) :
    let D := TopCat.of (Dom (k+2))
    let S : Set D := {v | ∃ i,v.weights i=0}
    push (embed S) k (sphereChain k)=differential D k (atom (native (ContinuousMap.id D))) := by
  intro D S
  rw [sphereChain,map_sum,differential_atom]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,push_atom,OrderedFaces.post_native]
  apply congrArg (fun a : Simplex D k => ((-1:ℤ)^i.val) • atom a)
  apply (TopCat.toSSetObjEquiv D _).injective
  apply ContinuousMap.ext
  intro v
  rw [native_read,singular_coface,native_read]
  rfl

theorem sphereChain_cycle (k : ℕ) :
    differential (TopCat.of (Rim (k+3))) k (sphereChain (k+1))=0 := by
  let D := TopCat.of (Dom (k+3))
  let S : Set D := {u | ∃ i,u.weights i=0}
  let d := differential (TopCat.of S) k (sphereChain (k+1))
  have zero : push (embed S) k d=0 := by
    rw [show push (embed S) k d=differential D k (push (embed S) (k+1) (sphereChain (k+1))) from
      push_differential _ _,rimChain_push,differential_squared]
  change d = 0
  rw [← retract_push S d,zero,map_zero]

def sphereObstruction (n : ℕ) (P : AdjacentTracks ({b} : Set Y) (n+2)) (based : Normalizes P.upper b)
    (f : C(Rim (n+4),Y)) : Additive (HomotopyGroup (Fin (n+2)) Y b) :=
  classCochain (n+2) P.upper based (push (TopCat.ofHom f) (n+2) (sphereChain (n+2)))

theorem sphereObstruction_homotopic (n : ℕ) (P : AdjacentTracks ({b} : Set Y) (n+2)) (based : Normalizes P.upper b)
    {f g : C(Rim (n+4),Y)} (hom : f.Homotopic g) :
    sphereObstruction n P based f=sphereObstruction n P based g :=
  cochain_homotopic_cycle (X := TopCat.of (Rim (n+4))) (Y := Y) (b := b) n P based f g hom
    (sphereChain (n+2)) (sphereChain_cycle (n+1))

theorem sphereObstruction_formula (n : ℕ) (P : AdjacentTracks ({b} : Set Y) (n+2)) (based : Normalizes P.upper b)
    (f : C(Rim (n+4),Y)) :
    sphereObstruction n P based f=
      ∑ i : Fin (n+4),((-1:ℤ)^i.val) • Additive.ofMul (normalizedClass P.upper based (f.comp (rimFace i))) := by
  simp only [sphereObstruction,sphereChain,map_sum,map_smul,push_atom,OrderedFaces.post_native,classCochain_atom]
  rfl

#print axioms additive_sign
#print axioms additive_prod
#print axioms cochain_homotopic_cycle
#print axioms classCochain_boundary
#print axioms sphereChain_cycle
#print axioms sphereObstruction_homotopic
#print axioms sphereObstruction_formula

end CriticalEmbedding.Coefficients.ColorCarrier.RelativeDisks.OrderedFaces
