import CriticalEmbedding.Coefficients.SingularPrismNaturality
import CriticalEmbedding.Coefficients.NativeRelativeSimplexStraightening

/-! The prism on choices of individual singular-simplex homotopies.
The chosen tracks need only have identical restrictions on their faces.
The chain identities use the genuine TopCat singular prism in each
standard simplex, including faces that coincide in the target. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
namespace CriticalEmbedding.Coefficients.ColorCarrier.RelativeDisks

open CategoryTheory CategoryTheory.Limits HomologicalComplex Set SingularCone
  EquivariantSingularHomotopy SignedSingular SingularSubdivision SingularSubdivision.Realization
  SingularChainComparison SupportedSingular TwoOpenExcision
open scoped Classical Simplicial Topology BigOperators

private abbrev Δtop (k : ℕ) := TopCat.of (Dom (k+1))
private def identitySimplex (k : ℕ) : Simplex (Δtop k) k := native (.id _)

private theorem simplex_post_id {Y : TopCat.{0}} {k : ℕ} (f : C(Dom (k+1),Y)) :
    post (TopCat.ofHom f) (identitySimplex k)=native f := by
  apply (TopCat.toSSetObjEquiv Y _).injective
  apply ContinuousMap.ext
  intro x
  rw [post_map,native_read]
  change f (TopCat.toSSetObjEquiv (Δtop k) _ (native (.id _)) x)=f x
  rw [native_read]; rfl

private theorem simplex_coface_id (k : ℕ) (i : Fin (k+2)) :
    (TopCat.toSSet.obj (Δtop (k+1))).δ i (identitySimplex (k+1))=
      post (TopCat.ofHom (faceMap i)) (identitySimplex k) := by
  refine Eq.trans ?_ (simplex_post_id (Y := Δtop (k+1)) (k := k) (faceMap i)).symm
  apply (TopCat.toSSetObjEquiv (Δtop (k+1)) _).injective
  apply ContinuousMap.ext
  intro x
  rw [singular_coface,native_read]
  change TopCat.toSSetObjEquiv (Δtop (k+1)) _ (native (.id _)) _=_
  rw [native_read]
  rfl

private def atTime {Y : TopCat.{0}} {k : ℕ} (H : Track (X := Y) (k+1)) (t : unitInterval) :
    C(Dom (k+1),Y) := ⟨fun v => H (t,v),H.continuous.comp (continuous_const.prodMk continuous_id)⟩

private def trackHom {Y : TopCat.{0}} {k : ℕ} (H : Track (X := Y) (k+1)) :
    TopCat.Homotopy (TopCat.ofHom (atTime H 0)) (TopCat.ofHom (atTime H 1)) where
  toContinuousMap := H
  map_zero_left _ := rfl
  map_one_left _ := rfl

/-- Integral prism of one assigned homotopy, evaluated on the affine
identity singular generator, and its linear extension to all chains. -/
def assignedPrism {Y : TopCat.{0}} {k : ℕ} (U : Assignment Y (k+1)) :
    SingularChain Y k →ₗ[ℤ] SingularChain Y (k+1) :=
  Finsupp.linearCombination ℤ fun σ =>
    (integralHomotopy (trackHom (Y := Y) (U (TopCat.toSSetObjEquiv Y _ σ)))).hom k (k+1) (atom (identitySimplex k))

theorem assignedPrism_atom {Y : TopCat.{0}} {k : ℕ} (U : Assignment Y (k+1)) (σ : Simplex Y k) :
    assignedPrism U (atom σ)=
      (integralHomotopy (trackHom (Y := Y) (U (TopCat.toSSetObjEquiv Y _ σ)))).hom k (k+1) (atom (identitySimplex k)) := by
  let F : Simplex Y k → SingularChain Y (k+1) := fun s =>
    (integralHomotopy (trackHom (Y := Y) (U (TopCat.toSSetObjEquiv Y _ s)))).hom k (k+1) (atom (identitySimplex k))
  change Finsupp.linearCombination ℤ F (Finsupp.single σ 1)=F σ
  simp

private theorem initial_push {Y : TopCat.{0}} {k : ℕ} (U : Assignment Y (k+1)) (start : beginAt U)
    (σ : Simplex Y k) :
    push (TopCat.ofHom (atTime (U (TopCat.toSSetObjEquiv Y _ σ)) 0)) k (atom (identitySimplex k))=atom σ := by
  rw [push_atom,simplex_post_id]
  apply congrArg atom
  apply (TopCat.toSSetObjEquiv Y _).injective
  rw [native_read]
  exact ContinuousMap.ext (fun x => start _ x)

private theorem final_push {Y : TopCat.{0}} {k : ℕ} (U : Assignment Y (k+1)) (σ : Simplex Y k) :
    push (TopCat.ofHom (atTime (U (TopCat.toSSetObjEquiv Y _ σ)) 1)) k (atom (identitySimplex k))=
      lastChain U (atom σ) := by
  rw [push_atom,simplex_post_id,lastChain_atom]; rfl

private theorem assigned_face {Y : TopCat.{0}} {k : ℕ} {A : Set Y} (P : AdjacentTracks A (k+1))
    (σ : Simplex Y (k+1)) (i : Fin (k+2)) :
    (integralHomotopy (trackHom (Y := Y) (P.upper (TopCat.toSSetObjEquiv Y _ σ)))).hom k (k+1)
      (atom ((TopCat.toSSet.obj (Δtop (k+1))).δ i (identitySimplex (k+1))))=
      assignedPrism P.lower (atom ((TopCat.toSSet.obj Y).δ i σ)) := by
  let f := TopCat.toSSetObjEquiv Y _ σ
  let sub := TopCat.toSSetObjEquiv Y _ ((TopCat.toSSet.obj Y).δ i σ)
  have reads : sub=f.comp (faceMap i) := ContinuousMap.ext (singular_coface Y σ i)
  have same (t : unitInterval) (x : Dom (k+1)) : P.upper f (t,faceMap i x)=P.lower sub (t,x) := by
    rw [reads,P.faces]
  have natural := integralHomotopy_natural (trackHom (Y := Y) (P.lower sub)) (trackHom (Y := Y) (P.upper f)) (TopCat.ofHom (faceMap i))
    (𝟙 Y) same k (k+1) (atom (identitySimplex k))
  rw [push_atom,← simplex_coface_id] at natural
  rw [assignedPrism_atom]
  exact natural.trans (push_id _)

/-- Chain homotopy formula in positive degree, using the same lower
track for every occurrence of each codimension-one singular face. -/
theorem assignedPrism_succ {Y : TopCat.{0}} {k : ℕ} {A : Set Y} (P : AdjacentTracks A (k+1))
    (a : SingularChain Y (k+1)) :
    a=assignedPrism P.lower (differential Y k a)+
      differential Y (k+1) (assignedPrism P.upper a)+lastChain P.upper a := by
  refine on_atoms LinearMap.id
    (((assignedPrism P.lower).comp (differential Y k)+(differential Y (k+1)).comp (assignedPrism P.upper))+
      lastChain P.upper) ?_ a
  intro σ
  let U := P.upper
  let H := trackHom (Y := Y) (U (TopCat.toSSetObjEquiv Y _ σ))
  let idc := atom (identitySimplex (k+1))
  have hc := (integralHomotopy H).comm (k+1)
  rw [_root_.Homotopy.dNext_succ_chainComplex,_root_.Homotopy.prevD_chainComplex,complex_d,complex_d] at hc
  have h := congrArg (fun h : (SingularChainComparison.complex (Δtop (k+1))).X (k+1) ⟶
    (SingularChainComparison.complex Y).X (k+1) => h idc) hc
  let L : SingularChain (Δtop (k+1)) k →ₗ[ℤ] SingularChain Y (k+1) :=
    ((integralHomotopy H).hom k (k+1)).hom
  change push (TopCat.ofHom (atTime (U (TopCat.toSSetObjEquiv Y _ σ)) 0)) (k+1) idc=
    L (differential (Δtop (k+1)) k idc)+
    differential Y (k+1) ((integralHomotopy H).hom (k+1) (k+2) idc)+
    push (TopCat.ofHom (atTime (U (TopCat.toSSetObjEquiv Y _ σ)) 1)) (k+1) idc at h
  have lower : L (differential (Δtop (k+1)) k idc)=
      assignedPrism P.lower (differential Y k (atom σ)) := by
    simp only [idc,differential_atom,map_sum,map_zsmul]
    exact Finset.sum_congr rfl fun i _ => congrArg (fun c => ((-1:ℤ)^i.val) • c) (assigned_face P σ i)
  rw [lower] at h
  rw [show idc=atom (identitySimplex (k+1)) from rfl,initial_push U P.upper_start,final_push,
    show (integralHomotopy H).hom (k+1) (k+2) (atom (identitySimplex (k+1)))=assignedPrism U (atom σ)
      from (assignedPrism_atom _ _).symm] at h
  change atom σ=assignedPrism P.lower (differential Y k (atom σ))+differential Y (k+1) (assignedPrism U (atom σ))+lastChain U (atom σ)
  exact h

/-- The augmentation-free degree-zero boundary formula. -/
theorem assignedPrism_zero {Y : TopCat.{0}} (U : Assignment Y 1) (start : beginAt U) (a : SingularChain Y 0) :
    a=differential Y 0 (assignedPrism U a)+lastChain U a := by
  refine on_atoms LinearMap.id ((differential Y 0).comp (assignedPrism U)+lastChain U) ?_ a
  intro σ
  let H := trackHom (Y := Y) (U (TopCat.toSSetObjEquiv Y _ σ))
  let idc := atom (identitySimplex 0)
  have hc := (integralHomotopy H).comm 0
  rw [_root_.Homotopy.dNext_zero_chainComplex,_root_.Homotopy.prevD_chainComplex] at hc
  simp only [zero_add,complex_d] at hc
  have h := congrArg (fun h : (SingularChainComparison.complex (Δtop 0)).X 0 ⟶
    (SingularChainComparison.complex Y).X 0 => h idc) hc
  change push (TopCat.ofHom (atTime (U (TopCat.toSSetObjEquiv Y _ σ)) 0)) 0 idc=
    differential Y 0 ((integralHomotopy H).hom 0 1 idc)+
    push (TopCat.ofHom (atTime (U (TopCat.toSSetObjEquiv Y _ σ)) 1)) 0 idc at h
  change atom σ=differential Y 0 (assignedPrism U (atom σ))+lastChain U (atom σ)
  rw [assignedPrism_atom]
  simpa only [idc,initial_push U start,final_push] using h

/-- A fixed track on every simplex of the retained subspace gives
a prism supported in that same subspace. -/
theorem assignedPrism_inside {Y : TopCat.{0}} {k : ℕ} (A : Set Y) (U : Assignment Y (k+1))
    (fixed : fixesIn A U) (a : SingularChain Y k) (ha : a∈inside Y A k) :
    assignedPrism U a∈inside Y A (k+1) := by
  refine SingularSubdivision.SmallChains.map_supported _ _ _ ?_ a ha
  intro σ hσ
  let f := TopCat.toSSetObjEquiv Y _ σ
  have ok (x) : f x∈A := hσ ⟨x,rfl⟩
  let H := U f
  have stays (p : unitInterval × Dom (k+1)) : H p ∈ A := by
    rw [show H p = f p.2 from fixed f ok p.1 p.2]
    exact ok _
  let h : C(unitInterval × Dom (k+1),TopCat.of A) := ⟨fun p => ⟨H p,stays p⟩,H.continuous.subtype_mk stays⟩
  change assignedPrism U (atom σ) ∈ inside Y A (k+1)
  rw [← SupportedSingular.range_push,assignedPrism_atom]
  refine ⟨(integralHomotopy (trackHom h)).hom k (k+1) (atom (identitySimplex k)),?_⟩
  have eqn := integralHomotopy_natural (trackHom h) (trackHom H) (𝟙 (Δtop k)) (SupportedSingular.embed A)
    (fun _ _ => rfl) k (k+1) (atom (identitySimplex k))
  rw [push_id] at eqn
  exact eqn.symm

theorem assignedLast_inside {Y : TopCat.{0}} {k : ℕ} (A : Set Y) (U : Assignment Y (k+1))
    (finish : endsIn A U) (a : SingularChain Y k) : lastChain U a∈inside Y A k := by
  apply lastChain_supported
  intro σ y hy
  obtain ⟨x,rfl⟩ := hy
  rw [lastSimplex,native_read]
  exact finish (TopCat.toSSetObjEquiv Y _ σ) x

/-- Simplices on opposite sheets use the transported base track at the
same time and at the same point of the standard simplex. -/
def tracksCommute {Y : TopCat.{0}} {k : ℕ} (τ : Y ⟶ Y) (U : Assignment Y k) : Prop :=
  ∀ (f : C(Dom k,Y)) t x,U (τ.hom.comp f) (t,x)=τ (U f (t,x))

theorem assignedPrism_deck {Y : TopCat.{0}} {k : ℕ} (τ : Y ⟶ Y) (U : Assignment Y (k+1))
    (eqv : tracksCommute τ U) (a : SingularChain Y k) :
    assignedPrism U (push τ k a)=push τ (k+1) (assignedPrism U a) := by
  refine on_atoms ((assignedPrism U).comp (push τ k)) ((push τ (k+1)).comp (assignedPrism U)) ?_ a
  intro σ
  change assignedPrism U (push τ k (atom σ))=push τ (k+1) (assignedPrism U (atom σ))
  rw [push_atom,assignedPrism_atom,assignedPrism_atom,post_map]
  let f := TopCat.toSSetObjEquiv Y _ σ
  have h := integralHomotopy_natural (trackHom (Y := Y) (U f)) (trackHom (Y := Y) (U (τ.hom.comp f))) (𝟙 (Δtop k)) τ
    (eqv f) k (k+1) (atom (identitySimplex k))
  rwa [push_id] at h

theorem assignedLast_deck {Y : TopCat.{0}} {k : ℕ} (τ : Y ⟶ Y) (U : Assignment Y (k+1))
    (eqv : tracksCommute τ U) (a : SingularChain Y k) :
    lastChain U (push τ k a)=push τ k (lastChain U a) := by
  refine on_atoms ((lastChain U).comp (push τ k)) ((push τ k).comp (lastChain U)) ?_ a
  intro σ
  change lastChain U (push τ k (atom σ))=push τ k (lastChain U (atom σ))
  rw [push_atom,lastChain_atom,lastChain_atom,push_atom]
  apply congrArg atom
  apply (TopCat.toSSetObjEquiv Y _).injective
  apply ContinuousMap.ext
  intro x
  simp only [lastSimplex,native_read,post_map,ContinuousMap.comp_apply]
  exact eqv _ 1 x

#print axioms assignedPrism_succ
#print axioms assignedPrism_inside
#print axioms assignedPrism_deck

end CriticalEmbedding.Coefficients.ColorCarrier.RelativeDisks
