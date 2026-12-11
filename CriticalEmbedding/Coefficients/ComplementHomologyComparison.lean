import CriticalEmbedding.Coefficients.IntegralHomologyComparison
import CriticalEmbedding.Coefficients.NativeReducedAmbientChains
import CriticalEmbedding.Coefficients.LocalRelativeHomology

/-!
# From the original relative comparison to the good-space pair

The connecting maps of the actual singular pairs identify the positive
homology maps of the two complements when their adjacent ambient groups
vanish. Degree zero is handled by actual integral augmentation and disk
fillings. The resulting isomorphisms make the relative homology of the
original inclusion vanish. The remaining Thom comparison is an explicit
input to this step; no homotopy conclusion is inferred from a boundary.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.ComplementHomologyComparison

open CategoryTheory CategoryTheory.Limits HomologicalComplex Function
open SingularSubdivision.Realization SingularChainComparison IntegralHomologyComparison
open LocalRelativeHomology ColorCarrier ColorCarrier.SingularCone SignedSingular
open scoped Classical Simplicial

variable {X Y : TopCat.{0}} {P Q : TopPair.{0}}

/-- Augmentation commutes with the original continuous map on chains. -/
theorem augment_push (f : X ⟶ Y) (c : SingularChain X 0) :
    augment Y (push f 0 c)=augment X c := by
  refine on_atoms ((augment Y).comp (push f 0)) (augment X) ?_ c
  intro σ
  change augment Y (push f 0 (atom σ))=augment X (atom σ)
  rw [push_atom,augment_atom,augment_atom]

def zeroCycle (X : TopCat.{0}) (c : SingularChain X 0) :
    ((complex X).sc' 1 0 0).g.hom.ker :=
  ⟨c,by
    change (complex X).d 0 0 c=0
    rw [(complex X).shape 0 0 (by decide)]
    rfl⟩

/-- Every map between spaces with the actual one-disk extension property
induces an isomorphism on integral degree-zero homology. The proof keeps
the original map and uses no choice of connected components. -/
theorem zero_complex_map_isIso (f : X ⟶ Y)
    (small : DiskExtensions 1 X) (large : DiskExtensions 1 Y) :
    IsIso (homologyMap (mapComplex f) 0) := by
  obtain ⟨o⟩ := nonempty_of_extensions small
  have fillX := (fill_reduced_chains small (by decide)).1
  have fillY := (fill_reduced_chains large (by decide)).1
  apply chain_isIso (mapComplex f) 0
  apply isIso_of_representatives_and_fillings (chainArrow (mapComplex f) 0)
  · intro y
    let y₀ : SingularChain Y 0 := y.val
    let a : SingularChain X 0 := augment Y y₀ • atom (native (ContinuousMap.const _ o))
    have same : augment X a=augment Y y₀ := by
      dsimp only [a]
      rw [map_zsmul,augment_atom]
      simp
    have reduced : augment Y (y₀-push f 0 a)=0 := by
      rw [map_sub,augment_push,same,sub_self]
    obtain ⟨b,hb⟩ := fillY _ reduced
    refine ⟨zeroCycle X a,b,?_⟩
    change (complex Y).d 1 0 b=y₀-push f 0 a
    rwa [complex_d]
  · intro x bound
    let x₀ : SingularChain X 0 := x.val
    obtain ⟨b,hb⟩ := bound
    have chain : differential Y 0 b=push f 0 x₀ := by
      change (complex Y).d 1 0 b=push f 0 x₀ at hb
      rwa [complex_d] at hb
    have aug : augment Y (push f 0 x₀)=0 := by
      change push f 0 x₀∈(augment Y).ker
      rw [← augmentation_exact Y large (by decide)]
      exact ⟨b,chain⟩
    obtain ⟨a,ha⟩ := fillX x₀ ((augment_push f x₀).symm.trans aug)
    refine ⟨a,?_⟩
    change (complex X).d 1 0 a=x₀
    rwa [complex_d]

private theorem transported_map {C : Type*} [Category C] {S T U V : C}
    (e : S ≅ U) (q : T ≅ V) (h : S ⟶ T) (g : U ⟶ V)
    (comm : e.hom ≫ g = h ≫ q.hom) : g = e.inv ≫ h ≫ q.hom := by
  rw [← comm, Iso.inv_hom_id_assoc]

private theorem transported_iso {C : Type*} [Category C] {S T U V : C}
    (e : S ≅ U) (q : T ≅ V) (h : S ⟶ T) (g : U ⟶ V)
    (comm : e.hom ≫ g = h ≫ q.hom) (iso : IsIso h) : IsIso g := by
  letI := iso
  rw [transported_map e q h g comm]
  infer_instance

/-- The preceding computation gives the library homology map itself. -/
theorem zero_native_map_isIso (f : X ⟶ Y)
    (small : DiskExtensions 1 X) (large : DiskExtensions 1 Y) :
    IsIso (SSet.homologyMap (TopCat.toSSet.map f) IntObject 0) := by
  let e := (homologyFunctor IntMod _ 0).mapIso (chainIso X)
  let q := (homologyFunctor IntMod _ 0).mapIso (chainIso Y)
  exact transported_iso e q (homologyMap (mapComplex f) 0)
    (SSet.homologyMap (TopCat.toSSet.map f) IntObject 0)
    (homology_natural f 0).symm (zero_complex_map_isIso f small large)

section Connecting

variable (f : P ⟶ Q) (k : ℕ)
  (pHigh : IsZero ((TopCat.toSSet.obj P.fst).homology IntObject (k+1)))
  (pLow : IsZero ((TopCat.toSSet.obj P.fst).homology IntObject k))
  (qHigh : IsZero ((TopCat.toSSet.obj Q.fst).homology IntObject (k+1)))
  (qLow : IsZero ((TopCat.toSSet.obj Q.fst).homology IntObject k))

/-- The original map on complements is the conjugate of the original
relative map by the actual connecting homomorphisms. -/
theorem subspace_map_eq :
    SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd f)) IntObject k=
      (boundaryIso P IntObject k pHigh pLow).inv ≫
        (integral (k+1)).map f ≫ (boundaryIso Q IntObject k qHigh qLow).hom := by
  let e := boundaryIso P IntObject k pHigh pLow
  let q := boundaryIso Q IntObject k qHigh qLow
  exact transported_map e q ((integral (k+1)).map f)
    (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd f)) IntObject k)
    (boundary_natural f IntObject k)

include pHigh pLow qHigh qLow in
theorem subspace_map_isIso (compare : IsIso ((integral (k+1)).map f)) :
    IsIso (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd f)) IntObject k) := by
  letI := compare
  rw [subspace_map_eq f k pHigh pLow qHigh qLow]
  infer_instance

end Connecting

/-- Exactness of the actual singular-pair sequence turns surjectivity
in degree k and injectivity in the preceding degree into relative
vanishing. This statement also covers degree zero. -/
theorem relative_zero_of_maps (P : TopPair.{0}) (k : ℕ)
    (onto : Epi (SSet.homologyMap (TopCat.toSSet.map P.map) IntObject k))
    (oneToOne : ∀ j,j+1=k → Mono (SSet.homologyMap (TopCat.toSSet.map P.map) IntObject j)) :
    IsZero ((integral k).obj P) := by
  let S := singularPair P
  have exactAt : (S.chainComplex IntObject).ExactAt k :=
    (S.shortExact_chainComplexShortComplex IntObject).exactAt_X₃ k onto
      (fun j hj => oneToOne j hj)
  exact ((S.chainComplex IntObject).exactAt_iff_isZero_homology k).mp exactAt

theorem relative_range_zero (P : TopPair.{0}) (N : ℕ)
    (same : ∀ k,k≤N → IsIso (SSet.homologyMap (TopCat.toSSet.map P.map) IntObject k)) :
    ∀ k,k≤N → IsZero ((integral k).obj P) := by
  intro k hk
  apply relative_zero_of_maps P k
  · letI := same k hk
    infer_instance
  · intro j hj
    have bound : j≤N := by omega
    letI := same j bound
    infer_instance

/-- A comparison of the actual relative ambient/complement pairs through
degree N+1 gives the actual complement homology comparison through N.
Only the positive ambient groups are required to vanish; degree zero
is paid separately by the original disk extension data. -/
theorem complement_range_isIso (f : P ⟶ Q) (N : ℕ)
    (small : DiskExtensions 1 P.snd) (large : DiskExtensions 1 Q.snd)
    (pAmbient : ∀ k,1≤k → k≤N+1 → IsZero ((TopCat.toSSet.obj P.fst).homology IntObject k))
    (qAmbient : ∀ k,1≤k → k≤N+1 → IsZero ((TopCat.toSSet.obj Q.fst).homology IntObject k))
    (compare : ∀ k,2≤k → k≤N+1 → IsIso ((integral k).map f)) :
    ∀ k,k≤N → IsIso (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd f)) IntObject k) := by
  intro k hk
  cases k with
  | zero => exact zero_native_map_isIso (TopPair.Hom.snd f) small large
  | succ j =>
    exact subspace_map_isIso f (j+1)
      (pAmbient (j+2) (by omega) (by omega))
      (pAmbient (j+1) (by omega) (by omega))
      (qAmbient (j+2) (by omega) (by omega))
      (qAmbient (j+1) (by omega) (by omega))
      (compare (j+2) (by omega) (by omega))

/-- This is the actual pair of good spaces, with its given inclusion. -/
def complementPair (f : P ⟶ Q) (embedded : Topology.IsEmbedding (TopPair.Hom.snd f)) : TopPair.{0} :=
  TopPair.of (TopPair.Hom.snd f) embedded

/-- The exact relative vanishing used by the geometric disk induction.
The unresolved Thom comparison remains visible as `compare`. -/
theorem original_relative_vanishing (f : P ⟶ Q)
    (embedded : Topology.IsEmbedding (TopPair.Hom.snd f)) (N : ℕ)
    (small : DiskExtensions 1 P.snd) (large : DiskExtensions 1 Q.snd)
    (pAmbient : ∀ k,1≤k → k≤N+1 → IsZero ((TopCat.toSSet.obj P.fst).homology IntObject k))
    (qAmbient : ∀ k,1≤k → k≤N+1 → IsZero ((TopCat.toSSet.obj Q.fst).homology IntObject k))
    (compare : ∀ k,2≤k → k≤N+1 → IsIso ((integral k).map f)) :
    ∀ k,k≤N → IsZero ((integral k).obj (complementPair f embedded)) :=
  relative_range_zero (complementPair f embedded) N
    (complement_range_isIso f N small large pAmbient qAmbient compare)

#print axioms zero_native_map_isIso
#print axioms subspace_map_eq
#print axioms relative_zero_of_maps
#print axioms original_relative_vanishing

end CriticalEmbedding.Coefficients.ComplementHomologyComparison
