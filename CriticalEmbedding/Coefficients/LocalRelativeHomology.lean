import CriticalEmbedding.Coefficients.NormalDiskLinearization
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Topology.Category.TopCat.EpiMono
import Mathlib.Topology.Category.TopPair
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits

/-!
# Relative singular homology of the transverse normal map

A topological pair gives a monomorphism of singular simplicial sets.
Its relative chain complex is the actual cokernel of the inclusion of
singular chains. Naturality of the connecting morphism follows from the
map of short exact complexes. For a target normal space, positive-degree
absolute homology vanishes by contraction. Thus homotopies on its deleted
part suffice to identify the two induced relative maps; in degree zero
the ambient homotopy and the surjection to relative homology suffice.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.LocalRelativeHomology

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Set Function NormalDisk
open scoped Classical Topology

universe w v u

/-- Apply the singular-set functor to the actual embedding of the
subspace. Its monicity follows from injectivity and preservation of
monomorphisms by the right adjoint. -/
def singularPair (X : TopPair.{w}) : SSetPair.{w} := by
  letI : Mono X.map := (TopCat.mono_iff_injective X.map).mpr X.isEmbedding_map.injective
  exact SSetPair.of (TopCat.toSSet.map X.map)

def singularPairMap {X Y : TopPair.{w}} (f : X ⟶ Y) : singularPair X ⟶ singularPair Y :=
  SSetPair.homMk (TopCat.toSSet.map (TopPair.Hom.snd f)) (TopCat.toSSet.map (TopPair.Hom.fst f)) (by
    change TopCat.toSSet.map _ ≫ TopCat.toSSet.map Y.map=TopCat.toSSet.map X.map ≫ TopCat.toSSet.map _
    rw [← Functor.map_comp,← Functor.map_comp,TopPair.Hom.w])

/-- A functor on pairs, retaining the same square on all singular
simplices. -/
def singularPairs : TopPair.{w} ⥤ SSetPair.{w} where
  obj := singularPair
  map := singularPairMap
  map_id X := by
    apply MorphismProperty.Arrow.Hom.ext
    · exact TopCat.toSSet.map_id X.snd
    · exact TopCat.toSSet.map_id X.fst
  map_comp f g := by
    apply MorphismProperty.Arrow.Hom.ext
    · exact TopCat.toSSet.map_comp (TopPair.Hom.snd f) (TopPair.Hom.snd g)
    · exact TopCat.toSSet.map_comp (TopPair.Hom.fst f) (TopPair.Hom.fst g)

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]

/-- Actual relative singular homology with the given coefficient object. -/
abbrev relative (R : C) (n : ℕ) : TopPair.{w} ⥤ C :=
  singularPairs ⋙ SSetPair.homologyFunctor R n

/-- The map of the three chain complexes for a map of pairs. The
absolute-to-relative square is the naturality of the cokernel map. -/
def chainTripleMap {X Y : SSetPair.{w}} (f : X ⟶ Y) (R : C) :
    X.chainComplexShortComplex R ⟶ Y.chainComplexShortComplex R where
  τ₁ := SSet.chainComplexMap f.hom.left R
  τ₂ := SSet.chainComplexMap f.hom.right R
  τ₃ := SSetPair.chainComplexMap f R
  comm₁₂ := ((SSetPair.chainComplexFunctorLeftToRight C).app R).naturality f
  comm₂₃ := ((SSetPair.chainComplexFunctorπ C).app R).naturality f

/-- Naturality of the actual relative connecting map, obtained from
the short exact sequence before passing to homology. -/
theorem boundary_natural {X Y : TopPair.{w}} (f : X ⟶ Y) (R : C) (n : ℕ) :
    (singularPair X).homologyδ R (n+1) n ≫
        SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd f)) R n =
      (relative R (n+1)).map f ≫ (singularPair Y).homologyδ R (n+1) n :=
  HomologicalComplex.HomologySequence.δ_naturality (chainTripleMap (singularPairMap f) R)
    ((singularPair X).shortExact_chainComplexShortComplex R)
    ((singularPair Y).shortExact_chainComplexShortComplex R) (n+1) n (by simp)

/-- Naturality of the surjection from absolute chains on the ambient
space to relative chains, after taking any homology degree. -/
theorem inclusion_natural {X Y : TopPair.{w}} (f : X ⟶ Y) (R : C) (n : ℕ) :
    SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.fst f)) R n ≫ (singularPair Y).homologyπ R n =
      (singularPair X).homologyπ R n ≫ (relative R n).map f := by
  let T := chainTripleMap (singularPairMap f) R
  change HomologicalComplex.homologyMap T.τ₂ n ≫ HomologicalComplex.homologyMap _ n=
    HomologicalComplex.homologyMap _ n ≫ HomologicalComplex.homologyMap T.τ₃ n
  rw [← HomologicalComplex.homologyMap_comp,← HomologicalComplex.homologyMap_comp,T.comm₂₃]

/-- If the ambient target homology vanishes, the relative boundary is
monic. When both adjacent ambient groups vanish it is an isomorphism. -/
theorem boundary_mono (Y : TopPair.{w}) (R : C) (n : ℕ)
    (vanish : IsZero ((TopCat.toSSet.obj Y.fst).homology R (n+1))) :
    Mono ((singularPair Y).homologyδ R (n+1) n) :=
  ((singularPair Y).shortExact_chainComplexShortComplex R).mono_δ (n+1) n (by simp) vanish

def boundaryIso (Y : TopPair.{w}) (R : C) (n : ℕ)
    (high : IsZero ((TopCat.toSSet.obj Y.fst).homology R (n+1)))
    (low : IsZero ((TopCat.toSSet.obj Y.fst).homology R n)) :
    (relative R (n+1)).obj Y ≅ (TopCat.toSSet.obj Y.snd).homology R n :=
  ((singularPair Y).shortExact_chainComplexShortComplex R).δIso (n+1) n (by simp) high low

/-- In positive degree a homotopy on the subspace induces equal maps
on relative homology whenever the ambient target has zero homology
in that degree. -/
theorem eq_of_subspace_homotopy {X Y : TopPair.{w}} (f g : X ⟶ Y) (R : C) (n : ℕ)
    (h : TopCat.Homotopy (TopPair.Hom.snd f) (TopPair.Hom.snd g))
    (vanish : IsZero ((TopCat.toSSet.obj Y.fst).homology R (n+1))) :
    (relative R (n+1)).map f=(relative R (n+1)).map g := by
  let dX : (relative R (n+1)).obj X ⟶ (TopCat.toSSet.obj X.snd).homology R n :=
    (singularPair X).homologyδ R (n+1) n rfl
  let dY : (relative R (n+1)).obj Y ⟶ (TopCat.toSSet.obj Y.snd).homology R n :=
    (singularPair Y).homologyδ R (n+1) n rfl
  letI : Mono dY := boundary_mono Y R n vanish
  apply (cancel_mono dY).mp
  calc
    (relative R (n+1)).map f ≫ dY =
        dX ≫ SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd f)) R n := (boundary_natural f R n).symm
    _ = dX ≫ SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd g)) R n :=
      congrArg (fun e => dX ≫ e) (h.toSSet.congr_homologyMap R n)
    _ = (relative R (n+1)).map g ≫ dY := boundary_natural g R n

/-- In degree zero the quotient from ambient homology is always epi;
no positive-degree vanishing is needed here. -/
theorem eq_zero_degree_of_ambient_homotopy {X Y : TopPair.{w}} (f g : X ⟶ Y) (R : C)
    (h : TopCat.Homotopy (TopPair.Hom.fst f) (TopPair.Hom.fst g)) :
    (relative R 0).map f=(relative R 0).map g := by
  apply (cancel_epi ((singularPair X).homologyπ R 0)).mp
  rw [← inclusion_natural,← inclusion_natural]
  exact congrArg (fun e => e ≫ (singularPair Y).homologyπ R 0) (h.toSSet.congr_homologyMap R 0)

section Contractible

/-- A contraction through a point kills every positive singular homology
group. This follows from actual singular homotopy invariance and the
alternating chain-complex calculation for a one-point space. -/
theorem isZero_of_contraction (X : TopCat.{w}) (base : X)
    (h : TopCat.Homotopy (TopCat.ofHom (ContinuousMap.const X base)) (𝟙 X)) (R : C) (n : ℕ) :
    IsZero ((TopCat.toSSet.obj X).homology R (n+1)) := by
  let H := (singularHomologyFunctor C (n+1)).obj R
  let point := TopCat.of (PUnit.{w+1})
  let collapse : X ⟶ point := TopCat.ofHom (ContinuousMap.const X PUnit.unit)
  let pick : point ⟶ X := TopCat.ofHom (ContinuousMap.const point base)
  have factor : collapse ≫ pick=TopCat.ofHom (ContinuousMap.const X base) := rfl
  have equal : H.map (collapse ≫ pick)=H.map (𝟙 X) := by
    rw [factor]
    exact h.congr_homologyMap_singularChainComplexFunctor R (n+1)
  have vanish : IsZero (H.obj point) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace C (n+1) R point (Nat.succ_ne_zero n)
  change IsZero (H.obj X)
  rw [IsZero.iff_id_eq_zero,← H.map_id X,← equal,H.map_comp,vanish.eq_of_src (H.map pick) 0,comp_zero]

variable (F : Type w) [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The original vector space contraction in normal coordinates. -/
def vectorContraction : TopCat.Homotopy (TopCat.ofHom (ContinuousMap.const F (0:F))) (𝟙 (TopCat.of F)) where
  toFun p := (p.1:ℝ) • p.2
  continuous_toFun := (continuous_subtype_val.comp continuous_fst).smul continuous_snd
  map_zero_left := fun v => zero_smul ℝ v
  map_one_left := fun v => one_smul ℝ v

theorem isZero_vector_homology (R : C) (n : ℕ) :
    IsZero ((TopCat.toSSet.obj (TopCat.of F)).homology R (n+1)) :=
  isZero_of_contraction (TopCat.of F) 0 (vectorContraction F) R n

end Contractible

section Normal

variable {E F : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def diskPair (E : Type w) [NormedAddCommGroup E] (r : ℝ) : TopPair.{w} :=
  TopPair.ofSubset (X := TopCat.of (Disk E r)) {x | (x:E)≠0}

def normalPair (F : Type w) [NormedAddCommGroup F] : TopPair.{w} :=
  TopPair.ofSubset (X := TopCat.of F) {x | x≠0}

/-- A map into the original normal space that preserves the puncture
gives a map from the actual pair of a disk and its deleted disk. -/
def fromDisk (r : ℝ) (g : C(Disk E r,F)) (nz : ∀ v : Punctured E r,g v.val≠0) :
    diskPair E r ⟶ normalPair F :=
  TopPair.ofHom (TopCat.ofHom g)
    (TopCat.ofHom ⟨fun v : Punctured E r => ⟨g v.val,nz v⟩,
      (g.continuous.comp continuous_subtype_val).subtype_mk _⟩) rfl

def linearMapOfDisk (r : ℝ) (A : E ≃L[ℝ] F) : diskPair E r ⟶ normalPair F :=
  fromDisk r ⟨fun v => A (v:E),A.continuous.comp continuous_subtype_val⟩ (fun v h =>
    v.property (A.injective (h.trans (map_zero A).symm)))

def nonlinearMapOfDisk (r : ℝ) (f : E → F) (A : E ≃L[ℝ] F)
    (cont : ContinuousOn f (Metric.closedBall 0 r))
    (bound : ∀ v∈Metric.closedBall (0:E) r, ‖f v-A v‖≤(inverseMargin A/2)*‖v‖) :
    diskPair E r ⟶ normalPair F :=
  fromDisk r ⟨fun v => f (v:E),cont.domRestrict⟩ (fun v => by
    have hn := rescale_nonzero f A bound 1 v
    change rescale f A (1:ℝ) (v.val:E) ≠ 0 at hn
    rwa [rescale_one] at hn)

/-- The linearization is an actual homotopy in the category of
topological pairs, with the same value in both components. -/
def normalPairHomotopy (r : ℝ) (hr : 0<r) (f : E → F) (A : E ≃L[ℝ] F)
    (zero : f 0=0) (deriv : HasFDerivAt f A.toContinuousLinearMap 0)
    (cont : ContinuousOn f (Metric.closedBall 0 r))
    (bound : ∀ v∈Metric.closedBall (0:E) r, ‖f v-A v‖≤(inverseMargin A/2)*‖v‖) :
    TopPair.Homotopy (linearMapOfDisk r A) (nonlinearMapOfDisk r f A cont bound) where
  fst := diskHomotopy f A r hr zero deriv cont
  snd := puncturedHomotopy f A r hr zero deriv cont bound
  w := by
    apply TopCat.ext
    intro p
    rfl

/-- In every degree, even degree zero, the relative homology class is
carried by the derivative. The proof uses the actual connecting map
in positive degrees and the actual cokernel map in degree zero. -/
theorem linearized_relative_map (r : ℝ) (hr : 0<r) (f : E → F) (A : E ≃L[ℝ] F)
    (zero : f 0=0) (deriv : HasFDerivAt f A.toContinuousLinearMap 0)
    (cont : ContinuousOn f (Metric.closedBall 0 r))
    (bound : ∀ v∈Metric.closedBall (0:E) r, ‖f v-A v‖≤(inverseMargin A/2)*‖v‖)
    (R : C) (n : ℕ) :
    (relative R n).map (linearMapOfDisk r A)=(relative R n).map (nonlinearMapOfDisk r f A cont bound) := by
  let h := normalPairHomotopy r hr f A zero deriv cont bound
  cases n with
  | zero => exact eq_zero_degree_of_ambient_homotopy _ _ R h.fst
  | succ n => exact eq_of_subspace_homotopy _ _ R n h.snd (isZero_vector_homology F R n)

/-- No normal radius or lower bound needs to be supplied at a transverse
smooth zero. The same chosen radius works for every degree and every
coefficient object. -/
theorem local_chart_relative_map (f : E → F) (A : E ≃L[ℝ] F) (U : Set E)
    (openU : IsOpen U) (inU : 0∈U) (smooth : ContinuousOn f U)
    (zero : f 0=0) (deriv : HasFDerivAt f A.toContinuousLinearMap 0) :
    ∃ r : ℝ, ∃ hr : 0<r, ∃ inside : Metric.closedBall 0 r⊆U,
      ∃ bound : ∀ v∈Metric.closedBall (0:E) r, ‖f v-A v‖≤(inverseMargin A/2)*‖v‖,
      ∀ (R : C) (n : ℕ), (relative R n).map (linearMapOfDisk r A)=
        (relative R n).map (nonlinearMapOfDisk r f A (smooth.mono inside) bound) := by
  obtain ⟨r,hr,sub,bound⟩ := exists_normal_radius f A U openU inU zero deriv
  exact ⟨r,hr,sub,bound,linearized_relative_map r hr f A zero deriv (smooth.mono sub) bound⟩

/-- The connecting isomorphism identifies a normal relative group
above degree one with the preceding homology of the puncture. -/
def normal_boundary_iso (R : C) (k : ℕ) :
    (relative R (k+2)).obj (normalPair F) ≅ (TopCat.toSSet.obj (TopCat.of (Deleted F))).homology R (k+1) :=
  boundaryIso (normalPair F) R (k+1) (isZero_vector_homology F R (k+1)) (isZero_vector_homology F R k)

end Normal

/-- Ordinary integral relative singular homology of small topological
pairs. The preceding theorems apply to this specific functor. -/
abbrev integral (n : ℕ) : TopPair.{0} ⥤ ModuleCat.{0} ℤ :=
  relative (ModuleCat.of ℤ ℤ) n

#print axioms boundary_natural
#print axioms normalPairHomotopy
#print axioms linearized_relative_map
#print axioms local_chart_relative_map
#print axioms normal_boundary_iso

end CriticalEmbedding.Coefficients.LocalRelativeHomology
