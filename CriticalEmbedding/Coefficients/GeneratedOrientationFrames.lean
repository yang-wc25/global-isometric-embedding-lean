import CriticalEmbedding.Coefficients.MovingDeterminantFrames

/-!
# Local determinant frames from original ambient operators

A constant ambient operator gives a section of the moving space by
restriction. Suppose these sections span each fiber and admit locally
continuous faithful readings in a fixed finite-dimensional space.
Choosing lifts of one basis at each center gives a genuine local frame:
a fixed square minor remains nonzero on an open neighborhood. The
transition signs are consequently locally constant. The probes used to
detect minors can be different at every center.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.GeneratedOrientationFrames

open Set Function Filter Module IncidenceOrientation MovingDeterminantFrames IntegralOrientationCover
open scoped Classical Topology BigOperators

variable {X ι : Type*} [TopologicalSpace X] [Fintype ι]
  {V : X → Type*} [∀ x,AddCommGroup (V x)] [∀ x,Module ℝ (V x)] [∀ x,FiniteDimensional ℝ (V x)]

structure Family (ι S E : Type*) [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : X → Type*) [∀ x,AddCommGroup (V x)] [∀ x,Module ℝ (V x)] where
  sectionAt : ∀ x : X,S → V x
  basisAt : ∀ x,Nonempty (Basis ι ℝ (V x))
  covers : ∀ x,Surjective (sectionAt x)
  probes : ∀ p,∃ probe : ∀ x,V x →ₗ[ℝ] E,Injective (probe p) ∧
    ∀ s,ContinuousAt (fun x => probe x (sectionAt x s)) p

namespace Family

variable {S E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (F : Family ι S E V)

def centerBasis (p : X) : Basis ι ℝ (V p) := (F.basisAt p).some

def ambient (p : X) (i : ι) : S := (F.covers p (F.centerBasis p i)).choose

theorem ambient_at (p : X) (i : ι) : F.sectionAt p (F.ambient p i)=F.centerBasis p i :=
  (F.covers p (F.centerBasis p i)).choose_spec

def sections (p x : X) (i : ι) : V x := F.sectionAt x (F.ambient p i)

theorem independent_near (p : X) : ∀ᶠ x in 𝓝 p,LinearIndependent ℝ (F.sections p x) := by
  obtain ⟨embed,inj,read⟩ := F.probes p
  obtain ⟨j,unit⟩ := retraction embed p inj (F.centerBasis p)
  let M (x : X) : Matrix ι ι ℝ := fun i k => j i (embed x (F.sections p x k))
  have center : M p=1 := by
    convert unit using 1
    funext i k
    simp only [M,sections,ambient_at,testMatrix]
  have mc : ContinuousAt M p := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro k
    exact (j i).continuous.continuousAt.comp (read (F.ambient p k))
  have det : ContinuousAt (fun x => (M x).det) p :=
    (show Continuous (Matrix.det : Matrix ι ι ℝ → ℝ) from continuous_id.matrix_det).continuousAt.comp mc
  have nz : (M p).det≠0 := by simp [center]
  filter_upwards [det.preimage_mem_nhds (isOpen_ne.mem_nhds nz)] with x hx
  let test : V x →ₗ[ℝ] (ι → ℝ) := LinearMap.pi fun i => (j i).toLinearMap.comp (embed x)
  exact LinearIndependent.of_comp test (Matrix.linearIndependent_cols_of_det_ne_zero (show (M x).det≠0 from hx))

def domain (p : X) : Set X := interior {x | LinearIndependent ℝ (F.sections p x)}

theorem at_domain (p : X) : p∈F.domain p := mem_interior_iff_mem_nhds.mpr (F.independent_near p)

def basis (p x : X) : Basis ι ℝ (V x) :=
  if h : LinearIndependent ℝ (F.sections p x) then
    basisOfLinearIndependentOfCardEqFinrank' (F.sections p x) h (Module.finrank_eq_card_basis (F.centerBasis x)).symm
  else F.centerBasis x

theorem basis_on (p x : X) (inside : x∈F.domain p) (i : ι) : F.basis p x i=F.sections p x i := by
  have li : LinearIndependent ℝ (F.sections p x) := interior_subset inside
  simp only [basis,dif_pos li,coe_basisOfLinearIndependentOfCardEqFinrank']

theorem signed_overlap (p q x : X) (inside : x∈F.domain p∩F.domain q) :
    ∀ᶠ u in 𝓝 x,basisSign (F.basis p u) (F.basis q u)=basisSign (F.basis p x) (F.basis q x) := by
  obtain ⟨embed,inj,read⟩ := F.probes x
  have local_read (a : X) (ha : x∈F.domain a) (i : ι) : ContinuousAt (fun u => embed u (F.basis a u i)) x := by
    apply (read (F.ambient a i)).congr_of_eventuallyEq
    filter_upwards [isOpen_interior.mem_nhds ha] with u hu
    exact congrArg (embed u) (F.basis_on a u hu i)
  exact change_near embed (F.basis p) (F.basis q) x inj (local_read p inside.1) (local_read q inside.2)

end Family

export Family (centerBasis ambient ambient_at sections independent_near domain at_domain basis basis_on signed_overlap)

variable {S E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (F : Family ι S E V)

variable {κ S' E' : Type*} [Fintype κ] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {W : X → Type*} [∀ x,AddCommGroup (W x)] [∀ x,Module ℝ (W x)] [∀ x,FiniteDimensional ℝ (W x)]
  (D : Family (ι⊕κ) S' E' W)

/-- Both frame sets are constructed by testing the ambient generators.
The resulting cover is defined on the whole base. -/
def determinantAtlas : Atlas (ι := X) (fun x => RelativeLattice ι κ (V x) (W x)) :=
  relativeAtlas (fun p => F.domain p∩D.domain p) (fun _ => isOpen_interior.inter isOpen_interior) id
    (fun p => ⟨F.at_domain p,D.at_domain p⟩) F.basis D.basis
    (fun i j p hp => F.signed_overlap i j p ⟨hp.1.1,hp.2.1⟩)
    (fun i j p hp => D.signed_overlap i j p ⟨hp.1.2,hp.2.2⟩)

#print axioms independent_near
#print axioms signed_overlap
#print axioms determinantAtlas

end CriticalEmbedding.Coefficients.GeneratedOrientationFrames
