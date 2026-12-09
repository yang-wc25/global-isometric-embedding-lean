import CriticalEmbedding.Coefficients.IntegralOrientationCover
import CriticalEmbedding.Coefficients.MarkedOrientationTransport
import Mathlib.Topology.Instances.Matrix

/-!
# Signs of moving frames in nonconstant vector spaces

A moving vector space is read in a fixed ambient space. To compare two
continuous frame lists at a base point, choose a linear retraction of
the ambient inclusion only at that point. Testing both frame lists
against this fixed retraction gives two continuous square matrices.
Their determinants compute the actual change of frame wherever the
first determinant is nonzero. This also constructs the topological
integral determinant cover for a pair of genuinely varying spaces.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.MovingDeterminantFrames

open Set Function Module Filter IncidenceOrientation IntegralOrientationCover
open scoped Classical Topology BigOperators

variable {X ι : Type*} [TopologicalSpace X] [Fintype ι]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {V : X → Type*} [∀ x,AddCommGroup (V x)] [∀ x,Module ℝ (V x)]

def testMatrix (j : ι → E →L[ℝ] ℝ) (embed : ∀ x,V x →ₗ[ℝ] E) (x : X)
    (b : Basis ι ℝ (V x)) : Matrix ι ι ℝ := fun i k => j i (embed x (b k))

theorem test_mul (j : ι → E →L[ℝ] ℝ) (embed : ∀ x,V x →ₗ[ℝ] E) (x : X)
    (b d : Basis ι ℝ (V x)) :
    testMatrix j embed x b*b.toMatrix d=testMatrix j embed x d := by
  ext i k
  have expr := congrArg (fun u : V x => j i (embed x u)) (b.sum_repr (d k))
  simpa only [Matrix.mul_apply,testMatrix,Basis.toMatrix_apply,map_sum,map_smul,smul_eq_mul,mul_comm] using expr

theorem retraction (embed : ∀ x,V x →ₗ[ℝ] E) (x : X) (inject : Injective (embed x))
    (b : Basis ι ℝ (V x)) : ∃ j : ι → E →L[ℝ] ℝ,testMatrix j embed x b=1 := by
  obtain ⟨P,left⟩ := (embed x).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inject)
  refine ⟨fun i => ((b.coord i).comp P).toContinuousLinearMap,?_⟩
  ext i k
  have inv : P (embed x (b k))=b k := LinearMap.congr_fun left _
  change b.repr (P (embed x (b k))) i=_
  rw [inv,Basis.repr_self]
  simp [Matrix.one_apply,Finsupp.single_apply,eq_comm]

theorem sign_near {f : X → ℝ} {p : X} (co : ContinuousAt f p) (nonzero : f p≠0) :
    ∀ᶠ x in 𝓝 p,sign (f x)=sign (f p) := by
  rcases lt_or_gt_of_ne nonzero with neg|pos
  · have near := co.preimage_mem_nhds (Iio_mem_nhds neg)
    exact Filter.mem_of_superset near fun x hx => by simp [sign,neg,show f x<0 from hx]
  · have near := co.preimage_mem_nhds (Ioi_mem_nhds pos)
    exact Filter.mem_of_superset near fun x hx => by simp [sign,not_lt_of_ge pos.le,not_lt_of_ge (show 0<f x from hx).le,(show 0<f x from hx).le]

theorem test_continuous (j : ι → E →L[ℝ] ℝ) (embed : ∀ x,V x →ₗ[ℝ] E)
    (b : ∀ x,Basis ι ℝ (V x)) {p : X} (continuous_b : ∀ i,ContinuousAt (fun x => embed x (b x i)) p) :
    ContinuousAt (fun x => testMatrix j embed x (b x)) p := by
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro k
  exact (j i).continuous.continuousAt.comp (continuous_b k)

/-- The determinant sign uses the transition on the original fibers.
The ambient retraction need not vary with the point. -/
theorem change_near (embed : ∀ x,V x →ₗ[ℝ] E) (b d : ∀ x,Basis ι ℝ (V x)) (p : X)
    (inject : Injective (embed p))
    (cb : ∀ i,ContinuousAt (fun x => embed x (b x i)) p)
    (cd : ∀ i,ContinuousAt (fun x => embed x (d x i)) p) :
    ∀ᶠ x in 𝓝 p,basisSign (b x) (d x)=basisSign (b p) (d p) := by
  obtain ⟨j,id₀⟩ := retraction embed p inject (b p)
  let M := fun x => testMatrix j embed x (b x)
  let N := fun x => testMatrix j embed x (d x)
  have mul (x) : (M x).det*(b x).det (d x)=(N x).det := by
    rw [Basis.det_apply,← Matrix.det_mul]
    exact congrArg Matrix.det (test_mul j embed x (b x) (d x))
  have det₀ : (M p).det=1 := by simp only [M,id₀,Matrix.det_one]
  have inM : (M p).det≠0 := by rw [det₀]; exact one_ne_zero
  have inN : (N p).det≠0 := by
    rw [← mul p,det₀,one_mul]
    exact ((b p).isUnit_det (d p)).ne_zero
  have mc : ContinuousAt (fun x => (M x).det) p :=
    (show Continuous (Matrix.det : Matrix ι ι ℝ → ℝ) from continuous_id.matrix_det).continuousAt.comp
      (test_continuous j embed b cb)
  have nc : ContinuousAt (fun x => (N x).det) p :=
    (show Continuous (Matrix.det : Matrix ι ι ℝ → ℝ) from continuous_id.matrix_det).continuousAt.comp
      (test_continuous j embed d cd)
  have nz : ∀ᶠ x in 𝓝 p,(M x).det≠0 := mc.preimage_mem_nhds (isOpen_ne.mem_nhds inM)
  filter_upwards [nz,sign_near mc inM,sign_near nc inN] with x hx hm hn
  have eq (u) (hu : (M u).det≠0) :
      sign (M u).det * basisSign (b u) (d u)=sign (N u).det := by
    rw [basisSign,← sign_mul _ _ hu ((b u).isUnit_det (d u)).ne_zero,mul u]
  have one : sign (M p).det=1 := by rw [det₀,sign_one]
  have cur := eq x hx
  have old := eq p inM
  rw [hm,one,one_mul,hn] at cur
  rw [one,one_mul] at old
  exact cur.trans old.symm

/-- The topology uses the determinant of both the tangent and the
equation frame. An overlap function is allowed to reverse the sign.
-/
def relativeAtlas {B S κ J : Type*} [TopologicalSpace B] [Fintype J] [Fintype κ]
    {U D : B → Type*} [∀ b,AddCommGroup (U b)] [∀ b,Module ℝ (U b)]
    [∀ b,AddCommGroup (D b)] [∀ b,Module ℝ (D b)]
    (openSet : S → Set B) (opens : ∀ i,IsOpen (openSet i)) (pick : B → S) (has : ∀ b,b∈openSet (pick b))
    (t : ∀ i : S,∀ b,Basis J ℝ (U b)) (e : ∀ i : S,∀ b,Basis (J⊕κ) ℝ (D b))
    (t_sign : ∀ i j p,p∈openSet i∩openSet j → ∀ᶠ b in 𝓝 p,basisSign (t i b) (t j b)=basisSign (t i p) (t j p))
    (e_sign : ∀ i j p,p∈openSet i∩openSet j → ∀ᶠ b in 𝓝 p,basisSign (e i b) (e j b)=basisSign (e i p) (e j p)) :
    Atlas (ι := S) (fun b => RelativeLattice J κ (U b) (D b)) where
  domain := openSet
  opens := opens
  atPoint := pick
  contains := has
  read := fun i b => evaluate relativeSign (t i b,e i b) relativeSign_self relativeSign_comp
  overlap := by
    intro i j p hp
    obtain ⟨N,subset,op,atP⟩ := mem_nhds_iff.mp ((t_sign i j p hp).and (e_sign i j p hp))
    refine ⟨N,op,atP,?_⟩
    intro b hb _
    have both := subset hb
    apply AddEquiv.ext
    intro z
    change (basisSign (t i b) (t j b)*basisSign (e i b) (e j b))*z=_
    rw [both.1,both.2]
    rfl

#print axioms change_near
#print axioms relativeAtlas

end CriticalEmbedding.Coefficients.MovingDeterminantFrames
