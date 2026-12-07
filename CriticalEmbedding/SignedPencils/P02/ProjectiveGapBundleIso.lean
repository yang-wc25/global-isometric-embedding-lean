import CriticalEmbedding.SignedPencils.P02.ComplexifiedGap
import CriticalEmbedding.SignedPencils.P02.ProjectiveComplement
import CriticalEmbedding.SignedPencils.P02.ProjectorGrothendieck
import CriticalEmbedding.SignedPencils.P02.TautologicalDecomposition

/-!
# Complex bundles and complementary isomorphism on a positive spectral gap

The two projections on the domain act inside the tautological tensor
bundle. Its ambient Hom space also contains maps supported on the
orthogonal complement of the line. On the target the ambient bundle
itself is trivial. The isomorphism between the large summands is
constructed from the descended pencil and its descended regularized
inverse. The formulas give an additive identity in the Grothendieck
group on the actual gap.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

open Set Module Metric
open FiniteProjectorBundle (Iso)

section ScalarExtension

variable {B H J : Type*} [TopologicalSpace B]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]

/-- Scalar extension of an actual continuous real projection. The image
fibers are subspaces of a single fixed complex coordinate space. -/
def complexImageBundle (P : B → H →L[ℝ] H) (hP : Continuous P)
    (hPP : ∀ b, P b * P b = P b) : FiniteProjectorBundle B where
  space := ComplexCoordinates H
  projection b := complexifyMap (P b).toLinearMap
  continuous_projection := continuous_complexifyMap.comp hP
  idempotent b := by
    change (complexifyMap (P b).toLinearMap).comp (complexifyMap (P b).toLinearMap) = _
    rw [← complexifyMap_comp]
    exact congrArg complexifyMap (congrArg ContinuousLinearMap.toLinearMap (hPP b))

private theorem fixes_image (p : H →L[ℝ] H) (hp : p * p = p)
    {v : H} (hv : v ∈ p.toLinearMap.range) : p v = v := by
  obtain ⟨w, rfl⟩ := hv
  exact DFunLike.congr_fun hp w

/-- Extend the two operators by their source projections. The resulting
complex operators satisfy the four ambient identities defining an
isomorphism of projector bundles. -/
def complexImageIso (P : B → H →L[ℝ] H) (Q : B → J →L[ℝ] J)
    (hP : Continuous P) (hQ : Continuous Q)
    (hPP : ∀ b, P b * P b = P b) (hQQ : ∀ b, Q b * Q b = Q b)
    (F : B → H →L[ℝ] J) (G : B → J →L[ℝ] H) (hF : Continuous F) (hG : Continuous G)
    (hGF : ∀ b x, x ∈ (P b).toLinearMap.range →
      F b x ∈ (Q b).toLinearMap.range ∧ G b (F b x) = x)
    (hFG : ∀ b y, y ∈ (Q b).toLinearMap.range →
      G b y ∈ (P b).toLinearMap.range ∧ F b (G b y) = y) :
    Iso (complexImageBundle P hP hPP) (complexImageBundle Q hQ hQQ) := by
  let f (b : B) := (F b).comp (P b)
  let g (b : B) := (G b).comp (Q b)
  have hgf (b : B) : (g b).comp (f b) = P b := by
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨hy, h⟩ := hGF b (P b x) ⟨x, rfl⟩
    change G b (Q b (F b (P b x))) = P b x
    rw [fixes_image _ (hQQ b) hy]
    exact h
  have hfg (b : B) : (f b).comp (g b) = Q b := by
    apply ContinuousLinearMap.ext
    intro y
    obtain ⟨hx, h⟩ := hFG b (Q b y) ⟨y, rfl⟩
    change F b (P b (G b (Q b y))) = Q b y
    rw [fixes_image _ (hPP b) hx]
    exact h
  have hfp (b : B) : (f b).comp (P b) = f b := by
    apply ContinuousLinearMap.ext
    intro x
    exact congrArg (F b) (DFunLike.congr_fun (hPP b) x)
  have hgq (b : B) : (g b).comp (Q b) = g b := by
    apply ContinuousLinearMap.ext
    intro y
    exact congrArg (G b) (DFunLike.congr_fun (hQQ b) y)
  refine
    { forward := fun b => complexifyMap (f b).toLinearMap
      backward := fun b => complexifyMap (g b).toLinearMap
      continuous_forward := continuous_complexifyMap.comp (hF.clm_comp hP)
      continuous_backward := continuous_complexifyMap.comp (hG.clm_comp hQ)
      left_inv := fun b => ?_
      right_inv := fun b => ?_
      source_support := fun b => ?_
      target_support := fun b => ?_ }
  · exact (complexifyMap_comp (g b).toLinearMap (f b).toLinearMap).symm.trans
      (congrArg complexifyMap (congrArg ContinuousLinearMap.toLinearMap (hgf b)))
  · exact (complexifyMap_comp (f b).toLinearMap (g b).toLinearMap).symm.trans
      (congrArg complexifyMap (congrArg ContinuousLinearMap.toLinearMap (hfg b)))
  · change (complexifyMap (f b).toLinearMap).comp (complexifyMap (P b).toLinearMap) = _
    rw [← complexifyMap_comp]
    exact congrArg complexifyMap (congrArg ContinuousLinearMap.toLinearMap (hfp b))
  · change (complexifyMap (g b).toLinearMap).comp (complexifyMap (Q b).toLinearMap) = _
    rw [← complexifyMap_comp]
    exact congrArg complexifyMap (congrArg ContinuousLinearMap.toLinearMap (hgq b))

end ScalarExtension

section Gap

variable {V E F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- In real coefficients taking the adjoint is linear. It produces the
left spectral family on the same parameter space as the right one. -/
def adjointPencilFamily (A : V →L[ℝ] (E →L[ℝ] F)) : V →L[ℝ] (F →L[ℝ] E) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => pencilAdjoint (A u)
      map_add' := by
        intro u v
        rw [map_add]
        apply ContinuousLinearMap.ext
        intro z
        change ((A u).toLinearMap + (A v).toLinearMap).adjoint z = _
        simp [pencilAdjoint]
      map_smul' := by
        intro t u
        rw [map_smul]
        apply ContinuousLinearMap.ext
        intro z
        change (t • (A u).toLinearMap).adjoint z = _
        simp [pencilAdjoint] }

variable (A : V →L[ℝ] (E →L[ℝ] F)) {n : ℕ}
  (hE : finrank ℝ E = n) (hF : finrank ℝ F = n) (k : Fin n)

include hE hF in
theorem mem_adjointPencil_cut (x : projectiveCut A k) :
    x.val ∈ projectiveCut (adjointPencilFamily A) k := by
  rcases x with ⟨x,hx⟩
  induction x using Quotient.inductionOn with | _ u =>
  change (pencilAdjoint (A u.val)).toLinearMap.singularValues k <
    (pencilAdjoint (A u.val)).toLinearMap.singularValues (k.val - 1)
  rw [pencilAdjoint_singularValues hE hF]
  exact hx

/-- The real small target projection is the right Gram projection of
the adjoint family. The two rank cuts agree for square pencils. -/
def leftGapSmall (x : projectiveCut A k) : F →L[ℝ] F :=
  projectiveSmallProjector (adjointPencilFamily A) k x.val

include hE hF in
theorem continuous_leftGapSmall : Continuous (leftGapSmall A k) := by
  let i (x : projectiveCut A k) : projectiveCut (adjointPencilFamily A) k :=
    ⟨x.val, mem_adjointPencil_cut A hE hF k x⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  exact ((continuousOn_projectiveSmallProjector (adjointPencilFamily A) hF k).domRestrict).comp hi

include hE hF in
theorem leftGapSmall_rank (x : projectiveCut A k) :
    leftGapSmall A k x * leftGapSmall A k x = leftGapSmall A k x ∧
      finrank ℝ (leftGapSmall A k x).toLinearMap.range = n - k.val :=
  projectiveSmallProjector_rank (adjointPencilFamily A) hF k
    ⟨x.val, mem_adjointPencil_cut A hE hF k x⟩

/-- Real domain projections act on the tautological factor as well
as on the right singular subspace. -/
def rightGapSmall (x : projectiveCut A k) : (V →L[ℝ] E) →L[ℝ] (V →L[ℝ] E) :=
  projectiveTensorProjector (projectiveSmallProjector A k x.val) x.val

def rightGapLarge (x : projectiveCut A k) : (V →L[ℝ] E) →L[ℝ] (V →L[ℝ] E) :=
  projectiveTensorProjector (1 - projectiveSmallProjector A k x.val) x.val

def leftGapLarge (x : projectiveCut A k) : F →L[ℝ] F :=
  1 - leftGapSmall A k x

section LargeContinuity

set_option maxHeartbeats 800000

include hE in
theorem continuous_rightGapLarge : Continuous (rightGapLarge A k) := by
  let pair (x : projectiveCut A k) : ProjectiveTestPlane V × (E →L[ℝ] E) :=
    (x.val,(1 : E →L[ℝ] E) - projectiveSmallProjector A k x.val)
  have hp : Continuous (fun x : projectiveCut A k => projectiveSmallProjector A k x.val) :=
    (continuousOn_projectiveSmallProjector A hE k).domRestrict
  have hq : Continuous (fun x : projectiveCut A k => (1 : E →L[ℝ] E) - projectiveSmallProjector A k x.val) :=
    continuous_const.sub hp
  have hpair : Continuous pair := continuous_subtype_val.prodMk hq
  let f (z : ProjectiveTestPlane V × (E →L[ℝ] E)) :=
    projectiveTensorProjector (V := V) (E := E) z.2 z.1
  have hf : Continuous f := continuous_projectiveTensorProjector (V := V) (E := E)
  change Continuous (f ∘ pair)
  exact hf.comp (f := pair) hpair

end LargeContinuity

private theorem one_sub_idem {R : Type*} [Ring R] {p : R} (hp : p * p = p) :
    (1 - p) * (1 - p) = 1 - p := by simp [sub_mul, mul_sub, hp]

include hE in
theorem rightGapLarge_idempotent (x : projectiveCut A k) :
    rightGapLarge A k x * rightGapLarge A k x = rightGapLarge A k x := by
  unfold rightGapLarge
  rw [← projectiveTensorProjector_mul,
    one_sub_idem (projectiveSmallProjector_rank A hE k x).1]

include hE hF in
theorem leftGapLarge_idempotent (x : projectiveCut A k) :
    leftGapLarge A k x * leftGapLarge A k x = leftGapLarge A k x :=
  one_sub_idem (leftGapSmall_rank A hE hF k x).1

/-- The right and left small bundles after scalar extension; their
large companions below are constructed from the two complementary
spectral projections. -/
def rightSmallBundle : FiniteProjectorBundle (projectiveCut A k) :=
  complexImageBundle (rightGapSmall A k) (projectiveTensorSmall hE k A).1
    (fun x => ((projectiveTensorSmall hE k A).2 x).1)

def leftSmallBundle : FiniteProjectorBundle (projectiveCut A k) :=
  complexImageBundle (leftGapSmall A k) (continuous_leftGapSmall A hE hF k)
    (fun x => (leftGapSmall_rank A hE hF k x).1)

def rightLargeBundle : FiniteProjectorBundle (projectiveCut A k) :=
  complexImageBundle (rightGapLarge A k) (continuous_rightGapLarge A hE k)
    (rightGapLarge_idempotent A hE k)

def leftLargeBundle : FiniteProjectorBundle (projectiveCut A k) :=
  complexImageBundle (leftGapLarge A k) (continuous_const.sub (continuous_leftGapSmall A hE hF k))
    (leftGapLarge_idempotent A hE hF k)

theorem rightSmallBundle_rank (x : projectiveCut A k) :
    finrank ℂ ((rightSmallBundle A hE k).projection x).range = n - k.val :=
  (complexifyMap_rank _).trans (((projectiveTensorSmall hE k A).2 x).2)

theorem leftSmallBundle_rank (x : projectiveCut A k) :
    finrank ℂ ((leftSmallBundle A hE hF k).projection x).range = n - k.val :=
  (complexifyMap_rank _).trans (leftGapSmall_rank A hE hF k x).2

include hE hF in
private theorem gapInverseOnImages (x : projectiveCut A k) :
    (∀ v ∈ (rightGapLarge A k x).toLinearMap.range,
      projectivePencilMap A x.val v ∈ (leftGapLarge A k x).toLinearMap.range ∧
        projectiveComplementInverse k A x.val (projectivePencilMap A x.val v) = v) ∧
    ∀ w ∈ (leftGapLarge A k x).toLinearMap.range,
      projectiveComplementInverse k A x.val w ∈ (rightGapLarge A k x).toLinearMap.range ∧
        projectivePencilMap A x.val (projectiveComplementInverse k A x.val w) = w := by
  rcases x with ⟨x, hx⟩
  induction x using Quotient.inductionOn with | _ u =>
  let T := A u.val
  let Q := gramSmallProjector k (pencilAdjoint T)
  have hg : T.toLinearMap.singularValues k < T.toLinearMap.singularValues (k.val - 1) := hx
  have hg' : (pencilAdjoint T).toLinearMap.singularValues k <
      (pencilAdjoint T).toLinearMap.singularValues (k.val - 1) := by
    rwa [pencilAdjoint_singularValues hE hF]
  have hQQ : IsIdempotentElem Q.toLinearMap :=
    congrArg ContinuousLinearMap.toLinearMap (gramSmallProjector_rank hF k (pencilAdjoint T) hg').1
  have heq : Q.toLinearMap.rangeᗮ = (1 - Q).toLinearMap.range :=
    (gramSmallProjector_orthogonal_range hF k (pencilAdjoint T) hg').trans
      (LinearMap.IsIdempotentElem.ker_eq_range_one_sub hQQ)
  have h := projectiveComplement_inverse_maps hE hF k A u hg
  change (∀ v ∈ (tensorLineProjector u.val (1 - gramSmallProjector k T)).toLinearMap.range,
    _ ∈ Q.toLinearMap.rangeᗮ ∧ _) ∧ (∀ w ∈ Q.toLinearMap.rangeᗮ, _ ∈ _ ∧ _) at h
  rw [heq] at h
  exact h

/-- Isomorphism of the *continuous complex bundles* on the projective
gap. It includes a supported inverse, so yields an isomorphism on total
spaces and an equality of Grothendieck classes. -/
def projectiveGapComplementIso :
    Iso (rightLargeBundle A hE k) (leftLargeBundle A hE hF k) :=
  complexImageIso (rightGapLarge A k) (leftGapLarge A k)
    (continuous_rightGapLarge A hE k) (continuous_const.sub (continuous_leftGapSmall A hE hF k))
    (rightGapLarge_idempotent A hE k) (leftGapLarge_idempotent A hE hF k)
    (fun x => projectivePencilMap A x.val) (fun x => projectiveComplementInverse k A x.val)
    ((continuous_projectivePencilMap A).comp continuous_subtype_val)
    (continuousOn_projectiveComplementInverse hE k A).domRestrict
    (fun x => (gapInverseOnImages A hE hF k x).1) (fun x => (gapInverseOnImages A hE hF k x).2)

theorem projectiveGapComplement_class :
    FiniteProjectorBundle.kClass (rightLargeBundle A hE k) =
      FiniteProjectorBundle.kClass (leftLargeBundle A hE hF k) :=
  congrArg Algebra.GrothendieckAddGroup.of
    ((FiniteProjectorBundle.classOf_eq_iff _ _).mpr ⟨projectiveGapComplementIso A hE hF k⟩)

#print axioms projectiveGapComplementIso
#print axioms projectiveGapComplement_class

end Gap

end CriticalEmbedding.SignedPencils.P02
