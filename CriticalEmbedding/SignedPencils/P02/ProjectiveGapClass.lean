import CriticalEmbedding.SignedPencils.P02.ProjectiveGapBundleIso

/-!
# The difference of small bundle classes on the actual spectral gap

On the domain the total bundle is the image of the *full twisted*
projection. On the target it is trivial. Splitting both bundles and
cancelling the class of the large subbundles gives the gap relation.
All operations are on the same projective parameter space.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

open Module Set
open FiniteProjectorBundle (Iso kClass)

section Splitting

variable {B H : Type*} [TopologicalSpace B] [NormedAddCommGroup H]
  [NormedSpace ℝ H] [FiniteDimensional ℝ H]

private theorem complexImage_add (p q : H →L[ℝ] H) :
    complexifyMap (p + q).toLinearMap =
      complexifyMap p.toLinearMap + complexifyMap q.toLinearMap := by
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨w,rfl⟩ := (complexCoordinatesEquiv H).surjective v
  simp [complexifyMap_apply, add_apply]

private theorem complexImage_zero :
    complexifyMap (0 : H →ₗ[ℝ] H) = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨w,rfl⟩ := (complexCoordinatesEquiv H).surjective v
  simp [complexifyMap_apply]

private theorem complexImage_mul_zero (p q : H →L[ℝ] H) (hpq : p * q = 0) :
    (complexifyMap p.toLinearMap).comp (complexifyMap q.toLinearMap) = 0 := by
  rw [← complexifyMap_comp]
  have h : p.toLinearMap.comp q.toLinearMap = 0 :=
    congrArg ContinuousLinearMap.toLinearMap hpq
  rw [h, complexImage_zero]

/-- The sum of two disjoint image subbundles. The addition map and its
inverse act in the ambient complex coordinate spaces. The target can
itself be a proper subbundle of the ambient trivial bundle. -/
def disjointComplexImageSumIso (p q s : B → H →L[ℝ] H)
    (hp : Continuous p) (hq : Continuous q) (hs : Continuous s)
    (hpp : ∀ b, p b * p b = p b) (hqq : ∀ b, q b * q b = q b)
    (hss : ∀ b, s b * s b = s b)
    (hpq : ∀ b, p b * q b = 0) (hqp : ∀ b, q b * p b = 0)
    (hsum : ∀ b, p b + q b = s b) :
    Iso ((complexImageBundle p hp hpp).directSum (complexImageBundle q hq hqq))
      (complexImageBundle s hs hss) := by
  let P := complexImageBundle p hp hpp
  let Q := complexImageBundle q hq hqq
  let S := complexImageBundle s hs hss
  have pp (b : B) (z : ComplexCoordinates H) :
      P.projection b (P.projection b z) = P.projection b z :=
    DFunLike.congr_fun (P.idempotent b) z
  have qq (b : B) (z : ComplexCoordinates H) :
      Q.projection b (Q.projection b z) = Q.projection b z :=
    DFunLike.congr_fun (Q.idempotent b) z
  have pq (b : B) (z : ComplexCoordinates H) : P.projection b (Q.projection b z) = 0 :=
    DFunLike.congr_fun (complexImage_mul_zero _ _ (hpq b)) z
  have qp (b : B) (z : ComplexCoordinates H) : Q.projection b (P.projection b z) = 0 :=
    DFunLike.congr_fun (complexImage_mul_zero _ _ (hqp b)) z
  have psum (b : B) (z : ComplexCoordinates H) :
      S.projection b z = P.projection b z + Q.projection b z := by
    change complexifyMap (s b).toLinearMap z = _
    rw [← hsum, complexImage_add] <;> rfl
  refine
    { forward := fun b => (P.projection b).coprod (Q.projection b)
      backward := fun b => (P.projection b).prod (Q.projection b)
      continuous_forward := ?_
      continuous_backward := ?_
      left_inv := ?_
      right_inv := ?_
      source_support := ?_
      target_support := ?_ }
  · apply continuous_clm_apply.mpr
    intro x
    exact (P.continuous_projection.clm_apply continuous_const).add
      (Q.continuous_projection.clm_apply continuous_const)
  · apply continuous_clm_apply.mpr
    intro x
    exact (P.continuous_projection.clm_apply continuous_const).prodMk
      (Q.continuous_projection.clm_apply continuous_const)
  · intro b
    apply ContinuousLinearMap.ext
    rintro ⟨x,y⟩
    change (P.projection b (P.projection b x + Q.projection b y),
      Q.projection b (P.projection b x + Q.projection b y)) = (P.projection b x, Q.projection b y)
    simp only [map_add, pp, qq, pq, qp, add_zero, zero_add]
  · intro b
    apply ContinuousLinearMap.ext
    intro x
    change P.projection b (P.projection b x) + Q.projection b (Q.projection b x) = S.projection b x
    rw [pp, qq, psum]
  · intro b
    apply ContinuousLinearMap.ext
    rintro ⟨x,y⟩
    change P.projection b (P.projection b x) + Q.projection b (Q.projection b y) = _
    rw [pp, qq] <;> rfl
  · intro b
    apply ContinuousLinearMap.ext
    intro x
    change (P.projection b (S.projection b x), Q.projection b (S.projection b x)) =
      (P.projection b x, Q.projection b x)
    simp only [psum, map_add, pp, qq, pq, qp, add_zero, zero_add]

end Splitting

section Gap

variable {V E F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]
variable (A : V →L[ℝ] (E →L[ℝ] F)) {n : ℕ} (hE : finrank ℝ E = n)
  (hF : finrank ℝ F = n) (k : Fin n)

/-- The full domain projection before the spectral splitting. It retains
the tautological line at the test parameter. -/
def rightGapTotal (x : projectiveCut A k) : (V →L[ℝ] E) →L[ℝ] (V →L[ℝ] E) :=
  projectiveTensorProjector 1 x.val

theorem continuous_rightGapTotal : Continuous (rightGapTotal A k) :=
  continuous_projectiveTensorProjector.comp (continuous_subtype_val.prodMk continuous_const)

theorem rightGapTotal_idempotent (x : projectiveCut A k) :
    rightGapTotal A k x * rightGapTotal A k x = rightGapTotal A k x := by
  unfold rightGapTotal
  rw [← projectiveTensorProjector_mul, one_mul]

def rightTotalBundle : FiniteProjectorBundle (projectiveCut A k) :=
  complexImageBundle (rightGapTotal A k) (continuous_rightGapTotal A k)
    (rightGapTotal_idempotent A k)

include hE in
private theorem rightGap_sum (x : projectiveCut A k) :
    rightGapSmall A k x + rightGapLarge A k x = rightGapTotal A k x ∧
      rightGapSmall A k x * rightGapLarge A k x = 0 ∧
      rightGapLarge A k x * rightGapSmall A k x = 0 :=
  projectiveTensorProjector_split (projectiveSmallProjector A k x.val)
    (projectiveSmallProjector_rank A hE k x).1 x.val

/-- Complex spectral splitting inside the tautological domain. -/
def rightGapSplitIso :
    Iso ((rightSmallBundle A hE k).directSum (rightLargeBundle A hE k)) (rightTotalBundle A k) :=
  disjointComplexImageSumIso (rightGapSmall A k) (rightGapLarge A k) (rightGapTotal A k)
    (projectiveTensorSmall hE k A).1 (continuous_rightGapLarge A hE k) (continuous_rightGapTotal A k)
    (fun x => ((projectiveTensorSmall hE k A).2 x).1)
    (rightGapLarge_idempotent A hE k) (rightGapTotal_idempotent A k)
    (fun x => (rightGap_sum A hE k x).2.1) (fun x => (rightGap_sum A hE k x).2.2)
    (fun x => (rightGap_sum A hE k x).1)

/-- Complex spectral splitting of the trivial target. -/
def leftGapSplitIso :
    Iso ((leftSmallBundle A hE hF k).directSum (leftLargeBundle A hE hF k))
      (FiniteProjectorBundle.trivial (ComplexCoordinates F)) := by
  let oneP (_ : projectiveCut A k) : F →L[ℝ] F := 1
  have ho : Continuous oneP := continuous_const
  have hoo (x : projectiveCut A k) : oneP x * oneP x = oneP x := one_mul _
  let O := complexImageBundle oneP ho hoo
  have hQ := fun (x : projectiveCut A k) => (leftGapSmall_rank A hE hF k x).1
  let d := disjointComplexImageSumIso (leftGapSmall A k) (leftGapLarge A k) oneP
    (continuous_leftGapSmall A hE hF k)
    (continuous_const.sub (continuous_leftGapSmall A hE hF k)) ho hQ
    (leftGapLarge_idempotent A hE hF k) hoo
    (fun x => by simp [leftGapLarge, mul_sub, hQ])
    (fun x => by simp [leftGapLarge, sub_mul, hQ])
    (fun x => by simp [oneP, leftGapLarge])
  have e : Iso O (FiniteProjectorBundle.trivial (ComplexCoordinates F)) :=
    FiniteProjectorBundle.Iso.ofAmbientEquiv (ContinuousLinearEquiv.refl ℂ _) (by
      intro x v
      change complexifyMap (LinearMap.id : F →ₗ[ℝ] F) v = v
      rw [complexifyMap_id] <;> rfl)
  exact d.trans e

/-- The actual small left and right complex bundles differ by the
trivial target minus the tautological domain, as in the paper before
identifying the domain with a sum of copies of the tautological line. -/
theorem projectiveGap_differenceClass :
    kClass (leftSmallBundle A hE hF k) - kClass (rightSmallBundle A hE k) =
      kClass (FiniteProjectorBundle.trivial (B := projectiveCut A k) (ComplexCoordinates F)) -
        kClass (rightTotalBundle A k) := by
  have hr := congrArg Algebra.GrothendieckAddGroup.of
    ((FiniteProjectorBundle.classOf_eq_iff _ _).mpr ⟨rightGapSplitIso A hE k⟩)
  change kClass ((rightSmallBundle A hE k).directSum (rightLargeBundle A hE k)) =
    kClass (rightTotalBundle A k) at hr
  have hl := congrArg Algebra.GrothendieckAddGroup.of
    ((FiniteProjectorBundle.classOf_eq_iff _ _).mpr ⟨leftGapSplitIso A hE hF k⟩)
  change kClass ((leftSmallBundle A hE hF k).directSum (leftLargeBundle A hE hF k)) =
    kClass (FiniteProjectorBundle.trivial (ComplexCoordinates F)) at hl
  rw [FiniteProjectorBundle.kClass_directSum] at hr hl
  rw [← hr, ← hl, projectiveGapComplement_class A hE hF k]
  abel

end Gap

#print axioms rightGapSplitIso
#print axioms leftGapSplitIso
#print axioms projectiveGap_differenceClass

end CriticalEmbedding.SignedPencils.P02
