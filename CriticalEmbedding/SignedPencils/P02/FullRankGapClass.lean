import CriticalEmbedding.SignedPencils.P02.TautologicalGapMultiplicity
import CriticalEmbedding.SignedPencils.P02.FullRankGap

/-!
# The full-rank gap of the coordinate pencil

On the index-zero gap the whole pencil is invertible. Its ordinary
inverse is odd in the representative. Tensoring that inverse with the
line representative descends it to projective space. This supplies the
continuous bundle isomorphism and the index-zero annihilator.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

open Module Set Metric FiniteProjectorBundle
open scoped RealInnerProductSpace

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem ringInverse_neg {R : Type*} [Ring R] (a : R) :
    Ring.inverse (-a) = -Ring.inverse a := by
  by_cases h : IsUnit a
  · have hn : IsUnit (-a) := h.neg
    have he := (Ring.inverse_mul_eq_iff_eq_mul (-a) 1 (-Ring.inverse a) hn).mpr
      (by rw [neg_mul_neg, Ring.mul_inverse_cancel a h])
    simpa only [mul_one] using he
  · have hn : ¬ IsUnit (-a) := fun hn => h (by simpa using hn.neg)
    rw [Ring.inverse_non_unit _ hn, Ring.inverse_non_unit _ h, neg_zero]

variable (A : V →L[ℝ] (E →L[ℝ] E))

/-- The actual open set indexed by zero in the compact gap cover. -/
def projectiveFullRankSet (n : ℕ) : Set (ProjectiveTestPlane V) :=
  {x | 0 < projectiveSingularValue A (n - 1) x}

theorem isOpen_projectiveFullRankSet (n : ℕ) : IsOpen (projectiveFullRankSet A n) :=
  isOpen_lt continuous_const (continuous_projectiveSingularValue A _)

theorem fullGap_isUnit {n : ℕ} (hn : 0 < n) (hE : finrank ℝ E = n) (u : sphere (0 : V) 1)
    (hu : Quotient.mk (antipodalSetoid V) u ∈ projectiveFullRankSet A n) : IsUnit (A u.val) := by
  let T := (A u.val).toLinearMap
  have hr : finrank ℝ T.range = n := (singularGap_zero_iff hn hE T).mp hu
  have hs : Function.Surjective T := LinearMap.range_eq_top.mp
    (Submodule.eq_top_of_finrank_eq (hr.trans hE.symm))
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hs, hs⟩

/-- The global ambient inverse formula; continuity is asserted on the
invertible locus. The two changes of sign cancel under the descent. -/
def projectiveFullInverse :
    ProjectiveTestPlane V → (E →L[ℝ] (V →L[ℝ] E)) :=
  Quotient.lift (fun u => (tautologicalEmbed u.val).comp (Ring.inverse (A u.val))) (by
    rintro u v (rfl | rfl)
    · rfl
    · ext y w
      change inner ℝ (-v.val) w • Ring.inverse (A (-v.val)) y =
        inner ℝ v.val w • Ring.inverse (A v.val) y
      simp [ringInverse_neg])

theorem continuousOn_projectiveFullInverse {n : ℕ} (hn : 0 < n) (hE : finrank ℝ E = n) :
    ContinuousOn (projectiveFullInverse A) (projectiveFullRankSet A n) := by
  let := FiniteDimensional.complete ℝ E
  apply (projectiveQuotientOpen.isQuotientMap.continuousOn_isOpen_iff
    (isOpen_projectiveFullRankSet A n)).mpr
  let q := Quotient.mk (antipodalSetoid V)
  have hi : ContinuousOn (fun u : sphere (0 : V) 1 => Ring.inverse (A u.val))
      (q ⁻¹' projectiveFullRankSet A n) := by
    intro u hu
    obtain ⟨v,hv⟩ := fullGap_isUnit A hn hE u hu
    have h := NormedRing.inverse_continuousAt v
    rw [hv] at h
    have ha : ContinuousAt (fun v : sphere (0 : V) 1 => A v.val) u :=
      (A.continuous.comp continuous_subtype_val).continuousAt
    exact (h.comp (f := fun v : sphere (0 : V) 1 => A v.val) ha).continuousWithinAt
  exact (((InnerProductSpace.rankOne ℝ (E := E) (F := V)).flip.continuous.comp
    continuous_subtype_val).continuousOn).clm_comp hi

private theorem fullInverseOnImages {n : ℕ} (hn : 0 < n) (hE : finrank ℝ E = n)
    (x : projectiveFullRankSet A n) :
    let D := projectiveTensorProjector (1 : E →L[ℝ] E) x.val
    let I := (1 : E →L[ℝ] E)
    (∀ f ∈ D.toLinearMap.range, projectivePencilMap A x.val f ∈ I.toLinearMap.range ∧
      projectiveFullInverse A x.val (projectivePencilMap A x.val f) = f) ∧
    ∀ y ∈ I.toLinearMap.range, projectiveFullInverse A x.val y ∈ D.toLinearMap.range ∧
      projectivePencilMap A x.val (projectiveFullInverse A x.val y) = y := by
  rcases x with ⟨x,hx⟩
  induction x using Quotient.inductionOn with | _ u =>
  let T := A u.val
  have h := fullGap_isUnit A hn hE u hx
  have hleft (v : E) : Ring.inverse T (T v) = v :=
    DFunLike.congr_fun (Ring.inverse_mul_cancel T h) v
  have hright (v : E) : T (Ring.inverse T v) = v :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel T h) v
  constructor
  · intro f hf
    obtain ⟨v, hv⟩ := (tensorLineRangeEquiv u (1 : E →L[ℝ] E)).surjective ⟨f,hf⟩
    have he : tautologicalEmbed u.val v.val = f := congrArg Subtype.val hv
    rw [← he, projectivePencilMap_tensor]
    refine ⟨⟨_,rfl⟩, ?_⟩
    change tautologicalEmbed u.val (Ring.inverse T (T v.val)) = tautologicalEmbed u.val v.val
    rw [hleft]
  · intro y _
    constructor
    · refine ⟨tautologicalEmbed u.val (Ring.inverse T y), ?_⟩
      change tautologicalEmbed u.val (tautologicalEmbed u.val (Ring.inverse T y) u.val) = _
      rw [tautologicalEmbed_unit] <;> rfl
    · change T (tautologicalEmbed u.val (Ring.inverse T y) u.val) = y
      rw [tautologicalEmbed_unit, hright]

/-- The whole descended pencil is a complex bundle isomorphism on its
full-rank set. The output uses precisely the trivial coordinate bundle. -/
def fullRankGapBundleIso {n : ℕ} (hn : 0 < n) (hE : finrank ℝ E = n) :
    Iso (tautologicalCoefficientBundle E
      (fun x : projectiveFullRankSet A n => x.val) continuous_subtype_val)
      (trivial (ComplexCoordinates E)) := by
  let P (x : projectiveFullRankSet A n) := projectiveTensorProjector (1 : E →L[ℝ] E) x.val
  let Q (_ : projectiveFullRankSet A n) := (1 : E →L[ℝ] E)
  let pair (z : projectiveFullRankSet A n) : ProjectiveTestPlane V × (E →L[ℝ] E) := (z.val,1)
  let transform (p : ProjectiveTestPlane V × (E →L[ℝ] E)) := projectiveTensorProjector p.2 p.1
  have hpair : Continuous pair := continuous_subtype_val.prodMk (continuous_const (y := (1 : E →L[ℝ] E)))
  have htransform : Continuous transform := continuous_projectiveTensorProjector (V := V) (E := E)
  have hP : Continuous P := htransform.comp (f := pair) hpair
  have hQ : Continuous Q := continuous_const
  have hPP (x : projectiveFullRankSet A n) : P x * P x = P x := by
    unfold P
    rw [← projectiveTensorProjector_mul, one_mul]
  have hQQ (x : projectiveFullRankSet A n) : Q x * Q x = Q x := one_mul _
  have pencils : Continuous (fun x : projectiveFullRankSet A n => projectivePencilMap A x.val) :=
    (continuous_projectivePencilMap A).comp continuous_subtype_val
  have inverses : Continuous (fun x : projectiveFullRankSet A n => projectiveFullInverse A x.val) :=
    (continuousOn_projectiveFullInverse A hn hE).domRestrict
  let f : Iso (complexImageBundle P hP hPP) (complexImageBundle Q hQ hQQ) :=
    complexImageIso P Q hP hQ hPP hQQ (fun x => projectivePencilMap A x.val)
    (fun x => projectiveFullInverse A x.val)
    pencils inverses
    (fun x => (fullInverseOnImages A hn hE x).1) (fun x => (fullInverseOnImages A hn hE x).2)
  let i : Iso (complexImageBundle Q hQ hQQ) (trivial (ComplexCoordinates E)) :=
    Iso.ofAmbientEquiv (ContinuousLinearEquiv.refl ℂ _) (by
      intro x v
      change complexifyMap (LinearMap.id : E →ₗ[ℝ] E) v = v
      rw [complexifyMap_id] <;> rfl)
  exact f.trans i

/-- The zeroth gap has the positive integer annihilator n. -/
theorem fullRankGap_annihilator {n : ℕ} (hn : 0 < n) (hE : finrank ℝ E = n) :
    let t : projectiveFullRankSet A n → ProjectiveTestPlane V := Subtype.val
    n • (kClass (complexSignLineOver t continuous_subtype_val) -
      kClass (trivial (B := projectiveFullRankSet A n) ℂ)) = 0 := by
  have h := congrArg Algebra.GrothendieckAddGroup.of
    ((classOf_eq_iff _ _).mpr ⟨fullRankGapBundleIso A hn hE⟩)
  change kClass (tautologicalCoefficientBundle E
    (fun x : projectiveFullRankSet A n => x.val) continuous_subtype_val) =
    kClass (trivial (ComplexCoordinates E)) at h
  rw [tautologicalMultiplicity_class hE, trivialCoordinates_class hE] at h
  change n • (kClass (complexSignLineOver (fun x : projectiveFullRankSet A n => x.val) continuous_subtype_val) -
    kClass (trivial (B := projectiveFullRankSet A n) ℂ))=0
  exact (smul_sub n _ _).trans (sub_eq_zero.mpr h)

#print axioms fullRankGapBundleIso
#print axioms fullRankGap_annihilator

end CriticalEmbedding.SignedPencils.P02
