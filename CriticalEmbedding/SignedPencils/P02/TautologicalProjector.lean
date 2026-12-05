import CriticalEmbedding.SignedPencils.P02.ProjectiveSmallBundle
import Mathlib.LinearAlgebra.TensorProduct.Associator

namespace CriticalEmbedding.SignedPencils.P02

open Set Metric Module InnerProductSpace Topology
open scoped RealInnerProductSpace

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Tensoring a vector `v` with the line representative `u` is realized
by the rank-one operator `w ↦ ⟪u,w⟫ v`, using the metric on the test plane. -/
noncomputable def tautologicalEmbed (u : V) : E →L[ℝ] (V →L[ℝ] E) :=
  (rankOne ℝ (E := E) (F := V)).flip u

theorem tautologicalEmbed_apply (u w : V) (v : E) :
    tautologicalEmbed u v w = ⟪u, w⟫ • v := rfl

theorem tautologicalEmbed_unit (u : sphere (0 : V) 1) (v : E) :
    tautologicalEmbed u.val v u.val = v := by
  simp [tautologicalEmbed_apply]

/-- Realize the tensor product of the tautological line with the image of a
projection `P` as the image of this projection on the fixed ambient Hom space. -/
noncomputable def tensorLineProjector (u : V) (P : E →L[ℝ] E) :
    (V →L[ℝ] E) →L[ℝ] (V →L[ℝ] E) :=
  (tautologicalEmbed u).comp (P.comp (ContinuousLinearMap.apply ℝ E u))

theorem tensorLineProjector_neg (u : V) (P : E →L[ℝ] E) :
    tensorLineProjector (-u) P = tensorLineProjector u P := by
  ext f w
  change ⟪-u,w⟫ • P (f (-u)) = ⟪u,w⟫ • P (f u)
  simp

theorem continuous_tensorLineProjector {X : Type*} [TopologicalSpace X]
    (u : X → V) (P : X → E →L[ℝ] E) (hu : Continuous u) (hP : Continuous P) :
    Continuous fun x => tensorLineProjector (u x) (P x) := by
  exact (((rankOne ℝ (E := E) (F := V)).flip.continuous).comp hu).clm_comp
    (hP.clm_comp ((ContinuousLinearMap.apply ℝ E).continuous.comp hu))

/-- Evaluation at the unit representative and tensoring with that representative
give inverse linear maps between the two images. Replacing the representative
by its negative changes both coordinates by a sign. -/
noncomputable def tensorLineRangeEquiv (u : sphere (0 : V) 1) (P : E →L[ℝ] E) :
    P.toLinearMap.range ≃ₗ[ℝ] (tensorLineProjector u.val P).toLinearMap.range := by
  let Y := (tensorLineProjector u.val P).toLinearMap.range
  let f : P.toLinearMap.range →ₗ[ℝ] Y := (tautologicalEmbed u.val).toLinearMap.restrict (by
    rintro v ⟨w,rfl⟩
    exact ⟨tautologicalEmbed u.val w, by
      change tautologicalEmbed u.val (P (tautologicalEmbed u.val w u.val)) = tautologicalEmbed u.val (P w)
      rw [tautologicalEmbed_unit]⟩)
  apply LinearEquiv.ofBijective f
  constructor
  · intro p q h
    have he := congrArg (fun g : Y => g.val u.val) h
    change tautologicalEmbed u.val p.val u.val = tautologicalEmbed u.val q.val u.val at he
    simpa only [tautologicalEmbed_unit, Subtype.val_inj] using he
  · rintro ⟨z, a, rfl⟩
    exact ⟨⟨P (a u.val), ⟨a u.val, rfl⟩⟩, rfl⟩

theorem tensorLineRangeEquiv_apply (u : sphere (0 : V) 1) (P : E →L[ℝ] E)
    (v : P.toLinearMap.range) :
    (tensorLineRangeEquiv u P v).val = tautologicalEmbed u.val v.val := rfl

theorem tensorLineProjector_idempotent (u : sphere (0 : V) 1) (P : E →L[ℝ] E)
    (hP : P * P = P) :
    tensorLineProjector u.val P * tensorLineProjector u.val P = tensorLineProjector u.val P := by
  apply ContinuousLinearMap.ext
  intro f
  change tautologicalEmbed u.val (P (tautologicalEmbed u.val (P (f u.val)) u.val)) = _
  rw [tautologicalEmbed_unit]
  exact congrArg (tautologicalEmbed u.val) (congrArg (fun g : E →L[ℝ] E => g (f u.val)) hP)

/-- The tensor projector descends in the line parameter for fixed `P`. -/
noncomputable def projectiveTensorProjector (P : E →L[ℝ] E) :
    ProjectiveTestPlane V → ((V →L[ℝ] E) →L[ℝ] (V →L[ℝ] E)) :=
  Quotient.lift (fun u => tensorLineProjector u.val P) (by
    rintro u v (rfl | rfl)
    · rfl
    · exact tensorLineProjector_neg v.val P)

theorem continuous_projectiveTensorProjector :
    Continuous (fun z : ProjectiveTestPlane V × (E →L[ℝ] E) =>
      projectiveTensorProjector z.2 z.1) := by
  have hq := (projectiveQuotientOpen (V := V)).prodMap
    (IsOpenQuotientMap.id : IsOpenQuotientMap (@id (E →L[ℝ] E)))
  apply hq.isQuotientMap.continuous_iff.mpr
  exact continuous_tensorLineProjector _ _ (continuous_subtype_val.comp continuous_fst) continuous_snd

/-- The full image is explicitly the algebraic tensor product of the
tautological line and the coordinate small space. -/
noncomputable def tautologicalTensorEquiv (u : sphere (0 : V) 1) (P : E →L[ℝ] E) :
    TensorProduct ℝ (ℝ ∙ u.val) P.toLinearMap.range ≃ₗ[ℝ]
      (tensorLineProjector u.val P).toLinearMap.range :=
  (TensorProduct.congr (LinearEquiv.toSpanNonzeroSingleton ℝ V u.val
    (ne_zero_of_mem_unit_sphere u)).symm (LinearEquiv.refl ℝ _)).trans
    ((TensorProduct.lid ℝ _).trans (tensorLineRangeEquiv u P))

section Small

variable {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Rank-j continuous projection on the fixed ambient Hom space, whose image
is the tautological line tensored with the coordinate small right subspace. -/
theorem projectiveTensorSmall {n : ℕ} (hn : finrank ℝ G = n) (k : Fin n)
    (A : V →L[ℝ] (G →L[ℝ] H)) :
    let Q (x : projectiveCut A k) : (V →L[ℝ] G) →L[ℝ] (V →L[ℝ] G) :=
      projectiveTensorProjector (V := V) (E := G)
      (projectiveSmallProjector A k x.val) x.val
    Continuous Q ∧ ∀ x, Q x * Q x = Q x ∧ finrank ℝ (Q x).toLinearMap.range = n - k.val := by
  constructor
  · let pair (x : projectiveCut A k) : ProjectiveTestPlane V × (G →L[ℝ] G) :=
      (x.val, projectiveSmallProjector A k x.val)
    have hp : Continuous pair := continuous_subtype_val.prodMk
      ((continuousOn_projectiveSmallProjector A hn k).domRestrict)
    let f (z : ProjectiveTestPlane V × (G →L[ℝ] G)) :=
      projectiveTensorProjector (V := V) (E := G) z.2 z.1
    have hf : Continuous f := continuous_projectiveTensorProjector
    change Continuous (f ∘ pair)
    exact hf.comp (f := pair) hp
  · rintro ⟨x,hx⟩
    induction x using Quotient.inductionOn with | _ u =>
    let P := gramSmallProjector k (A u.val)
    have hdim := gramSmallProjector_rank hn k (A u.val) hx
    exact ⟨tensorLineProjector_idempotent u P hdim.1,
      (tensorLineRangeEquiv u P).finrank_eq.symm.trans hdim.2⟩

end Small

#print axioms tautologicalTensorEquiv
#print axioms projectiveTensorSmall
#print axioms tensorLineRangeEquiv
#print axioms continuous_projectiveTensorProjector

end CriticalEmbedding.SignedPencils.P02
