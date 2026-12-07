import CriticalEmbedding.SignedPencils.P02.HardySymbolCalculus
import Mathlib.Analysis.Normed.Group.BallSphere

/-!
# Antipodal pullback on the surface-measure Hardy space

Negation preserves the polar measure and the algebra of coordinate polynomials.
Its pullback on surface L² therefore restricts to the Hardy space. The restriction
commutes with orthogonal compression and takes the symbol at z to the symbol
at −z. On each normalized monomial the pullback has its ordinary degree sign.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

open MeasureTheory Set

def hardySphereNeg (m : ℕ) : C(HardySphere m, HardySphere m) :=
  let e : EuclideanSpace ℂ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin m) := LinearIsometryEquiv.neg ℝ
  ⟨sphereRotation e,(sphereRotation e).continuous⟩

@[simp] theorem hardySphereNeg_apply {m : ℕ} (z : HardySphere m) : hardySphereNeg m z = -z := rfl

theorem hardySphereNeg_measurePreserving (m : ℕ) :
    MeasurePreserving (hardySphereNeg m) (hardySurfaceMeasure m) (hardySurfaceMeasure m) :=
  sphereRotation_measurePreserving Measure.addHaar (LinearIsometryEquiv.neg ℝ)

private def symbolPullback (m : ℕ) : C(HardySphere m, ℂ) →ₐ[ℂ] C(HardySphere m, ℂ) where
  toFun f := f.comp (hardySphereNeg m)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

theorem spherePolynomial_comp_neg {m : ℕ} {f : C(HardySphere m, ℂ)}
    (hf : f ∈ sphereHolomorphicPolynomials m) :
    f.comp (hardySphereNeg m) ∈ sphereHolomorphicPolynomials m := by
  let A := sphereHolomorphicPolynomials m
  have h : A ≤ A.comap (symbolPullback m) := by
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    change (hardySphereCoordinate m i).comp (hardySphereNeg m) ∈ A
    have hcoord : (hardySphereCoordinate m i).comp (hardySphereNeg m) = -hardySphereCoordinate m i :=
      ContinuousMap.ext (fun _ => rfl)
    rw [hcoord]
    exact A.neg_mem (Algebra.subset_adjoin
      (show hardySphereCoordinate m i ∈ Set.range (hardySphereCoordinate m) from ⟨i,rfl⟩))
  exact h hf

def lTwoAntipodal (m : ℕ) :
    Lp ℂ 2 (hardySurfaceMeasure m) →ₗᵢ[ℂ] Lp ℂ 2 (hardySurfaceMeasure m) :=
  Lp.compMeasurePreservingₗᵢ ℂ (hardySphereNeg m) (hardySphereNeg_measurePreserving m)

theorem lTwoAntipodal_ae {m : ℕ} (x : Lp ℂ 2 (hardySurfaceMeasure m)) :
    lTwoAntipodal m x =ᵐ[hardySurfaceMeasure m] fun z => x (-z) :=
  Lp.coeFn_compMeasurePreserving x (hardySphereNeg_measurePreserving m)

theorem lTwoAntipodal_involution {m : ℕ} (x : Lp ℂ 2 (hardySurfaceMeasure m)) :
    lTwoAntipodal m (lTwoAntipodal m x) = x := by
  apply Lp.ext
  filter_upwards [lTwoAntipodal_ae (lTwoAntipodal m x),
    (hardySphereNeg_measurePreserving m).quasiMeasurePreserving.ae (lTwoAntipodal_ae x)] with z h₁ h₂
  change lTwoAntipodal m x (-z) = x (- -z) at h₂
  simpa only [h₁,h₂,neg_neg]

theorem lTwoAntipodal_toLp {m : ℕ} (f : C(HardySphere m, ℂ)) :
    lTwoAntipodal m (ContinuousMap.toLp 2 (hardySurfaceMeasure m) ℂ f) =
      ContinuousMap.toLp 2 (hardySurfaceMeasure m) ℂ (f.comp (hardySphereNeg m)) := by
  let μ := hardySurfaceMeasure m
  apply Lp.ext
  filter_upwards [lTwoAntipodal_ae (ContinuousMap.toLp 2 μ ℂ f),
    (hardySphereNeg_measurePreserving m).quasiMeasurePreserving.ae
      (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ f),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (f.comp (hardySphereNeg m))] with z h hf hneg
  exact (h.trans hf).trans hneg.symm

private theorem lTwoAntipodal_mem_hardy {m : ℕ} {x : Lp ℂ 2 (hardySurfaceMeasure m)}
    (hx : x ∈ sphereHardySpace m) : lTwoAntipodal m x ∈ sphereHardySpace m := by
  let L : C(HardySphere m, ℂ) →L[ℂ] Lp ℂ 2 (hardySurfaceMeasure m) :=
    ContinuousMap.toLp 2 (hardySurfaceMeasure m) ℂ
  let D := (sphereHolomorphicPolynomials m).toSubmodule.map L.toLinearMap
  let J := (lTwoAntipodal m).toContinuousLinearMap
  have hD : D ≤ D.topologicalClosure.comap J.toLinearMap := by
    rintro _ ⟨f,hf,rfl⟩
    change lTwoAntipodal m (L f) ∈ D.topologicalClosure
    rw [lTwoAntipodal_toLp]
    exact D.le_topologicalClosure ⟨_,spherePolynomial_comp_neg hf,rfl⟩
  exact D.topologicalClosure_minimal hD
    (D.isClosed_topologicalClosure.preimage J.continuous) hx

theorem lTwoAntipodal_multiplier {m : ℕ} (f : C(HardySphere m, ℂ))
    (x : Lp ℂ 2 (hardySurfaceMeasure m)) :
    lTwoAntipodal m (lTwoMultiplier (hardySurfaceMeasure m) f x) =
      lTwoMultiplier (hardySurfaceMeasure m) (f.comp (hardySphereNeg m)) (lTwoAntipodal m x) := by
  let μ := hardySurfaceMeasure m
  apply Lp.ext
  filter_upwards [lTwoAntipodal_ae (lTwoMultiplier μ f x),
    (hardySphereNeg_measurePreserving m).quasiMeasurePreserving.ae (lTwoMultiplier_ae μ f x),
    lTwoMultiplier_ae μ (f.comp (hardySphereNeg m)) (lTwoAntipodal m x),
    lTwoAntipodal_ae x] with z hj hm hprod hx
  change (lTwoMultiplier μ f x) (-z) = f (-z) * x (-z) at hm
  change (lTwoMultiplier μ (f.comp (hardySphereNeg m)) (lTwoAntipodal m x)) z =
    f (-z) * (lTwoAntipodal m x) z at hprod
  rw [hj,hm,hprod,hx]

/-- Antipodal pullback on the closed Hardy subspace of surface L². -/
def hardyAntipodal (m : ℕ) : sphereHardySpace m →L[ℂ] sphereHardySpace m :=
  (lTwoAntipodal m).toContinuousLinearMap.restrict (fun _ hx => lTwoAntipodal_mem_hardy hx)

@[simp] theorem hardyAntipodal_val {m : ℕ} (x : sphereHardySpace m) :
    (hardyAntipodal m x).val = lTwoAntipodal m x.val := rfl

theorem hardyAntipodal_ae {m : ℕ} (x : sphereHardySpace m) :
    (hardyAntipodal m x).val =ᵐ[hardySurfaceMeasure m] fun z => x.val (-z) :=
  lTwoAntipodal_ae x.val

theorem hardyAntipodal_involution (m : ℕ) (x : sphereHardySpace m) :
    hardyAntipodal m (hardyAntipodal m x) = x :=
  Subtype.ext (lTwoAntipodal_involution x.val)

theorem hardyAntipodal_norm {m : ℕ} (x : sphereHardySpace m) :
    ‖hardyAntipodal m x‖ = ‖x‖ := (lTwoAntipodal m).norm_map x.val

theorem hardyAntipodal_inner {m : ℕ} (x y : sphereHardySpace m) :
    inner ℂ (hardyAntipodal m x) (hardyAntipodal m y) = inner ℂ x y :=
  (lTwoAntipodal m).inner_map_map x.val y.val

private theorem lTwoAntipodal_inner_flip {m : ℕ} (x y : Lp ℂ 2 (hardySurfaceMeasure m)) :
    inner ℂ (lTwoAntipodal m x) y = inner ℂ x (lTwoAntipodal m y) := by
  calc
    _ = inner ℂ (lTwoAntipodal m x) (lTwoAntipodal m (lTwoAntipodal m y)) := by
      rw [lTwoAntipodal_involution]
    _ = _ := (lTwoAntipodal m).inner_map_map _ _

theorem hardyAntipodal_adjoint (m : ℕ) : (hardyAntipodal m).adjoint = hardyAntipodal m := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact lTwoAntipodal_inner_flip _ _

theorem hardyAntipodal_projection {m : ℕ} (y : Lp ℂ 2 (hardySurfaceMeasure m)) :
    hardyAntipodal m ((sphereHardySpace m).orthogonalProjectionOnto y) =
      (sphereHardySpace m).orthogonalProjectionOnto (lTwoAntipodal m y) := by
  let H := sphereHardySpace m
  apply ext_inner_left ℂ
  intro x
  calc
    inner ℂ x (hardyAntipodal m (H.orthogonalProjectionOnto y)) =
        inner ℂ (hardyAntipodal m x) (H.orthogonalProjectionOnto y) :=
      (lTwoAntipodal_inner_flip _ _).symm
    _ = inner ℂ (hardyAntipodal m x).val y := Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left _ _
    _ = inner ℂ x.val (lTwoAntipodal m y) := lTwoAntipodal_inner_flip _ _
    _ = _ := (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left x _).symm

/-- The genuine scalar compression intertwines pullback of its continuous symbol. -/
theorem hardyAntipodal_toeplitz {m : ℕ} (f : C(HardySphere m, ℂ)) :
    (hardyAntipodal m).comp (sphereToeplitz m f) =
      (sphereToeplitz m (f.comp (hardySphereNeg m))).comp (hardyAntipodal m) := by
  apply ContinuousLinearMap.ext
  intro x
  change hardyAntipodal m ((sphereHardySpace m).orthogonalProjectionOnto
      (lTwoMultiplier (hardySurfaceMeasure m) f x.val)) =
    (sphereHardySpace m).orthogonalProjectionOnto
      (lTwoMultiplier (hardySurfaceMeasure m) (f.comp (hardySphereNeg m)) (lTwoAntipodal m x.val))
  rw [hardyAntipodal_projection, lTwoAntipodal_multiplier]

theorem sphereMonomial_comp_neg {m : ℕ} (a : Fin m → ℕ) :
    (sphereMonomial a).comp (hardySphereNeg m) = ((-1 : ℂ)^(∑ i, a i)) • sphereMonomial a := by
  apply ContinuousMap.ext
  intro x
  simp only [ContinuousMap.comp_apply,ContinuousMap.smul_apply,sphereMonomial,ContinuousMap.prod_apply,
    ContinuousMap.pow_apply]
  change (∏ j, (-x.val j)^a j) = (-1 : ℂ)^(∑ i, a i) * ∏ j, (x.val j)^a j
  calc
    _ = ∏ j, ((-1 : ℂ)^a j * (x.val j)^a j) := by
      apply Finset.prod_congr rfl
      intro j _
      rw [← mul_pow,neg_one_mul]
    _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]

theorem hardyAntipodal_monomial {m : ℕ} (a : Fin m → ℕ) :
    hardyAntipodal m (hardyMonomial a) = ((-1 : ℂ)^(∑ i, a i)) • hardyMonomial a := by
  apply Subtype.ext
  change lTwoAntipodal m (ContinuousMap.toLp 2 (hardySurfaceMeasure m) ℂ (sphereMonomial a)) =
    ((-1 : ℂ)^(∑ i, a i)) • ContinuousMap.toLp 2 (hardySurfaceMeasure m) ℂ (sphereMonomial a)
  rw [lTwoAntipodal_toLp,sphereMonomial_comp_neg,map_smul]

theorem hardyAntipodal_monomialBasis {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ) :
    hardyAntipodal m (hardyMonomialBasis hm a) = ((-1 : ℂ)^(∑ i, a i)) • hardyMonomialBasis hm a := by
  simp only [hardyMonomialBasis,HilbertBasis.coe_mk,normalizedHardyMonomial,map_smul,
    hardyAntipodal_monomial,smul_comm ((‖hardyMonomial a‖ : ℂ)⁻¹) ((-1 : ℂ)^(∑ i, a i))]

#print axioms hardyAntipodal_involution
#print axioms hardyAntipodal_toeplitz
#print axioms hardyAntipodal_monomialBasis

end CriticalEmbedding.SignedPencils.P02
