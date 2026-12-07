import CriticalEmbedding.SignedPencils.P02.HardyCompactCommutator
import CriticalEmbedding.SignedPencils.P02.CompactCommutators
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Continuous Toeplitz symbols modulo compact operators

On mixed polynomials, the only interchange required is between a
holomorphic shift polynomial and an adjoint polynomial. The compact
coordinate commutators give that interchange. The mixed polynomials
span a self-adjoint separating algebra, so uniform approximation and
operator-norm closedness give the result for all continuous symbols.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

open Set Module MeasureTheory Metric
open scoped ComplexConjugate

abbrev sphereToeplitz (m : ℕ) := hardyToeplitz (hardySurfaceMeasure m) (sphereHolomorphicPolynomials m)

theorem sphereToeplitz_star {m : ℕ} (f : C(HardySphere m, ℂ)) :
    sphereToeplitz m (star f) = (sphereToeplitz m f).adjoint := by
  let μ := hardySurfaceMeasure m
  let H := sphereHardySpace m
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right]
  change inner ℂ x (H.orthogonalProjectionOnto (lTwoMultiplier μ (star f) y.val)) =
    inner ℂ (H.orthogonalProjectionOnto (lTwoMultiplier μ f x.val)) y
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [lTwoMultiplier_ae μ (star f) y.val, lTwoMultiplier_ae μ f x.val] with t hy hx
  rw [hy,hx]
  change inner ℂ (x.val t) (star (f t) * y.val t) = inner ℂ (f t * x.val t) (y.val t)
  simp only [RCLike.inner_apply, map_mul]
  ring

theorem sphereToeplitz_mul_holomorphic {m : ℕ} (f : C(HardySphere m,ℂ))
    {p : C(HardySphere m,ℂ)} (hp : p ∈ sphereHolomorphicPolynomials m) :
    sphereToeplitz m (f*p) = sphereToeplitz m f * sphereToeplitz m p := by
  let μ := hardySurfaceMeasure m
  let H := sphereHardySpace m
  apply ContinuousLinearMap.ext
  intro x
  change H.orthogonalProjectionOnto (lTwoMultiplier μ (f*p) x.val) =
    H.orthogonalProjectionOnto (lTwoMultiplier μ f (sphereToeplitz m p x).val)
  rw [hardyToeplitz_polynomial μ _ hp x]
  apply congrArg H.orthogonalProjectionOnto
  apply Lp.ext
  filter_upwards [lTwoMultiplier_ae μ (f*p) x.val,
    lTwoMultiplier_ae μ f (lTwoMultiplier μ p x.val), lTwoMultiplier_ae μ p x.val] with z hl hr hi
  rw [hl,hr,hi]
  exact mul_assoc _ _ _

private theorem sphereToeplitz_star_poly_mul {m : ℕ} (p q : C(HardySphere m,ℂ))
    (hq : q ∈ sphereHolomorphicPolynomials m) :
    sphereToeplitz m (star (p*q)) = sphereToeplitz m (star q) * sphereToeplitz m (star p) := by
  rw [sphereToeplitz_star, sphereToeplitz_mul_holomorphic _ hq, sphereToeplitz_star,
    sphereToeplitz_star]
  exact ContinuousLinearMap.adjoint_comp _ _

private theorem sphereToeplitz_scalar {m : ℕ} (a : ℂ) :
    sphereToeplitz m (algebraMap ℂ C(HardySphere m,ℂ) a) = a • 1 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, hardyToeplitz_one]

/-- The coordinate compact commutators propagate through both actual
polynomial algebras. -/
theorem sphereToeplitz_polynomials_compactCommute {m : ℕ} (hm : 0 < m)
    {p q : C(HardySphere m,ℂ)} (hp : p ∈ sphereHolomorphicPolynomials m)
    (hq : q ∈ sphereHolomorphicPolynomials m) :
    CompactCommutes (sphereToeplitz m (star p)) (sphereToeplitz m q) := by
  apply Algebra.adjoin_induction₂ (p := fun p q _ _ =>
    CompactCommutes (sphereToeplitz m (star p)) (sphereToeplitz m q)) _ _ _ _ _ _ _ _ hp hq
  · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    rw [sphereToeplitz_star]
    exact hardyCoordinate_compactCommutes hm i j
  · intro a b
    rw [sphereToeplitz_scalar]
    exact (compactCommutes_one _).smul_right b
  · intro a x _
    rw [← algebraMap_star_comm, sphereToeplitz_scalar]
    exact ((compactCommutes_one _).smul_right (star a)).symm
  · intro a x _
    rw [sphereToeplitz_scalar]
    exact (compactCommutes_one _).smul_right a
  · intro x y z _ _ _ h₁ h₂
    rw [star_add, map_add]
    exact (h₁.symm.add_right h₂.symm).symm
  · intro x y z _ _ _ h₁ h₂
    rw [map_add]
    exact h₁.add_right h₂
  · intro x y z _ hy _ h₁ h₂
    rw [sphereToeplitz_star_poly_mul x y hy]
    exact (h₂.symm.mul_right h₁.symm).symm
  · intro x y z _ _ hz h₁ h₂
    rw [sphereToeplitz_mul_holomorphic _ hz]
    exact h₁.mul_right h₂

private def mixedGenerators (m : ℕ) : Set C(HardySphere m,ℂ) :=
  {v | ∃ p ∈ sphereHolomorphicPolynomials m, ∃ q ∈ sphereHolomorphicPolynomials m, star p * q = v}

private def mixedSpan (m : ℕ) : Submodule ℂ C(HardySphere m,ℂ) := Submodule.span ℂ (mixedGenerators m)

private theorem mixed_mem {m : ℕ} {p q : C(HardySphere m,ℂ)}
    (hp : p ∈ sphereHolomorphicPolynomials m) (hq : q ∈ sphereHolomorphicPolynomials m) :
    star p * q ∈ mixedSpan m := Submodule.subset_span ⟨p,hp,q,hq,rfl⟩

private theorem mixed_mul_mem {m : ℕ} {f g : C(HardySphere m,ℂ)}
    (hf : f ∈ mixedSpan m) (hg : g ∈ mixedSpan m) : f*g ∈ mixedSpan m := by
  apply Submodule.span_induction₂ (p := fun x y _ _ => x*y ∈ mixedSpan m) _ _ _ _ _ _ _ hf hg
  · rintro _ _ ⟨p,hp,q,hq,rfl⟩ ⟨r,hr,s,hs,rfl⟩
    have he : star p * q * (star r * s) = star (p*r) * (q*s) := by rw [star_mul]; ac_rfl
    rw [he]
    exact mixed_mem ((sphereHolomorphicPolynomials m).mul_mem hp hr)
      ((sphereHolomorphicPolynomials m).mul_mem hq hs)
  · intro y _; simp
  · intro x _; simp
  · intro x y z _ _ _ hx hy
    rw [add_mul]
    exact (mixedSpan m).add_mem hx hy
  · intro x y z _ _ _ hy hz
    rw [mul_add]
    exact (mixedSpan m).add_mem hy hz
  · intro a x y _ _ h
    rw [smul_mul_assoc]
    exact (mixedSpan m).smul_mem a h
  · intro a x y _ _ h
    rw [mul_smul_comm]
    exact (mixedSpan m).smul_mem a h

private theorem mixed_star_mem {m : ℕ} {f : C(HardySphere m,ℂ)} (hf : f ∈ mixedSpan m) :
    star f ∈ mixedSpan m := by
  induction hf using Submodule.span_induction with
  | mem v h =>
    obtain ⟨p,hp,q,hq,rfl⟩ := h
    simpa only [star_mul, star_star] using mixed_mem hq hp
  | zero => simp
  | add x y _ _ hx hy => simpa only [star_add] using (mixedSpan m).add_mem hx hy
  | smul a x _ hx => simpa only [star_smul] using (mixedSpan m).smul_mem (star a) hx

private def mixedStarAlgebra (m : ℕ) : StarSubalgebra ℂ C(HardySphere m,ℂ) where
  carrier := (mixedSpan m : Set C(HardySphere m,ℂ))
  add_mem' := (mixedSpan m).add_mem
  mul_mem' := mixed_mul_mem
  algebraMap_mem' c := by
    have h := mixed_mem (sphereHolomorphicPolynomials m).one_mem
      ((sphereHolomorphicPolynomials m).algebraMap_mem c)
    simpa using h
  star_mem' := mixed_star_mem

private theorem mixedSpan_dense (m : ℕ) : Dense (mixedSpan m : Set C(HardySphere m,ℂ)) := by
  let M := mixedStarAlgebra m
  have hsep : M.SeparatesPoints := by
    intro x y hxy
    have hex : ∃ i : Fin m, x.val i ≠ y.val i := by
      by_contra! h
      exact hxy (Subtype.ext ((WithLp.ext_iff 2).mpr (funext h)))
    obtain ⟨i,hi⟩ := hex
    have hm : hardySphereCoordinate m i ∈ M := by
      simpa only [star_one, one_mul] using mixed_mem (sphereHolomorphicPolynomials m).one_mem
        (Algebra.subset_adjoin ⟨i,rfl⟩ : hardySphereCoordinate m i ∈ sphereHolomorphicPolynomials m)
    exact ⟨_,⟨hardySphereCoordinate m i,hm,rfl⟩,hi⟩
  have h := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints M hsep
  apply dense_iff_closure_eq.mpr
  exact congrArg (fun S : StarSubalgebra ℂ C(HardySphere m,ℂ) => (S : Set C(HardySphere m,ℂ))) h

private theorem mixedGenerator_defect {m : ℕ} (hm : 0 < m)
    {p q r s : C(HardySphere m,ℂ)} (hp : p ∈ sphereHolomorphicPolynomials m)
    (hq : q ∈ sphereHolomorphicPolynomials m) (hr : r ∈ sphereHolomorphicPolynomials m)
    (hs : s ∈ sphereHolomorphicPolynomials m) :
    IsCompactOperator (sphereToeplitz m (star p*q) * sphereToeplitz m (star r*s) -
      sphereToeplitz m ((star p*q)*(star r*s))) := by
  let T := sphereToeplitz m
  have hc := (sphereToeplitz_polynomials_compactCommute hm hr hq).symm
  change IsCompactOperator (T q * T (star r) - T (star r) * T q) at hc
  have h₁ : IsCompactOperator (T (star p) * (T q * T (star r) - T (star r) * T q)) :=
    hc.clm_comp (T (star p))
  have h₂ := h₁.comp_clm (T s)
  have he : (star p*q)*(star r*s) = star (r*p)*(q*s) := by rw [star_mul]; ac_rfl
  rw [he, sphereToeplitz_mul_holomorphic _ hq, sphereToeplitz_mul_holomorphic _ hs,
    sphereToeplitz_mul_holomorphic _ ((sphereHolomorphicPolynomials m).mul_mem hq hs),
    sphereToeplitz_star_poly_mul r p hp, sphereToeplitz_mul_holomorphic _ hs]
  have heq : T (star p) * T q * (T (star r) * T s) -
      (T (star p) * T (star r)) * (T q * T s) =
      (T (star p) * (T q * T (star r) - T (star r) * T q)) * T s := by noncomm_ring
  rw [heq]
  exact h₂

private theorem zero_compact {m : ℕ} : IsCompactOperator (0 : sphereHardySpace m →L[ℂ] sphereHardySpace m) :=
  (isCompactOperator_zero : IsCompactOperator (0 : sphereHardySpace m → sphereHardySpace m))

private theorem mixedSpan_defect {m : ℕ} (hm : 0 < m) {f g : C(HardySphere m,ℂ)}
    (hf : f ∈ mixedSpan m) (hg : g ∈ mixedSpan m) :
    IsCompactOperator (sphereToeplitz m f * sphereToeplitz m g - sphereToeplitz m (f*g)) := by
  let T := sphereToeplitz m
  apply Submodule.span_induction₂ (p := fun a b _ _ =>
    IsCompactOperator (T a * T b - T (a*b))) _ _ _ _ _ _ _ hf hg
  · rintro _ _ ⟨p,hp,q,hq,rfl⟩ ⟨r,hr,s,hs,rfl⟩
    exact mixedGenerator_defect hm hp hq hr hs
  · intro y _
    simpa only [map_zero, zero_mul, sub_self] using (zero_compact (m := m))
  · intro x _
    simpa only [map_zero, mul_zero, sub_self] using (zero_compact (m := m))
  · intro x y z _ _ _ hx hy
    rw [map_add, add_mul, add_mul, map_add]
    rw [show (T x * T z + T y * T z) - (T (x*z) + T (y*z)) =
      (T x*T z - T (x*z)) + (T y*T z - T (y*z)) by abel]
    exact hx.add hy
  · intro x y z _ _ _ hy hz
    rw [map_add, mul_add, mul_add, map_add]
    rw [show (T x*T y + T x*T z) - (T (x*y) + T (x*z)) =
      (T x*T y - T (x*y)) + (T x*T z - T (x*z)) by abel]
    exact hy.add hz
  · intro c x y _ _ h
    simpa only [smul_mul_assoc, map_smul, smul_sub] using h.smul c
  · intro c x y _ _ h
    simpa only [mul_smul_comm, map_smul, smul_sub] using h.smul c

/-- Uniform approximation of both symbols makes their Toeplitz
multiplicative defect compact on the surface-measure Hardy space. -/
theorem sphereToeplitz_mul_sub_compact {m : ℕ} (hm : 0 < m) (f g : C(HardySphere m,ℂ)) :
    IsCompactOperator (sphereToeplitz m f * sphereToeplitz m g - sphereToeplitz m (f*g)) := by
  let T := sphereToeplitz m
  have hd := mixedSpan_dense m
  have hleft (g : C(HardySphere m,ℂ)) (hg : g ∈ mixedSpan m) (f : C(HardySphere m,ℂ)) :
      IsCompactOperator (T f * T g - T (f*g)) := by
    have hcl : IsClosed {a : C(HardySphere m,ℂ) | IsCompactOperator (T a * T g - T (a*g))} :=
      isClosed_setOfPred_isCompactOperator.preimage
        ((T.continuous.mul continuous_const).sub (T.continuous.comp (continuous_id.mul continuous_const)))
    exact closure_minimal (fun a ha => mixedSpan_defect hm ha hg) hcl (hd f)
  have hcl : IsClosed {b : C(HardySphere m,ℂ) | IsCompactOperator (T f * T b - T (f*b))} :=
    isClosed_setOfPred_isCompactOperator.preimage
      ((continuous_const.mul T.continuous).sub (T.continuous.comp (continuous_const.mul continuous_id)))
  exact closure_minimal (fun b hb => hleft b hb f) hcl (hd g)

/-- Scalar Toeplitz operators with continuous symbols commute modulo compact
operators, including the coordinate shifts and their adjoints. -/
theorem sphereToeplitz_compactCommutes {m : ℕ} (hm : 0 < m) (f g : C(HardySphere m,ℂ)) :
    CompactCommutes (sphereToeplitz m f) (sphereToeplitz m g) := by
  let T := sphereToeplitz m
  have hfg := sphereToeplitz_mul_sub_compact hm f g
  have hgf := sphereToeplitz_mul_sub_compact hm g f
  rw [mul_comm g f] at hgf
  have he : T f * T g - T g * T f =
      (T f * T g - T (f*g)) + -(T g * T f - T (f*g)) := by abel
  rw [CompactCommutes, he]
  exact hfg.add hgf.neg

#print axioms sphereToeplitz_star
#print axioms sphereToeplitz_polynomials_compactCommute
#print axioms sphereToeplitz_mul_sub_compact

end CriticalEmbedding.SignedPencils.P02
