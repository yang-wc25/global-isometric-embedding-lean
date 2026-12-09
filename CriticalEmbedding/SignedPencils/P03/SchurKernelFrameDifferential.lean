import CriticalEmbedding.SignedPencils.P03.JointSchurWitnessRows
import CriticalEmbedding.SignedPencils.P03.CubicGoodSheetOpen
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Derivatives in the continued true left and right Schur frames

A fixed pair of algebraic bases is used only to put finite spaces in
Hilbert coordinates. The two kernel graphs are those of the original
bilinear operator and its transpose. Either graph fixes an old vector
exactly if the new operator still kills it.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Set Module Filter Topology GlobalEmbedding.Upgrade
open scoped ContDiff

variable {A B : Type*} [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
  [AddCommGroup B] [Module ℝ B] [FiniteDimensional ℝ B]

private abbrev HC (V : Type*) [AddCommGroup V] [Module ℝ V] := CubicKernelCoordinates V

private def schurCoordinates (V : Type*) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] :
    V ≃ₗ[ℝ] HC V := cubicKernelCoordinatesEquiv V

private def bilinearKernelOperator :
    (A →ₗ[ℝ] B →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (HC A →L[ℝ] HC B) :=
  let d := ((finBasis ℝ B).constr ℝ).symm.trans (WithLp.linearEquiv 2 ℝ (Fin (finrank ℝ B) → ℝ)).symm
  ((schurCoordinates A).arrowCongr d).trans LinearMap.toContinuousLinearMap

private def scalarBilinearOperator :
    (A →ₗ[ℝ] B →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (HC A →L[ℝ] HC B →L[ℝ] ℝ) :=
  let d := ((schurCoordinates B).arrowCongr (LinearEquiv.refl ℝ ℝ)).trans LinearMap.toContinuousLinearMap
  ((schurCoordinates A).arrowCongr d).trans LinearMap.toContinuousLinearMap

private theorem scalarBilinearOperator_apply (Q : A →ₗ[ℝ] B →ₗ[ℝ] ℝ) (x : HC A) (y : HC B) :
    scalarBilinearOperator Q x y = Q ((schurCoordinates A).symm x) ((schurCoordinates B).symm y) := rfl

private theorem bilinearKernelOperator_kills (Q : A →ₗ[ℝ] B →ₗ[ℝ] ℝ) (a : A) (ha : Q a = 0) :
    bilinearKernelOperator Q (schurCoordinates A a) = 0 := by
  let d := ((finBasis ℝ B).constr ℝ).symm.trans (WithLp.linearEquiv 2 ℝ (Fin (finrank ℝ B) → ℝ)).symm
  change d (Q ((schurCoordinates A).symm (schurCoordinates A a))) = 0
  rw [LinearEquiv.symm_apply_apply,ha,map_zero]

private theorem kernelGraph_fixed_of_kills {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (B F : E →L[ℝ] H) (x : B.ker) (h : F x = 0) :
    rankQKernelGraph B F x = (x : E) := by
  have he : rankQBlockN B F x = 0 := by
    change B.range.orthogonalProjectionOnto (F x) = 0
    rw [h,map_zero]
  change (x : E) - rankQRangeSection B ((rankQBlockA B F).inverse (rankQBlockN B F x)) = _
  rw [he,map_zero,map_zero,sub_zero]

def algebraicSchurKernelGraph (Q F : A →ₗ[ℝ] B →ₗ[ℝ] ℝ) (a : Q.ker) : HC A :=
  rankQKernelGraph (bilinearKernelOperator Q) (bilinearKernelOperator F)
    ⟨schurCoordinates A (a : A),bilinearKernelOperator_kills Q _ a.property⟩

theorem algebraicSchurKernelGraph_fixed (Q F : A →ₗ[ℝ] B →ₗ[ℝ] ℝ) (a : Q.ker) (h : F a = 0) :
    algebraicSchurKernelGraph Q F a = cubicKernelCoordinatesEquiv A (a : A) :=
  kernelGraph_fixed_of_kills _ _ _ (bilinearKernelOperator_kills F _ h)

private theorem affineOperatorAlong {Z H : Type*} [AddCommGroup Z] [Module ℝ Z]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (T : Z →ₗ[ℝ] H) (A D : Z) :
    HasDerivAt (fun t : ℝ => T (A+t • D)) (T D) 0 := by
  have hd := (hasDerivAt_const (0 : ℝ) (T A)).add ((hasDerivAt_id (0 : ℝ)).smul_const (T D))
  change HasDerivAt (fun t : ℝ => T A + t • T D) (0 + (1 : ℝ) • T D) 0 at hd
  simpa only [map_add,map_smul,one_smul,zero_add] using hd

private theorem algebraicSchurKernelGraph_along_differentiable (Q D : A →ₗ[ℝ] B →ₗ[ℝ] ℝ)
    (a : Q.ker) : DifferentiableAt ℝ (fun t : ℝ => algebraicSchurKernelGraph Q (Q+t • D) a) 0 := by
  let T := bilinearKernelOperator (A := A) (B := B)
  let k : (T Q).ker := ⟨schurCoordinates A (a : A),bilinearKernelOperator_kills Q _ a.property⟩
  have hg := (kernelGraph_continues_on_equal_rank (T Q) k).2.1.differentiableAt (by simp)
  have hd := affineOperatorAlong T.toLinearMap Q D
  have hg₀ : DifferentiableAt ℝ (fun F => rankQKernelGraph (T Q) F k) (T (Q+(0 : ℝ) • D)) := by
    simpa using hg
  change DifferentiableAt ℝ ((fun F : HC A →L[ℝ] HC B => rankQKernelGraph (T Q) F k) ∘
    (fun t : ℝ => T (Q+t • D))) 0
  exact hg₀.comp 0 hd.differentiableAt

/-- Evaluate any held bilinear reading on the two continued Schur frames.
In the normal equations the reading is the pencil at its tested direction.
In the witness equation it is evaluated at each tested angular variation. -/
def continuedSchurFrameReading (Q F T : A →ₗ[ℝ] B →ₗ[ℝ] ℝ) (a : Q.ker) (b : Q.flip.ker) : ℝ :=
  scalarBilinearOperator T (algebraicSchurKernelGraph Q F a) (algebraicSchurKernelGraph Q.flip F.flip b)

theorem continuedSchurFrameReading_fixed (Q F T : A →ₗ[ℝ] B →ₗ[ℝ] ℝ) (a : Q.ker) (b : Q.flip.ker)
    (ha : F a = 0) (hb : F.flip b = 0) : continuedSchurFrameReading Q F T a b = T a b := by
  unfold continuedSchurFrameReading
  rw [algebraicSchurKernelGraph_fixed _ _ _ ha,algebraicSchurKernelGraph_fixed _ _ _ hb,
    scalarBilinearOperator_apply]
  simp [schurCoordinates]

/-- The derivative contains no corrections from either moving frame.
Their two velocities pair with the original left and right kernels. -/
theorem continuedSchurNormal_hasDerivAt (Q D : A →ₗ[ℝ] B →ₗ[ℝ] ℝ) (a : Q.ker) (b : Q.flip.ker) :
    HasDerivAt (fun t : ℝ => continuedSchurFrameReading Q (Q+t • D) (Q+t • D) a b) (D a b) 0 := by
  let K := fun t : ℝ => algebraicSchurKernelGraph Q (Q+t • D) a
  let V := fun t : ℝ => algebraicSchurKernelGraph Q.flip (Q.flip+t • D.flip) b
  let H := fun t : ℝ => scalarBilinearOperator (Q+t • D)
  have hl : DifferentiableAt ℝ K 0 := algebraicSchurKernelGraph_along_differentiable Q D a
  have hr : DifferentiableAt ℝ V 0 := algebraicSchurKernelGraph_along_differentiable Q.flip D.flip b
  have hd : HasDerivAt H (scalarBilinearOperator D) 0 :=
    affineOperatorAlong (Z := A →ₗ[ℝ] B →ₗ[ℝ] ℝ) (H := HC A →L[ℝ] HC B →L[ℝ] ℝ)
      (scalarBilinearOperator (A := A) (B := B)).toLinearMap Q D
  have he := (hd.clm_apply hl.hasDerivAt).clm_apply hr.hasDerivAt
  have hflip (t : ℝ) : (Q+t • D).flip = Q.flip+t • D.flip := by ext x y; rfl
  have hfun : (fun t : ℝ => continuedSchurFrameReading Q (Q+t • D) (Q+t • D) a b) =
      (fun t : ℝ => H t (K t) (V t)) := by
    funext t
    unfold continuedSchurFrameReading
    rw [hflip]
  rw [hfun]
  have hk : K 0 = schurCoordinates A (a : A) := by
    dsimp only [K]
    rw [zero_smul,add_zero]
    exact algebraicSchurKernelGraph_fixed Q Q a a.property
  have hv : V 0 = schurCoordinates B (b : B) := by
    dsimp only [V]
    rw [zero_smul,add_zero]
    exact algebraicSchurKernelGraph_fixed Q.flip Q.flip b b.property
  have hH : H 0 = scalarBilinearOperator Q := by
    dsimp only [H]
    rw [zero_smul,add_zero]
  apply he.congr_deriv
  rw [hk,hv,hH,ContinuousLinearMap.add_apply]
  simp only [scalarBilinearOperator_apply,LinearEquiv.symm_apply_apply]
  have hl₀ (y : B) : Q a y = 0 := DFunLike.congr_fun a.property y
  have hr₀ (x : A) : Q x b = 0 := DFunLike.congr_fun b.property x
  rw [hl₀,hr₀,add_zero,add_zero]

/-- For a frame-preserving displacement the whole scalar line, and hence
its derivative, is the actual fixed-row variation tested against the
same angular direction. -/
theorem continuedSchurWitness_hasDerivAt (Q D T N : A →ₗ[ℝ] B →ₗ[ℝ] ℝ) (a : Q.ker) (b : Q.flip.ker)
    (ha : D a = 0) (hb : D.flip b = 0) :
    HasDerivAt (fun t : ℝ => continuedSchurFrameReading Q (Q+t • D) (T+t • N) a b) (N a b) 0 := by
  have hfun (t : ℝ) : continuedSchurFrameReading Q (Q+t • D) (T+t • N) a b = T a b + t*(N a b) := by
    rw [continuedSchurFrameReading_fixed]
    · rfl
    · simp [a.property,ha]
    · ext x
      change Q x b + t • D x b = 0
      rw [show Q x b = 0 from DFunLike.congr_fun b.property x,show D x b = 0 from DFunLike.congr_fun hb x]
      simp
  simp_rw [hfun]
  have hd := (hasDerivAt_const (0 : ℝ) (T a b)).add ((hasDerivAt_id (0 : ℝ)).mul_const (N a b))
  change HasDerivAt (fun t : ℝ => T a b + t * (N a b)) (0 + 1 * (N a b)) 0 at hd
  simpa only [one_mul,zero_add] using hd

def schurFramePivot (Q F : A →ₗ[ℝ] B →ₗ[ℝ] ℝ) : Prop :=
  (rankQBlockA (bilinearKernelOperator Q) (bilinearKernelOperator F)).IsInvertible ∧
  (rankQBlockA (bilinearKernelOperator Q.flip) (bilinearKernelOperator F.flip)).IsInvertible

private def kernelSchurCoordinates (Q : A →ₗ[ℝ] B →ₗ[ℝ] ℝ) :
    Q.ker ≃ₗ[ℝ] (bilinearKernelOperator Q).ker where
  toFun a := ⟨schurCoordinates A (a : A),bilinearKernelOperator_kills Q _ a.property⟩
  invFun x := ⟨(schurCoordinates A).symm (x : HC A), by
    let d := ((finBasis ℝ B).constr ℝ).symm.trans (WithLp.linearEquiv 2 ℝ (Fin (finrank ℝ B) → ℝ)).symm
    apply d.injective
    rw [map_zero]
    exact x.property⟩
  left_inv a := Subtype.ext ((schurCoordinates A).symm_apply_apply _)
  right_inv x := Subtype.ext ((schurCoordinates A).apply_symm_apply _)
  map_add' a b := Subtype.ext (map_add _ _ _)
  map_smul' t a := Subtype.ext (map_smul _ _ _)

private def fixedRankOperatorKernelEquiv {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (D T : E →L[ℝ] H) (hp : (rankQBlockA D T).IsInvertible)
    (hr : finrank ℝ T.ker = finrank ℝ D.ker) : D.ker ≃ₗ[ℝ] T.ker where
  toFun x := ⟨rankQKernelGraph D T x,(rankQKernelGraph_mem_ker_iff D T hp x).mpr
    (by rw [schur_zero_of_same_kernel_finrank D T hp hr]; simp)⟩
  invFun y := rankQKernelProjection D (y : E)
  left_inv x := rankQKernelProjection_graph D T x
  right_inv y := Subtype.ext (rankQKernelGraph_projection_of_mem_ker D T hp y y.property)
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_smul' t x := Subtype.ext (map_smul _ _ _)

/-- The continued Schur vector in the differentiated equations is an
isomorphism of the two actual algebraic kernels throughout this
equal-rank pivot. -/
def algebraicSchurKernelEquiv (Q F : A →ₗ[ℝ] B →ₗ[ℝ] ℝ)
    (hp : schurFramePivot Q F) (hr : finrank ℝ F.ker = finrank ℝ Q.ker) :
    Q.ker ≃ₗ[ℝ] F.ker :=
  (kernelSchurCoordinates Q).trans ((fixedRankOperatorKernelEquiv _ _ hp.1
    ((kernelSchurCoordinates F).finrank_eq.symm.trans (hr.trans (kernelSchurCoordinates Q).finrank_eq))).trans
    (kernelSchurCoordinates F).symm)

theorem algebraicSchurKernelEquiv_apply (Q F : A →ₗ[ℝ] B →ₗ[ℝ] ℝ)
    (hp : schurFramePivot Q F) (hr : finrank ℝ F.ker = finrank ℝ Q.ker) (a : Q.ker) :
    (algebraicSchurKernelEquiv Q F hp hr a : A) =
      (cubicKernelCoordinatesEquiv A).symm (algebraicSchurKernelGraph Q F a) := rfl

/-- Both continued bases evaluate the original held bilinear reading, also
when its angular direction differs from the direction of the kernel. -/
theorem continuedSchurFrameReading_at_equal_rank (Q F T : A →ₗ[ℝ] B →ₗ[ℝ] ℝ)
    (hp : schurFramePivot Q F) (hl : finrank ℝ F.ker = finrank ℝ Q.ker)
    (hr : finrank ℝ F.flip.ker = finrank ℝ Q.flip.ker) (a : Q.ker) (b : Q.flip.ker) :
    continuedSchurFrameReading Q F T a b =
      T (algebraicSchurKernelEquiv Q F hp hl a) (algebraicSchurKernelEquiv Q.flip F.flip ⟨hp.2,hp.1⟩ hr b) := by
  exact (scalarBilinearOperator_apply T (algebraicSchurKernelGraph Q F a)
    (algebraicSchurKernelGraph Q.flip F.flip b)).trans
    (congrArg₂ (fun x : A => fun y : B => T x y)
      (algebraicSchurKernelEquiv_apply Q F hp hl a).symm
      (algebraicSchurKernelEquiv_apply Q.flip F.flip ⟨hp.2,hp.1⟩ hr b).symm)

theorem schurFramePivot_self (Q : A →ₗ[ℝ] B →ₗ[ℝ] ℝ) : schurFramePivot Q Q := by
  constructor <;> rw [rankQBlockA_self] <;> exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩

theorem schurFramePivot_isOpen (Q : A →ₗ[ℝ] B →ₗ[ℝ] ℝ) :
    IsOpen {z : HC (A →ₗ[ℝ] B →ₗ[ℝ] ℝ) | schurFramePivot Q ((schurCoordinates _).symm z)} := by
  let e := schurCoordinates (A →ₗ[ℝ] B →ₗ[ℝ] ℝ)
  let D := (bilinearKernelOperator.toLinearMap.comp e.symm.toLinearMap).toContinuousLinearMap
  let T := ((bilinearKernelOperator (A := B) (B := A)).toLinearMap.comp
    (LinearMap.lflip.toLinearMap.comp e.symm.toLinearMap)).toContinuousLinearMap
  exact (ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
    ((rankQBlockA_contDiff (bilinearKernelOperator Q)).continuous.comp D.continuous)).inter
    (ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
      ((rankQBlockA_contDiff (bilinearKernelOperator Q.flip)).continuous.comp T.continuous))

private theorem graph_contDiffAt_pivot {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (B A : V →L[ℝ] H) (x : B.ker) (hp : (rankQBlockA B A).IsInvertible) :
    ContDiffAt ℝ ∞ (fun T => rankQKernelGraph B T x) A := by
  have hi := hp.contDiffAt_map_inverse.comp A (rankQBlockA_contDiff B).contDiffAt
  have hg : ContDiffAt ℝ ∞ (rankQKernelGraph B) A :=
    contDiffAt_const.sub (contDiffAt_const.clm_comp (hi.clm_comp (rankQBlockN_contDiff B).contDiffAt))
  exact hg.clm_apply contDiffAt_const

/-- Smoothness of both genuine graphs and the evaluated reading on a
parameter germ, with finite-dimensional coordinates on the algebraic
bilinear spaces. -/
theorem continuedSchurFrameReading_contDiffAt_pivot {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (z : Z) (Q : A →ₗ[ℝ] B →ₗ[ℝ] ℝ) (F T : Z → A →ₗ[ℝ] B →ₗ[ℝ] ℝ)
    (hF : ContDiffAt ℝ ∞ (fun s => cubicKernelCoordinatesEquiv _ (F s)) z)
    (hT : ContDiffAt ℝ ∞ (fun s => cubicKernelCoordinatesEquiv _ (T s)) z)
    (hp : schurFramePivot Q (F z)) (a : Q.ker) (b : Q.flip.ker) :
    ContDiffAt ℝ ∞ (fun s => continuedSchurFrameReading Q (F s) (T s) a b) z := by
  let E := schurCoordinates (A →ₗ[ℝ] B →ₗ[ℝ] ℝ)
  let left := (bilinearKernelOperator.toLinearMap.comp E.symm.toLinearMap).toContinuousLinearMap
  let right := ((bilinearKernelOperator (A := B) (B := A)).toLinearMap.comp
    (LinearMap.lflip.toLinearMap.comp E.symm.toLinearMap)).toContinuousLinearMap
  let testsLinear : HC (A →ₗ[ℝ] B →ₗ[ℝ] ℝ) →ₗ[ℝ] (HC A →L[ℝ] HC B →L[ℝ] ℝ) :=
    (scalarBilinearOperator (A := A) (B := B)).toLinearMap.comp E.symm.toLinearMap
  let tests : HC (A →ₗ[ℝ] B →ₗ[ℝ] ℝ) →L[ℝ] (HC A →L[ℝ] HC B →L[ℝ] ℝ) :=
    ⟨testsLinear, LinearMap.continuous_of_finiteDimensional
      (E := HC (A →ₗ[ℝ] B →ₗ[ℝ] ℝ)) (F' := HC A →L[ℝ] HC B →L[ℝ] ℝ) testsLinear⟩
  have hl : ContDiffAt ℝ ∞ (fun s => bilinearKernelOperator (F s)) z := by
    have he : (fun s => bilinearKernelOperator (F s)) = left ∘ (fun s => E (F s)) := by
      funext s
      change _ = bilinearKernelOperator (E.symm (E (F s)))
      rw [E.symm_apply_apply]
    rw [he]
    exact left.contDiff.contDiffAt.comp z hF
  have hr : ContDiffAt ℝ ∞ (fun s => bilinearKernelOperator (F s).flip) z := by
    have he : (fun s => bilinearKernelOperator (F s).flip) = right ∘ (fun s => E (F s)) := by
      funext s
      change _ = bilinearKernelOperator (E.symm (E (F s))).flip
      rw [E.symm_apply_apply]
    rw [he]
    exact right.contDiff.contDiffAt.comp z hF
  have ht : ContDiffAt ℝ ∞ (fun s => scalarBilinearOperator (T s)) z := by
    have he : (fun s => scalarBilinearOperator (T s)) = tests ∘ (fun s => E (T s)) := by
      funext s
      change _ = scalarBilinearOperator (E.symm (E (T s)))
      rw [E.symm_apply_apply]
    rw [he]
    have htests : ContDiff ℝ ∞ (fun w : HC (A →ₗ[ℝ] B →ₗ[ℝ] ℝ) => tests w) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
        (E := HC (A →ₗ[ℝ] B →ₗ[ℝ] ℝ)) (F := HC A →L[ℝ] HC B →L[ℝ] ℝ) tests
    exact htests.contDiffAt.comp z hT
  let i : (bilinearKernelOperator Q).ker := ⟨schurCoordinates A a,bilinearKernelOperator_kills Q _ a.property⟩
  let j : (bilinearKernelOperator Q.flip).ker := ⟨schurCoordinates B b,bilinearKernelOperator_kills Q.flip _ b.property⟩
  have hi' := graph_contDiffAt_pivot _ _ i hp.1
  have hj' := graph_contDiffAt_pivot _ _ j hp.2
  have hl' := hi'.comp z hl
  have hr' := hj'.comp z hr
  have hreading := (ht.clm_apply hl').clm_apply hr'
  exact hreading

theorem continuedSchurFrameReading_contDiffAt {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (z : Z) (Q : A →ₗ[ℝ] B →ₗ[ℝ] ℝ) (F T : Z → A →ₗ[ℝ] B →ₗ[ℝ] ℝ)
    (hF : ContDiffAt ℝ ∞ (fun s => cubicKernelCoordinatesEquiv _ (F s)) z)
    (hT : ContDiffAt ℝ ∞ (fun s => cubicKernelCoordinatesEquiv _ (T s)) z)
    (h₀ : F z = Q) (a : Q.ker) (b : Q.flip.ker) :
    ContDiffAt ℝ ∞ (fun s => continuedSchurFrameReading Q (F s) (T s) a b) z :=
  continuedSchurFrameReading_contDiffAt_pivot z Q F T hF hT (h₀.symm ▸ schurFramePivot_self Q) a b

end CriticalEmbedding.SignedPencils.P03
