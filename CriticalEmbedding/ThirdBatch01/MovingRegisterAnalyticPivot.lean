module

public import CriticalEmbedding.ThirdBatch01.MovingRegisterKernel
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
import Mathlib.Tactic.Abel

/-!
# Analytic coordinates on a moving register pivot

On a fixed minor chart we keep the entries outside its principal row block
and read the restriction to the actual selected columns. The inverse uses
the same basic matrix throughout. Both coordinates use ordinary transpose.
-/

@[expose] public section

namespace CriticalEmbedding.ThirdBatch01

open Matrix Set
open scoped Matrix.Norms.Frobenius

private abbrev rpSym (K I : Type*) [Field K] [Fintype I] [DecidableEq I] :=
  selfAdjointMatricesSubmodule (1 : Matrix I I K)

private def rpSymPull {K I J : Type*} [Field K] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (U : Matrix I J K) :
    rpSym K I →ₗ[K] rpSym K J :=
  ((registerFormPullback U).domRestrict _).codRestrict _ fun Q => by
    have h := Q.property
    simp only [rpSym, mem_selfAdjointMatricesSubmodule, Matrix.IsSelfAdjoint,
      Matrix.IsAdjointPair, Matrix.mul_one, Matrix.one_mul] at h ⊢
    change (U.transpose * Q.val * U).transpose = U.transpose * Q.val * U
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, h, Matrix.mul_assoc]

private theorem rpSymComp {K I J H : Type*} [Field K]
    [Fintype I] [Fintype J] [Fintype H] [DecidableEq I] [DecidableEq J] [DecidableEq H]
    (U : Matrix I J K) (V : Matrix J H K) (Q : rpSym K I) :
    rpSymPull V (rpSymPull U Q) = rpSymPull (U * V) Q := by
  apply Subtype.ext
  change V.transpose * (U.transpose * Q.val * U) * V = (U * V).transpose * Q.val * (U * V)
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]

private theorem rpSymOne {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (Q : rpSym K I) : rpSymPull (1 : Matrix I I K) Q = Q := by
  apply Subtype.ext
  change (1 : Matrix I I K).transpose * Q.val * 1 = Q.val
  simp

section PivotAnalytic

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Pass from the ambient analytic representative to a fixed subspace. -/
private theorem rpAnalyticSubmodule {V : Type*} [NormedAddCommGroup V]
    [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V] (S : Submodule 𝕜 V)
    {f : X → S} {x : X} (h : AnalyticAt 𝕜 (fun y => (f y : V)) x) :
    AnalyticAt 𝕜 f x := by
  let j := S.subtypeL
  have hj : j.HasLeftInverse :=
    ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional
      (show Function.Injective j from Subtype.val_injective)
  have heq : (hj.leftInverse ∘ fun y => (f y : V)) = f :=
    funext fun y => hj.leftInverse_leftInverse (f y)
  rw [← heq]
  exact (hj.leftInverse.analyticAt (f x : V)).comp (f := fun y : X => (f y : V)) h

private theorem rpAnalyticVal {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    (S : Submodule 𝕜 V) {f : X → S} {x : X} (h : AnalyticAt 𝕜 f x) :
    AnalyticAt 𝕜 (fun y => (f y : V)) x :=
  (S.subtypeL.analyticAt (f x)).comp (f := f) h

private theorem rpAnalyticMatrixMul {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    {f : X → Matrix I J 𝕜} {g : X → Matrix J K 𝕜} {x : X}
    (hf : AnalyticAt 𝕜 f x) (hg : AnalyticAt 𝕜 g x) :
    AnalyticAt 𝕜 (fun y => f y * g y) x := by
  let B : Matrix I J 𝕜 →ₗ[𝕜] Matrix J K 𝕜 →ₗ[𝕜] Matrix I K 𝕜 :=
    mulLinearMap 𝕜
  exact (B.toContinuousBilinearMap.analyticAt_bilinear (f x, g x)).comp
    (f := fun y => (f y, g y)) (hf.prod hg)

/-- Ordinary transpose here is linear over the scalar field, including ℂ. -/
private theorem rpAnalyticPullback {I J : Type*} [Fintype I] [Fintype J]
    {u : X → Matrix I J 𝕜} {q : X → Matrix I I 𝕜} {x : X}
    (hu : AnalyticAt 𝕜 u x) (hq : AnalyticAt 𝕜 q x) :
    AnalyticAt 𝕜 (fun y => registerFormPullback (u y) (q y)) x := by
  have ht : AnalyticAt 𝕜 (fun y => (u y).transpose) x :=
    ((Matrix.transposeLinearEquiv I J 𝕜 𝕜).toContinuousLinearEquiv.analyticAt (u x)).comp hu
  exact rpAnalyticMatrixMul (rpAnalyticMatrixMul ht hq) hu

private theorem rpAnalyticSubmatrix {I J I' J' : Type*}
    [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
    (a : I' → I) (b : J' → J) {f : X → Matrix I J 𝕜} {x : X}
    (hf : AnalyticAt 𝕜 f x) : AnalyticAt 𝕜 (fun y => (f y).submatrix a b) x := by
  let T : Matrix I J 𝕜 →ₗ[𝕜] Matrix I' J' 𝕜 :=
    { toFun := fun A => A.submatrix a b
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact (T.toContinuousLinearMap.analyticAt (f x)).comp hf

private theorem rpAnalyticLeft {M N : Type*} [Fintype M] [Fintype N] {r : ℕ}
    (i : Fin r ↪ M) (j : Fin r ↪ N) (E : Matrix (Fin r) M 𝕜)
    {f : X → Matrix M N 𝕜} {x : X} (hf : AnalyticAt 𝕜 f x)
    (hdet : ((f x).submatrix i j).det ≠ 0) :
    AnalyticAt 𝕜 (fun y => ((f y).submatrix i j)⁻¹ * E) x := by
  have hP := rpAnalyticSubmatrix i j hf
  have hu : IsUnit ((f x).submatrix i j) :=
    ((f x).submatrix i j).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdet)
  have hi : AnalyticAt 𝕜 (fun y => ((f y).submatrix i j)⁻¹) x := by
    simp_rw [Matrix.nonsing_inv_eq_ringInverse]
    exact (analyticOnNhd_inverse (𝕜 := 𝕜) _ hu).comp
      (f := fun y => (f y).submatrix i j) hP
  exact rpAnalyticMatrixMul hi (analyticAt_const (v := E))

end PivotAnalytic

set_option maxHeartbeats 800000 in
/-- On a single moving pivot chart the actual restriction has a fixed complement and
an analytic inverse. Its rank tests use the selected-column form at every threshold. -/
theorem registerRestrictionAnalyticPivotChart {𝕜 M N : Type*} [RCLike 𝕜]
    [Fintype M] [Fintype N] [DecidableEq M] {r : ℕ}
    (i : Fin r ↪ M) (j : Fin r ↪ N) :
    let Aspace := Matrix M N 𝕜
    let S := selfAdjointMatricesSubmodule (1 : Matrix M M 𝕜)
    let T := selfAdjointMatricesSubmodule (1 : Matrix (Fin r) (Fin r) 𝕜)
    let E := (1 : Matrix M M 𝕜).submatrix (Equiv.refl M) i
    let Z := LinearMap.ker ((registerFormPullback E).domRestrict S)
    let C := fun A : Aspace => A.submatrix id j
    let L := fun A : Aspace => (A.submatrix i j)⁻¹ * E.transpose
    let U := {x : Aspace × S | (x.1.submatrix i j).det ≠ 0}
    let V := {w : Aspace × Z × T | (w.1.submatrix i j).det ≠ 0}
    ∃ e : OpenPartialHomeomorph (Aspace × S) (Aspace × Z × T),
      e.source = U ∧ e.target = V ∧
      AnalyticOnNhd 𝕜 e Set.univ ∧ AnalyticOnNhd 𝕜 e.symm V ∧
      (∀ x : Aspace × S,
        (e x).1 = x.1 ∧
        ((e x).2.1.val : Matrix M M 𝕜) =
          x.2.val - registerFormPullback E.transpose (registerFormPullback E x.2.val) ∧
        (e x).2.2.val = registerFormPullback (C x.1) x.2.val) ∧
      (∀ w ∈ V,
        (e.symm w).1 = w.1 ∧
        (e.symm w).2.val = w.2.1.val.val +
          registerFormPullback (L w.1)
            (w.2.2.val - registerFormPullback (C w.1) w.2.1.val.val)) ∧
      ∀ k : ℕ, e '' {x : Aspace × S | x ∈ U ∧ x.1.rank = r ∧
        (registerFormPullback x.1 x.2.val).rank ≤ k} =
        {w : Aspace × Z × T | w ∈ V ∧ w.1.rank = r ∧ w.2.2.val.rank ≤ k} := by
  let Aspace := Matrix M N 𝕜
  let S := rpSym 𝕜 M
  let T := rpSym 𝕜 (Fin r)
  let E := (1 : Matrix M M 𝕜).submatrix (Equiv.refl M) i
  let Z := LinearMap.ker ((registerFormPullback E).domRestrict S)
  let P := fun A : Aspace => A.submatrix i j
  let C := fun A : Aspace => A.submatrix id j
  let L := fun A : Aspace => (P A)⁻¹ * E.transpose
  let U := {x : Aspace × S | (P x.1).det ≠ 0}
  let V := {w : Aspace × Z × T | (P w.1).det ≠ 0}
  let p : S →ₗ[𝕜] T := rpSymPull E
  let J : T →ₗ[𝕜] S := rpSymPull E.transpose
  let read := fun A : Aspace => rpSymPull (C A)
  let lift := fun A : Aspace => rpSymPull (L A)
  have hEt : E.transpose = (1 : Matrix M M 𝕜).submatrix i (Equiv.refl M) := by
    simp only [E, Matrix.transpose_submatrix, Matrix.transpose_one]
  have hEE : E.transpose * E = 1 := by
    rw [hEt]
    exact (Matrix.one_submatrix_mul i (Equiv.refl M) E).trans (Matrix.submatrix_one_embedding i)
  have hEC (A : Aspace) : E.transpose * C A = P A := by
    rw [hEt]
    exact Matrix.one_submatrix_mul i (Equiv.refl M) (C A)
  have hpJ (D : T) : p (J D) = D := by
    change rpSymPull E (rpSymPull E.transpose D) = D
    rw [rpSymComp, hEE, rpSymOne]
  let ρ : S →ₗ[𝕜] Z := (LinearMap.id - J.comp p).codRestrict Z fun Q => by
    have h : p (Q - J (p Q)) = 0 := by rw [map_sub, hpJ, sub_self]
    exact congrArg (fun d : T => d.val) h
  have hρz (z : Z) : ρ z.val = z := by
    apply Subtype.ext
    have hz : p z.val = 0 := Subtype.ext z.property
    change z.val - J (p z.val) = z.val
    rw [hz, map_zero, sub_zero]
  have hρJ (D : T) : ρ (J D) = 0 := by
    apply Subtype.ext
    change J D - J (p (J D)) = 0
    rw [hpJ, sub_self]
  have hliftJ (A : Aspace) (D : T) : lift A D = J (rpSymPull (P A)⁻¹ D) :=
    (rpSymComp (P A)⁻¹ E.transpose D).symm
  have hreadJ (A : Aspace) (D : T) : read A (J D) = rpSymPull (P A) D := by
    change rpSymPull (C A) (rpSymPull E.transpose D) = rpSymPull (P A) D
    rw [rpSymComp, hEC]
  have hreadLift (A : Aspace) (hA : (P A).det ≠ 0) (D : T) : read A (lift A D) = D := by
    rw [hliftJ, hreadJ, rpSymComp, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA), rpSymOne]
  have hliftReadJ (A : Aspace) (hA : (P A).det ≠ 0) (D : T) : lift A (read A (J D)) = J D := by
    rw [hliftJ, hreadJ, rpSymComp (P A) (P A)⁻¹ D,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA), rpSymOne]
  let Φ := fun x : Aspace × S => (x.1, ρ x.2, read x.1 x.2)
  let Ψ := fun w : Aspace × Z × T =>
    (w.1, w.2.1.val + lift w.1 (w.2.2 - read w.1 w.2.1.val))
  have hleft (x : Aspace × S) (hx : x ∈ U) : Ψ (Φ x) = x := by
    rcases x with ⟨A, Q⟩
    refine Prod.ext rfl ?_
    change Q - J (p Q) + lift A (read A Q - read A (Q - J (p Q))) = Q
    have hd : read A Q - read A (Q - J (p Q)) = read A (J (p Q)) := by
      rw [map_sub]
      abel
    rw [hd, hliftReadJ A hx, sub_add_cancel]
  have hright (w : Aspace × Z × T) (hw : w ∈ V) : Φ (Ψ w) = w := by
    rcases w with ⟨A, z, D⟩
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · change ρ (z.val + lift A (D - read A z.val)) = z
      rw [map_add, hρz, hliftJ, hρJ, add_zero]
    · change read A (z.val + lift A (D - read A z.val)) = D
      rw [map_add, hreadLift A hw]
      abel
  have hΦ : AnalyticOnNhd 𝕜 Φ univ := by
    intro x _
    have ha : AnalyticAt 𝕜 (fun y : Aspace × S => y.1) x := analyticAt_fst
    have hq : AnalyticAt 𝕜 (fun y : Aspace × S => y.2) x := analyticAt_snd
    have hqv := rpAnalyticVal S hq
    have hpQ := rpAnalyticPullback (u := fun _ : Aspace × S => E) analyticAt_const hqv
    have hJpQ := rpAnalyticPullback (u := fun _ : Aspace × S => E.transpose) analyticAt_const hpQ
    have hρS := rpAnalyticSubmodule S (f := fun y : Aspace × S => (ρ y.2).val) (hqv.sub hJpQ)
    have hρ := rpAnalyticSubmodule Z (f := fun y : Aspace × S => ρ y.2) hρS
    have hc := rpAnalyticSubmatrix id j ha
    have hd := rpAnalyticSubmodule T (f := fun y : Aspace × S => read y.1 y.2)
      (rpAnalyticPullback hc hqv)
    exact ha.prod (hρ.prod hd)
  have hΨ : AnalyticOnNhd 𝕜 Ψ V := by
    intro w hw
    have ha : AnalyticAt 𝕜 (fun y : Aspace × Z × T => y.1) w := analyticAt_fst
    have hrest : AnalyticAt 𝕜 (fun y : Aspace × Z × T => y.2) w := analyticAt_snd
    have hz : AnalyticAt 𝕜 (fun y : Aspace × Z × T => y.2.1) w :=
      analyticAt_fst.comp hrest
    have hd : AnalyticAt 𝕜 (fun y : Aspace × Z × T => y.2.2) w :=
      analyticAt_snd.comp hrest
    have hzS := rpAnalyticVal Z hz
    have hzM := rpAnalyticVal S hzS
    have hdM := rpAnalyticVal T hd
    have hc := rpAnalyticSubmatrix id j ha
    have hl := rpAnalyticLeft i j E.transpose ha hw
    have hval := hzM.add (rpAnalyticPullback hl (hdM.sub (rpAnalyticPullback hc hzM)))
    have hQ : AnalyticAt 𝕜 (fun y : Aspace × Z × T => (Ψ y).2) w :=
      rpAnalyticSubmodule S (f := fun y : Aspace × Z × T => (Ψ y).2) hval
    exact ha.prod hQ
  have hU₀ : IsOpen {A : Aspace | (P A).det ≠ 0} :=
    isOpen_ne_fun ((continuous_id.matrix_submatrix i j).matrix_det) continuous_const
  let e : OpenPartialHomeomorph (Aspace × S) (Aspace × Z × T) := {
    toFun := Φ
    invFun := Ψ
    source := U
    target := V
    map_source' := fun _ hx => hx
    map_target' := fun _ hw => hw
    left_inv' := hleft
    right_inv' := hright
    open_source := hU₀.preimage continuous_fst
    open_target := hU₀.preimage continuous_fst
    continuousOn_toFun := hΦ.continuousOn.mono (subset_univ U)
    continuousOn_invFun := hΨ.continuousOn }
  refine ⟨e, rfl, rfl, hΦ, hΨ, fun _ => ⟨rfl, rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩, ?_⟩
  have hrank (A : Aspace) (hA : (P A).det ≠ 0) (hr : A.rank = r) (Q : S) :
      (registerFormPullback A Q.val).rank = (read A Q).val.rank := by
    obtain ⟨_, _, _, _, _, htest, _, _, _⟩ := registerRestrictionAtPivot A i j hA hr.le
    exact (htest Q.val).2
  intro k
  ext w
  constructor
  · rintro ⟨x, ⟨hx, hr, hk⟩, rfl⟩
    exact ⟨hx, hr, (hrank x.1 hx hr x.2).ge.trans hk⟩
  · rintro ⟨hw, hr, hk⟩
    have hreadΨ : read w.1 (Ψ w).2 = w.2.2 := by
      change read w.1 (w.2.1.val + lift w.1 (w.2.2 - read w.1 w.2.1.val)) = w.2.2
      rw [map_add, hreadLift w.1 hw]
      abel
    refine ⟨Ψ w, ⟨hw, hr, ?_⟩, hright w hw⟩
    change (registerFormPullback w.1 (Ψ w).2.val).rank ≤ k
    rw [hrank w.1 hw hr (Ψ w).2, hreadΨ]
    exact hk

end CriticalEmbedding.ThirdBatch01
