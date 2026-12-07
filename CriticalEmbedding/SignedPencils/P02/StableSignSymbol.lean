import CriticalEmbedding.SignedPencils.P02.ProjectorGrothendieck
import CriticalEmbedding.SignedPencils.P02.ComplexTautologicalLine

/-! # The equivariant matrix symbol on the covering sphere

An annihilator of the reduced sign line gives an actual continuous invertible
matrix on the sphere, with sign on precisely the first `N` source coordinates.
Both the symbol and its inverse are constructed, so a Toeplitz parametrix can
use the inverse symbol directly (TeX 1657–1669).
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

open Metric InnerProductSpace FiniteProjectorBundle

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- From a relation in the additive group of actual projection bundles obtain
continuous operators in both directions, pointwise inverse to each other.
The trivial source and target summands are the same finite-dimensional space. -/
theorem exists_stableSignSymbol (N : ℕ)
    (h : N • (kClass (complexTautologicalLine H) -
      kClass (trivial (B := ProjectiveTestPlane H) ℂ)) = 0) :
    ∃ T : FiniteProjectorBundle.{0,0} (ProjectiveTestPlane H),
    ∃ U V : sphere (0 : H) 1 →
      (((Fin N → ℂ) × T.space) →L[ℂ] ((Fin N → ℂ) × T.space)),
      Continuous U ∧ Continuous V ∧
      (∀ z, (V z).comp (U z) = 1) ∧ (∀ z, (U z).comp (V z) = 1) ∧
      ∀ z a w, U (-z) (-a, w) = U z (a, w) := by
  let L := complexTautologicalLine H
  let I : FiniteProjectorBundle (ProjectiveTestPlane H) := trivial ℂ
  have he : kClass (L.copies N) = kClass (I.copies N) := by
    rw [kClass_copies, kClass_copies]
    rw [smul_sub, sub_eq_zero] at h
    exact h
  obtain ⟨T, ⟨f⟩⟩ := (kClass_eq_iff_stableTrivial (L.copies N) (I.copies N)).mp he
  let q (z : sphere (0 : H) 1) := Quotient.mk (antipodalSetoid H) z
  have hq : Continuous q := continuous_quotient_mk'
  have hqneg (z : sphere (0 : H) 1) : q (-z) = q z := Quotient.sound (Or.inr rfl)
  let J (z : sphere (0 : H) 1) : ((Fin N → ℂ) × T.space) →L[ℂ] ((Fin N → H) × T.space) :=
    (ContinuousLinearMap.piMap (fun _ : Fin N => ContinuousLinearMap.toSpanSingleton ℂ z.val)).prodMap 1
  let R (z : sphere (0 : H) 1) : ((Fin N → H) × T.space) →L[ℂ] ((Fin N → ℂ) × T.space) :=
    (ContinuousLinearMap.piMap (fun _ : Fin N => innerSL ℂ z.val)).prodMap 1
  have hJ : Continuous J := by
    apply continuous_clm_apply.mpr
    intro x
    exact (continuous_pi fun i => (continuous_const (y := x.1 i)).smul continuous_subtype_val).prodMk
      (continuous_const (y := x.2))
  have hR : Continuous R := by
    apply continuous_clm_apply.mpr
    intro x
    exact (continuous_pi fun i => continuous_subtype_val.inner (continuous_const (y := x.1 i))).prodMk
      (continuous_const (y := x.2))
  have hRJ (z : sphere (0 : H) 1) (x : (Fin N → ℂ) × T.space) : R z (J z x) = x := by
    apply Prod.ext
    · funext i
      change inner ℂ z.val (x.1 i • z.val) = x.1 i
      simp [inner_smul_right]
    · rfl
  have hJR (z : sphere (0 : H) 1) (x : (Fin N → H) × T.space) :
      J z (R z x) = ((L.copies N).directSum (trivial T.space)).projection (q z) x := rfl
  let U (z : sphere (0 : H) 1) := (f.forward (q z)).comp (J z)
  let V (z : sphere (0 : H) 1) := (R z).comp (f.backward (q z))
  refine ⟨T, U, V, (f.continuous_forward.comp hq).clm_comp hJ,
    hR.clm_comp (f.continuous_backward.comp hq), ?_, ?_, ?_⟩
  · intro z
    apply ContinuousLinearMap.ext
    intro x
    have he := DFunLike.congr_fun (f.left_inv (q z)) (J z x)
    change R z (f.backward (q z) (f.forward (q z) (J z x))) = x
    change f.backward (q z) (f.forward (q z) (J z x)) = _ at he
    calc
      _ = R z (J z (R z (J z x))) :=
        congrArg (fun y : (Fin N → H) × T.space => R z y) (he.trans (hJR z (J z x)).symm)
      _ = R z (J z x) := hRJ z (R z (J z x))
      _ = x := hRJ z x
  · intro z
    apply ContinuousLinearMap.ext
    intro x
    change f.forward (q z) (J z (R z (f.backward (q z) x))) = x
    have hs := DFunLike.congr_fun (f.source_support (q z)) (f.backward (q z) x)
    change f.forward (q z) (((L.copies N).directSum (trivial T.space)).projection
      (q z) (f.backward (q z) x)) = f.forward (q z) (f.backward (q z) x) at hs
    have he : f.forward (q z) (f.backward (q z) x) =
        ((I.copies N).directSum (trivial T.space)).projection (q z) x :=
      DFunLike.congr_fun (f.right_inv (q z)) x
    have hp : ((I.copies N).directSum (trivial T.space)).projection (q z) x = x := by
      apply Prod.ext
      · funext i
        rfl
      · rfl
    exact (congrArg (fun y : (Fin N → H) × T.space => f.forward (q z) y)
      (hJR z (f.backward (q z) x))).trans (hs.trans (he.trans hp))
  · intro z a w
    change f.forward (q (-z)) (J (-z) (-a,w)) = f.forward (q z) (J z (a,w))
    rw [hqneg]
    apply congrArg (f.forward (q z))
    apply Prod.ext
    · funext i
      change -(a i) • (-z.val) = a i • z.val
      simp
    · rfl

end CriticalEmbedding.SignedPencils.P02
