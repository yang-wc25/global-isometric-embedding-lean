module

public import Mathlib.Analysis.Calculus.ContDiff.Comp

@[expose] public section

namespace CriticalEmbedding.NewBatch10

theorem surjective_fderiv_firstJet_postcomp_of_rightInverse {X : Type*} {Y : Type*} {Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (ρ : Y → Z) (y : Y) (D : X →L[ℝ] Y) (hρ : ContDiffAt ℝ 2 ρ y)
    (R : Z →L[ℝ] Y) (hR : (fderiv ℝ ρ y).comp R = ContinuousLinearMap.id ℝ Z) :
    Function.Surjective
      (fderiv ℝ (fun j : Y × (X →L[ℝ] Y) ↦
        (ρ j.1, (fderiv ℝ ρ j.1).comp j.2)) (y, D)) := by
  let P := Y × (X →L[ℝ] Y)
  let A := fderiv ℝ ρ y
  let B := fderiv ℝ (fderiv ℝ ρ) y
  let fstL := ContinuousLinearMap.fst ℝ Y (X →L[ℝ] Y)
  let sndL := ContinuousLinearMap.snd ℝ Y (X →L[ℝ] Y)
  have hA : HasFDerivAt ρ A y :=
    (hρ.differentiableAt (by simp)).hasFDerivAt
  have hfield : ContDiffAt ℝ 1 (fderiv ℝ ρ) y :=
    hρ.fderiv_right (by decide)
  have hB : HasFDerivAt (fderiv ℝ ρ) B y :=
    (hfield.differentiableAt (by simp)).hasFDerivAt
  have hfst : HasFDerivAt (Prod.fst : P → Y) fstL (y, D) := hasFDerivAt_fst
  have hsnd : HasFDerivAt (Prod.snd : P → (X →L[ℝ] Y)) sndL (y, D) := hasFDerivAt_snd
  have hval : HasFDerivAt (fun j : P ↦ ρ j.1) (A.comp fstL) (y, D) :=
    hA.comp (f := (Prod.fst : P → Y)) (y, D) hfst
  have hop : HasFDerivAt (fun j : P ↦ fderiv ℝ ρ j.1) (B.comp fstL) (y, D) :=
    hB.comp (f := (Prod.fst : P → Y)) (y, D) hfst
  have hjet := (hval.prodMk (hop.clm_comp hsnd)).fderiv
  have happ (u : Y) (L : X →L[ℝ] Y) :
      fderiv ℝ (fun j : P ↦ (ρ j.1, (fderiv ℝ ρ j.1).comp j.2)) (y, D) (u, L) =
        (A u, A.comp L + (B u).comp D) :=
    DFunLike.congr_fun hjet (u, L)
  have hAR (w : Z) : A (R w) = w := DFunLike.congr_fun hR w
  rintro ⟨v, K⟩
  let u := R v
  let L := R.comp (K - (B u).comp D)
  refine ⟨(u, L), ?_⟩
  rw [happ]
  apply Prod.ext
  · exact hAR v
  · apply ContinuousLinearMap.ext
    intro h
    change A (R (K h - B u (D h))) + B u (D h) = K h
    rw [hAR, sub_add_cancel]

#print axioms surjective_fderiv_firstJet_postcomp_of_rightInverse

end CriticalEmbedding.NewBatch10
