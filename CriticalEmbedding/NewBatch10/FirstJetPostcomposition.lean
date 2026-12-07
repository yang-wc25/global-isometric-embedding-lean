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

/-- At a fixed base point, a split surjective fiber derivative lifts both the value
and the material derivative of a first jet through a base-dependent map. -/
theorem surjective_fderiv_firstJet_fiberPostcomp_of_rightInverse
    {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (ρ : X × Y → Z) (x : X) (y : Y) (D : X →L[ℝ] Y)
    (hρ : ContDiffAt ℝ 2 ρ (x, y)) (R : Z →L[ℝ] Y)
    (hR : ((fderiv ℝ ρ (x, y)).comp (ContinuousLinearMap.inr ℝ X Y)).comp R =
      ContinuousLinearMap.id ℝ Z) :
    Function.Surjective
      (fderiv ℝ (fun j : Y × (X →L[ℝ] Y) ↦
        (ρ (x, j.1), (fderiv ℝ ρ (x, j.1)).comp
          ((ContinuousLinearMap.id ℝ X).prod j.2))) (y, D)) := by
  let P := Y × (X →L[ℝ] Y)
  let A := fderiv ℝ ρ (x, y)
  let B := fderiv ℝ (fderiv ℝ ρ) (x, y)
  let fstL := ContinuousLinearMap.fst ℝ Y (X →L[ℝ] Y)
  let sndL := ContinuousLinearMap.snd ℝ Y (X →L[ℝ] Y)
  let incl := (0 : P →L[ℝ] X).prod fstL
  let pairL : ((X →L[ℝ] X) × (X →L[ℝ] Y)) →L[ℝ] (X →L[ℝ] X × Y) :=
    (ContinuousLinearMap.prodL ℝ).toContinuousLinearMap
  let dGraph := pairL.comp ((0 : P →L[ℝ] (X →L[ℝ] X)).prod sndL)
  have hA : HasFDerivAt ρ A (x, y) :=
    (hρ.differentiableAt (by simp)).hasFDerivAt
  have hfield : ContDiffAt ℝ 1 (fderiv ℝ ρ) (x, y) :=
    hρ.fderiv_right (by decide)
  have hB : HasFDerivAt (fderiv ℝ ρ) B (x, y) :=
    (hfield.differentiableAt (by simp)).hasFDerivAt
  have hfst : HasFDerivAt (Prod.fst : P → Y) fstL (y, D) := hasFDerivAt_fst
  have hsnd : HasFDerivAt (Prod.snd : P → (X →L[ℝ] Y)) sndL (y, D) := hasFDerivAt_snd
  have hincl : HasFDerivAt (fun j : P ↦ (x, j.1)) incl (y, D) :=
    (hasFDerivAt_const x (y, D)).prodMk hfst
  have hgraph : HasFDerivAt (fun j : P ↦ (ContinuousLinearMap.id ℝ X).prod j.2)
      dGraph (y, D) :=
    pairL.hasFDerivAt.comp (f := fun j : P ↦ (ContinuousLinearMap.id ℝ X, j.2)) (y, D)
      ((hasFDerivAt_const (ContinuousLinearMap.id ℝ X) (y, D)).prodMk hsnd)
  have hval : HasFDerivAt (fun j : P ↦ ρ (x, j.1)) (A.comp incl) (y, D) :=
    hA.comp (f := fun j : P ↦ (x, j.1)) (y, D) hincl
  have hop : HasFDerivAt (fun j : P ↦ fderiv ℝ ρ (x, j.1)) (B.comp incl) (y, D) :=
    hB.comp (f := fun j : P ↦ (x, j.1)) (y, D) hincl
  have hjet := (hval.prodMk (hop.clm_comp hgraph)).fderiv
  have happ (u : Y) (L : X →L[ℝ] Y) :
      fderiv ℝ (fun j : P ↦ (ρ (x, j.1), (fderiv ℝ ρ (x, j.1)).comp
        ((ContinuousLinearMap.id ℝ X).prod j.2))) (y, D) (u, L) =
        (A (0, u), A.comp ((0 : X →L[ℝ] X).prod L) +
          (B (0, u)).comp ((ContinuousLinearMap.id ℝ X).prod D)) :=
    DFunLike.congr_fun hjet (u, L)
  have hAR (w : Z) : A (0, R w) = w := DFunLike.congr_fun hR w
  rintro ⟨v, K⟩
  let u := R v
  let L := R.comp (K - (B (0, u)).comp ((ContinuousLinearMap.id ℝ X).prod D))
  refine ⟨(u, L), ?_⟩
  rw [happ]
  apply Prod.ext
  · exact hAR v
  · apply ContinuousLinearMap.ext
    intro h
    change A (0, R (K h - B (0, u) (h, D h))) + B (0, u) (h, D h) = K h
    rw [hAR, sub_add_cancel]

end CriticalEmbedding.NewBatch10
