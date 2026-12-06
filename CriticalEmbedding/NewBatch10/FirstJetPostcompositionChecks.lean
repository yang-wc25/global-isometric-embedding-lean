module

import CriticalEmbedding.NewBatch10.FirstJetPostcomposition
import CriticalEmbedding.Coefficients.Continuation.RectangularSchurNormal

open CriticalEmbedding.NewBatch10 CriticalEmbedding.Coefficients.Continuation

set_option pp.deepTerms true

example {X : Type*} {Y : Type*} {Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (ρ : Y → Z) (y : Y) (D : X →L[ℝ] Y) (hρ : ContDiffAt ℝ 2 ρ y)
    (R : Z →L[ℝ] Y) (hR : (fderiv ℝ ρ y).comp R = ContinuousLinearMap.id ℝ Z) :
    Function.Surjective
      (fderiv ℝ (fun j : Y × (X →L[ℝ] Y) ↦
        (ρ j.1, (fderiv ℝ ρ j.1).comp j.2)) (y, D)) := by
  exact surjective_fderiv_firstJet_postcomp_of_rightInverse ρ y D hρ R hR

example {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {r m n : ℕ}
    (z : RectPivotData r m n × RectBlock m n) (hz : z ∈ rectangularPivotOpen r m n)
    (D : X →L[ℝ] (RectPivotData r m n × RectBlock m n)) :
    Function.Surjective
      (fderiv ℝ (fun j : (RectPivotData r m n × RectBlock m n) ×
          (X →L[ℝ] (RectPivotData r m n × RectBlock m n)) ↦
        (rectangularNormal j.1, (fderiv ℝ rectangularNormal j.1).comp j.2)) (z, D)) := by
  have hρ : ContDiffAt ℝ 2 rectangularNormal z :=
    ((contDiffOn_rectangularNormal r m n).contDiffAt
      ((isOpen_rectangularPivot r m n).mem_nhds hz)).of_le (by simp)
  let R := ContinuousLinearMap.inr ℝ (RectPivotData r m n) (RectBlock m n)
  have hR : (fderiv ℝ rectangularNormal z).comp R = ContinuousLinearMap.id ℝ (RectBlock m n) := by
    apply ContinuousLinearMap.ext
    intro v
    exact fderiv_rectangularNormal_vertical z hz v
  exact surjective_fderiv_firstJet_postcomp_of_rightInverse rectangularNormal z D hρ R hR

example :
    let V := Fin 0 → ℝ
    let ρ : V → V := fun _ ↦ 0
    let D : V →L[ℝ] V := 0
    Function.Surjective
      (fderiv ℝ (fun j : V × (V →L[ℝ] V) ↦
        (ρ j.1, (fderiv ℝ ρ j.1).comp j.2)) ((0 : V), D)) := by
  intro V ρ D
  have hρ : ContDiffAt ℝ 2 ρ (0 : V) := contDiffAt_const
  have hR : (fderiv ℝ ρ (0 : V)).comp (0 : V →L[ℝ] V) = ContinuousLinearMap.id ℝ V := by
    apply ContinuousLinearMap.ext
    intro v
    exact Subsingleton.elim _ _
  exact surjective_fderiv_firstJet_postcomp_of_rightInverse ρ (0 : V) D hρ 0 hR

example :
    let ρ : ℝ → ℝ := fun t ↦ t + t ^ 2
    let I := ContinuousLinearMap.id ℝ ℝ
    let Φ := fun j : ℝ × (ℝ →L[ℝ] ℝ) ↦ (ρ j.1, (fderiv ℝ ρ j.1).comp j.2)
    Function.Surjective (fderiv ℝ Φ (0, I)) ∧ ((fderiv ℝ Φ (0, I) (1, 0)).2) 1 = 2 := by
  intro ρ I Φ
  let C := ℝ →L[ℝ] ℝ
  have hρ : ContDiffAt ℝ 2 ρ 0 := (contDiff_id.add (contDiff_id.pow 2)).contDiffAt
  let T : ℝ →L[ℝ] C := I.smulRight I
  have hlin (t : ℝ) : HasFDerivAt (fun s : ℝ ↦ s • I) T t := T.hasFDerivAt
  have hder : fderiv ℝ ρ = fun t : ℝ ↦ I + (t • I + t • I) := by
    funext t
    have hi : HasFDerivAt (id : ℝ → ℝ) I t := hasFDerivAt_id t
    have hsq := (hlin t).clm_apply hi
    change fderiv ℝ (fun s : ℝ ↦ s + s ^ 2) t = _
    simp only [pow_two]
    apply ContinuousLinearMap.ext
    intro u
    have hu := DFunLike.congr_fun (hi.add hsq).fderiv u
    change fderiv ℝ (fun s : ℝ ↦ s + s * s) t u = u + (t * u + u * t) at hu
    change fderiv ℝ (fun s : ℝ ↦ s + s * s) t u = u + (t * u + t * u)
    exact hu.trans (by rw [mul_comm u t])
  have hR : (fderiv ℝ ρ 0).comp I = ContinuousLinearMap.id ℝ ℝ := by
    rw [hder]
    apply ContinuousLinearMap.ext
    intro v
    change v + (0 * v + 0 * v) = v
    simp
  refine ⟨surjective_fderiv_firstJet_postcomp_of_rightInverse ρ 0 I hρ I hR, ?_⟩
  have hB : HasFDerivAt (fderiv ℝ ρ) (T + T) 0 := by
    rw [hder]
    exact ((hlin 0).add (hlin 0)).const_add I
  let fstL := ContinuousLinearMap.fst ℝ ℝ C
  let sndL := ContinuousLinearMap.snd ℝ ℝ C
  have hfst : HasFDerivAt (Prod.fst : ℝ × C → ℝ) fstL (0, I) := hasFDerivAt_fst
  have hsnd : HasFDerivAt (Prod.snd : ℝ × C → C) sndL (0, I) := hasFDerivAt_snd
  have h₀ : HasFDerivAt ρ (fderiv ℝ ρ 0) 0 :=
    (hρ.differentiableAt (by simp)).hasFDerivAt
  have hval : HasFDerivAt (fun j : ℝ × C ↦ ρ j.1) ((fderiv ℝ ρ 0).comp fstL) (0, I) :=
    h₀.comp (f := (Prod.fst : ℝ × C → ℝ)) (0, I) hfst
  have hop : HasFDerivAt (fun j : ℝ × C ↦ fderiv ℝ ρ j.1) ((T + T).comp fstL) (0, I) :=
    hB.comp (f := (Prod.fst : ℝ × C → ℝ)) (0, I) hfst
  have hjet := (hval.prodMk (hop.clm_comp hsnd)).fderiv
  calc
    ((fderiv ℝ Φ (0, I) (1, 0)).2) 1 =
        (fderiv ℝ ρ 0) 0 + (1 * 1 + 1 * 1) :=
      congrArg (fun Q : (ℝ × C) →L[ℝ] (ℝ × C) ↦ ((Q (1, 0)).2) 1) hjet
    _ = 0 + (1 * 1 + 1 * 1) :=
      congrArg (fun v : ℝ ↦ v + (1 * 1 + 1 * 1)) (map_zero (fderiv ℝ ρ 0))
    _ = 2 := by norm_num

#print CriticalEmbedding.NewBatch10.surjective_fderiv_firstJet_postcomp_of_rightInverse
#print axioms CriticalEmbedding.NewBatch10.surjective_fderiv_firstJet_postcomp_of_rightInverse
