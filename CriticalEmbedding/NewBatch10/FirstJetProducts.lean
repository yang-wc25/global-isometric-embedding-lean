module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

open scoped BigOperators

namespace CriticalEmbedding.NewBatch10

theorem span_firstJets_of_smul {X F ι κ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Finite κ] (s : ι → X → ℝ) (t : κ → X → F) (x : X)
    (hs : ∀ i, DifferentiableAt ℝ (s i) x) (ht : ∀ j, DifferentiableAt ℝ (t j) x)
    (hscalar : Submodule.span ℝ (Set.range fun i ↦ (s i x, fderiv ℝ (s i) x)) = ⊤)
    (hvector : Submodule.span ℝ (Set.range fun j ↦ t j x) = ⊤) :
    Submodule.span ℝ (Set.range fun p : ι × κ ↦
      (s p.1 x • t p.2 x, fderiv ℝ (fun y ↦ s p.1 y • t p.2 y) x)) = ⊤ := by
  classical
  let : Fintype κ := Fintype.ofFinite κ
  let jet (p : ι × κ) : F × (X →L[ℝ] F) :=
    (s p.1 x • t p.2 x, fderiv ℝ (fun y ↦ s p.1 y • t p.2 y) x)
  let U : Submodule ℝ (F × (X →L[ℝ] F)) := Submodule.span ℝ (Set.range jet)
  change U = ⊤

  let scalarValue := LinearMap.fst ℝ ℝ (X →L[ℝ] ℝ)
  let scalarDeriv := LinearMap.snd ℝ ℝ (X →L[ℝ] ℝ)
  let Φ (j : κ) : (ℝ × (X →L[ℝ] ℝ)) →ₗ[ℝ] (F × (X →L[ℝ] F)) :=
    let rankOne : (X →L[ℝ] ℝ) →ₗ[ℝ] (X →L[ℝ] F) :=
      ((ContinuousLinearMap.smulRightL ℝ X F).flip (t j x)).toLinearMap
    (scalarValue.smulRight (t j x)).prod
      (scalarValue.smulRight (fderiv ℝ (t j) x) + rankOne.comp scalarDeriv)
  have hΦ (j : κ) (b : ℝ) (l : X →L[ℝ] ℝ) :
      Φ j (b, l) = (b • t j x, b • fderiv ℝ (t j) x + l.smulRight (t j x)) := by
    apply Prod.ext
    · rfl
    · apply ContinuousLinearMap.ext
      intro h
      rfl
  have hmem (j : κ) (b : ℝ) (l : X →L[ℝ] ℝ) :
      (b • t j x, b • fderiv ℝ (t j) x + l.smulRight (t j x)) ∈ U := by
    have hm : Submodule.map (Φ j)
        (Submodule.span ℝ (Set.range fun i ↦ (s i x, fderiv ℝ (s i) x))) ≤ U := by
      apply (Submodule.map_span_le (Φ j) _ U).mpr
      rintro _ ⟨i, rfl⟩
      rw [hΦ, ← fderiv_fun_smul (hs i) (ht j)]
      exact Submodule.subset_span (show jet (i, j) ∈ Set.range jet from ⟨(i, j), rfl⟩)
    rw [hscalar] at hm
    exact hm ⟨(b, l), trivial, hΦ j b l⟩

  let T : (κ → ℝ) →ₗ[ℝ] F := Fintype.linearCombination ℝ (fun j ↦ t j x)
  have hT : Function.Surjective T :=
    (span_range_eq_top_iff_surjective_fintypeLinearCombination ℝ (fun j ↦ t j x)).mp hvector
  let : FiniteDimensional ℝ F := FiniteDimensional.of_surjective T hT
  let A : (κ → ℝ) →L[ℝ] F := LinearMap.toContinuousLinearMap T
  have hA : A.range = ⊤ := LinearMap.range_eq_top.mpr hT
  obtain ⟨R, hAR⟩ := A.exists_rightInverse_of_surjective hA
  have hR (q : F) : (∑ j, (R q) j • t j x) = q := by
    calc
      (∑ j, (R q) j • t j x) = T (R q) :=
        (Fintype.linearCombination_apply ℝ (fun j ↦ t j x) (R q)).symm
      _ = q := DFunLike.congr_fun hAR q

  apply top_unique
  rintro ⟨v, D⟩ _
  let a : κ → ℝ := R v
  let B : X →L[ℝ] F := ∑ j, a j • fderiv ℝ (t j) x
  let D₀ : X →L[ℝ] F := D - B
  let ell (j : κ) : X →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j : (κ → ℝ) →L[ℝ] ℝ).comp (R.comp D₀)
  have hrank : (∑ j, (ell j).smulRight (t j x)) = D₀ := by
    apply ContinuousLinearMap.ext
    intro h
    rw [_root_.sum_apply Finset.univ (fun j ↦ (ell j).smulRight (t j x)) h]
    exact hR (D₀ h)

  let G (j : κ) : F × (X →L[ℝ] F) :=
    (a j • t j x, a j • fderiv ℝ (t j) x + (ell j).smulRight (t j x))
  have hsum : (∑ j, G j) ∈ U := U.sum_mem fun j _ ↦ hmem j (a j) (ell j)
  have heq : (∑ j, G j) = (v, D) := by
    apply Prod.ext
    · change (LinearMap.fst ℝ F (X →L[ℝ] F)) (∑ j, G j) = v
      rw [map_sum]
      exact hR v
    · change (LinearMap.snd ℝ F (X →L[ℝ] F)) (∑ j, G j) = D
      rw [map_sum]
      change (∑ j, (a j • fderiv ℝ (t j) x + (ell j).smulRight (t j x))) = D
      rw [Finset.sum_add_distrib, hrank]
      exact (add_comm B (D - B)).trans (sub_add_cancel D B)
  exact heq ▸ hsum

#print axioms span_firstJets_of_smul

end CriticalEmbedding.NewBatch10
