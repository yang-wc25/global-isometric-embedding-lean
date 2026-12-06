module

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

open scoped BigOperators

namespace CriticalEmbedding.NewBatch10

theorem hasFDerivAt_firstJet_sum_smul {X F ι : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
    (g : ι → X → F) (x : X) (hg : ∀ i, DifferentiableAt ℝ (g i) x)
    (c₀ : ι → ℝ) :
    HasFDerivAt
      (fun c : ι → ℝ ↦
        ((∑ i, c i • g i x), fderiv ℝ (fun y ↦ ∑ i, c i • g i y) x))
      (LinearMap.toContinuousLinearMap
        (Fintype.linearCombination ℝ (fun i ↦ (g i x, fderiv ℝ (g i) x))))
      c₀ := by
  let j (i : ι) : F × (X →L[ℝ] F) := (g i x, fderiv ℝ (g i) x)
  let Q : (ι → ℝ) →L[ℝ] (F × (X →L[ℝ] F)) :=
    LinearMap.toContinuousLinearMap (Fintype.linearCombination ℝ j)
  let J (c : ι → ℝ) : F × (X →L[ℝ] F) :=
    ((∑ i, c i • g i x), fderiv ℝ (fun y ↦ ∑ i, c i • g i y) x)

  have hmaterial (c : ι → ℝ) :
      fderiv ℝ (fun y ↦ ∑ i, c i • g i y) x = ∑ i, c i • fderiv ℝ (g i) x := by
    calc
      _ = ∑ i, fderiv ℝ (fun y ↦ c i • g i y) x :=
        fderiv_fun_sum (u := Finset.univ) (A := fun i y ↦ c i • g i y)
          (fun i _ ↦ (hg i).const_smul (c i))
      _ = _ := Finset.sum_congr rfl fun i _ ↦ fderiv_fun_const_smul (hg i) (c i)

  have hJ : J = ⇑Q := by
    funext c
    change ((∑ i, c i • g i x), fderiv ℝ (fun y ↦ ∑ i, c i • g i y) x) = Q c
    rw [hmaterial c]
    calc
      _ = ∑ i, (c i • g i x, c i • fderiv ℝ (g i) x) :=
        _root_.prod_mk_sum Finset.univ (fun i ↦ c i • g i x)
          (fun i ↦ c i • fderiv ℝ (g i) x)
      _ = Q c := (Fintype.linearCombination_apply ℝ j c).symm

  change HasFDerivAt J Q c₀
  rw [hJ]
  exact Q.hasFDerivAt

#print axioms hasFDerivAt_firstJet_sum_smul

end CriticalEmbedding.NewBatch10
