import CriticalEmbedding.Installation.NativePolarDifferenceJets
noncomputable section
open CriticalEmbedding.Installation CriticalEmbedding.Installation.NativePolarDifferenceJets
open CriticalEmbedding.Installation.NativeAccelerationJets CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.Installation.PolarGap GlobalEmbedding.NormalPolar
local notation "D" => EuclideanSpace ℝ (Fin 1)
local notation "V" => EuclideanSpace ℝ (Fin 2)

-- Constant frame inclusions may point in different directions. The
-- physical native chart is nonempty and every small positive slope is covered.
example (J : ℕ) : ∃ K > 0, ∃ δ > 0, ∀ μ ∈ Set.Icc 0 δ, ∀ (A W : D →ₗᵢ[ℝ] V),
    let B := A.toContinuousLinearMap + μ • W.toContinuousLinearMap
    let n := (firstJetNormal B).starProjection
    let o := (firstJetNormal A.toContinuousLinearMap).starProjection
    WeightedJetBound J nativeScale (Metric.ball (0:D) 1) (fun _ => n-actualPolarOperator n o) (K*μ) := by
  obtain ⟨K,hK,δ,hδ,h⟩ := exists_projection_polar_difference_jets (n:=1) (N:=2) J 1 1 zero_lt_one zero_le_one
  refine ⟨K,hK,δ,hδ,?_⟩
  intro μ hμ A W B n o
  let O : Set D := Metric.ball 0 1
  have budget (L : D →ₗᵢ[ℝ] V) : WeightedJetBound (J+1) nativeScale O (fun _ => L.toContinuousLinearMap) 1 := by
    refine ⟨zero_le_one,?_⟩
    intro j _ _ _
    cases j with
    | zero => simp
    | succ j => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]
  have z := h μ hμ.1 hμ.2 O Metric.isOpen_ball (fun _ => A.toContinuousLinearMap) (fun _ => W.toContinuousLinearMap)
    contDiffOn_const contDiffOn_const (fun _ _ v => by simp) (budget A) (budget W)
  simpa only [projectionPolarDifference_eq,O,B,n,o] using z.2

#print axioms CriticalEmbedding.Installation.NativePolarDifferenceJets.exists_spatial_polar_difference_jets
#print axioms CriticalEmbedding.Installation.NativePolarDifferenceJets.projectionPolarDifference
#print axioms CriticalEmbedding.Installation.NativePolarDifferenceJets.projectionPolarDifference_eq
#print axioms CriticalEmbedding.Installation.NativePolarDifferenceJets.exists_projection_polar_difference_jets
