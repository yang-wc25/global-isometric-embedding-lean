import CriticalEmbedding.Installation.NativeCircleRowJets

noncomputable section
open scoped Topology ContDiff
open CriticalEmbedding.Installation
open CriticalEmbedding.Installation.NativeCircleRowJets
local notation "D" => EuclideanSpace ℝ (Fin 1)
local notation "V" => EuclideanSpace ℝ (Fin 3)

-- Flat graph, arbitrary amplitude/angle and signed mu, at every grade.
-- Projected old rows vanish, even if the individual circle has nonzero Gram.
example (J : ℕ) (r : {t : ℝ // 0<t}) (L : D →L[ℝ] V) (a θ : D → ℝ) (e p : V)
    (μ A T : ℝ) (v w : D) (ha : ContDiff ℝ (J+1 : ℕ) a) (hθ : ContDiff ℝ (J+1 : ℕ) θ)
    (hne : e ∈ (LinearMap.range L.toLinearMap)ᗮ) (hnp : p ∈ (LinearMap.range L.toLinearMap)ᗮ)
    (ba : WeightedJetBound J r Set.univ a A)
    (bc : WeightedJetBound J r Set.univ (fun x => Real.cos (θ x)) T)
    (bs : WeightedJetBound J r Set.univ (fun x => Real.sin (θ x)) T) :
    WeightedJetBound J r Set.univ (oldStrain L a θ (fun _ => e) (fun _ => p) μ v w) 0 := by
  have hflat : fderiv ℝ (L : D → V) = fun _ => L := funext (fun _ => L.fderiv)
  have row (E : V) : pairedRow (L : D → V) (fun _ => E) v w = 0 := by
    funext x
    simp [pairedRow, NativeCircleStage.oldProjected, hflat]
  have bound (E : V) : WeightedJetBound J r Set.univ
      (pairedRow (L : D → V) (fun _ => E) v w) (|μ| * 0) := by
    simp only [row, mul_zero]
    exact ⟨le_rfl, fun j _ x _ => by simp⟩
  have h := oldStrain_weightedJets J r Set.univ Set.univ isOpen_univ (Set.Subset.rfl)
    (L : D → V) a θ (fun _ => e) (fun _ => p) μ A T 0 le_rfl v w L.contDiff.contDiffOn
    ha.contDiffOn hθ.contDiffOn contDiffOn_const contDiffOn_const
    (fun x _ => by simpa only [L.fderiv] using And.intro hne hnp) ba bc bs (bound e) (bound p)
  simpa only [mul_zero] using h

#print axioms CriticalEmbedding.Installation.NativeCircleRowJets.pairedRow
#print axioms CriticalEmbedding.Installation.NativeCircleRowJets.oldStrain
#print axioms CriticalEmbedding.Installation.NativeCircleRowJets.pairedRow_contDiffOn
#print axioms CriticalEmbedding.Installation.NativeCircleRowJets.oldStrain_eq
#print axioms CriticalEmbedding.Installation.NativeCircleRowJets.oldStrain_weightedJets
