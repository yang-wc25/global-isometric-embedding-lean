import CriticalEmbedding.Installation.TangentGramJets

noncomputable section

open scoped ContDiff Topology
open CriticalEmbedding.Installation CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.Installation.TangentGramJets CriticalEmbedding.Installation.NormalStrain

#print axioms TangentGramJets.orderedGram
#print axioms TangentGramJets.dividedChange
#print axioms TangentGramJets.dividedChange_pair
#print axioms TangentGramJets.dividedChange_eq
#print axioms TangentGramJets.orderedGram_native_jets
#print axioms TangentGramJets.dividedChange_native_jets
#print axioms TangentGramJets.dividedMetric_native_jets

local notation "E" => EuclideanSpace ℝ (Fin 1)
local notation "E0" => EuclideanSpace ℝ (Fin 0)

-- Coincident velocity directions: neither ordered mixed term vanishes.
example (x v : E) (hv : ‖v‖ = 1) (μ : ℝ) (hμ : 0 < μ) :
    (coordinateGram (μ • (id : E → E) + μ^2 • (id : E → E)) x v v -
      coordinateGram (μ • (id : E → E)) x v v) / μ^2 = 2*μ + μ^2 := by
  rw [← dividedChange_pair, dividedChange_eq id id hμ.ne' x differentiableAt_id differentiableAt_id]
  simp [orderedGram, inner_add_right, real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right, hv]
  ring

-- The full operator bound is meaningful also on a zero-dimensional chart.
example (J : ℕ) (μ : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1) :
    WeightedJetBound J nativeScale Set.univ
      (dividedChange (fun _ : E0 => (0 : E)) (fun _ : E0 => (0 : E)) μ) 0 := by
  have h : WeightedJetBound (J+1) nativeScale Set.univ (fun _ : E0 => (0 : E)) 0 := by
    refine ⟨le_rfl, ?_⟩
    intro j _ x _
    simp
  simpa using dividedChange_native_jets J Set.univ Set.univ isOpen_univ (fun _ hx => hx)
    (fun _ : E0 => (0 : E)) (fun _ : E0 => (0 : E)) 0 0 μ hμ hμ1
    contDiffOn_const contDiffOn_const h h

-- Empty sampling window, arbitrary actual profiles, any grade and allowed mu.
example (P W : E → E) (J : ℕ) (μ : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1) :
    WeightedJetBound J nativeScale ∅ (dividedChange P W μ) 0 := by
  have h (Y : E → E) : WeightedJetBound (J+1) nativeScale ∅ Y 0 := ⟨le_rfl, by simp⟩
  simpa using dividedChange_native_jets J ∅ ∅ isOpen_empty (fun _ hx => hx)
    P W 0 0 μ hμ hμ1 (by simp) (by simp) (h P) (h W)
