import CriticalEmbedding.Installation.DonorGramJets

noncomputable section

open scoped ContDiff Topology
open CriticalEmbedding.Installation CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.Installation.NormalStrain CriticalEmbedding.Installation.DonorJets

#print axioms DonorGramJets.nativeScale
#print axioms DonorGramJets.donor_velocity_jets
#print axioms DonorGramJets.totalPosition
#print axioms DonorGramJets.gramOperator
#print axioms DonorGramJets.gramOperator_pair
#print axioms DonorGramJets.total_gram_ordered
#print axioms DonorGramJets.total_gram_jets
#print axioms DonorGramJets.total_metric_and_ordered_jets

local notation "E" => EuclideanSpace ℝ (Fin 1)

-- Two identical displacements, so both off-diagonal terms are nonzero.
example (x v : E) (hv : ‖v‖ = 1) :
    coordinateGram (totalPosition Finset.univ (fun _ : Fin 2 => fun _ : E => (1 : ℝ))
      (fun _ y => y) 2 1) x v v = 4 := by
  rw [total_gram_ordered (Finset.univ : Finset (Fin 2))
    (fun _ => fun _ : E => (1 : ℝ)) (fun _ => fun y : E => y) 2 1 x v v
    (fun _ _ => differentiableAt_const _)
    (fun _ _ => differentiableAt_id)]
  have hp : position (fun y : E => y) (fun _ : E => (1 : ℝ)) 2 1 = id := by
    funext y
    simp [position]
  norm_num [hp, hv]

-- Coincident constant unit columns with a moving linear coefficient.
-- Both off-diagonal contributions equal one on the displayed source slot.
example (x v : E) (hv : ‖v‖ = 1) (z : EuclideanSpace ℝ (Fin 2)) (hz : ‖z‖ = 1) :
    coordinateGram (totalPosition Finset.univ (fun _ : Fin 2 => fun y : E => inner ℝ v y)
      (fun _ _ => z) 2 1) x v v = 4 := by
  let L := (innerSL ℝ v).smulRight z
  have hp : position (fun _ : E => z) (fun y => inner ℝ v y) 2 1 = L := by
    funext y
    simp [position, L]
  rw [total_gram_ordered (Finset.univ : Finset (Fin 2))
    (fun _ => fun y : E => inner ℝ v y) (fun _ => fun _ : E => z) 2 1 x v v
    (fun _ _ => (innerSL ℝ v).differentiableAt)
    (fun _ _ => differentiableAt_const _)]
  norm_num [hp, L.fderiv, L, hv, hz]

-- No input index needs a profile estimate in the empty case.
example (J : ℕ) (μ C : ℝ) (hμ : 0 ≤ μ) (hC : 0 < C) (a : ℕ → E → ℝ) (U : ℕ → E → E) :
    WeightedJetBound J nativeScale Set.univ (gramOperator (totalPosition ∅ a U μ C)) 0 := by
  have h := total_gram_jets (∅ : Finset ℕ) J Set.univ Set.univ isOpen_univ (fun _ hx => hx) a U μ C
    hμ hC (fun _ => 0) (fun _ => 0) (by simp) (by simp) (by simp) (by simp)
  simpa using h
