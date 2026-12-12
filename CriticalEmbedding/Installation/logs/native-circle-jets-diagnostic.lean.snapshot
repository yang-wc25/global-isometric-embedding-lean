import CriticalEmbedding.Installation.NativeCircleRowJets

/-! # All finite grades of one native normal circle

Only the amplitude, phase profiles, old normal columns, their actual
positive derivatives and prior unused Hessian rows are priced as inputs.
The estimates are for the full derivative norm of a fixed unit-slot metric
coefficient in the native variable.
-/

noncomputable section
open Filter Manifold
open scoped Topology ContDiff
open CriticalEmbedding.Reference CriticalEmbedding.Installation.NativeCircleStage
open CriticalEmbedding.Installation.NormalStrain CriticalEmbedding.Installation.NativeCircleRowJets
open CriticalEmbedding.Installation.DonorGramJets

namespace CriticalEmbedding.Installation.NativeCircleJets

variable {n N : ℕ}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)

private abbrev Budget {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (J : ℕ) (O S : Set D) (f : D → G) (K : ℝ) : Prop :=
  ContDiffOn ℝ J f O ∧ WeightedJetBound J nativeScale S f K

variable {J : ℕ} {O S : Set D}
variable {A B G : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup G] [NormedSpace ℝ G]

set_option linter.unusedVariables false in
private theorem weaken {f : D → G} {a b : ℝ} (h : Budget J O S f a) (hab : a ≤ b) :
    Budget J O S f b := ⟨h.1,h.2.1.trans hab,fun j hj x hx => (h.2.2 j hj x hx).trans hab⟩

#check @Budget
#print weaken
end CriticalEmbedding.Installation.NativeCircleJets
