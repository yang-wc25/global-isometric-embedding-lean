import Std

/-!
# Scalar interfaces for the installed metric budget

TeX 2173–2178 and 2251–2299. Evaluate each symmetric tensor on a fixed
ordered pair of tangent vectors at the same point. The entries below denote
those values for successive actual maps. The last stage includes both
terminal means. These standalone definitions expose the proposed signs,
denominators and quantifiers for review.
-/

namespace CriticalEmbedding.Installation.Candidates

universe u

/-- The Gram value after one displacement, the associated slow debit, and
the positive slope used to divide its metric error. -/
structure StageSample (R : Type u) where
  gramAfter : R
  debit : R
  slope : R

variable {R : Type u} [Lean.Grind.Field R]

def totalDebit (stages : List (StageSample R)) : R :=
  stages.foldl (fun partialSum stage => partialSum + stage.debit) 0

def finalGram (initialGram : R) (stages : List (StageSample R)) : R :=
  stages.foldl (fun _ stage => stage.gramAfter) initialGram

/-- Here the sign is the positive Gram increment minus the purchased debit. -/
def stageError (before : R) (stage : StageSample R) : R :=
  (stage.gramAfter - before - stage.debit) / stage.slope ^ 2

/-- The factor at an old stage is (μ_i / μ)^2 = P_i^(-2). -/
def chargedErrors (terminalSlope before : R) : List (StageSample R) → R
  | [] => 0
  | stage :: later =>
    (stage.slope / terminalSlope) ^ 2 * stageError before stage +
      chargedErrors terminalSlope stage.gramAfter later

/-- Candidate for the component identity of lines 2291–2295. The initial
graph is the orthogonal sum of the horizontal map and the retained height.
Every subsequent Gram sample is taken from the same list of displacements. -/
def terminalIdentityAt (target horizontalGram heightGram terminalSlope : R)
    (stages : List (StageSample R)) : Prop :=
  let initialGram := horizontalGram + heightGram
  let reducedTarget := target - heightGram
  terminalSlope ≠ 0 → (∀ stage ∈ stages, stage.slope ≠ 0) →
    (target - finalGram initialGram stages) / terminalSlope ^ 2 =
      (reducedTarget - horizontalGram - totalDebit stages) / terminalSlope ^ 2 -
        chargedErrors terminalSlope initialGram stages

/-- The two outputs of one H6 estimate are simultaneous. The variables
represent nonnegative seminorms after the cited geometric estimates. -/
def ordinaryStepBounds [LE R] (constant priorShape tilt slope shape metricError : R) : Prop :=
  let errorSum := priorShape + tilt + slope
  shape ≤ constant * errorSum ∧ metricError ≤ constant * slope ^ 2 * errorSum

end CriticalEmbedding.Installation.Candidates
