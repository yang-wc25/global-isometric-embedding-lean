import CriticalEmbedding.ThirdBatch07.StrongDonorHessianChecks

noncomputable section
open Set
open scoped Topology ContDiff
open CriticalEmbedding.Installation
open CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Installation.NativeCircleJets

variable {n N q : ℕ}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)
local notation "W" => EuclideanSpace ℝ (Fin q)

example (J : ℕ) (O S : Set D) (hO : IsOpen O) (hSO : S ⊆ O)
    (μ C t A B Q : ℝ) (hμ : 0 < μ) (hC : 0 < C)
    (b : D → ℝ) (U : D → V) (Lft : D → V →L[ℝ] W) (u₀ : W)
    (hb : JetBudget (J+2) nativeScale O S b B)
    (hU : ContDiffOn ℝ (J+2 : ℕ) U O)
    (hdU : positiveJets (J+1) S U (t*Q))
    (hLft : JetBudget J nativeScale O S Lft A)
    (hrow : ∀ x ∈ O ∩ tsupport b, Lft x (U x) = C⁻¹ • u₀) :
    let Z := DonorJets.position U b μ C
    JetBudget J nativeScale O S
      (fun x => μ⁻¹ •
        ((ContinuousLinearMap.compL ℝ D V W (Lft x)).comp
          (fderiv ℝ (fderiv ℝ Z) x)))
      (B * ‖u₀‖ / (2*C^2) + 3*((2 : ℝ)^J)^2*A*B*(t*Q)/(2*C))
  := by
  exact CriticalEmbedding.ThirdBatch07.strong_donor_hessian_reference_jets (n := n) (N := N) (q := q)
    J O S hO hSO μ C t A B Q hμ hC b U Lft u₀ hb hU hdU hLft hrow

set_option pp.all true in
set_option pp.maxSteps 1000000 in
#check @CriticalEmbedding.ThirdBatch07.strong_donor_hessian_reference_jets

set_option pp.all false in
set_option pp.universes false in
#print axioms CriticalEmbedding.ThirdBatch07.strong_donor_hessian_reference_jets
