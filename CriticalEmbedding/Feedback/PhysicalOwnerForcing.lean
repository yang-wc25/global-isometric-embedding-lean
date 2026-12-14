import CriticalEmbedding.Feedback.BandPacket
import CriticalEmbedding.Convergence.PhysicalReturnWords

/-! Compare the original integer forcing after folding the two signs.
The reference for subtracting the constant term is the energy of
the actual layers with the same original geometric weights. -/
noncomputable section
open Set Function Metric Filter IsManifold Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Classical BigOperators ContDiff Topology InnerProductSpace
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Convergence.Smoothing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M idx : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Key" => (ℕ⊕ℕ)
local notation "Reg" => (Key →₀ ℤ)
local notation "Table" => ((Reg →₀ ℝ) × (Reg →₀ ℝ))

theorem owner_folded_reading (F P : Table) (bill : ℝ)
    (each : ∀ m : Reg, |F.1 m-P.1 m| ≤ 2*bill ∧ |F.2 m-P.2 m| ≤ 2*bill) (m : Reg) :
    ‖foldedIntegerSource (-F) m-foldedIntegerSource (-P) m‖ ≤ 8*bill := by
  let re := -(F.1 m-P.1 m) - (F.1 (-m)-P.1 (-m))
  let im := -(F.2 m-P.2 m) + (F.2 (-m)-P.2 (-m))
  have real : |re| ≤ 4*bill := by
    unfold re
    refine (abs_sub ..).trans ?_
    rw [abs_neg,show (4:ℝ)*bill = 2*bill+2*bill by ring]
    exact add_le_add (each m).1 (each (-m)).1
  have imag : |im| ≤ 4*bill := by
    unfold im
    refine (abs_add_le ..).trans ?_
    rw [abs_neg,show (4:ℝ)*bill = 2*bill+2*bill by ring]
    exact add_le_add (each m).2 (each (-m)).2
  have same : foldedIntegerSource (-F) m-foldedIntegerSource (-P) m =
      (re:ℂ) - Complex.I*(im:ℂ) := by
    simp [foldedIntegerSource,re,im] <;> ring
  rw [same]
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul,Complex.norm_I,one_mul,show (8:ℝ)*bill = 4*bill+4*bill by ring]
  simpa using add_le_add real imag

#print axioms owner_folded_reading

theorem owner_installed_forcing {I : Type*} [Fintype I]
    (family : I → PhysicalBand n M) (s : I → ℝ) (sn : ∀ i, 0 ≤ s i)
    (site : MixedPhysicalSite Key idx n M) (o : idx) (z u v : X) (bill : ℝ) :
    let U := total family s
    let ob := site.chart o
    let C := U.carriers (site.phase o) (site.wavelength o)
    let raw := physicalGramCoefficients C C ob z u v
    let received := site.forcing U U U 0 o u v z
    let gross := inner ℝ (weightChartVelocity ob U.weight.field z u)
      (weightChartVelocity ob U.weight.field z v)
    let neutral := ∑ i, s i * (family i).energy ob z u v
    ∀ P : Table,
      (∀ m, |raw.1 m-P.1 m| ≤ 2*bill ∧ |raw.2 m-P.2 m| ≤ 2*bill) →
      (∀ θ : Reg →+ ℝ, |trigRealize θ raw-trigRealize θ P| ≤ bill) →
      (∀ m, ‖foldedIntegerSource received m-foldedIntegerSource (-P) m‖ ≤ 8*bill) ∧
      |neutral-formalTrigMean P| ≤ 2*bill ∧
      |gross-trigRealize (C.angle z) P| ≤ bill ∧
      |(gross-neutral) - (trigRealize (C.angle z) P-formalTrigMean P)| ≤ 3*bill := by
  intro U ob C raw received gross neutral P digits wave
  have coeff : formalTrigMean raw = neutral :=
    diagonal family s sn (site.phase o) (site.wavelength o) ob z u v
  have actual : trigRealize (C.angle z) raw = gross :=
    (physicalGramCoefficients_realize C C ob z u v rfl).trans
      (weightFourierPairing_eq _ _ ob z u v)
  have dc : |neutral-formalTrigMean P| ≤ 2*bill := by
    rw [← coeff]
    exact (digits 0).1
  have real : |gross-trigRealize (C.angle z) P| ≤ bill := by
    rw [← actual]
    exact wave _
  refine ⟨owner_folded_reading raw P bill digits,dc,real,?_⟩
  rw [sub_sub_sub_comm,show (3:ℝ)*bill = bill+2*bill by ring]
  exact (abs_sub ..).trans (add_le_add real dc)

#print axioms owner_installed_forcing
end CriticalEmbedding.Feedback.PhysicalBand
