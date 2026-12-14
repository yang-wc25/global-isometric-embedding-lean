import CriticalEmbedding.Feedback.HarmonicRotation
import CriticalEmbedding.Feedback.SlowPair

/-! # Removing the phase from the two forced quadratures

The registered cut is centred at the point of the forced solve.
The affine phase is centred at the original retained atom instead.
Keep both centres and the two nonzero source rows in the formula.
-/

noncomputable section
open Set Function Metric Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Convergence Endpoint Correction.IntegerCarriers Convergence.Smoothing
open CriticalEmbedding.Phase1 Installation Correction.Phase1
open Endpoint.PrimaryGaussianTransport GlobalEmbedding.Continuation
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false

variable {n dim : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}

theorem history_harmonic_rotate
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (μ : ℝ) (F : X → Y) (frame : X → CriticalEmbedding.E dim →L[ℝ] Y)
    (strength : X → CriticalEmbedding.E dim →L[ℝ] CriticalEmbedding.E dim)
    (e : OpenPartialHomeomorph M X) (Ω : Set X) (op : IsOpen Ω)
    (z c : X) (v : Pos) (ξ : StrongDual ℝ X) (β : Fin 2 → StrongDual ℝ X)
    (χ : X → ℝ) (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X))
    (T₁ T₂ : X → StrongDual ℝ S) (U V : M → Y)
    (phase : X → ℂ) (localPhase : EqOn phase (doubleVisitPhase v z ξ) Ω) :
    let α := fun _ : X => (2/(v:ℝ)^2) • ξ
    let cov := ordinaryReturnCovectors c v β (fun _ => 1) A B a b
    let C := fun y => χ y • (cov y).1
    let Dᵢ := fun y => χ y • (cov y).2
    let lift := registeredHarmonicSynthesis j met μ F frame strength
    let R := fun y => homogeneousStress j F C y - registeredPhaseStress j α Dᵢ y - (1/2:ℝ) • T₁ y
    let I := fun y => homogeneousStress j F Dᵢ y + registeredPhaseStress j α C y - (1/2:ℝ) • T₂ y
    let fast := doubleVisitPhase v z ξ
    RegisteredSlotRepresentatives j met μ F frame strength e Ω χ
      (ordinaryReturnCovectors c v β phase A B a b) phase T₁ T₂ U V →
    ∀ x ∈ Ω, DifferentiableAt ℝ C x → DifferentiableAt ℝ Dᵢ x →
      U (e.symm x) = (fast x).re • lift C R x + (-(fast x).im) • lift Dᵢ I x ∧
      V (e.symm x) = (fast x).im • lift C R x + (fast x).re • lift Dᵢ I x := by
  intro α cov C Dᵢ lift R I fast fields x hx dc dd
  let r := fun y => (phase y).re
  let s := fun y => (phase y).im
  have rotate : ordinaryReturnCovectors c v β phase A B a b =
      fun y => (r y • (cov y).1 + (-s y) • (cov y).2,
        s y • (cov y).1 + r y • (cov y).2) := by
    funext y
    let u := (v:ℝ)⁻¹ • (y-c)
    exact registered_harmonic_profile_rotation (v:ℝ) (phase y) (A u) (B u) β (a u) (b u)
  rw [rotate] at fields
  have clock := registered_fine_slow_clock z v ξ x
  have value : phase x = fast x := localPhase hx
  have dr : HasFDerivAt r ((-s x) • α x) x := by
    rw [show s x = (fast x).im from congrArg Complex.im value]
    refine clock.1.congr_of_eventuallyEq ?_
    filter_upwards [op.mem_nhds hx] with y hy
    exact congrArg Complex.re (localPhase hy)
  have ds : HasFDerivAt s (r x • α x) x := by
    rw [show r x = (fast x).re from congrArg Complex.re value]
    refine clock.2.congr_of_eventuallyEq ?_
    filter_upwards [op.mem_nhds hx] with y hy
    exact congrArg Complex.im (localPhase hy)
  have neg : HasFDerivAt (fun y => -s y) ((-r x) • α x) x := by
    convert ds.neg using 1
    exact neg_smul (r x) (α x)
  have rc : (fun y => χ y • (r y • (cov y).1 + (-s y) • (cov y).2)) =
      fun y => r y • C y + (-s y) • Dᵢ y := by
    funext y
    dsimp only [C,Dᵢ]
    module
  have ic : (fun y => χ y • (s y • (cov y).1 + r y • (cov y).2)) =
      fun y => s y • C y + r y • Dᵢ y := by
    funext y
    dsimp only [C,Dᵢ]
    module
  have real := registered_rotating_quadrature j met μ F frame strength C Dᵢ T₁ T₂
    r (fun y => -s y) α x dr neg dc dd
  have imag := registered_rotating_quadrature j met μ F frame strength C Dᵢ T₁ T₂
    s r α x ds dr dc dd
  rw [← value]
  constructor
  · refine (fields.1 hx).trans ?_
    change registeredSlotVector j met μ F frame strength
      (fun y => χ y • (r y • (cov y).1 + (-s y) • (cov y).2))
      (fun y => r y • T₁ y - s y • T₂ y) x = _
    rw [rc]
    simpa only [registeredSlotVector,registeredHarmonicSynthesis,metricRowCoefficient,
      neg_smul,sub_eq_add_neg,lift,R,I,r,s] using real
  · refine (fields.2 hx).trans ?_
    change registeredSlotVector j met μ F frame strength
      (fun y => χ y • (s y • (cov y).1 + r y • (cov y).2))
      (fun y => s y • T₁ y + r y • T₂ y) x = _
    rw [ic]
    simpa only [registeredSlotVector,registeredHarmonicSynthesis,metricRowCoefficient,
      lift,R,I,r,s] using imag

#print axioms history_harmonic_rotate

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
