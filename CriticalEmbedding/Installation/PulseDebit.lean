import CriticalEmbedding.Installation.PulseEnergy
import CriticalEmbedding.Installation.PulseTransport
import CriticalEmbedding.Installation.FourPartMeanInitialGraph

/-! # The actual pulse energy in the same four-part debit

The energy field is produced from the actual joint acceleration. Terminal
installation commutes with this replacement, so the prior geometry-before-
data initial-graph theorem uses this exact tensor and the same reserved g'.
No smoothness of the discarded energy placeholder is required.
-/

noncomputable section
open Manifold
open scoped ContDiff
open CriticalEmbedding.Installation.SlowDebit
open CriticalEmbedding.Installation.PulsePrimitive
open CriticalEmbedding.Installation.PulseCompanion

namespace CriticalEmbedding.Installation.PulseDebit

variable {Ord Res Ax Mode Site M V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def withPulseEnergy (D : FourPartData Ord Res Ax Mode Site M) (τ : ℝ)
    (K : M × ℝ → V) : FourPartData Ord Res Ax Mode Site M :=
  {D with pulseEnergy := fun x => energy τ (fun θ => K (x,θ))}

theorem withPulseEnergy_apply (D : FourPartData Ord Res Ax Mode Site M) (τ : ℝ)
    (K : M × ℝ → V) (x : M) :
    (withPulseEnergy D τ K).pulseEnergy x =
      periodMean τ (fun θ => ‖periodicPrimitive τ (fun t => K (x,t)) θ‖^2) := rfl

theorem withPulseEnergy_isometry {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace V] [CompleteSpace W]
    (D : FourPartData Ord Res Ax Mode Site M) (τ : ℝ) (K : M × ℝ → V)
    (L : M → V →ₗᵢ[ℝ] W) :
    withPulseEnergy D τ (fun q => L q.1 (K q)) = withPulseEnergy D τ K := by
  have h : (fun x => energy τ (fun θ => L x (K (x,θ)))) =
      fun x => energy τ (fun θ => K (x,θ)) :=
    funext fun x => PulseTransport.energy_isometry (L x) τ (fun θ => K (x,θ))
  unfold withPulseEnergy
  rw [h]

theorem terminal_install_commutes {P : Type*} [Fintype P] {Fibre : M → Type*}
    [∀ x, NormedAddCommGroup (Fibre x)] [∀ x, InnerProductSpace ℝ (Fibre x)]
    (T : TerminalFourierData P Res Mode M Fibre)
    (D : FourPartData Ord Res Ax Mode Site M) (τ : ℝ) (K : M × ℝ → V) :
    T.install (withPulseEnergy D τ K) = withPulseEnergy (T.install D) τ K := rfl

variable {n : ℕ} [TopologicalSpace M] [ChartedSpace (E n) M]

/-- This supplies every scalar regularity field needed by the existing
terminal/initial graph bridge, including the actual pulse mean. -/
theorem smoothInputs_from_joint_pulse {P : Type*} [Fintype P] {Fibre : M → Type*}
    [∀ x, NormedAddCommGroup (Fibre x)] [∀ x, InnerProductSpace ℝ (Fibre x)]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [IsManifold 𝓘(ℝ,E n) ∞ M] [CompleteSpace V]
    (T : TerminalFourierData P Res Mode M Fibre) (D : FourPartData Ord Res Ax Mode Site M)
    (J : (x : M) → Fibre x →ₗᵢ[ℝ] W) (τ : ℝ) (hτ : τ ≠ 0) (K : M × ℝ → V)
    (hK : ContMDiff (𝓘(ℝ,E n).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,V) ∞ K)
    (hw : ∀ i ∈ D.ordinary, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ (D.ordinaryWeight i))
    (hφ : ∀ i ∈ D.ordinary, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ (D.ordinaryPhase i))
    (ha : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ D.pulseAmplitude)
    (hψ : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ D.pulsePhase)
    (hm : ∀ j ∈ D.residual, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ (D.residualMask j))
    (hc : ∀ i ∈ D.axes, ∀ t ∈ D.sites i, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ (D.cutoff t))
    (hs : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,P → ℝ) ∞ T.slow)
    (hcos : ∀ j ∈ D.residual, ∀ a, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,W) ∞
      (fun x => J x (T.cosAccel j x a)))
    (hsin : ∀ j ∈ D.residual, ∀ a, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,W) ∞
      (fun x => J x (T.sinAccel j x a))) :
    T.SmoothInputs (withPulseEnergy D τ K) (n := n) J :=
  ⟨hw,hφ,ha,PulseEnergy.energy_contMDiff τ hτ K hK,hψ,hm,hc,hs,hcos,hsin⟩

/-- The exact pulse summand is the purchased Gram of the actual derivative
of U, plus the actual tangent companion derivative, in both material slots. -/
theorem pulse_leading_payment [CompleteSpace V]
    (D : FourPartData Ord Res Ax Mode Site M) (τ : ℝ) (hτ : τ ≠ 0)
    (K : M × ℝ → V) (x : M) (hK : Continuous (fun θ => K (x,θ)))
    (hp : Function.Periodic (fun θ => K (x,θ)) τ)
    (hm : periodMean τ (fun θ => K (x,θ)) = 0)
    (A θ : ℝ) (v w : TangentSpace 𝓘(ℝ,E n) x) :
    let ξv := mvfderiv 𝓘(ℝ,E n) D.pulsePhase x v
    let ξw := mvfderiv 𝓘(ℝ,E n) D.pulsePhase x w
    let μ := A*D.pulseRatio
    let U := twicePrimitive τ (fun t => K (x,t))
    inner ℝ ((μ*D.pulseAmplitude x*ξv) • deriv U θ)
      ((μ*D.pulseAmplitude x*ξw) • deriv U θ) +
      (2*μ^2*deriv (tangentProfile τ (fun t => K (x,t)) (D.pulseAmplitude x)) θ)*ξv*ξw =
    μ^2*(D.pulseAmplitude x)^2*(withPulseEnergy D τ K).pulseEnergy x*ξv*ξw := by
  intro ξv ξw μ U
  have hd : deriv U θ = periodicPrimitive τ (fun t => K (x,t)) θ :=
    (twicePrimitive_hasDerivAt τ hτ _ hK hp hm θ).deriv
  rw [hd]
  exact leading_gram_payment τ hτ _ hK hp (D.pulseAmplitude x) μ θ ξv ξw

#print axioms withPulseEnergy_apply
#print axioms withPulseEnergy_isometry
#print axioms terminal_install_commutes
#print axioms smoothInputs_from_joint_pulse
#print axioms pulse_leading_payment

end CriticalEmbedding.Installation.PulseDebit
