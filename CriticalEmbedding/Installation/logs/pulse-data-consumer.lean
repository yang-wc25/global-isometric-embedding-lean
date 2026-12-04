import CriticalEmbedding.Installation.PulseDebit
import CriticalEmbedding.Installation.PulseNativeTransport

noncomputable section
open Manifold
open scoped ContDiff
open CriticalEmbedding.Installation
open PulsePrimitive PulseCompanion PulseDebit SlowDebit

namespace CriticalEmbedding.Installation.PulseDataConsumer

abbrev X := EuclideanSpace ℝ (Fin 1)
def linearPhase : X →L[ℝ] ℝ := EuclideanSpace.proj 0
def K (q : X × ℝ) : ℝ := (1+(linearPhase q.1)^2)*Real.sin q.2

theorem K_joint_smooth : ContMDiff (𝓘(ℝ,X).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ K :=
  (contMDiff_const.add ((linearPhase.contDiff.contMDiff.comp contMDiff_fst).pow 2)).mul
    (Real.contDiff_sin.contMDiff.comp contMDiff_snd)

def data (junk : X → ℝ) : FourPartData (Fin 0) (Fin 0) (Fin 0) (Fin 0) (Fin 0) X where
  ordinary := ∅
  residual := ∅
  axes := ∅
  modes := ∅
  sites := fun _ => ∅
  ordinaryRatio := Fin.elim0
  pulseRatio := 2
  terminalRatio := 3
  masterAmplitude := 4
  ordinaryWeight := Fin.elim0
  ordinaryPhase := Fin.elim0
  pulseAmplitude := fun _ => 1
  pulseEnergy := junk
  pulsePhase := fun x => (linearPhase x)^2+7
  residualMask := Fin.elim0
  residualEnergy := Fin.elim0
  residualPhase := Fin.elim0
  cutoff := Fin.elim0
  code := Fin.elim0
  primaryU := Fin.elim0
  primaryV := Fin.elim0

def terminal : TerminalFourierData (Fin 0) (Fin 0) (Fin 0) X (fun _ => ℝ) where
  slow := fun _ => 0
  primaryU := Fin.elim0
  primaryV := Fin.elim0
  residualRow := Fin.elim0
  cosAccel := Fin.elim0
  sinAccel := Fin.elim0

def inclusion (_ : X) : ℝ →ₗᵢ[ℝ] ℝ := LinearIsometry.id

theorem actual_inputs (junk : X → ℝ) :
    terminal.SmoothInputs (withPulseEnergy (data junk) (2*Real.pi) K) (n := 1) inclusion := by
  apply smoothInputs_from_joint_pulse terminal (data junk) inclusion (2*Real.pi)
    (by positivity) K K_joint_smooth
  · intro i; exact Fin.elim0 i
  · intro i; exact Fin.elim0 i
  · exact contMDiff_const
  · exact (linearPhase.contDiff.contMDiff.pow 2).add contMDiff_const
  · intro i; exact Fin.elim0 i
  · intro i; exact Fin.elim0 i
  · exact contMDiff_const
  · intro i; exact Fin.elim0 i
  · intro i; exact Fin.elim0 i

theorem installed_smooth (junk : X → ℝ) :
    (terminal.install (withPulseEnergy (data junk) (2*Real.pi) K)).Smooth (n := 1) :=
  terminal.install_smooth_of_inputs _ inclusion (actual_inputs junk)

theorem discarded_placeholder (f g : X → ℝ) :
    terminal.install (withPulseEnergy (data f) (2*Real.pi) K) =
      terminal.install (withPulseEnergy (data g) (2*Real.pi) K) := rfl

theorem actual_energy_and_unbounded_phase :
    ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ (fun x => energy (2*Real.pi) (fun t => K (x,t))) ∧
    ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ (fun x =>
      twicePrimitive (2*Real.pi) (fun t => K (x,t)) ((linearPhase x)^2+7)) ∧
    ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ (fun x =>
      tangentProfile (2*Real.pi) (fun t => K (x,t)) ((linearPhase x)^2+1)
        ((linearPhase x)^2+7)) := by
  have hτ : 2*Real.pi ≠ 0 := by positivity
  have hφ : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ (fun x => (linearPhase x)^2+7) :=
    (linearPhase.contDiff.contMDiff.pow 2).add contMDiff_const
  have ha : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ (fun x => (linearPhase x)^2+1) :=
    (linearPhase.contDiff.contMDiff.pow 2).add contMDiff_const
  exact ⟨PulseEnergy.energy_contMDiff _ hτ K K_joint_smooth,
    PulseEnergy.twicePrimitive_contMDiff_at_phase _ hτ K K_joint_smooth _ hφ,
    PulseEnergy.tangentProfile_contMDiff_at_phase _ hτ K K_joint_smooth _ _ ha hφ⟩

theorem same_data_under_reflection (junk : X → ℝ) :
    withPulseEnergy (data junk) (2*Real.pi) (fun q => -K q) =
      withPulseEnergy (data junk) (2*Real.pi) K :=
  withPulseEnergy_isometry _ _ K
    (fun _ => (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ).toLinearIsometry)

theorem actual_reflected_profiles (x : X) (a θ : ℝ) :
    twicePrimitive (2*Real.pi) (fun t => -K (x,t)) θ =
      -twicePrimitive (2*Real.pi) (fun t => K (x,t)) θ ∧
    tangentProfile (2*Real.pi) (fun t => -K (x,t)) a θ =
      tangentProfile (2*Real.pi) (fun t => K (x,t)) a θ :=
  ⟨PulseTransport.twicePrimitive_isometry
      (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ).toLinearIsometry _ _ θ,
    PulseTransport.tangentProfile_isometry
      (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ).toLinearIsometry _ _ a θ⟩

#print axioms actual_inputs
#print axioms installed_smooth
#print axioms discarded_placeholder
#print axioms actual_energy_and_unbounded_phase
#print axioms same_data_under_reflection
#print axioms actual_reflected_profiles
#print axioms PulseTransport.native_polar_preserves_pulse

end CriticalEmbedding.Installation.PulseDataConsumer
