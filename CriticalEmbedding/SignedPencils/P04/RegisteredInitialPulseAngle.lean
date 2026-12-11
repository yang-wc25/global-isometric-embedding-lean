import CriticalEmbedding.SignedPencils.P04.RegisteredFundedWaveBudget

/-! # A single initial pulse on the circle of earlier angles

The public profile here is precomposed with the original chart foot.
Its lift is smooth and its values agree with every actual carried
state. Both facts hold for the same installed pulse and amplitude.
-/

noncomputable section
namespace CriticalEmbedding.SignedPencils.P04

open Manifold Set Module GlobalEmbedding.Paper GlobalEmbedding.NormalPolar
open CriticalEmbedding.Installation CriticalEmbedding.Installation.FiniteInstallationFamily
open scoped InnerProductSpace ContDiff BigOperators Classical

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
variable {n N m k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M]
  [IsManifold 𝓘(ℝ,Eu n) ∞ M] [CompactSpace M]
local notation "IM" => 𝓘(ℝ,Eu n)

def registeredInitialPulseAngle (data : Recipe M m k) (cols : InitialColumns M N m k)
    (F : M → Eu N) (a : M) (θ : Real.Angle) : ℝ :=
  let per : Function.Periodic (fun t => pulseK data cols (start F) (a,t)) (2*Real.pi) :=
    PulseWindowAcceleration.acceleration_periodic (cols.spare a)
      (fun i => data.weight i a) (fun i => cols.weak i a)
  data.pulseAmplitude a*‖per.lift θ‖

theorem registeredInitialPulseAngle_carried (data : Recipe M m k) (cols : InitialColumns M N m k)
    (F : M → Eu N) (valid : cols.Valid (n:=n) data F) (state : State M N)
    (carry : Carries (n:=n) F state) (a : M) (θ : ℝ) :
    registeredInitialPulseAngle data cols F a (θ : Real.Angle)=data.pulseAmplitude a*‖pulseK data cols state (a,θ)‖ :=
  congrArg (fun t => data.pulseAmplitude a*t) (registered_carried_pulse_norm data cols F state valid carry a θ).symm

theorem registeredInitialPulseAngle_smooth (data : Recipe M m k) (cols : InitialColumns M N m k) (F : M → Eu N)
    (valid : cols.Valid (n:=n) data F) (hs : ContMDiff IM 𝓘(ℝ,Eu N) ∞ cols.spare)
    (hw : ∀ i, ContMDiff IM 𝓘(ℝ) ∞ (data.weight i))
    (hv : ∀ i, ContMDiff IM 𝓘(ℝ,Eu N) ∞ (fun x => data.weight i x • cols.weak i x))
    (ha : ContMDiff IM 𝓘(ℝ) ∞ data.pulseAmplitude)
    (foot : Eu n → M) (U : Set (Eu n)) (hf : ContMDiffOn IM IM ∞ foot U) :
    ContDiffOn ℝ ∞ (fun a : Eu n × ℝ => registeredInitialPulseAngle data cols F (foot a.1) (a.2 : Real.Angle)) (U ×ˢ univ) := by
  let O := U ×ˢ (univ : Set ℝ)
  let G := fun a : Eu n × ℝ => pulseK data cols (start F) (foot a.1,a.2)
  have h₁ : ContMDiffOn 𝓘(ℝ,Eu n × ℝ) IM ∞ (fun z : Eu n × ℝ => foot z.1) O :=
    hf.comp contDiff_fst.contMDiff.contMDiffOn (fun _ hz => hz.1)
  have hG : ContDiffOn ℝ ∞ G O :=
    ((PulseWindowGlobalBudget.acceleration_smooth cols.spare data.weight cols.weak hs hw hv).comp_contMDiffOn
      (h₁.prodMk contDiff_snd.contMDiff.contMDiffOn)).contDiffOn
  obtain ⟨c,_,hc,_,bound⟩ := registered_pulse_norm_bounds (M:=M) (n:=n) k
  have ne (a : Eu n × ℝ) : G a≠0 := norm_pos_iff.mp
    (hc.trans_le (bound m N data cols F (start F) valid (start_carries (n:=n) F) (foot a.1) a.2).1)
  exact ((ha.comp_contMDiffOn h₁).contDiffOn).mul (hG.norm ℝ (fun a _ => ne a))

end CriticalEmbedding.SignedPencils.P04
#print axioms CriticalEmbedding.SignedPencils.P04.registeredInitialPulseAngle_smooth
