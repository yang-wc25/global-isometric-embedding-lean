import CriticalEmbedding.SignedPencils.P04.RegisteredEarlierPulseBudget
import CriticalEmbedding.SignedPencils.P04.RegisteredPulseRange

/-! # The earlier scale in the physical pulse diagonal

The incoming state's common normal isometry preserves the norm of
the original pulse at each angle. It suffices to price the original
spare and weighted weak sections before choosing the incoming state.
The pulse floor keeps the norm smooth on the entire angle circle.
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

/-- Pointwise equality in the actual state. No derivatives of the
ordinary frame rotation occur in the magnitude of the pulse. -/
theorem registered_carried_pulse_norm (data : Recipe M m k) (cols : InitialColumns M N m k)
    (F : M → Eu N) (state : State M N) (valid : cols.Valid (n:=n) data F)
    (carry : Carries (n:=n) F state) (x : M) (θ : ℝ) :
    ‖pulseK data cols state (x,θ)‖=‖pulseK data cols (start F) (x,θ)‖ := by
  let S := normalSpace (I:=IM) F x
  let v := pulseK data cols (start F) (x,θ)
  have mem : v∈S := by
    change PulseWindowAcceleration.acceleration (cols.spare x) (fun i => data.weight i x) (fun i => cols.weak i x) θ∈S
    rw [← PulseRotationBudget.modelAcceleration_actual]
    apply S.add_mem (valid.spare_mem x)
    apply Submodule.sum_mem
    intro j _
    apply S.add_mem (S.smul_mem _ (valid.spare_mem x))
    apply S.smul_mem
    by_cases h : data.weight j x=0
    · simp [h]
    · exact S.smul_mem _ (valid.weak_mem j x h)
  rw [pulseK_from_initial data cols F state]
  exact (carry.normalIsometry x).norm_map (⟨v,mem⟩ : S)

/-- The two constants work on the prescribed material compact for all
incoming carried states and all positive earlier and terminal radii.
The original globally smooth inputs only require weighted weak columns. -/
theorem registered_carried_pulse_scale_budget
    (data : Recipe M m k) (cols : InitialColumns M N m k) (F : M → Eu N)
    (valid : cols.Valid (n:=n) data F)
    (hs : ContMDiff IM 𝓘(ℝ,Eu N) ∞ cols.spare)
    (hw : ∀ i, ContMDiff IM 𝓘(ℝ) ∞ (data.weight i))
    (hv : ∀ i, ContMDiff IM 𝓘(ℝ,Eu N) ∞ (fun x => data.weight i x • cols.weak i x))
    (ha : ContMDiff IM 𝓘(ℝ) ∞ data.pulseAmplitude) (hphase : ContMDiff IM 𝓘(ℝ) ∞ data.pulsePhase)
    (foot : Eu n → M) (K U : Set (Eu n)) (compact : IsCompact K) (inside : K⊆U) (op : IsOpen U)
    (hf : ContMDiffOn IM IM ∞ foot U) :
    ∃ C₀ C₁ : ℝ, 0<C₀ ∧ 0<C₁ ∧ ∀ η : ℝ, 0<η → ∃ reserve : ℝ, 0<reserve ∧
    ∀ (state : State M N), Carries (n:=n) F state →
    ∀ (r s : ℝ), 0<r → 0<s → s<reserve → s/r<reserve → ∀ x∈K,
      let pulseValue := fun a => data.pulseAmplitude (foot a)*‖pulseK data cols state (foot a,data.pulsePhase (foot a)/r)‖
      DifferentiableAt ℝ pulseValue x ∧ s*‖fderiv ℝ pulseValue x‖≤s*C₀+(s/r)*C₁ ∧ s*C₀+(s/r)*C₁<η := by
  let K₀ := fun (a : Eu n) (θ : ℝ) => pulseK data cols (start F) (foot a,θ)
  have periodic (a : Eu n) : Function.Periodic (K₀ a) (2*Real.pi) :=
    PulseWindowAcceleration.acceleration_periodic _ _ _
  let P := fun (_ : Unit) (a : Eu n) (θ : Real.Angle) => data.pulseAmplitude (foot a)*‖(periodic a).lift θ‖
  let O := U ×ˢ (univ : Set ℝ)
  let H := fun a : Eu n × ℝ => (foot a.1,a.2)
  have hf' : ContMDiffOn (𝓘(ℝ,Eu n × ℝ)) IM ∞ (fun a : Eu n × ℝ => foot a.1) O :=
    hf.comp contDiff_fst.contMDiff.contMDiffOn (fun _ ha => ha.1)
  have hH : ContMDiffOn 𝓘(ℝ,Eu n × ℝ) ((𝓘(ℝ,Eu n)).prod 𝓘(ℝ,ℝ)) ∞ H O :=
    hf'.prodMk contDiff_snd.contMDiff.contMDiffOn
  have slow : ContDiffOn ℝ ∞ (fun a : Eu n × ℝ => K₀ a.1 a.2) O :=
    ((PulseWindowGlobalBudget.acceleration_smooth cols.spare data.weight cols.weak hs hw hv).comp_contMDiffOn hH).contDiffOn
  obtain ⟨c,B,hc,_,floor⟩ := registered_pulse_norm_bounds (M:=M) (n:=n) k
  have ne (a : Eu n × ℝ) : K₀ a.1 a.2≠0 := norm_pos_iff.mp
    (hc.trans_le (floor m N data cols F (start F) valid (start_carries (n:=n) F) (foot a.1) a.2).1)
  have hP (i : Unit) : ContDiffOn ℝ ∞ (fun a : Eu n × ℝ => P i a.1 (a.2 : Real.Angle)) O :=
    ((ha.comp_contMDiffOn hf').contDiffOn).mul (slow.norm ℝ (fun x _ => ne x))
  let ψ := data.pulsePhase ∘ foot
  have hψ : ContDiffOn ℝ ∞ ψ U := (hphase.comp_contMDiffOn hf).contDiffOn
  obtain ⟨C₀,C₁,h₀,h₁,price⟩ := registered_earlier_pulse_scale_budget P ψ K U compact inside op hP hψ
  refine ⟨C₀,C₁,h₀,h₁,?_⟩
  intro η hη
  obtain ⟨reserve,hres,choose⟩ := price η hη
  refine ⟨reserve,hres,?_⟩
  intro state carry r s hr hs' narrow ratio x hx pulseValue
  have same : pulseValue=fun a => P () a ((ψ a/r : ℝ) : Real.Angle) := by
    funext a
    change data.pulseAmplitude (foot a)*‖pulseK data cols state (foot a,ψ a/r)‖=_
    rw [registered_carried_pulse_norm data cols F state valid carry] <;> rfl
  rw [same]
  exact choose r s hr hs' narrow ratio () x hx

end CriticalEmbedding.SignedPencils.P04
#print axioms CriticalEmbedding.SignedPencils.P04.registered_carried_pulse_scale_budget
