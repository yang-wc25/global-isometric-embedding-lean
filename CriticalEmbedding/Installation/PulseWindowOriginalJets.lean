import CriticalEmbedding.Installation.PulseWindowPhysicalBudget

/-! # Physical first derivative of the pulse from the original map and phase jets

The actual dual lift is evaluated on the old first-jet class and the
original covector ball. Only the input Hessians and the first derivative
of the weighted material are charged. The physical width is arbitrary.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff
namespace CriticalEmbedding.Installation.PulseWindowOriginalJets
open PulseWindowPhysicalBudget PulseProfileBudget PulsePrimitive PulseCompanion FirstJetClass

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem pair_norm {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : X → Y} {g : X → Z} {x : X} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ‖fderiv ℝ (fun y => (f y,g y)) x‖ = max ‖fderiv ℝ f x‖ ‖fderiv ℝ g x‖ := by
  rw [(hf.hasFDerivAt.prodMk hg.hasFDerivAt).fderiv,ContinuousLinearMap.opNorm_prod,Prod.norm_def]

/-- The fixed numerical first-jet and covector class pays the derivative
of the actual raised covector, including its dependence on the old map. -/
theorem exists_lift_derivative_bound (B a R : ℝ) (ha : 0<a) :
    ∃ C > (0:ℝ), ∀ (F : E → V) (ψ : E → ℝ) (x : E),
      ContDiffAt ℝ 2 F x → ContDiffAt ℝ 2 ψ x →
      fderiv ℝ F x ∈ firstJets B a → ‖fderiv ℝ ψ x‖ ≤ R →
      let L := TangentPrimitive.coefficient F (fderiv ℝ ψ)
      DifferentiableAt ℝ L x ∧ ‖L x‖ ≤ R/a ∧
        ‖fderiv ℝ L x‖ ≤ C * max ‖iteratedFDeriv ℝ 2 F x‖ ‖iteratedFDeriv ℝ 2 ψ x‖ := by
  obtain ⟨C,hC,h⟩ := exists_uniform_dualTangentLift_jet_bounds (X := E) (Y := V) B a R ha
  refine ⟨C 1+1,by linarith [hC 1],?_⟩
  intro F ψ x hF hψ hT hξ L
  let q := fun y => (fderiv ℝ F y,fderiv ℝ ψ y)
  let S := fun p : (E →L[ℝ] V) × StrongDual ℝ E => dualTangentLift p.1 p.2
  let O : Set ((E →L[ℝ] V) × StrongDual ℝ E) := {p | Function.Injective p.1}
  have ho : IsOpen O := ContinuousLinearMap.isOpen_injective.preimage continuous_fst
  have hmem : q x ∈ O := UniformPolar.injective_of_lower _ a ha hT.2
  have hs : DifferentiableAt ℝ S (q x) :=
    (contDiffOn_dualTangentLift.contDiffAt (ho.mem_nhds hmem)).differentiableAt (by simp)
  have hf := (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hp := (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hq : DifferentiableAt ℝ q x := hf.prodMk hp
  have hS := h 1 (fderiv ℝ F x) hT (fderiv ℝ ψ x) hξ
  rw [norm_iteratedFDeriv_one] at hS
  have hl : ‖L x‖ ≤ R/a :=
    (norm_dualTangentLift_le hT ha _).trans (div_le_div_of_nonneg_right hξ ha.le)
  refine ⟨hs.comp x hq,hl,?_⟩
  change ‖fderiv ℝ (S ∘ q) x‖ ≤ _
  rw [fderiv_comp x hs hq]
  have hq' := pair_norm hf hp
  rw [← norm_iteratedFDeriv_one (fderiv ℝ F),norm_iteratedFDeriv_fderiv,
    ← norm_iteratedFDeriv_one (fderiv ℝ ψ),norm_iteratedFDeriv_fderiv] at hq'
  exact ((fderiv ℝ S (q x)).opNorm_comp_le (fderiv ℝ q x)).trans
    (mul_le_mul (hS.trans (by linarith)) hq'.le (norm_nonneg _) (by linarith [hC 1]))

/-- All derivative hypotheses refer to original material, map or phase.
Only weighted weak vectors require differentiability. The same numerical C
works for every positive r under the three raw scaled derivative bounds. -/
theorem exists_original_physical_C1 (m : ℕ) (B a R M H : ℝ) (ha : 0<a) :
    ∃ C > (0:ℝ), ∀ (F p : E → V) (w : Fin m → E → ℝ) (v : Fin m → E → V)
      (amp ψ : E → ℝ) (x : E),
      let u := fun y => ((p y,fun i => w i y,fun i => w i y • v i y,amp y) : Raw V m)
      ContDiffAt ℝ 2 F x → ContDiffAt ℝ 2 ψ x → fderiv ℝ F x ∈ firstJets B a →
      ‖fderiv ℝ ψ x‖ ≤ R → ‖u x‖ ≤ M → DifferentiableAt ℝ p x →
      (∀ i, DifferentiableAt ℝ (w i) x) → (∀ i, DifferentiableAt ℝ (fun y => w i y • v i y) x) →
      DifferentiableAt ℝ amp x → ∀ r : ℝ, 0<r → r*‖fderiv ℝ u x‖ ≤ H →
      r*‖iteratedFDeriv ℝ 2 F x‖ ≤ H → r*‖iteratedFDeriv ℝ 2 ψ x‖ ≤ H →
      let K := fun y => PulseWindowAcceleration.acceleration (p y) (fun i => w i y) (fun i => v i y)
      let L := TangentPrimitive.coefficient F (fderiv ℝ ψ)
      let Z := fun y => r • (amp y • twicePrimitive (2*Real.pi) (K y) (ψ y/r),
        tangentProfile (2*Real.pi) (K y) (amp y) (ψ y/r) • L y)
      ‖Z x‖ ≤ r*C ∧ ‖fderiv ℝ Z x‖ ≤ C := by
  obtain ⟨D,hD,hd⟩ := exists_lift_derivative_bound (E := E) (V := V) B a R ha
  obtain ⟨C,hC,hp⟩ := exists_two_position_physical_C1 V m (max M (R/a))
  let Q := max 1 (max (max H (D*H)) R)
  have hQ : 1 ≤ Q := le_max_left _ _
  refine ⟨C*Q,mul_pos hC (lt_of_lt_of_le zero_lt_one hQ),?_⟩
  intro F p w v amp ψ x u hF hψ hT hξ hum hpd hwd hvd had r hr hur hFr hψr K L Z
  have hu : DifferentiableAt ℝ u x :=
    hpd.prodMk ((differentiableAt_pi.mpr hwd).prodMk ((differentiableAt_pi.mpr hvd).prodMk had))
  obtain ⟨hl,hl₀,hl₁⟩ := hd F ψ x hF hψ hT hξ
  let raw := fun y => (u y,L y)
  have hb : ‖raw x‖ ≤ max M (R/a) := max_le_max hum hl₀
  have hrp := hu.prodMk hl
  obtain ⟨hz,hz'⟩ := hp E F p w v amp ψ x hb hrp (hψ.differentiableAt (by norm_num)) r hr
  have hrl : r*‖fderiv ℝ L x‖ ≤ D*H := calc
    _ ≤ r*(D*max ‖iteratedFDeriv ℝ 2 F x‖ ‖iteratedFDeriv ℝ 2 ψ x‖) := mul_le_mul_of_nonneg_left hl₁ hr.le
    _ = D*max (r*‖iteratedFDeriv ℝ 2 F x‖) (r*‖iteratedFDeriv ℝ 2 ψ x‖) := by
      rw [← mul_max_of_nonneg _ _ hr.le]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (max_le hFr hψr) hD.le
  have hraw : r*‖fderiv ℝ raw x‖ ≤ max H (D*H) := by
    rw [show raw = (fun y => (u y,L y)) from rfl,pair_norm hu hl,mul_max_of_nonneg _ _ hr.le]
    exact max_le_max hur hrl
  refine ⟨hz.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hC.le hQ) hr.le),?_⟩
  exact hz'.trans (mul_le_mul_of_nonneg_left
    ((max_le_max hraw hξ).trans (le_max_right _ _)) hC.le)

#print axioms exists_lift_derivative_bound
#print axioms exists_original_physical_C1
end CriticalEmbedding.Installation.PulseWindowOriginalJets
