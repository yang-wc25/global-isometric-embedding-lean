import CriticalEmbedding.Installation.PulseWidthChain
import CriticalEmbedding.Installation.PulseProfileBudget
import CriticalEmbedding.Installation.TangentPrimitive

/-! # A width-uniform physical first derivative for the actual two positions

The slow parameter includes the actual old dual tangent lift. The common
angular profile provides the normal and tangential position together.
The angular derivative of ψ/r is compensated by r in both positions.
-/

set_option autoImplicit false
noncomputable section
open Set Metric
open scoped ContDiff
namespace CriticalEmbedding.Installation.PulseWindowPhysicalBudget
open PulseWindowAcceleration PulsePrimitive PulseCompanion PulseProfileBudget

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {m : ℕ}
abbrev Material (V : Type) (m : ℕ) := Raw V m × V

/-- The two actual angular positions before the powers μ and μ². -/
def positions (z : Material V m × ℝ) : V × V :=
  let f := fields (z.1.1,z.2)
  (f.1,f.2 • z.1.2)

private theorem smoothPositions : ContDiff ℝ ∞ (positions (V := V) (m := m)) := by
  have hf := (fields_smooth (V := V) (m := m)).comp
    (show ContDiff ℝ ∞ (fun z : Material V m × ℝ => (z.1.1,z.2)) from
      (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  exact (contDiff_fst.comp hf).prodMk ((contDiff_snd.comp hf).smul (contDiff_snd.comp contDiff_fst))

/-- The same old map R and original covector dψ determine the tangent
factor on both sides. The class bounds the actual slow tuple; its angular
entry is deliberately absent, so no bound on ψ/r is imposed. -/
theorem exists_two_position_physical_C1 (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (m : ℕ) (B : ℝ) :
    ∃ C > (0:ℝ), ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (F p : E → V) (w : Fin m → E → ℝ) (v : Fin m → E → V) (a ψ : E → ℝ) (x : E),
      let L := TangentPrimitive.coefficient F (fderiv ℝ ψ)
      let raw := fun y : E => (((p y,fun i => w i y,fun i => w i y • v i y,a y) : Raw V m),L y)
      ‖raw x‖ ≤ B → DifferentiableAt ℝ raw x → DifferentiableAt ℝ ψ x →
      ∀ r : ℝ, 0<r →
      let K := fun y => PulseWindowAcceleration.acceleration (p y) (fun i => w i y) (fun i => v i y)
      let Z := fun y => r • (a y • twicePrimitive (2*Real.pi) (K y) (ψ y/r),
        tangentProfile (2*Real.pi) (K y) (a y) (ψ y/r) • L y)
      ‖Z x‖ ≤ r*C ∧ ‖fderiv ℝ Z x‖ ≤ C*max (r*‖fderiv ℝ raw x‖) ‖fderiv ℝ ψ x‖ := by
  have hper (b : Material V m) : Function.Periodic (fun t => positions (b,t)) (2*Real.pi) := by
    intro t
    simp only [positions,fields_periodic b.1 t]
  obtain ⟨C,hC,hprice⟩ := PulseWidthChain.exists_uniform_positive_width_bound
    (positions (V := V) (m := m)) smoothPositions (2*Real.pi) (by positivity)
    hper (closedBall 0 B) (isCompact_closedBall _ _)
  refine ⟨C,hC,?_⟩
  intro E _ _ _ F p w v a ψ x L raw hx hraw hψ r hr K Z
  have hmem : raw x ∈ closedBall 0 B := by simpa only [mem_closedBall,dist_zero_right] using hx
  have he : Z = PulseWidthChain.reading positions raw ψ r := by
    funext y
    simp only [Z,PulseWidthChain.reading,positions,raw,fields_actual,K]
  rw [he]
  exact hprice E raw ψ x hmem hraw hψ r hr

#print axioms exists_two_position_physical_C1
end CriticalEmbedding.Installation.PulseWindowPhysicalBudget
