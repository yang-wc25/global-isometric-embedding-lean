import CriticalEmbedding.Installation.TerminalMetricBudget

/-! Pointwise bounds for the actual signed pair and receiver material
charges. The Fourier energy bounds both coefficients at each harmonic.
The only receiver value that enters is the cutoff times that receiver's
strength. -/

noncomputable section

open Function Set Manifold GlobalEmbedding.Paper
open scoped BigOperators InnerProductSpace ContDiff Classical

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Installation Installation.TerminalMetricBudget Installation.NativeAccelerationJets

set_option Elab.async false

section Bounds

/-- The two allowed harmonics retain their actual denominators. Each
acceleration norm has an absolute upper bound when the total weighted
energy radius is one. -/
theorem four_invoice_column_bounds {W : Type*} [NormedAddCommGroup W] (a b : Fin 2 → W)
    (unit : (1/2 : ℝ)*∑ h : Fin 2,(‖a h‖^2+‖b h‖^2)/(TerminalFourierData.harmonicOrder h : ℝ)^2=1) :
    ∀ h,‖a h‖≤4 ∧ ‖b h‖≤4 := by
  have eqn : ‖a 0‖^2+‖b 0‖^2+(‖a 1‖^2+‖b 1‖^2)/4=2 := by
    norm_num [Fin.sum_univ_two,TerminalFourierData.harmonicOrder] at unit
    linarith only [unit]
  intro h
  have two : h = 0 ∨ h = 1 := by omega
  rcases two with rfl | rfl <;> constructor <;> apply nonneg_le_nonneg_of_sq_le_sq (by norm_num : 0≤(4:ℝ)) <;>
    nlinarith only [eqn,sq_nonneg ‖a 0‖,sq_nonneg ‖b 0‖,sq_nonneg ‖a 1‖,sq_nonneg ‖b 1‖]

end Bounds

variable {n N m J : ℕ} {Reg Ord Res Mode Site Donor Copy : Type*}
  [Fintype Reg] [Fintype Donor] [Fintype Copy]
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Out" => EuclideanSpace ℝ (Fin N)
local notation "Cov" => StrongDual ℝ X
variable {W : X → Type*} [∀ x,NormedAddCommGroup (W x)] [∀ x,InnerProductSpace ℝ (W x)] [∀ x,CompleteSpace (W x)]
  {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable {r : {r : ℝ // 0<r}} {U K : Set X}

/-- One copy factor, one signed amplitude and the prescribed constant
weight are the entire individual occurrence. The same bound controls
its value and every normalized derivative. -/
theorem funded_occurrence_jet_price {Ev : Type*} [Fintype Ev] (plan : CopyPlan Ev Donor Copy n)
    (a : Ev → X → ℝ) (part event : ℝ) (opened : IsOpen U) (seen : K⊆U)
    (partition : ∀ e j,Installation.NativeAccelerationJets.JetBudget J r U K (plan.partition e j) part)
    (amplitude : ∀ e,Installation.NativeAccelerationJets.JetBudget J r U K (a e) event) (i : plan.Entry) :
    let fee := |(plan.scheme i.1 i.2.1).weight i.2.2| * ((2:ℝ)^J*part*event)
    Installation.NativeAccelerationJets.JetBudget J r U K (plan.slowCharge a i) fee ∧ ∀ x∈K, |plan.slowCharge a i x|≤fee := by
  intro fee
  let c := (plan.scheme i.1 i.2.1).weight i.2.2
  let h := Installation.NativeAccelerationJets.JetBudget.smul opened seen (partition i.1 i.2.1) (amplitude i.1)
  have value := Installation.NativeAccelerationJets.JetBudget.const_smul opened seen c h
  have same : (c • (fun x => plan.partition i.1 i.2.1 x • a i.1 x))=plan.slowCharge a i := by
    funext x
    change c*(plan.partition i.1 i.2.1 x*a i.1 x)=(plan.partition i.1 i.2.1 x*a i.1 x)*c
    exact mul_comm _ _
  rw [same] at value
  refine ⟨value,fun x hx => ?_⟩
  simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs] using value.2.2 0 (Nat.zero_le _) x hx

/-- The tangent part factors through the very same signed amplitude.
Its remaining one-form contains all copies and their original
ordinary, measuring, diagonal or unused funding program. -/
def paidRemainder {Lab : Type*} [Fintype Lab] (p : MainPacket Reg Lab n N N)
    (plan : CopyPlan (MainPacket.Event Lab N) Donor Copy n) (v : Lab → X → Cov)
    (e : MainPacket.Event Lab N) (x : X) : Cov :=
  ∑ c : Copy, plan.partition e c x • (plan.scheme e c).remainder
    (p.firstLeft v e x) (p.firstRight v e x) (p.angularFirst e x)
    (plan.shiftFirst e c x) (plan.stepFirst e c x)

theorem paidCovector_factor {Lab : Type*} [Fintype Lab] (p : MainPacket Reg Lab n N N)
    (plan : CopyPlan (MainPacket.Event Lab N) Donor Copy n) (v : Lab → X → Cov)
    (size : Lab × Fin N → X → ℝ) (e : MainPacket.Event Lab N) :
    p.paidCovector plan size v e=fun x => p.amplitude size e x • paidRemainder p plan v e x := by
  funext x
  change (∑ c : Copy, (plan.partition e c x * p.amplitude size e x) • _) = _ • ∑ c : Copy, _ • _
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl (fun c _ => by rw [smul_smul,mul_comm])

theorem paidCovector_jet_price {Lab : Type*} [Fintype Lab] (p : MainPacket Reg Lab n N N)
    (plan : CopyPlan (MainPacket.Event Lab N) Donor Copy n) (v : Lab → X → Cov)
    (size : Lab × Fin N → X → ℝ) (e : MainPacket.Event Lab N) (R cost : ℝ)
    (opened : IsOpen U) (seen : K⊆U) (amp : Installation.NativeAccelerationJets.JetBudget J r U K (p.amplitude size e) R)
    (rem : Installation.NativeAccelerationJets.JetBudget J r U K (paidRemainder p plan v e) cost) :
    Installation.NativeAccelerationJets.JetBudget J r U K (p.paidCovector plan size v e) ((2:ℝ)^J*R*cost) := by
  rw [paidCovector_factor]
  exact Installation.NativeAccelerationJets.JetBudget.smul opened seen amp rem

#print axioms funded_occurrence_jet_price
#print axioms paidCovector_jet_price
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
