import CriticalEmbedding.Feedback.ActualPrimaryCover
import CriticalEmbedding.Feedback.ReturnGeometry

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Manifold IsManifold Convergence
open scoped ContDiff Manifold NNReal

/-- The cost of reading all probe positions in the enlarged box, including
the original return count. It is independent of the number of sheets. -/
def registeredActualPaletteFactor (n charts box : ℕ) : ℕ :=
  1 + (box+1)^n * (charts * registeredWideProbeCount n box)

/-- Both box counts contain the same original return count. This comparison
works for all sheet counts, including zero, without comparing probe sets. -/
theorem registered_actual_coarse_dominate (n : ℕ) (M L : Type*) [TopologicalSpace M]
    [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
    [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
    [Fintype L] (small large sheets : ℕ) :
    registeredCoarseCount n large M L sheets ≤
      registeredActualPaletteFactor n (Fintype.card L) large * registeredCoarseCount n small M L sheets := by
  let m := physicalMaterialOverlap (n:=n) M L * sheets
  let a := registeredReturnCount n M L sheets
  let f := (large+1)^n * (Fintype.card L * registeredWideProbeCount n large)
  have one : 1 ≤ (2:ℕ)^n := Nat.succ_le_of_lt (by positivity)
  have hm : m ≤ a :=
    (show m ≤ 2^n*m by simpa only [one_mul] using Nat.mul_le_mul_right m one).trans
      (registeredReturnCount_bounds n M L sheets).1
  have hs : a ≤ registeredCoarseCount n small M L sheets := by
    unfold registeredCoarseCount
    exact Nat.le_add_right _ _
  calc
    _ = a + f*m := by simp only [registeredCoarseCount,a,f,m,Nat.mul_assoc]
    _ ≤ a + f*a := add_le_add le_rfl (Nat.mul_le_mul_left f hm)
    _ = (1+f)*a := by rw [add_mul,one_mul]
    _ ≤ _ := Nat.mul_le_mul_left (1+f) hs

variable {n stage : ℕ} (par : PhysicalFeedbackParameters n stage)
  (charts slots box dim : ℕ) (power : {s : ℝ // 0 < s})

private theorem actual_palette_count_gap (hn : 0 < n) :
    0 < (((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => dim) (fun _ => power) : ℝ≥0) : ℝ) *
      (par.β+par.η) - (n:ℝ)*2*par.β := by
  have lower := samplingGridCountRate_spatial n 0 2 (fun _ : Unit => dim) (fun _ => power)
  rw [samplingGridCountRate_loss] at lower
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  linarith only [mul_le_mul_of_nonneg_right lower (add_pos par.beta_pos par.eta_pos).le,
    mul_pos np par.eta_pos]

/-- Prepay the angular slots and the enlarged box before the amplitude,
site and replacement fields are selected. -/
def registeredActualPaletteCap (hn : 0 < n) : {s : ℝ // 0 < s} :=
  let K := (slots:ℝ)*(registeredActualPaletteFactor n charts box:ℝ)
  let gap := (((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => dim)
    (fun _ => power) : ℝ≥0) : ℝ)*(par.β+par.η) - (n:ℝ)*2*par.β
  ⟨fixedSourceThreshold K gap 1,
    (fixedSourceThreshold_spec (show 0 ≤ K by unfold K; positivity)
      (actual_palette_count_gap par dim power hn) one_pos).1⟩

/-- The positive exponent gap pays for the larger palette at the original
rate. Multiplication by the rate also covers a zero rate. -/
theorem registered_actual_palette_absorb (hn : 0 < n) (rate : ℝ≥0) {h : ℝ} (hp : 0 < h)
    (entered : h ≤ (registeredActualPaletteCap par charts slots box dim power hn : ℝ)) :
    (slots:ℝ)*((registeredActualPaletteFactor n charts box:ℝ)*(rate:ℝ)*h^(-((n:ℝ)*2*par.β))) ≤
      (rate:ℝ)*h^(-((((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => dim)
        (fun _ => power) : ℝ≥0) : ℝ)*(par.β+par.η))) := by
  let K := (slots:ℝ)*(registeredActualPaletteFactor n charts box:ℝ)
  let target := (((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => dim)
    (fun _ => power) : ℝ≥0) : ℝ)*(par.β+par.η)
  let gap := target - (n:ℝ)*2*par.β
  have nn : 0 ≤ K := by unfold K; positivity
  have gp : 0 < gap := actual_palette_count_gap par dim power hn
  have buy := fixedSourceThreshold_spec nn gp one_pos
  have small : K*h^gap ≤ 1 := by
    simpa only [one_mul,mul_one,pow_one,mul_comm] using
      buy.2.2 h 1 hp entered one_pos le_rfl 1 le_rfl K nn le_rfl
  calc
    _ = K*h^(-((n:ℝ)*2*par.β))*(rate:ℝ) := by unfold K; ring
    _ = (K*h^gap)*h^(-target)*(rate:ℝ) := by
      rw [mul_assoc K (h^gap),← Real.rpow_add hp,
        show gap + -target = -((n:ℝ)*2*par.β) by unfold gap; ring]
    _ ≤ h^(-target)*(rate:ℝ) := mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (Real.rpow_nonneg hp.le _) small) rate.property
    _ = _ := mul_comm _ _

#print axioms registeredActualPaletteFactor
#print axioms registered_actual_coarse_dominate
#print axioms registeredActualPaletteCap
#print axioms registered_actual_palette_absorb

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
