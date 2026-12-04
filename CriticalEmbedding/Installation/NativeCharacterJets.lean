import CriticalEmbedding.Installation.NativePhaseJets
import CriticalEmbedding.Coefficients.Continuation.PhysicalCharacterReadings

/-! # Native jets of actual finite torus Fourier sums

Every term reads an integer row of the same physical torus phase. Arbitrary
translations of the torus and of each mode are allowed after the jet price
has been chosen. The full sum retains every labelled mode.
-/

noncomputable section

open Set Function Manifold
open scoped ContDiff BigOperators
open CriticalEmbedding.Coefficients.Continuation

namespace CriticalEmbedding.Installation

variable {X I L : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype I]

/-- Integer combination and the full uncentered native rescaling commute,
including the real base angle divided by the physical radius. -/
theorem nativePhase_integerRowCharacter (a : I → ℤ) (Ψ : X → I → ℝ)
    (c : X) (s : {t : ℝ // 0 < t}) (y : X) :
    nativePhase (fun x => integerRowCharacter a (Ψ x)) c s y =
      integerRowCharacter a (fun i => nativePhase (fun x => Ψ x i) c s y) := by
  simp only [nativePhase, integerRowCharacter_apply, zsmul_eq_mul, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Evaluation on the genuine physical torus is the quotient of the very
same real native row. This uses the common physical map for every row. -/
theorem physicalIntegerCharacter_eq_nativePhase (a : I → ℤ) (Ψ : X → I → ℝ)
    (c : X) (s : {t : ℝ // 0 < t}) (y : X) :
    integerRowCharacter a (physicalTorusPhase Ψ (s : ℝ) (c + (s : ℝ) • y)) =
      (nativePhase (fun z => integerRowCharacter a (Ψ z)) c s y : AddCircle (2 * Real.pi)) := by
  simpa only [nativePhase, integerRowCharacter_apply, zsmul_eq_mul, dotProduct, smul_eq_mul,
    div_eq_inv_mul] using physicalIntegerCharacter a Ψ (s : ℝ) (c + (s : ℝ) • y)

/-- Finite real Fourier sum on the period-`2π` torus. The labels may carry
the same, opposite or zero integer row and have arbitrary angle shifts. -/
def finiteTorusFourierProfile (modes : Finset L) (a : L → I → ℤ)
    (A B : L → ℝ) (offset : L → AddCircle (2 * Real.pi)) (θ : I → AddCircle (2 * Real.pi)) : ℝ :=
  ∑ l ∈ modes, (A l * Real.cos_periodic.lift (offset l + integerRowCharacter (a l) θ) +
    B l * Real.sin_periodic.lift (offset l + integerRowCharacter (a l) θ))

/-- Real chart formula for the entire sum with arbitrary initial torus
point. Representatives are taken only for the fixed angle shifts. -/
theorem finiteTorusFourierProfile_physical (modes : Finset L) (a : L → I → ℤ)
    (A B : L → ℝ) (offset : L → AddCircle (2 * Real.pi)) (origin : I → AddCircle (2 * Real.pi)) (Ψ : X → I → ℝ)
    (shift : L → ℝ) (hshift : ∀ l, (shift l : AddCircle (2 * Real.pi)) =
      offset l + integerRowCharacter (a l) origin)
    (c : X) (s : {t : ℝ // 0 < t}) (y : X) :
    finiteTorusFourierProfile modes a A B offset
      (origin + physicalTorusPhase Ψ (s : ℝ) (c + (s : ℝ) • y)) =
    ∑ l ∈ modes, (A l * Real.cos (shift l +
        nativePhase (fun x => integerRowCharacter (a l) (Ψ x)) c s y) +
      B l * Real.sin (shift l +
        nativePhase (fun x => integerRowCharacter (a l) (Ψ x)) c s y)) := by
  unfold finiteTorusFourierProfile
  apply Finset.sum_congr rfl
  intro l _
  rw [map_add, ← add_assoc, physicalIntegerCharacter_eq_nativePhase, ← hshift,
    ← AddCircle.coe_add, Function.Periodic.lift_coe, Function.Periodic.lift_coe]

/-- A common price through grade `J` for the actual torus sum. The choice
uses the full finite list of rows and smooth physical components on a fixed
compact block, and precedes every torus origin, mode shift and native scale. -/
theorem exists_native_torusFourier_jet_bound (modes : Finset L) (a : L → I → ℤ)
    (A B : L → ℝ) (Ψ : X → I → ℝ) {K O : Set X} (hK : IsCompact K)
    (hO : IsOpen O) (hKO : K ⊆ O) (hΨ : ∀ i, ContDiffOn ℝ ∞ (fun x => Ψ x i) O) (J : ℕ) :
    ∃ C > (0 : ℝ), ∀ (offset : L → AddCircle (2 * Real.pi)) (origin : I → AddCircle (2 * Real.pi))
      (c : X) (s : {t : ℝ // 0 < t}), (s : ℝ) ≤ 1 → ∀ y : X, c + (s : ℝ) • y ∈ K →
      ∀ j ≤ J, ‖iteratedFDeriv ℝ j (fun z => finiteTorusFourierProfile modes a A B offset
        (origin + physicalTorusPhase Ψ (s : ℝ) (c + (s : ℝ) • z))) y‖ ≤ C := by
  classical
  let φ (l : L) (x : X) := integerRowCharacter (a l) (Ψ x)
  let p (l : L) (t : ℝ) := A l * Real.cos t + B l * Real.sin t
  have hφ (l : L) : ContDiffOn ℝ ∞ (φ l) O := by
    simp only [φ, integerRowCharacter_apply, zsmul_eq_mul]
    exact ContDiffOn.sum (fun i _ => contDiffOn_const.mul (hΨ i))
  have hp (l : L) : ContDiff ℝ ∞ (p l) := by dsimp [p]; fun_prop
  have hper (l : L) : Periodic (p l) (2 * Real.pi) := by
    intro t
    simp only [p, Real.cos_periodic t, Real.sin_periodic t]
  have each (l : L) := exists_native_periodic_profile_jet_bound (φ l) hK hO hKO (hφ l)
    (p l) (hp l) (period := 2 * Real.pi) (by positivity) (hper l) J
  choose C hC hprice using each
  have hsum : 0 ≤ ∑ l ∈ modes, C l := Finset.sum_nonneg (fun l _ => (hC l).le)
  refine ⟨1 + ∑ l ∈ modes, C l, by linarith, ?_⟩
  intro offset origin c s hs y hy j hj
  have hrepShift (l : L) : ∃ t : ℝ, (t : AddCircle (2 * Real.pi)) =
      offset l + integerRowCharacter (a l) origin :=
    QuotientAddGroup.mk_surjective _
  choose shift hshift using hrepShift
  let f (l : L) (z : X) := p l (shift l + nativePhase (φ l) c s z)
  have hrep : (fun z => finiteTorusFourierProfile modes a A B offset
      (origin + physicalTorusPhase Ψ (s : ℝ) (c + (s : ℝ) • z))) =
      fun z => ∑ l ∈ modes, f l z :=
    funext (finiteTorusFourierProfile_physical modes a A B offset origin Ψ shift hshift c s)
  have ha : ContDiffAt ℝ ∞ (fun z : X => c + (s : ℝ) • z) y :=
    contDiffAt_const.add (contDiffAt_const.smul contDiffAt_id)
  have hf (l : L) : ContDiffAt ℝ (j : ℕ) (f l) y := by
    have hinner := ((hφ l).contDiffAt (hO.mem_nhds (hKO hy))).comp y ha
    have hn : ContDiffAt ℝ ∞ (nativePhase (φ l) c s) y :=
      (contDiffAt_const (c := (s : ℝ)⁻¹)).smul hinner
    exact (((hp l).contDiffAt).comp y (contDiffAt_const.add hn)).of_le (by simp)
  rw [hrep, iteratedFDeriv_fun_sum_apply (fun l _ => hf l)]
  calc
    _ ≤ ∑ l ∈ modes, ‖iteratedFDeriv ℝ j (f l) y‖ := norm_sum_le _ _
    _ ≤ ∑ l ∈ modes, C l := Finset.sum_le_sum fun l _ => hprice l (shift l) c s hs y hy j hj
    _ ≤ _ := by linarith

/-- The physical torus map may live on the manifold. Its single smooth real
vector lift supplies every component on any genuine maximal inverse chart. -/
theorem exists_maximalChart_native_torusFourier_jet_bound
    {M : Type*} [TopologicalSpace M] [ChartedSpace X M]
    (Ψ : M → I → ℝ) (hΨ : ContMDiff 𝓘(ℝ, X) 𝓘(ℝ, I → ℝ) ∞ Ψ)
    (e : OpenPartialHomeomorph M X) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, X) ∞ M)
    (K : Set X) (hK : IsCompact K) (hKe : K ⊆ e.target)
    (modes : Finset L) (a : L → I → ℤ) (A B : L → ℝ) (J : ℕ) :
    ∃ C > (0 : ℝ), ∀ (offset : L → AddCircle (2 * Real.pi)) (origin : I → AddCircle (2 * Real.pi))
      (c : X) (s : {t : ℝ // 0 < t}), (s : ℝ) ≤ 1 → ∀ y : X, c + (s : ℝ) • y ∈ K →
      ∀ j ≤ J, ‖iteratedFDeriv ℝ j (fun z => finiteTorusFourierProfile modes a A B offset
        (origin + physicalTorusPhase Ψ (s : ℝ) (e.symm (c + (s : ℝ) • z)))) y‖ ≤ C := by
  let ψ := Ψ ∘ (e.symm : X → M)
  have hchart (z : X) (hz : z ∈ e.target) : ContDiffAt ℝ ∞ ψ z :=
    ((hΨ (e.symm z)).comp z (contMDiffAt_symm_of_mem_maximalAtlas he hz)).contDiffAt
  have hcomp (i : I) : ContDiffOn ℝ ∞ (fun x => ψ x i) e.target := by
    intro z hz
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i).contDiff.contDiffAt.comp z
      (hchart z hz)).contDiffWithinAt
  exact exists_native_torusFourier_jet_bound modes a A B ψ hK e.open_target hKe hcomp J

#print axioms nativePhase_integerRowCharacter
#print axioms physicalIntegerCharacter_eq_nativePhase
#print axioms finiteTorusFourierProfile_physical
#print axioms exists_native_torusFourier_jet_bound

#print axioms exists_maximalChart_native_torusFourier_jet_bound

end CriticalEmbedding.Installation
