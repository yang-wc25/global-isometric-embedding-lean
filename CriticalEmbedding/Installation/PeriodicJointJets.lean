import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Algebra.Order.ToIntervalMod

/-! # Uniform joint jets on a compact material class and an unrestricted angle

The numerical ceiling is chosen before the material field or its phase.
Integer angular translations preserve every joint derivative. Only the
positive jets of a later actual reading are paid in the composition bound;
no bound on the value of that phase is required.
-/

set_option autoImplicit false
noncomputable section
open Set Metric
open scoped ContDiff Topology

namespace CriticalEmbedding.Installation.PeriodicJointJets

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The complete joint tensors, including mixed material/angular slots, have
one ceiling at every angular reading and every point of the fixed compact set. -/
theorem exists_compact_cylinder_bound (f : E × ℝ → W) (hf : ContDiff ℝ ∞ f)
    (T : ℝ) (hT : 0 < T) (hp : ∀ u, Function.Periodic (fun θ => f (u,θ)) T)
    (K : Set E) (hK : IsCompact K) (J : ℕ) :
    ∃ C > (0:ℝ), ∀ u ∈ K, ∀ θ : ℝ, ∀ j ≤ J,
      ‖iteratedFDeriv ℝ j f (u,θ)‖ ≤ C := by
  have hb (j : ℕ) : ∃ C > (0:ℝ), ∀ z ∈ K ×ˢ Icc 0 T,
      ‖iteratedFDeriv ℝ j f z‖ ≤ C := by
    obtain ⟨C,hC⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn
      (f := iteratedFDeriv ℝ j f) (hf.continuous_iteratedFDeriv (by simp)).continuousOn
    exact ⟨max 1 C,zero_lt_one.trans_le (le_max_left _ _),
      fun z hz => (hC z hz).trans (le_max_right _ _)⟩
  choose B hB hbound using hb
  let C := 1 + ∑ i ∈ Finset.range (J+1), B i
  have hsum := Finset.sum_nonneg (s := Finset.range (J+1)) (fun i _ => (hB i).le)
  refine ⟨C,by dsimp [C]; linarith,?_⟩
  intro u hu θ j hj
  let t := toIcoMod hT 0 θ
  let k := toIcoDiv hT 0 θ
  let shift : E × ℝ := (0,k • T)
  have heq : (u,θ) = (u,t) + shift := by simp [t,k,shift]
  have hshift : (fun z : E × ℝ => f (z+shift)) = f := by
    funext z
    change f (z.1+0,z.2+k • T) = f (z.1,z.2)
    simpa only [add_zero] using (hp z.1).zsmul k z.2
  rw [heq,← iteratedFDeriv_comp_add_right j shift (u,t),hshift]
  have ht := toIcoMod_mem_Ico' hT θ
  have hbase := hbound j (u,t) ⟨hu,ht.1,ht.2.le⟩
  have hjB := Finset.single_le_sum (fun i _ => (hB i).le)
    (Finset.mem_range.mpr (by omega : j < J+1))
  exact hbase.trans (by dsimp [C]; linarith)

/-- The same preselected ceiling pays a later true material field and phase.
The assumed derivative bounds concern their raw tuple, not the composite. -/
theorem exists_actual_reading_bound (f : E × ℝ → W) (hf : ContDiff ℝ ∞ f)
    (T : ℝ) (hT : 0 < T) (hp : ∀ u, Function.Periodic (fun θ => f (u,θ)) T)
    (K : Set E) (hK : IsCompact K) (J : ℕ) (D : ℝ) (hD : 1 ≤ D) :
    ∃ H > (0:ℝ), ∀ (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (O : Set X) (_ : IsOpen O) (u : X → E) (θ : X → ℝ),
      ContDiffOn ℝ J (fun x => (u x,θ x)) O →
      (∀ x ∈ O, u x ∈ K) →
      ∀ x ∈ O, (∀ i, 1 ≤ i → i ≤ J →
        ‖iteratedFDeriv ℝ i (fun y => (u y,θ y)) x‖ ≤ D^i) →
      ∀ j ≤ J, ‖iteratedFDeriv ℝ j (fun y => f (u y,θ y)) x‖ ≤ H := by
  obtain ⟨C,hC,hbound⟩ := exists_compact_cylinder_bound f hf T hT hp K hK J
  refine ⟨(J.factorial:ℝ)*C*D^J,by positivity,?_⟩
  intro X _ _ O hO u θ hs hval x hx hraw j hj
  let raw : X → E × ℝ := fun y => (u y,θ y)
  have houter : ContDiffOn ℝ J f univ := (hf.of_le (by simp)).contDiffOn
  have hs' (i : ℕ) (hi : i ≤ j) :
      ‖iteratedFDerivWithin ℝ i f univ (raw x)‖ ≤ C := by
    rw [iteratedFDerivWithin_univ]
    exact hbound (u x) (hval x hx) (θ x) i (hi.trans hj)
  have hr' (i : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) :
      ‖iteratedFDerivWithin ℝ i raw O x‖ ≤ D^i := by
    rw [iteratedFDerivWithin_of_isOpen i hO hx]
    exact hraw i hi (hij.trans hj)
  have h := norm_iteratedFDerivWithin_comp_le houter hs
    (by exact_mod_cast hj : (j : ℕ∞ω) ≤ J) uniqueDiffOn_univ hO.uniqueDiffOn
    (mapsTo_univ _ _) hx hs' hr'
  rw [iteratedFDerivWithin_of_isOpen j hO hx] at h
  have hfac : (j.factorial : ℝ) ≤ J.factorial := by exact_mod_cast Nat.factorial_le hj
  exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_right hfac hC.le)
    (pow_le_pow_right₀ hD hj) (pow_nonneg (zero_le_one.trans hD) _) (by positivity))

#print axioms exists_compact_cylinder_bound
#print axioms exists_actual_reading_bound

end CriticalEmbedding.Installation.PeriodicJointJets
