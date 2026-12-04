import CriticalEmbedding.Correction.Phase1.NativeMetricBridge
import CriticalEmbedding.Correction.Phase1.QuarticCorrection

/-! The differentiated high-weight residual (TeX 3252–3275) on one fixed
material chart. All four coefficient positions are evaluated on the same
buffer with the same two constant source directions. -/

noncomputable section
set_option autoImplicit false

open Manifold
open scoped ContDiff RealInnerProductSpace

namespace CriticalEmbedding.Correction.Phase1

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def nativeQuarticTail (t : ℝ) (s : Set E) (A B C D : E → V) (u v : E) : E → ℝ :=
  let pair := fun P Q => nativeMetricPairOn s P Q u v
  let cross := fun P Q => pair P Q + pair Q P
  t^5 • (cross A D + cross B C) + t^6 • (cross B D + pair C C) +
    t^7 • cross C D + t^8 • pair D D

/-- A k-th derivative bound on the entire sum of the five-through-eight
weight terms, priced by the actual four operator-valued velocity tables. -/
theorem weighted_nativeQuarticTail_jet_le {k : ℕ} {s : Set E} (hs : IsOpen s)
    {x : E} (hx : x ∈ s) (t : ℝ) (u v : E) {δ a b c d : ℝ} (hδ : 0 ≤ δ)
    (A B C D : E → V)
    (hA : ContDiffOn ℝ ((k : ℕ∞ω) + 1) A s) (hB : ContDiffOn ℝ ((k : ℕ∞ω) + 1) B s)
    (hC : ContDiffOn ℝ ((k : ℕ∞ω) + 1) C s) (hD : ContDiffOn ℝ ((k : ℕ∞ω) + 1) D s)
    (ha : ∀ i ≤ k, δ^i * ‖iteratedFDerivWithin ℝ i (fderivWithin ℝ A s) s x‖ ≤ a)
    (hb : ∀ i ≤ k, δ^i * ‖iteratedFDerivWithin ℝ i (fderivWithin ℝ B s) s x‖ ≤ b)
    (hc : ∀ i ≤ k, δ^i * ‖iteratedFDerivWithin ℝ i (fderivWithin ℝ C s) s x‖ ≤ c)
    (hd : ∀ i ≤ k, δ^i * ‖iteratedFDerivWithin ℝ i (fderivWithin ℝ D s) s x‖ ≤ d) :
    δ^k * ‖iteratedFDerivWithin ℝ k (nativeQuarticTail t s A B C D u v) s x‖ ≤
      2^k * (|t|^5 * (2*a*d + 2*b*c) + |t|^6 * (2*b*d + c^2) +
        |t|^7 * (2*c*d) + |t|^8 * d^2) * (‖u‖*‖v‖) := by
  let Good := fun (f : E → ℝ) (K : ℝ) =>
    ContDiffWithinAt ℝ k f s x ∧ δ^k * ‖iteratedFDerivWithin ℝ k f s x‖ ≤ K
  have add {f g : E → ℝ} {p q : ℝ} (hf : Good f p) (hg : Good g q) :
      Good (f+g) (p+q) := by
    refine ⟨hf.1.add hg.1, ?_⟩
    rw [iteratedFDerivWithin_add_apply hf.1 hg.1 hs.uniqueDiffOn hx]
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hδ k)
      _ = _ := mul_add _ _ _
      _ ≤ _ := add_le_add hf.2 hg.2
  have scale (r : ℝ) {f : E → ℝ} {p : ℝ} (hf : Good f p) : Good (r • f) (|r| * p) := by
    refine ⟨hf.1.const_smul r, ?_⟩
    rw [iteratedFDerivWithin_const_smul_apply hf.1 hs.uniqueDiffOn hx, norm_smul, Real.norm_eq_abs]
    calc
      _ = |r| * (δ^k * ‖iteratedFDerivWithin ℝ k f s x‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hf.2 (abs_nonneg r)
  let Vel := fun (P : E → V) (p : ℝ) =>
    ContDiffOn ℝ ((k : ℕ∞ω)+1) P s ∧
    ∀ i ≤ k, δ^i * ‖iteratedFDerivWithin ℝ i (fderivWithin ℝ P s) s x‖ ≤ p
  have pair {P Q : E → V} {p q : ℝ} (hP : Vel P p) (hQ : Vel Q q) :
      Good (nativeMetricPairOn s P Q u v) ((2:ℝ)^k * (p*q) * (‖u‖*‖v‖)) := by
    have hDP : ContDiffOn ℝ k (fderivWithin ℝ P s) s := hP.1.fderivWithin hs.uniqueDiffOn le_rfl
    have hDQ : ContDiffOn ℝ k (fderivWithin ℝ Q s) s := hQ.1.fderivWithin hs.uniqueDiffOn le_rfl
    have hpair : ContDiffOn ℝ k (nativeMetricPairOn s P Q u v) s :=
      (hDP.clm_apply contDiffOn_const).inner ℝ (hDQ.clm_apply contDiffOn_const)
    exact ⟨hpair x hx, weighted_nativeMetricPairOn_jet_le hs hx hP.1 hQ.1 u v hδ hP.2 hQ.2⟩
  have aA : Vel A a := ⟨hA, ha⟩
  have bB : Vel B b := ⟨hB, hb⟩
  have cC : Vel C c := ⟨hC, hc⟩
  have dD : Vel D d := ⟨hD, hd⟩
  have fifth := scale (t^5) (add (add (pair aA dD) (pair dD aA)) (add (pair bB cC) (pair cC bB)))
  have sixth := scale (t^6) (add (add (pair bB dD) (pair dD bB)) (pair cC cC))
  have seventh := scale (t^7) (add (pair cC dD) (pair dD cC))
  have eighth := scale (t^8) (pair dD dD)
  calc
    _ ≤ _ := (add (add (add fifth sixth) seventh) eighth).2
    _ = _ := by simp only [abs_pow]; ring

section ActualRemainder

variable {E' H M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E' H} [TopologicalSpace M] [ChartedSpace H M] {N : ℕ}
local notation "Ambient" => EuclideanSpace ℝ (Fin N)

/-- Entire remainder of the original four positions evaluated in the two
actual directions transported from the fixed material coordinates. -/
def materialQuarticRemainder (t : ℝ) (ψ : E → M) (A B C D : M → Ambient) (u v x : E) : ℝ :=
  let dir := fun w : E => mfderiv 𝓘(ℝ,E) I ψ x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w)
  quarticRemainder (I := I) t A B C D (ψ x) (dir u) (dir v)

theorem materialQuarticRemainder_eqOn_tail {s : Set E} (hs : IsOpen s) (t : ℝ) (ψ : E → M)
    (A B C D : M → Ambient) (u v : E) (hψ : ∀ x ∈ s, MDifferentiableAt 𝓘(ℝ,E) I ψ x)
    (hA : ∀ x ∈ s, MDifferentiableAt I 𝓘(ℝ, Ambient) A (ψ x))
    (hB : ∀ x ∈ s, MDifferentiableAt I 𝓘(ℝ, Ambient) B (ψ x))
    (hC : ∀ x ∈ s, MDifferentiableAt I 𝓘(ℝ, Ambient) C (ψ x))
    (hD : ∀ x ∈ s, MDifferentiableAt I 𝓘(ℝ, Ambient) D (ψ x)) :
    s.EqOn (materialQuarticRemainder (I := I) t ψ A B C D u v)
      (nativeQuarticTail t s (A ∘ ψ) (B ∘ ψ) (C ∘ ψ) (D ∘ ψ) u v) := by
  intro x hx
  unfold nativeQuarticTail nativeMetricPairOn
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    nativeVelocityOn_comp_chart hs hx A ψ (hA x hx) (hψ x hx) u,
    nativeVelocityOn_comp_chart hs hx B ψ (hB x hx) (hψ x hx) u,
    nativeVelocityOn_comp_chart hs hx C ψ (hC x hx) (hψ x hx) u,
    nativeVelocityOn_comp_chart hs hx D ψ (hD x hx) (hψ x hx) u,
    nativeVelocityOn_comp_chart hs hx A ψ (hA x hx) (hψ x hx) v,
    nativeVelocityOn_comp_chart hs hx B ψ (hB x hx) (hψ x hx) v,
    nativeVelocityOn_comp_chart hs hx C ψ (hC x hx) (hψ x hx) v,
    nativeVelocityOn_comp_chart hs hx D ψ (hD x hx) (hψ x hx) v]
  rfl

/-- All observation derivatives on the actual graph, including the variation
of the chart differential, agree with the derivatives on the native buffer.
Combining this equality with weighted_nativeQuarticTail_jet_le gives the
same quantitative bound from the four composed position jets. -/
theorem materialQuarticRemainder_jet_eq {s : Set E} (hs : IsOpen s) (t : ℝ) (ψ : E → M)
    (A B C D : M → Ambient) (u v : E) (hψ : ∀ x ∈ s, MDifferentiableAt 𝓘(ℝ,E) I ψ x)
    (hA : ∀ x ∈ s, MDifferentiableAt I 𝓘(ℝ, Ambient) A (ψ x))
    (hB : ∀ x ∈ s, MDifferentiableAt I 𝓘(ℝ, Ambient) B (ψ x))
    (hC : ∀ x ∈ s, MDifferentiableAt I 𝓘(ℝ, Ambient) C (ψ x))
    (hD : ∀ x ∈ s, MDifferentiableAt I 𝓘(ℝ, Ambient) D (ψ x)) (k : ℕ) :
    s.EqOn (iteratedFDerivWithin ℝ k (materialQuarticRemainder (I := I) t ψ A B C D u v) s)
      (iteratedFDerivWithin ℝ k (nativeQuarticTail t s (A ∘ ψ) (B ∘ ψ) (C ∘ ψ) (D ∘ ψ) u v) s) :=
  (materialQuarticRemainder_eqOn_tail hs t ψ A B C D u v hψ hA hB hC hD).iteratedFDerivWithin k

end ActualRemainder

#print axioms materialQuarticRemainder_eqOn_tail
#print axioms materialQuarticRemainder_jet_eq

#print axioms weighted_nativeQuarticTail_jet_le

end CriticalEmbedding.Correction.Phase1
