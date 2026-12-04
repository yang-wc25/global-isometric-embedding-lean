import CriticalEmbedding.Correction.Phase1.NativeQuarticTail

/-! Conditional assembly at a finite material grade, for the one actual
quartic position in TeX 3103–3108. The low defect is computed from actual
derivatives through weight four. Its analytic smallness must be proved by
the returns and the means. -/

noncomputable section
set_option autoImplicit false
open Manifold
open scoped ContDiff RealInnerProductSpace

namespace CriticalEmbedding.Correction.Phase1

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Finite regularity and the weighted velocity bounds of a position at x. -/
def NativeVelocityTable (k : ℕ) (s : Set E) (x : E) (δ : ℝ) (P : E → V) (p : ℝ) : Prop :=
  ContDiffOn ℝ ((k : ℕ∞ω)+1) P s ∧
    ∀ i ≤ k, δ^i * ‖iteratedFDerivWithin ℝ i (fderivWithin ℝ P s) s x‖ ≤ p

private theorem NativeVelocityTable.lowerGrade {i j : ℕ} (hij : i ≤ j) {s : Set E} {x : E}
    {δ p : ℝ} {P : E → V} (hP : NativeVelocityTable j s x δ P p) :
    NativeVelocityTable i s x δ P p := by
  refine ⟨hP.1.of_le ?_, fun n hn => hP.2 n (hn.trans hij)⟩
  exact add_le_add (by exact_mod_cast hij : (i : ℕ∞ω) ≤ (j : ℕ∞ω)) le_rfl

/-- The operator-valued k-th velocity derivative of the same summed position. -/
theorem weighted_quarticPosition_velocity_jet_le {k : ℕ} {s : Set E} (hs : IsOpen s) {x : E}
    (hx : x ∈ s) (t : ℝ) {δ a b c d : ℝ} (hδ : 0 ≤ δ) {A B C D : E → V}
    (hA : NativeVelocityTable k s x δ A a) (hB : NativeVelocityTable k s x δ B b)
    (hC : NativeVelocityTable k s x δ C c) (hD : NativeVelocityTable k s x δ D d) :
    δ^k * ‖iteratedFDerivWithin ℝ k (fderivWithin ℝ (t • A + t^2 • B + t^3 • C + t^4 • D) s) s x‖ ≤
      |t| * a + |t|^2*b + |t|^3*c + |t|^4*d := by
  let DP := fun (P : E → V) => fderivWithin ℝ P s
  have he : s.EqOn (fderivWithin ℝ (t • A + t^2 • B + t^3 • C + t^4 • D) s)
      (t • DP A + t^2 • DP B + t^3 • DP C + t^4 • DP D) := by
    intro y hy
    have hd {P : E → V} {p : ℝ} (hp : NativeVelocityTable k s x δ P p) :
        HasFDerivWithinAt P (DP P y) s y :=
      ((hp.1 y hy).differentiableWithinAt (by simp)).hasFDerivWithinAt
    exact (((((hd hA).const_smul t).add ((hd hB).const_smul (t^2))).add
      ((hd hC).const_smul (t^3))).add ((hd hD).const_smul (t^4))).fderivWithin (hs.uniqueDiffOn y hy)
  rw [he.iteratedFDerivWithin (𝕜 := ℝ) k hx]
  let Good := fun (f : E → E →L[ℝ] V) (p : ℝ) =>
    ContDiffWithinAt ℝ k f s x ∧ δ^k * ‖iteratedFDerivWithin ℝ k f s x‖ ≤ p
  have add {f g : E → E →L[ℝ] V} {p q : ℝ} (hf : Good f p) (hg : Good g q) :
      Good (f+g) (p+q) := by
    refine ⟨hf.1.add hg.1, ?_⟩
    rw [iteratedFDerivWithin_add_apply hf.1 hg.1 hs.uniqueDiffOn hx]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hδ k)).trans
      (by rw [mul_add]; exact add_le_add hf.2 hg.2)
  have atom (r : ℝ) {P : E → V} {p : ℝ} (hp : NativeVelocityTable k s x δ P p) :
      Good (r • DP P) (|r| * p) := by
    have hr : ContDiffOn ℝ k (DP P) s := hp.1.fderivWithin hs.uniqueDiffOn le_rfl
    refine ⟨(hr x hx).const_smul r, ?_⟩
    rw [iteratedFDerivWithin_const_smul_apply (hr x hx) hs.uniqueDiffOn hx, norm_smul, Real.norm_eq_abs]
    calc
      _ = |r| * (δ^k * ‖iteratedFDerivWithin ℝ k (DP P) s x‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hp.2 k le_rfl) (abs_nonneg r)
  have hfinal : δ^k * ‖iteratedFDerivWithin ℝ k
      (t • DP A + t^2 • DP B + t^3 • DP C + t^4 • DP D) s x‖ ≤
      |t| * a + |t^2| * b + |t^3| * c + |t^4| * d := (add (add (add (atom t hA) (atom (t^2) hB)) (atom (t^3) hC))
    (atom (t^4) hD)).2
  simpa only [abs_pow] using hfinal

variable {E' H M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E' H} [TopologicalSpace M] [ChartedSpace H M] {N : ℕ}
local notation "Ambient" => EuclideanSpace ℝ (Fin N)

/-- Weight-five through weight-eight speed polynomial, with all mixed terms. -/
def quarticTailPrice (t a b c d : ℝ) : ℝ :=
  |t|^5 * (2*a*d + 2*b*c) + |t|^6 * (2*b*d + c^2) + |t|^7 * (2*c*d) + |t|^8 * d^2

/-- A genuine k-th derivative bound for the pulled-back original bilinear remainder. -/
theorem weighted_materialQuarticRemainder_jet_le {s : Set E} (hs : IsOpen s) {x : E} (hx : x ∈ s)
    (t : ℝ) (ψ : E → M) (A B C D : M → Ambient) (u v : E) {k : ℕ} {δ a b c d : ℝ} (hδ : 0 ≤ δ)
    (hψ : ∀ y ∈ s, MDifferentiableAt 𝓘(ℝ,E) I ψ y)
    (hA : ∀ y ∈ s, MDifferentiableAt I 𝓘(ℝ,Ambient) A (ψ y))
    (hB : ∀ y ∈ s, MDifferentiableAt I 𝓘(ℝ,Ambient) B (ψ y))
    (hC : ∀ y ∈ s, MDifferentiableAt I 𝓘(ℝ,Ambient) C (ψ y))
    (hD : ∀ y ∈ s, MDifferentiableAt I 𝓘(ℝ,Ambient) D (ψ y))
    (ha : NativeVelocityTable k s x δ (A ∘ ψ) a) (hb : NativeVelocityTable k s x δ (B ∘ ψ) b)
    (hc : NativeVelocityTable k s x δ (C ∘ ψ) c) (hd : NativeVelocityTable k s x δ (D ∘ ψ) d) :
    δ^k * ‖iteratedFDerivWithin ℝ k (materialQuarticRemainder (I := I) t ψ A B C D u v) s x‖ ≤
      2^k * quarticTailPrice t a b c d * (‖u‖*‖v‖) := by
  rw [materialQuarticRemainder_jet_eq hs t ψ A B C D u v hψ hA hB hC hD k hx]
  exact weighted_nativeQuarticTail_jet_le hs hx t u v hδ _ _ _ _ ha.1 hb.1 hc.1 hd.1 ha.2 hb.2 hc.2 hd.2

/-- Evaluate both slots of a true metric tensor field on the differential of
the same material parameterization, keeping the coordinate vectors fixed. -/
def materialTensorComponent (ψ : E → M) (S : TensorSection (I := I) (M := M)) (u v x : E) : ℝ :=
  let ξ := fun w : E => mfderiv 𝓘(ℝ,E) I ψ x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w)
  S (ψ x) (ξ u) (ξ v)

/-- The unsolved low defect appearing in the finite return, before adding any
terms of weight at least five. All four coefficients are the actual positions. -/
def materialQuarticLowDefect (h t μ : ℝ) (T : SymmetricTensorSection (I := I) (M := M))
    (ψ : E → M) (F A B C D : M → Ambient) (u v : E) : E → ℝ :=
  materialTensorComponent (I := I) ψ (h • T.val - quarticLowStrain (I := I) t μ F A B C D) u v

/-- Conditional assembly. The (k+2)-th velocity grade and k-th full comparison defect
refer to a single V. Only the low polynomial defect is separately required to
be small; the complete high tail is controlled by the four velocity tables. -/
theorem materialQuartic_velocity_and_comparison_bound {s : Set E} (hs : IsOpen s) {x : E} (hx : x ∈ s)
    (h t μ : ℝ) (T : SymmetricTensorSection (I := I) (M := M)) (ψ : E → M)
    (F A B C D : M → Ambient) (u v : E) {k : ℕ} {δ a b c d e : ℝ} (hδ : 0 ≤ δ)
    (hψ : ∀ y ∈ s, MDifferentiableAt 𝓘(ℝ,E) I ψ y)
    (hA : ContMDiff I 𝓘(ℝ,Ambient) ∞ A) (hB : ContMDiff I 𝓘(ℝ,Ambient) ∞ B)
    (hC : ContMDiff I 𝓘(ℝ,Ambient) ∞ C) (hD : ContMDiff I 𝓘(ℝ,Ambient) ∞ D)
    (ha : NativeVelocityTable (k+2) s x δ (A ∘ ψ) a) (hb : NativeVelocityTable (k+2) s x δ (B ∘ ψ) b)
    (hc : NativeVelocityTable (k+2) s x δ (C ∘ ψ) c) (hd : NativeVelocityTable (k+2) s x δ (D ∘ ψ) d)
    (hLowReg : ContDiffWithinAt ℝ k (materialQuarticLowDefect h t μ T ψ F A B C D u v) s x)
    (hLow : δ^k * ‖iteratedFDerivWithin ℝ k (materialQuarticLowDefect h t μ T ψ F A B C D u v) s x‖ ≤ e) :
    let W := quarticPosition t A B C D
    δ^(k+2) * ‖iteratedFDerivWithin ℝ (k+2) (fderivWithin ℝ (W ∘ ψ) s) s x‖ ≤
      |t| * a + |t|^2*b + |t|^3*c + |t|^4*d ∧
    δ^k * ‖iteratedFDerivWithin ℝ k
      (materialTensorComponent ψ (comparisonResidual h μ T F W) u v) s x‖ ≤
      e + 2^k * quarticTailPrice t a b c d * (‖u‖*‖v‖) := by
  dsimp only
  constructor
  · exact weighted_quarticPosition_velocity_jet_le hs hx t hδ ha hb hc hd
  have hgrade : k ≤ k+2 := Nat.le_add_right _ _
  have haLow := ha.lowerGrade hgrade
  have hbLow := hb.lowerGrade hgrade
  have hcLow := hc.lowerGrade hgrade
  have hdLow := hd.lowerGrade hgrade
  let low := materialQuarticLowDefect h t μ T ψ F A B C D u v
  let tail := nativeQuarticTail t s (A ∘ ψ) (B ∘ ψ) (C ∘ ψ) (D ∘ ψ) u v
  have htailReg : ContDiffWithinAt ℝ k tail s x := by
    have pair {P Q : M → Ambient} {p q : ℝ}
        (hp : NativeVelocityTable k s x δ (P ∘ ψ) p) (hq : NativeVelocityTable k s x δ (Q ∘ ψ) q) :
        ContDiffWithinAt ℝ k (nativeMetricPairOn s (P ∘ ψ) (Q ∘ ψ) u v) s x := by
      have hP : ContDiffOn ℝ k (fderivWithin ℝ (P ∘ ψ) s) s := hp.1.fderivWithin hs.uniqueDiffOn le_rfl
      have hQ : ContDiffOn ℝ k (fderivWithin ℝ (Q ∘ ψ) s) s := hq.1.fderivWithin hs.uniqueDiffOn le_rfl
      have hpair : ContDiffOn ℝ k (nativeMetricPairOn s (P ∘ ψ) (Q ∘ ψ) u v) s :=
        (hP.clm_apply contDiffOn_const).inner ℝ (hQ.clm_apply contDiffOn_const)
      exact hpair x hx
    exact ((((((pair haLow hdLow).add (pair hdLow haLow)).add ((pair hbLow hcLow).add (pair hcLow hbLow))).const_smul (t^5)).add
        ((((pair hbLow hdLow).add (pair hdLow hbLow)).add (pair hcLow hcLow)).const_smul (t^6))).add
      (((pair hcLow hdLow).add (pair hdLow hcLow)).const_smul (t^7))).add ((pair hdLow hdLow).const_smul (t^8))
  have eqTail := materialQuarticRemainder_eqOn_tail hs t ψ A B C D u v hψ
    (fun y _ => (hA (ψ y)).mdifferentiableAt (by simp)) (fun y _ => (hB (ψ y)).mdifferentiableAt (by simp))
    (fun y _ => (hC (ψ y)).mdifferentiableAt (by simp)) (fun y _ => (hD (ψ y)).mdifferentiableAt (by simp))
  have eqRes : s.EqOn (materialTensorComponent ψ
      (comparisonResidual h μ T F (quarticPosition t A B C D)) u v) (low - tail) := by
    intro y hy
    rw [Pi.sub_apply]
    dsimp only [tail]
    rw [← eqTail hy]
    unfold materialTensorComponent
    rw [comparisonResidual_quarticPosition h t μ F A B C D T hA hB hC hD (ψ y)]
    rfl
  rw [eqRes.iteratedFDerivWithin (𝕜 := ℝ) k hx,
    iteratedFDerivWithin_sub_apply hLowReg htailReg hs.uniqueDiffOn hx]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left (norm_sub_le _ _) (pow_nonneg hδ k)
    _ = _ := mul_add _ _ _
    _ ≤ _ := add_le_add hLow (weighted_nativeQuarticTail_jet_le hs hx t u v hδ
      _ _ _ _ haLow.1 hbLow.1 hcLow.1 hdLow.1 haLow.2 hbLow.2 hcLow.2 hdLow.2)

#print axioms weighted_quarticPosition_velocity_jet_le
#print axioms weighted_materialQuarticRemainder_jet_le
#print axioms materialQuartic_velocity_and_comparison_bound

end CriticalEmbedding.Correction.Phase1
