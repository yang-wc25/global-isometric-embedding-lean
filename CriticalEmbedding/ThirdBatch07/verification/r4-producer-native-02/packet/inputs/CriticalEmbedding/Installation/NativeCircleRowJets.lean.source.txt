import CriticalEmbedding.Installation.NativeCircleStage

/-! # Finite jets of the old normal strain for the actual ordinary circle

The old-row inputs are the contracted projected Hessians of the old native
map along the two actual frame columns. The output is the mixed part of
the metric increment after removal of the complete quadratic Gram.
-/

noncomputable section

open Filter
open scoped Topology ContDiff
open CriticalEmbedding.Reference CriticalEmbedding.Installation.DonorJets
open CriticalEmbedding.Installation.NormalStrain CriticalEmbedding.Installation.NativeCircleStage

namespace CriticalEmbedding.Installation.NativeCircleRowJets

variable {n N : ℕ}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)

def pairedRow (P U : D → V) (v w x : D) : ℝ :=
  inner ℝ (oldProjected P x v w) (U x)

def oldStrain (P : D → V) (a θ : D → ℝ) (e p : D → V) (μ : ℝ) (v w x : D) : ℝ :=
  let Z := circlePosition a θ e p μ
  coordinateGram (P+Z) x v w - coordinateGram P x v w - coordinateGram Z x v w

theorem pairedRow_contDiffOn (J : ℕ) (P U : D → V) (v w : D) (O : Set D)
    (hO : IsOpen O) (hP : ContDiffOn ℝ (J+2 : ℕ) P O) (hU : ContDiffOn ℝ J U O)
    (hn : ∀ x ∈ O, U x ∈ (LinearMap.range (fderiv ℝ P x).toLinearMap)ᗮ) :
    ContDiffOn ℝ J (pairedRow P U v w) O := by
  have h := rowError_contDiffOn J P U (fun _ => 0) 0 0 v w O hO hP hU contDiffOn_const hn
  apply h.congr
  intro x _
  simp [rowError, pairedRow, oldProjected]

/-- Both unused rows enter with their actual angles and the common sign
of the circle displacement. The angle need not have nonzero differential. -/
theorem oldStrain_eq (P : D → V) (a θ : D → ℝ) (e p : D → V) (μ : ℝ) (v w x : D)
    (hP : ContDiffAt ℝ 2 P x) (ha : DifferentiableAt ℝ a x) (hθ : DifferentiableAt ℝ θ x)
    (he : DifferentiableAt ℝ e x) (hp : DifferentiableAt ℝ p x)
    (hn : ∀ᶠ y in 𝓝 x, e y ∈ (LinearMap.range (fderiv ℝ P y).toLinearMap)ᗮ ∧
      p y ∈ (LinearMap.range (fderiv ℝ P y).toLinearMap)ᗮ) :
    oldStrain P a θ e p μ v w x = 2*μ*(a x *
      (Real.cos (θ x) * pairedRow P e v w x + Real.sin (θ x) * pairedRow P p v w x)) := by
  let Z := circlePosition a θ e p μ
  have hz : DifferentiableAt ℝ Z x :=
    (ha.const_mul (-μ)).smul ((hθ.cos.smul he).add (hθ.sin.smul hp))
  have hnz : ∀ᶠ y in 𝓝 x, Z y ∈ (LinearMap.range (fderiv ℝ P y).toLinearMap)ᗮ := by
    filter_upwards [hn] with y hy
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hy.1)
      (Submodule.smul_mem _ _ hy.2))
  change coordinateGram (P+Z) x v w - coordinateGram P x v w - _ = _
  rw [metric_increment_projected P Z x v w hP hz hnz]
  simp only [Z, circlePosition, primitiveCircle, real_inner_smul_right, inner_add_right, pairedRow,
    oldProjected]
  ring

private theorem product_bound (J : ℕ) (r : {t : ℝ // 0 < t}) (O S : Set D)
    (hO : IsOpen O) (hSO : S ⊆ O) (f g : D → ℝ) (A B : ℝ)
    (hf : ContDiffOn ℝ J f O) (hg : ContDiffOn ℝ J g O)
    (hA : WeightedJetBound J r S f A) (hB : WeightedJetBound J r S g B) :
    WeightedJetBound J r S (fun y => f y*g y) (2^J*A*B) := by
  refine ⟨by have := hA.1; have := hB.1; positivity, ?_⟩
  intro j hj x hx
  exact (weighted_product_at J r O S hO hSO f g A B hf hg hA hB j hj x hx).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hj) hA.1) hB.1)

/-- Finite-grade old normal charge. The bound is quadratic in the signed
stage amplitude for every jet whenever the actual previous row bounds carry
one power of its absolute value. The constant is fixed by the amplitude and
angular profile budgets and the grade before that amplitude is selected. -/
theorem oldStrain_weightedJets (J : ℕ) (r : {t : ℝ // 0 < t}) (O S : Set D)
    (hO : IsOpen O) (hSO : S ⊆ O) (P : D → V) (a θ : D → ℝ) (e p : D → V)
    (μ A T old : ℝ) (ho : 0 ≤ old) (v w : D) (hP : ContDiffOn ℝ (J+2 : ℕ) P O)
    (ha : ContDiffOn ℝ (J+1 : ℕ) a O) (hθ : ContDiffOn ℝ (J+1 : ℕ) θ O)
    (he : ContDiffOn ℝ (J+1 : ℕ) e O) (hp : ContDiffOn ℝ (J+1 : ℕ) p O)
    (hn : ∀ x ∈ O, e x ∈ (LinearMap.range (fderiv ℝ P x).toLinearMap)ᗮ ∧
      p x ∈ (LinearMap.range (fderiv ℝ P x).toLinearMap)ᗮ)
    (hA : WeightedJetBound J r S a A)
    (hC : WeightedJetBound J r S (fun y => Real.cos (θ y)) T)
    (hS : WeightedJetBound J r S (fun y => Real.sin (θ y)) T)
    (hE : WeightedJetBound J r S (pairedRow P e v w) (|μ| *old))
    (hQ : WeightedJetBound J r S (pairedRow P p v w) (|μ| *old)) :
    WeightedJetBound J r S (oldStrain P a θ e p μ v w) (μ^2*(4*(2^J)^2*A*T)*old) := by
  have hJ : (J : ℕ∞ω) ≤ (J+1 : ℕ) := by simp
  have h1 : ((J+1 : ℕ) : ℕ∞ω) ≠ 0 := by simp
  have h2 : (2 : ℕ∞ω) ≤ (J+2 : ℕ) := by exact_mod_cast (show 2 ≤ J+2 by omega)
  let ce := fun y => Real.cos (θ y) * pairedRow P e v w y
  let sp := fun y => Real.sin (θ y) * pairedRow P p v w y
  let M := 2^J*T*(|μ| *old)
  have ehr := pairedRow_contDiffOn J P e v w O hO hP (he.of_le hJ) (fun x hx => (hn x hx).1)
  have phr := pairedRow_contDiffOn J P p v w O hO hP (hp.of_le hJ) (fun x hx => (hn x hx).2)
  have hc : ContDiffOn ℝ J ce O := ((hθ.of_le hJ).cos).mul ehr
  have hs : ContDiffOn ℝ J sp O := ((hθ.of_le hJ).sin).mul phr
  have bc : WeightedJetBound J r S ce M :=
    product_bound J r O S hO hSO _ _ T _ ((hθ.of_le hJ).cos) ehr hC hE
  have bs : WeightedJetBound J r S sp M :=
    product_bound J r O S hO hSO _ _ T _ ((hθ.of_le hJ).sin) phr hS hQ
  have bsum : WeightedJetBound J r S (ce+sp) (M+M) := by
    refine ⟨add_nonneg bc.1 bs.1, ?_⟩
    intro j hj x hx
    have hj' : (j : ℕ∞ω) ≤ J := by exact_mod_cast hj
    have hxN := hO.mem_nhds (hSO hx)
    rw [iteratedFDeriv_add_apply ((hc.contDiffAt hxN).of_le hj') ((hs.contDiffAt hxN).of_le hj')]
    calc
      _ ≤ (r:ℝ)^j * (‖iteratedFDeriv ℝ j ce x‖+‖iteratedFDeriv ℝ j sp x‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg r.property.le _)
      _ ≤ _ := by rw [mul_add]; exact add_le_add (bc.2 j hj x hx) (bs.2 j hj x hx)
  let B := fun y => a y*(ce+sp) y
  have hB : ContDiffOn ℝ J B O := (ha.of_le hJ).mul (hc.add hs)
  have bb := product_bound J r O S hO hSO a (ce+sp) A _ (ha.of_le hJ) (hc.add hs) hA bsum
  have nnA := hA.1
  have nnT := hC.1
  refine ⟨by positivity, ?_⟩
  intro j hj x hx
  have hnear : oldStrain P a θ e p μ v w =ᶠ[𝓝 x] (2*μ) • B := by
    filter_upwards [hO.mem_nhds (hSO hx)] with y hy
    have hyN := hO.mem_nhds hy
    exact oldStrain_eq P a θ e p μ v w y ((hP.of_le h2).contDiffAt hyN)
      ((ha.differentiableOn h1).differentiableAt hyN) ((hθ.differentiableOn h1).differentiableAt hyN)
      ((he.differentiableOn h1).differentiableAt hyN) ((hp.differentiableOn h1).differentiableAt hyN)
      (Filter.eventually_of_mem hyN hn)
  have hj' : (j : ℕ∞ω) ≤ J := by exact_mod_cast hj
  rw [(hnear.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_const_smul_apply
    ((hB.contDiffAt (hO.mem_nhds (hSO hx))).of_le hj'), norm_smul, Real.norm_eq_abs]
  calc
    _ = |2*μ| *((r:ℝ)^j * ‖iteratedFDeriv ℝ j B x‖) := by ring
    _ ≤ |2*μ| *(2^J*A*(M+M)) := mul_le_mul_of_nonneg_left (bb.2 j hj x hx) (abs_nonneg _)
    _ = _ := by
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      calc
        _ = |μ|^2*(4*(2^J)^2*A*T)*old := by dsimp only [M]; ring
        _ = _ := by rw [sq_abs]

end CriticalEmbedding.Installation.NativeCircleRowJets
