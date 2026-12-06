import CriticalEmbedding.Installation.Bridges
import GlobalEmbedding.Offline.RepairMetricIdentity
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Physical and native coordinates for the same map and the given metric.
The differentiated Gram estimate is local on an arbitrary open coordinate buffer.
-/

noncomputable section
open Manifold Bundle Set
open scoped ContDiff BigOperators Topology

namespace CriticalEmbedding.Convergence.Smoothing

open Installation

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The source dilation and target normalization cancel exactly in the first jet.
The target translation is the value of the very same physical map at the center. -/
theorem nativePosition_fderiv (F : X → Y) (c : X) (s : {r : ℝ // 0 < r}) (y : X)
    (hF : DifferentiableAt ℝ F (c + (s : ℝ) • y)) :
    fderiv ℝ (nativePosition F c s) y = fderiv ℝ F (c + (s : ℝ) • y) := by
  have ha : HasFDerivAt (fun z : X => c + (s : ℝ) • z)
      ((s : ℝ) • ContinuousLinearMap.id ℝ X) y :=
    ((hasFDerivAt_id y).const_smul (s : ℝ)).const_add c
  have hd := ((hF.hasFDerivAt.comp y ha).sub_const (F c)).const_smul ((s : ℝ)⁻¹)
  change fderiv ℝ _ y = _
  rw [show fderiv ℝ (nativePosition F c s) y = _ from hd.fderiv]
  ext v
  simp [smul_smul, s.property.ne']

/-- The inverse square of the chart length cancels the two differentials of the
source dilation in an arbitrary physical covariant tensor at a single point. -/
theorem normalized_covariant_pullback_apply {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (T : LinearMap.BilinForm ℝ Z) (J : X →ₗ[ℝ] Z) {s : ℝ} (hs : s ≠ 0) (v w : X) :
    (s ^ 2)⁻¹ * T (J (s • v)) (J (s • w)) = T (J v) (J w) := by
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  field_simp

section Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]

omit [IsManifold 𝓘(ℝ, E n) ∞ M] in
/-- The coordinate derivative is the actual differential of F composed with the
differential of the inverse chart, in the canonical tangent identifications. -/
theorem fderiv_chart_repr_apply {N : ℕ} (F : M → E N) (e : OpenPartialHomeomorph M (E n))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    {z : E n} (hz : z ∈ e.target)
    (hF : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E N) F (e.symm z)) (v : E n) :
    fderiv ℝ (F ∘ (e.symm : E n → M)) z v =
      tangentSpaceCastModel 𝓘(ℝ, E N) (F (e.symm z))
        (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E N) F (e.symm z)
          (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) (e.symm : E n → M) z
            ((tangentSpaceCastModel 𝓘(ℝ, E n) z).symm v))) := by
  have he' := (contMDiffAt_symm_of_mem_maximalAtlas he hz).mdifferentiableAt (by simp)
  have h := mfderiv_comp_apply z hF he' ((tangentSpaceCastModel 𝓘(ℝ, E n) z).symm v)
  rw [mfderiv_eq_fderiv] at h
  exact congrArg (tangentSpaceCastModel 𝓘(ℝ, E N) (F (e.symm z))) h

/-- TeX 2291–2301. The residual in native coordinates is the inverse-square
pullback of the original residual on M with the independently prescribed g. -/
theorem native_originalResidual_apply
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n)
      (TangentSpace 𝓘(ℝ, E n) : M → Type _))
    (F : M → E (criticalDim n)) (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ F)
    (e : OpenPartialHomeomorph M (E n)) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (c : E n) (s : {r : ℝ // 0 < r}) (y v w : E n) (hy : c + (s : ℝ) • y ∈ e.target) :
    let z := c + (s : ℝ) • y
    let J := (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) (e.symm : E n → M) z).comp
      (tangentSpaceCastModel 𝓘(ℝ, E n) z).symm.toContinuousLinearMap
    let D := fderiv ℝ (nativePosition (F ∘ (e.symm : E n → M)) c s) y
    g.inner (e.symm z) (J v) (J w) - inner ℝ (D v) (D w) =
      ((s : ℝ) ^ 2)⁻¹ * originalResidual g F (e.symm z) (J ((s : ℝ) • v)) (J ((s : ℝ) • w)) := by
  dsimp only
  let z := c + (s : ℝ) • y
  let J := (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) (e.symm : E n → M) z).comp
    (tangentSpaceCastModel 𝓘(ℝ, E n) z).symm.toContinuousLinearMap
  have he' := (contMDiffAt_symm_of_mem_maximalAtlas he hy).mdifferentiableAt (by simp)
  have hF' := hF.contMDiffAt (x := e.symm z) |>.mdifferentiableAt (by simp)
  rw [nativePosition_fderiv _ _ _ _ ((hF'.comp z he').differentiableAt)]
  rw [fderiv_chart_repr_apply F e he hy hF' v, fderiv_chart_repr_apply F e he hy hF' w]
  exact (normalized_covariant_pullback_apply (originalResidual g F (e.symm z))
    J.toLinearMap s.property.ne' v w).symm

end Manifold

section Gram

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An evaluated differential costs one derivative of its actual source.
All norms are ordinary Fréchet derivatives on the open coordinate buffer. -/
theorem directional_jet_le {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U)
    (F : X → H) (hF : ContDiffOn ℝ ∞ F U) (v : X) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun z => fderiv ℝ F z v) x‖ ≤
      ‖v‖ * ‖iteratedFDeriv ℝ (j + 1) F x‖ := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ F) U := hF.fderiv_of_isOpen hU (by simp)
  rw [← norm_iteratedFDeriv_fderiv]
  exact norm_iteratedFDeriv_clm_apply_const (hd.contDiffAt (hU.mem_nhds hx)) (by simp)

/-- A single ordered Gram pairing obeys the binomial Leibniz estimate with the
derivatives of the original chart representatives F and G on the right. -/
theorem gramPair_jet_le {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U)
    (F G : X → H) (hF : ContDiffOn ℝ ∞ F U) (hG : ContDiffOn ℝ ∞ G U) (v w : X) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun z => inner ℝ (fderiv ℝ F z v) (fderiv ℝ G z w)) x‖ ≤
      (‖v‖ * ‖w‖) * ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) *
        ‖iteratedFDeriv ℝ (j + 1) F x‖ * ‖iteratedFDeriv ℝ (i - j + 1) G x‖ := by
  have hA := (hF.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply
    (contDiffOn_const (c := v))
  have hB := (hG.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply
    (contDiffOn_const (c := w))
  have h := (innerSL ℝ (E := H)).norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
    hA hB hU.uniqueDiffOn hx (n := i) (by simp) (norm_innerSL_le ℝ)
  simp only [iteratedFDerivWithin_of_isOpen _ hU hx] at h
  apply h.trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  calc
    _ ≤ (i.choose j : ℝ) * (‖v‖ * ‖iteratedFDeriv ℝ (j + 1) F x‖) *
        (‖w‖ * ‖iteratedFDeriv ℝ (i - j + 1) G x‖) := by
      gcongr
      · exact directional_jet_le hU hx F hF v j
      · exact directional_jet_le hU hx G hG w (i - j)
    _ = _ := by ring

/-- Both terms of the genuine symmetric Gram cross term. Swapping fixed slots
in the second term leaves the same two derivative orders and costs a factor 2. -/
theorem crossGram_jet_le {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U)
    (Werr V : X → H) (hW : ContDiffOn ℝ ∞ Werr U) (hV : ContDiffOn ℝ ∞ V U)
    (v w : X) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun z => inner ℝ (fderiv ℝ Werr z v) (fderiv ℝ V z w) +
        inner ℝ (fderiv ℝ V z v) (fderiv ℝ Werr z w)) x‖ ≤
      2 * (‖v‖ * ‖w‖) * ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) *
        ‖iteratedFDeriv ℝ (j + 1) Werr x‖ * ‖iteratedFDeriv ℝ (i - j + 1) V x‖ := by
  have hA := (hW.fderiv_of_isOpen hU (m := ∞) (by simp)).contDiffAt (hU.mem_nhds hx)
  have hB := (hV.fderiv_of_isOpen hU (m := ∞) (by simp)).contDiffAt (hU.mem_nhds hx)
  have hpair (p q : X) : ContDiffAt ℝ i
      (fun z => inner ℝ (fderiv ℝ Werr z p) (fderiv ℝ V z q)) x :=
    ((hA.clm_apply contDiffAt_const).inner ℝ (hB.clm_apply contDiffAt_const)).of_le (by simp)
  have hswap : (fun z => inner ℝ (fderiv ℝ Werr z v) (fderiv ℝ V z w) +
      inner ℝ (fderiv ℝ V z v) (fderiv ℝ Werr z w)) =
      fun z => inner ℝ (fderiv ℝ Werr z v) (fderiv ℝ V z w) +
        inner ℝ (fderiv ℝ Werr z w) (fderiv ℝ V z v) := by
    funext z
    rw [real_inner_comm (fderiv ℝ V z v) (fderiv ℝ Werr z w)]
  rw [hswap]
  rw [fun_iteratedFDeriv_add_apply (hpair v w) (hpair w v)]
  apply (norm_add_le _ _).trans
  have h := add_le_add (gramPair_jet_le hU hx Werr V hW hV v w i)
    (gramPair_jet_le hU hx Werr V hW hV w v i)
  exact h.trans_eq (by ring)

/-- The weighted Leibniz estimate at scale a. The two input budgets are only
bounds on actual jets through i+1. The binomial cost depends on i alone. -/
theorem weighted_crossGram_jet_le {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U)
    (Werr V : X → H) (hW : ContDiffOn ℝ ∞ Werr U) (hV : ContDiffOn ℝ ∞ V U)
    (v w : X) (i : ℕ) {a A B : ℝ} (ha : 0 ≤ a)
    (hA : ∀ j ≤ i, a ^ j * ‖iteratedFDeriv ℝ (j + 1) Werr x‖ ≤ A)
    (hB : ∀ j ≤ i, a ^ j * ‖iteratedFDeriv ℝ (j + 1) V x‖ ≤ B) :
    a ^ i * ‖iteratedFDeriv ℝ i (fun z => inner ℝ (fderiv ℝ Werr z v) (fderiv ℝ V z w) +
        inner ℝ (fderiv ℝ V z v) (fderiv ℝ Werr z w)) x‖ ≤
      2 * (‖v‖ * ‖w‖) * (2 : ℝ) ^ i * A * B := by
  have hA₀ : 0 ≤ A := le_trans (by positivity) (hA 0 (Nat.zero_le i))
  have hsum : a ^ i * (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) *
      ‖iteratedFDeriv ℝ (j + 1) Werr x‖ * ‖iteratedFDeriv ℝ (i - j + 1) V x‖) ≤
      (2 : ℝ) ^ i * A * B := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * A * B := by
        apply Finset.sum_le_sum
        intro j hj
        have hji : j ≤ i := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        have hsplit : a ^ i = a ^ j * a ^ (i - j) := by
          rw [← pow_add, Nat.add_sub_of_le hji]
        have hprod := mul_le_mul (hA j hji) (hB (i - j) (Nat.sub_le _ _))
          (by positivity) hA₀
        rw [hsplit]
        calc
          _ = (i.choose j : ℝ) * ((a ^ j * ‖iteratedFDeriv ℝ (j + 1) Werr x‖) *
              (a ^ (i - j) * ‖iteratedFDeriv ℝ (i - j + 1) V x‖)) := by ring
          _ ≤ _ := by
            simpa only [mul_assoc] using
              (mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg (i.choose j)))
      _ = _ := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
        norm_num
  have h := mul_le_mul_of_nonneg_left (crossGram_jet_le hU hx Werr V hW hV v w i)
    (pow_nonneg ha i)
  calc
    _ ≤ _ := h
    _ = 2 * (‖v‖ * ‖w‖) * (a ^ i * _) := by ring
    _ ≤ 2 * (‖v‖ * ‖w‖) * ((2 : ℝ) ^ i * A * B) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

end Gram

/-- The chart coefficient of the *manifold* cross tensor in the actual update
has the same binomial estimate. The two tangent arguments are the images of
fixed coordinate directions by the differential of the inverse chart. -/
theorem metricCrossTerm_chart_jet_le {n N : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M]
    (e : OpenPartialHomeomorph M (E n)) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (Werr V : M → E N) (hW : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E N) ∞ Werr)
    (hV : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E N) ∞ V) (x v w : E n) (hx : x ∈ e.target) (i : ℕ) :
    let J (z : E n) := (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) (e.symm : E n → M) z).comp
      (tangentSpaceCastModel 𝓘(ℝ, E n) z).symm.toContinuousLinearMap
    ‖iteratedFDeriv ℝ i (fun z => GlobalEmbedding.Offline.metricCrossTerm
        (I := 𝓘(ℝ, E n)) Werr V (e.symm z) (J z v) (J z w)) x‖ ≤
      2 * (‖v‖ * ‖w‖) * ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) *
        ‖iteratedFDeriv ℝ (j + 1) (Werr ∘ (e.symm : E n → M)) x‖ *
        ‖iteratedFDeriv ℝ (i - j + 1) (V ∘ (e.symm : E n → M)) x‖ := by
  let J (z : E n) := (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) (e.symm : E n → M) z).comp
    (tangentSpaceCastModel 𝓘(ℝ, E n) z).symm.toContinuousLinearMap
  let P := Werr ∘ (e.symm : E n → M)
  let Q := V ∘ (e.symm : E n → M)
  have hc := contMDiffOn_symm_of_mem_maximalAtlas he
  have hP : ContDiffOn ℝ ∞ P e.target := (hW.comp_contMDiffOn hc).contDiffOn
  have hQ : ContDiffOn ℝ ∞ Q e.target := (hV.comp_contMDiffOn hc).contDiffOn
  have heq : (fun z => GlobalEmbedding.Offline.metricCrossTerm (I := 𝓘(ℝ, E n))
      Werr V (e.symm z) (J z v) (J z w)) =ᶠ[𝓝 x]
      fun z => inner ℝ (fderiv ℝ P z v) (fderiv ℝ Q z w) +
        inner ℝ (fderiv ℝ Q z v) (fderiv ℝ P z w) := by
    filter_upwards [e.open_target.mem_nhds hx] with z hz
    dsimp only [P, Q]
    simp only [fderiv_chart_repr_apply Werr e he hz
      (hW.contMDiffAt.mdifferentiableAt (by simp)),
      fderiv_chart_repr_apply V e he hz (hV.contMDiffAt.mdifferentiableAt (by simp))]
    rfl
  exact (congrArg (‖·‖) (heq.iteratedFDeriv ℝ i).eq_of_nhds).le.trans
    (crossGram_jet_le e.open_target hx P Q hP hQ v w i)

#print axioms nativePosition_fderiv
#print axioms normalized_covariant_pullback_apply
#print axioms fderiv_chart_repr_apply
#print axioms native_originalResidual_apply
#print axioms directional_jet_le
#print axioms gramPair_jet_le
#print axioms crossGram_jet_le
#print axioms weighted_crossGram_jet_le
#print axioms metricCrossTerm_chart_jet_le

end CriticalEmbedding.Convergence.Smoothing
