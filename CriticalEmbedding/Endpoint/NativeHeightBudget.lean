import CriticalEmbedding.Endpoint.IntrinsicChartBudget

/-!
# Native value and first derivative bounds for a family of physical increments

TeX 3323–3331 fixes the physical atlas comparisons before choosing the small
native radius. At orders zero and one a rescaled increment costs `s * μ` and
`μ`, respectively (TeX 3457–3469, 3664–3672, 3702–3710). These bounds use the
actual material chart at the point where each operation is measured.
-/

noncomputable section

open Bundle Manifold IsManifold Filter Set Topology
open scoped ContDiff Manifold NNReal

namespace CriticalEmbedding.Endpoint

/-- Differentiate the actual local representative of one operation. The
material-to-native dilation contributes the inverse of the very same spatial
scale used to return the increment to physical coordinates. -/
theorem native_germ_value_and_derivative {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (actual native : X → Y) (transition : X → X) (c z : X) {s μ t A B T : ℝ}
    (hs : 0 < s) (hμ : 0 ≤ μ)
    (hid : actual =ᶠ[𝓝 z] fun w ↦ (s * μ) • native (s⁻¹ • (transition w - c)))
    (htransition : DifferentiableAt ℝ transition z) (hT : ‖fderiv ℝ transition z‖ ≤ T)
    (hnative : DifferentiableAt ℝ native (s⁻¹ • (transition z - c)))
    (hval : ‖native (s⁻¹ • (transition z - c))‖ ≤ A * t)
    (hgrad : ‖fderiv ℝ native (s⁻¹ • (transition z - c))‖ ≤ B * t) :
    DifferentiableAt ℝ actual z ∧ ‖actual z‖ ≤ A * ((s * μ) * t) ∧
      ‖fderiv ℝ actual z‖ ≤ (B * T) * (μ * t) := by
  let w := s⁻¹ • (transition z - c)
  let D := fderiv ℝ native w
  let Q := fderiv ℝ transition z
  have hinner : HasFDerivAt (fun y ↦ s⁻¹ • (transition y - c)) (s⁻¹ • Q) z :=
    (htransition.hasFDerivAt.sub_const c).const_smul s⁻¹
  have hactual : HasFDerivAt actual ((s * μ) • (D.comp (s⁻¹ • Q))) z :=
    ((hnative.hasFDerivAt.comp z hinner).const_smul (s * μ)).congr_of_eventuallyEq hid
  have hsμ := mul_nonneg hs.le hμ
  have hinv := inv_nonneg.mpr hs.le
  refine ⟨hactual.differentiableAt, ?_, ?_⟩
  · calc
      ‖actual z‖ = (s * μ) * ‖native w‖ := by rw [hid.eq_of_nhds, norm_smul, Real.norm_of_nonneg hsμ]
      _ ≤ (s * μ) * (A * t) := mul_le_mul_of_nonneg_left hval hsμ
      _ = _ := by ring
  · calc
      ‖fderiv ℝ actual z‖ = (s * μ) * ‖D.comp (s⁻¹ • Q)‖ := by
        rw [hactual.fderiv, norm_smul, Real.norm_of_nonneg hsμ]
      _ ≤ (s * μ) * (‖D‖ * ‖s⁻¹ • Q‖) := mul_le_mul_of_nonneg_left (D.opNorm_comp_le _) hsμ
      _ = (s * μ) * (‖D‖ * (s⁻¹ * ‖Q‖)) := by rw [norm_smul, Real.norm_of_nonneg hinv]
      _ ≤ (s * μ) * ((B * t) * (s⁻¹ * T)) := mul_le_mul_of_nonneg_left
        (mul_le_mul hgrad (mul_le_mul_of_nonneg_left hT hinv)
          (mul_nonneg hinv Q.opNorm_nonneg) (D.opNorm_nonneg.trans hgrad)) hsμ
      _ = (s * s⁻¹) * ((B * T) * (μ * t)) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hs.ne', one_mul]

variable {n N : ℕ} {M : Type*} [TopologicalSpace M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]

local notation "IM" => 𝓘(ℝ, E n)
local notation "IV" => 𝓘(ℝ, E N)

/-- Uniform native bounds and unscaled material chart comparisons imply one
global pair of physical estimates on every history. The material chart, center
and native germ may vary with the parameter, operation and point. Each
preferred window and its three comparison constants precede all those choices. -/
theorem intrinsic_budget_of_native_germs {P : Type*}
    (auxiliary : Reference.Draft.Metric n M) (U : P → ℕ → M → E N)
    (s μ : P → ℝ) (hs : ∀ p, 0 < s p) (hμ : ∀ p, 0 ≤ μ p)
    (t : P → ℕ → ℝ) (ht : ∀ p j, 0 ≤ t p j)
    (hchart : ∀ x : M, ∃ O : Set (E n), IsOpen O ∧ extChartAt IM x x ∈ O ∧
      ∃ A B T : ℝ, ∀ p j z, z ∈ O →
        ∃ (material : OpenPartialHomeomorph M (E n)) (native : E n → E N) (c : E n),
          material ∈ maximalAtlas IM ∞ M ∧ z ∈ ((chartAt (E n) x).symm.trans material).source ∧
          let transition := material ∘ (extChartAt IM x).symm
          let w := (s p)⁻¹ • (transition z - c)
          (U p j ∘ (extChartAt IM x).symm =ᶠ[𝓝 z] fun y ↦
            (s p * μ p) • native ((s p)⁻¹ • (transition y - c))) ∧
          DifferentiableAt ℝ native w ∧ ‖native w‖ ≤ A * t p j ∧
          ‖fderiv ℝ native w‖ ≤ B * t p j ∧ ‖fderiv ℝ transition z‖ ≤ T) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p j x, ‖U p j x‖ ≤ C * ((s p * μ p) * t p j) ∧
      ‖mfderiv IM IV (U p j) x‖ ≤ C * (μ p * t p j) ∧
      ∀ v : TangentSpace IM x, ‖mfderiv IM IV (U p j) x v‖ₑ ≤
        ENNReal.ofReal (C * (μ p * t p j)) * ‖v‖ₑ := by
  let : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  obtain ⟨C, hC, hglobal⟩ := exists_uniform_intrinsic_chart_budget auxiliary
    (fun q : P × ℕ ↦ U q.1 q.2)
    (fun q ↦ (s q.1 * μ q.1) * t q.1 q.2) (fun q ↦ μ q.1 * t q.1 q.2)
    (fun q ↦ mul_nonneg (mul_nonneg (hs _).le (hμ _)) (ht _ _))
    (fun q ↦ mul_nonneg (hμ _) (ht _ _)) (fun x ↦ by
      obtain ⟨O, hO, hx, A, B, T, hdata⟩ := hchart x
      refine ⟨O, hO, hx, A, B * T, ?_⟩
      rintro ⟨p, j⟩ z hz
      obtain ⟨material, native, c, hm, hover, hid, hnat, hval, hgrad, hT⟩ := hdata p j z hz
      let e := (chartAt (E n) x).symm.trans material
      let transition := material ∘ (extChartAt IM x).symm
      have hreg : ContDiffOn ℝ ∞ transition e.source := by
        have h := (𝓘(ℝ, E n)).contDiffOn_extendCoordChange (chart_mem_maximalAtlas x) hm
        rw [(𝓘(ℝ, E n)).extendCoordChange_source, modelWithCornersSelf_coe, Set.image_id] at h
        exact h
      exact native_germ_value_and_derivative _ native transition c z (hs p) (hμ p)
        hid ((hreg.contDiffAt (e.open_source.mem_nhds hover)).differentiableAt (by simp))
        hT hnat hval hgrad)
  refine ⟨C, hC, ?_⟩
  intro p j x
  obtain ⟨hval, hD⟩ := hglobal (p, j) x
  refine ⟨hval, hD, ?_⟩
  intro v
  apply ((mfderiv IM IV (U p j) x).le_opENorm v).trans
  apply mul_le_mul' _ le_rfl
  let price : ℝ≥0 := ⟨C * (μ p * t p j), mul_nonneg hC (mul_nonneg (hμ p) (ht p j))⟩
  change ‖mfderiv IM IV (U p j) x‖ₑ ≤ ENNReal.ofReal (price : ℝ)
  rw [ENNReal.ofReal_coe_nnreal]
  exact ENNReal.coe_le_coe.mpr (show ‖mfderiv IM IV (U p j) x‖₊ ≤ price from hD)

#print axioms native_germ_value_and_derivative
#print axioms intrinsic_budget_of_native_germs

end CriticalEmbedding.Endpoint
