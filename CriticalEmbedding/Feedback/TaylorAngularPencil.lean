import CriticalEmbedding.Feedback.TaylorRadialPencil

/-! # Integrate the signed pencil price over both original marks

The first mark sets the Hessian. The second chart is pulled back by
the actual change of coordinates before normalizing the quadratic.
Small Hessian readings use the second chart's angular estimate. The
remaining readings use two independent unit radii. Both terms retain
the masses of the original angular laws.
-/

noncomputable section
open Set Function MeasureTheory Measure GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open scoped BigOperators Classical ENNReal ContDiff
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch01
open CriticalEmbedding.NewBatch07.Sublevel
set_option backward.isDefEq.respectTransparency false

/-- Use the price on the original second chart. Its normalization is
computed after pulling the quadratic back, not on the anchor chart. -/
theorem taylor_angular_direction {V W Y : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (ν : Measure Y) (v : Y → V) (chart : (ℝ × W) ≃L[ℝ] V) (move : V ≃L[ℝ] V)
    {κ t : ℝ} (kp : 0 < κ) (tp : 0 < t) {fee : ℝ≥0∞}
    (paid : ∀ q : QuadraticForm ℝ V, homogeneousCoefficientNorm (q.comp chart.toLinearMap) = 1 →
      ν {y | |q (v y)| ≤ t} ≤ fee)
    (Q : QuadraticForm ℝ V)
    (strong : 2*κ ≤ homogeneousCoefficientNorm (Q.comp (chart.trans move).toLinearMap)) :
    ν {y | |Q (move (v y))| < 2*κ*t} ≤ fee := by
  let q := Q.comp move.toLinearMap
  let size := homogeneousCoefficientNorm (Q.comp (chart.trans move).toLinearMap)
  have pos : 0 < size := (mul_pos (by norm_num) kp).trans_le strong
  have scale : ((size⁻¹ • q).comp chart.toLinearMap) =
      size⁻¹ • (Q.comp (chart.trans move).toLinearMap) := by
    ext z
    rfl
  have unit : homogeneousCoefficientNorm ((size⁻¹ • q).comp chart.toLinearMap) = 1 := by
    rw [scale,homogeneousCoefficientNorm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos)]
    exact inv_mul_cancel₀ pos.ne'
  refine (measure_mono ?_).trans (paid _ unit)
  intro y hit
  have low : |Q (move (v y))| < 2*κ*t := hit
  change |size⁻¹ * Q (move (v y))| ≤ t
  rw [abs_mul,abs_of_pos (inv_pos.mpr pos),← div_eq_inv_mul,div_le_iff₀ pos,mul_comm t]
  exact low.le.trans (mul_le_mul_of_nonneg_right strong tp.le)

#print axioms taylor_angular_direction

private theorem angular_or_radial {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) (ν : Measure Y) (law : Measure Z)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsProbabilityMeasure law]
    (weak : Set (X × Y)) (event : Set ((X × Y) × Z))
    (mw : MeasurableSet weak) (me : MeasurableSet event)
    {first second : ℝ≥0∞}
    (angular : ∀ᵐ x ∂μ, ν (Prod.mk x ⁻¹' weak) ≤ first)
    (radial : ∀ z ∉ weak, law (Prod.mk z ⁻¹' event) ≤ second) :
    ((μ.prod ν).prod law) event ≤ μ univ*first + (μ univ*ν univ)*second := by
  let bad := weak ×ˢ (univ : Set Z)
  let rest := event ∩ (Prod.fst ⁻¹' weak)ᶜ
  have cover : event ⊆ bad ∪ rest := by
    intro z hz
    by_cases small : z.1 ∈ weak
    · exact Or.inl ⟨small,mem_univ _⟩
    exact Or.inr ⟨hz,small⟩
  have one : ((μ.prod ν).prod law) bad ≤ μ univ*first := by
    unfold bad
    rw [Measure.prod_prod,measure_univ,mul_one,Measure.prod_apply mw]
    calc
      _ ≤ ∫⁻ _x, first ∂μ := lintegral_mono_ae angular
      _ = _ := by simp only [lintegral_const,mul_comm]
  have two : ((μ.prod ν).prod law) rest ≤ (μ univ*ν univ)*second := by
    rw [Measure.prod_apply (me.inter (measurable_fst mw).compl)]
    calc
      _ ≤ ∫⁻ _z, second ∂(μ.prod ν) := by
        apply lintegral_mono
        intro z
        by_cases small : z ∈ weak
        · have none : Prod.mk z ⁻¹' rest = ∅ := by
            apply Set.eq_empty_iff_forall_notMem.mpr
            exact fun _ hz => hz.2 small
          rw [none,measure_empty]
          exact zero_le _
        have sub : Prod.mk z ⁻¹' rest ⊆ Prod.mk z ⁻¹' event := fun _ hz => hz.1
        exact (measure_mono sub).trans (radial z small)
      _ = _ := by simp [mul_comm]
  exact (measure_mono cover).trans ((measure_union_le _ _).trans (add_le_add one two))

variable {I V S : Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
local notation "Cov" => StrongDual ℝ V

private theorem angular_pencil_smooth (tensor : S ≃ₗ[ℝ] SymmetricSquare V)
    (basis : I → Cov) (rows : I → S) :
    ContDiff ℝ ∞ (fun ξ => (nativeRegisteredPencilMatrix tensor basis rows ξ).det) := by
  let mat := nativeRegisteredPencilMatrix tensor basis rows
  have entry (i j : I) : ContDiff ℝ ∞ (fun ξ => mat ξ i j) := by
    let col : S →L[ℝ] V := contractionKernelCovectorOperator tensor.toLinearMap (basis j)
    change ContDiff ℝ ∞ (fun ξ : Cov => ξ (col (rows i)))
    exact (contDiff_id : ContDiff ℝ ∞ (fun ξ : Cov => ξ)).clm_apply contDiff_const
  have smooth (σ : Equiv.Perm I) (s : Finset I) :
      ContDiff ℝ ∞ (fun ξ => ∏ i ∈ s, mat ξ (σ i) i) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using
        (contDiff_const : ContDiff ℝ ∞ (fun _ : Cov => (1:ℝ)))
    | insert i s hi ih => simpa only [Finset.prod_insert hi] using (entry (σ i) i).mul ih
  simp_rw [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (smooth σ Finset.univ)

/-- Charge a fixed interference section of the original pair. The
Hessian norm is evaluated in the transported chart, but the angular
price is supplied on the original source. No conditioning is needed. -/
theorem taylor_angular_pencil {X Y W : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare V) (basis : I → Cov) (rows : I → S)
    (two : 2 ≤ Fintype.card I) (u : X → Cov) (v : Y → Cov)
    (hu : Measurable u) (hv : Measurable v)
    (chart : (ℝ × W) ≃L[ℝ] Cov) (move : Cov ≃L[ℝ] Cov)
    (shift : Cov) (c₁ c₂ : ℝ)
    {h η ρ a r κ gain : ℝ} (hp : 0 < h) (scale : 0 < ρ) (positive : 0 < a)
    (small : a ≤ r) (kp : 0 < κ) (nn : 0 ≤ gain) (first : ρ ≤ |c₁|) (second : ρ ≤ |c₂|)
    (fee : ℝ≥0∞)
    (paid : ∀ q : QuadraticForm ℝ Cov, homogeneousCoefficientNorm (q.comp chart.toLinearMap) = 1 →
      ν {y | |q (v y)| ≤ h^(η/2)} ≤ fee) :
    let n := Fintype.card I
    let p := fun ξ => (nativeRegisteredPencilMatrix tensor basis rows ξ).det
    (∀ᵐ x ∂μ, 2*κ ≤ homogeneousCoefficientNorm
      (((fderiv ℝ (fderiv ℝ p) (u x)).toLinearMap₁₂.toQuadraticMap).comp
        (chart.trans move).toLinearMap)) →
    let α := fun t : ℝ => 1+a*(t+1/2)
    let law : Measure ℝ := volume.restrict (Icc (-(1/2:ℝ)) (1/2))
    let C := bivariateCoefficientLengthConstant n (1+r) (1+r)
    let event := {z : (X × Y) × (ℝ × ℝ) |
      |p (shift+(α z.2.1*c₁) • u z.1.1+(α z.2.2*c₂) • move (v z.1.2))| ≤ gain*ρ^n*h^η}
    MeasurableSet event ∧
      ((μ.prod ν).prod (law.prod law)) event ≤ μ univ*fee +
        (μ univ*ν univ)*ENNReal.ofReal
          (a⁻¹^2*(C*gain/κ)^(((2*n:ℕ):ℝ)⁻¹)*h^(η/(4*(n:ℝ)))) := by
  intro n p strong α law C event
  let w := fun y => move (v y)
  have hw : Measurable w := move.continuous.measurable.comp hv
  have sm : ContDiff ℝ ∞ p := angular_pencil_smooth tensor basis rows
  have hes : Continuous (fderiv ℝ (fderiv ℝ p)) :=
    ((sm.fderiv_right (m:=∞) (by simp)).fderiv_right (m:=∞) (by simp)).continuous
  let weak := {z : X × Y | |(fderiv ℝ (fderiv ℝ p) (u z.1) (w z.2)) (w z.2)| < 2*κ*h^(η/2)}
  have mw : MeasurableSet weak := by
    apply measurableSet_lt _ measurable_const
    have read : Continuous (fun z : ((Cov →L[ℝ] Cov →L[ℝ] ℝ) × Cov) => (z.1 z.2) z.2) :=
      (continuous_fst.clm_apply continuous_snd).clm_apply continuous_snd
    exact (read.measurable.comp ((hes.measurable.comp (hu.comp measurable_fst)).prodMk
      (hw.comp measurable_snd))).abs
  have me : MeasurableSet event := by
    apply measurableSet_le _ measurable_const
    apply Measurable.abs
    apply sm.continuous.measurable.comp
    change Measurable (fun z : (X × Y) × (ℝ × ℝ) =>
      shift+(α z.2.1*c₁) • u z.1.1+(α z.2.2*c₂) • w z.1.2)
    dsimp only [α]
    fun_prop
  have angular : ∀ᵐ x ∂μ, ν (Prod.mk x ⁻¹' weak) ≤ fee := by
    filter_upwards [strong] with x hx
    let Q : QuadraticForm ℝ Cov := (fderiv ℝ (fderiv ℝ p) (u x)).toLinearMap₁₂.toQuadraticMap
    exact taylor_angular_direction ν v chart move kp (Real.rpow_pos_of_pos hp (η/2)) paid Q hx
  letI : IsProbabilityMeasure law := ⟨by
    unfold law
    rw [Measure.restrict_apply_univ]
    norm_num [Real.volume_Icc]⟩
  refine ⟨me,angular_or_radial μ ν (law.prod law) weak event mw me angular ?_⟩
  intro z safe
  have lower : 2*κ*h^(η/2) ≤ |(fderiv ℝ (fderiv ℝ p) (u z.1) (w z.2)) (w z.2)| :=
    le_of_not_gt safe
  exact taylor_radial_pencil_price tensor basis rows two (u z.1) (w z.2)
    shift c₁ c₂ hp scale positive small kp nn first second lower

#print axioms taylor_angular_pencil
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
