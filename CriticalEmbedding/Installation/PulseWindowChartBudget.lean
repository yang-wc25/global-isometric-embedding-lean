import CriticalEmbedding.Installation.PulseWindowOriginalJets
import CriticalEmbedding.Installation.PulsePhysicalStage

/-! # Original chart budgets for an entire physical window pulse

The upper bounds in a chart neighborhood concern only the original fields.
The stage displacement uses both actual positions with their different
signed powers of μ and its full physical first derivative.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace CriticalEmbedding.Installation.PulseWindowChartBudget
open PulseProfileBudget PulsePrimitive PulseCompanion FirstJetClass PulsePhysicalStage
variable {n N : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Y" => EuclideanSpace ℝ (Fin N)

private theorem local_ceiling {D Z : Type*} [TopologicalSpace D] [NormedAddCommGroup Z]
    (f : D → Z) (x : D) (h : ContinuousAt f x) :
    ∀ᶠ y in 𝓝 x, ‖f y‖ ≤ ‖f x‖+1 :=
  (h.norm.eventually_lt_const (lt_add_one _)).mono (fun _ => le_of_lt)

/-- A genuine local numerical class from the germ of the old immersion,
original phase and unlifted weighted material. It is valid on one common
neighborhood before the oscillation width or signed amplitude is selected. -/
theorem exists_local_original_class {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (F : X → Y) (ψ : X → ℝ) (u : X → G) (x : X)
    (hF : ContDiffAt ℝ 2 F x) (hψ : ContDiffAt ℝ 2 ψ x) (hu : ContDiffAt ℝ 1 u x)
    (hi : Function.Injective (fderiv ℝ F x)) :
    ∃ B a R M H : ℝ, 0<a ∧ ∀ᶠ y in 𝓝 x,
      fderiv ℝ F y ∈ firstJets B a ∧ ‖fderiv ℝ ψ y‖ ≤ R ∧ ‖u y‖ ≤ M ∧
      ‖fderiv ℝ u y‖ ≤ H ∧ ‖iteratedFDeriv ℝ 2 F y‖ ≤ H ∧ ‖iteratedFDeriv ℝ 2 ψ y‖ ≤ H := by
  let A := fderiv ℝ F x
  obtain ⟨K,hK,hlow⟩ := A.toLinearMap.injective_iff_antilipschitz.mp hi
  let a := (K:ℝ)⁻¹
  have ha : 0<a := inv_pos.mpr (NNReal.coe_pos.mpr hK)
  have hc : A ∈ firstJets ‖A‖ a := by
    refine ⟨le_rfl,?_⟩
    intro v
    have h := hlow.le_mul_dist v 0
    change dist v 0 ≤ (K:ℝ)*dist (A v) (A 0) at h
    rw [map_zero,dist_zero_right,dist_zero_right] at h
    exact (inv_mul_le_iff₀ (NNReal.coe_pos.mpr hK)).mpr h
  have hcA : ContinuousAt (fun y => ‖A-fderiv ℝ F y‖) x :=
    (continuousAt_const.sub (hF.continuousAt_fderiv (by norm_num))).norm
  have hs : ∀ᶠ y in 𝓝 x, ‖A-fderiv ℝ F y‖ < a/2 := hcA.eventually_lt_const (by simpa only [A,sub_self,norm_zero] using half_pos ha)
  let H := max (‖fderiv ℝ u x‖+1)
    (max (‖iteratedFDeriv ℝ 2 F x‖+1) (‖iteratedFDeriv ℝ 2 ψ x‖+1))
  refine ⟨‖A‖+a/2,a-a/2,‖fderiv ℝ ψ x‖+1,‖u x‖+1,H,by linarith,?_⟩
  filter_upwards [hs,local_ceiling _ x (hψ.continuousAt_fderiv (by norm_num)),
    local_ceiling _ x hu.continuousAt,local_ceiling _ x (hu.continuousAt_fderiv (by norm_num)),
    local_ceiling _ x (hF.continuousAt_iteratedFDeriv (k := 2) (by norm_num)),
    local_ceiling _ x (hψ.continuousAt_iteratedFDeriv (k := 2) (by norm_num))] with y hy h₁ h₂ h₃ h₄ h₅
  exact ⟨mem_firstJets_of_perturbation hc hy.le,h₁,h₂,h₃.trans (le_max_left _ _),
    h₄.trans ((le_max_left _ _).trans (le_max_right _ _)),
    h₅.trans ((le_max_right _ _).trans (le_max_right _ _))⟩

private def collapse (μ : ℝ) : Y × Y →L[ℝ] Y :=
  μ • ContinuousLinearMap.fst ℝ Y Y+μ^2 • ContinuousLinearMap.snd ℝ Y Y

private theorem norm_collapse (μ : ℝ) (hμ : |μ|≤1) : ‖collapse (N := N) μ‖ ≤ 2*|μ| := by
  have hs : |μ^2|≤|μ| := by
    rw [abs_pow,pow_two]
    exact mul_le_of_le_one_right (abs_nonneg _) hμ
  calc _ ≤ ‖μ • ContinuousLinearMap.fst ℝ Y Y‖+‖μ^2 • ContinuousLinearMap.snd ℝ Y Y‖ := norm_add_le _ _
       _ ≤ |μ| * 1+|μ| * 1 := by
         simp only [norm_smul,Real.norm_eq_abs]
         exact add_le_add (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_fst_le _ _ _) (abs_nonneg μ))
           (mul_le_mul hs (ContinuousLinearMap.norm_snd_le _ _ _) (norm_nonneg _) (abs_nonneg μ))
       _ = _ := by ring

/-- The old first jet, original Hessians and the unlifted material budget
produce estimates on the actual displacement, with value weight r|μ|,
derivative weight |μ|, and a common constant chosen before the fields. -/
theorem exists_chart_displacement_budget (m : ℕ) (B a R M H : ℝ) (ha : 0<a) :
    ∃ C > (0:ℝ), ∀ (F p : X → Y) (w : Fin m → X → ℝ) (v : Fin m → X → Y)
      (amp ψ : X → ℝ) (x : X),
      let u := fun y => ((p y,fun i => w i y,fun i => w i y • v i y,amp y) : Raw Y m)
      ContDiffAt ℝ 2 F x → ContDiffAt ℝ 2 ψ x → fderiv ℝ F x ∈ firstJets B a →
      ‖fderiv ℝ ψ x‖ ≤ R → ‖u x‖ ≤ M → DifferentiableAt ℝ p x →
      (∀ i, DifferentiableAt ℝ (w i) x) → (∀ i, DifferentiableAt ℝ (fun y => w i y • v i y) x) →
      DifferentiableAt ℝ amp x → ∀ (r : {b:ℝ // 0<b}) (μ : ℝ), |μ| ≤ 1 →
      (r:ℝ)*‖fderiv ℝ u x‖ ≤ H → (r:ℝ)*‖iteratedFDeriv ℝ 2 F x‖ ≤ H →
      (r:ℝ)*‖iteratedFDeriv ℝ 2 ψ x‖ ≤ H →
      let K := fun z : X × ℝ => PulseWindowAcceleration.acceleration (p z.1) (fun i => w i z.1) (fun i => v i z.1) z.2
      let d := physicalMap F (2*Real.pi) K amp ψ r μ - F
      DifferentiableAt ℝ d x ∧ ‖d x‖ ≤ C*((r:ℝ)*|μ|) ∧ ‖fderiv ℝ d x‖ ≤ C*|μ| := by
  obtain ⟨C,hC,hh⟩ := PulseWindowOriginalJets.exists_original_physical_C1 (E := X) (V := Y) m B a R M H ha
  refine ⟨2*C,by positivity,?_⟩
  intro F p w v amp ψ x u hF hψ hT hξ hum hpd hwd hvd had r μ hμ hur hFr hψr K d
  let L := TangentPrimitive.coefficient F (fderiv ℝ ψ)
  let f := fun y => fields (u y,ψ y/(r:ℝ))
  let Z := fun y => (r:ℝ) • ((f y).1,(f y).2 • L y)
  have h₀ := hh F p w v amp ψ x hF hψ hT hξ hum hpd hwd hvd had (r:ℝ) r.property hur hFr hψr
  have hb : ‖Z x‖ ≤ (r:ℝ)*C ∧ ‖fderiv ℝ Z x‖ ≤ C := by
    simpa only [Z,f,u,fields_actual,L] using h₀
  have hu : DifferentiableAt ℝ u x :=
    hpd.prodMk ((differentiableAt_pi.mpr hwd).prodMk ((differentiableAt_pi.mpr hvd).prodMk had))
  have hθ : DifferentiableAt ℝ (fun y => ψ y/(r:ℝ)) x := by
    simpa only [div_eq_mul_inv] using (hψ.differentiableAt (by norm_num)).mul_const (r:ℝ)⁻¹
  have hf : DifferentiableAt ℝ f x := (fields_smooth.differentiable (by simp) _).comp x
    (hu.prodMk hθ)
  have hL : DifferentiableAt ℝ L x := TangentPrimitive.coefficient_differentiableAt _ _ x hF
    ((hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
    (UniformPolar.injective_of_lower _ a ha hT.2)
  have hZ : DifferentiableAt ℝ Z x := ((differentiableAt_fst.comp x hf).prodMk
    ((differentiableAt_snd.comp x hf).smul hL)).const_smul (r:ℝ)
  have he : d = collapse μ ∘ Z := by
    funext y
    simp only [d,Pi.sub_apply,physicalMap,collapse,Function.comp_apply,Z,f,u,fields_actual,L,
      add_apply,smul_apply,Prod.smul_mk,ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',
      ParameterizedTangent.position,ParameterizedTangent.reading,PulseStage.normalPosition,PulseStage.profile,
      PulseStage.companion,K,smul_smul,smul_eq_mul,div_eq_inv_mul]
    module
  rw [he]
  refine ⟨(collapse μ).differentiableAt.comp x hZ,?_,?_⟩
  · calc _ ≤ ‖collapse μ‖*‖Z x‖ := (collapse μ).le_opNorm _
         _ ≤ (2*|μ|)*((r:ℝ)*C) := mul_le_mul (norm_collapse μ hμ) hb.1 (norm_nonneg _) (by positivity)
         _ = _ := by ring
  · rw [fderiv_comp x (collapse μ).differentiableAt hZ,(collapse μ).fderiv]
    calc _ ≤ ‖collapse μ‖*‖fderiv ℝ Z x‖ := ContinuousLinearMap.opNorm_comp_le _ _
         _ ≤ (2*|μ|)*C := mul_le_mul (norm_collapse μ hμ) hb.2 (norm_nonneg _) (by positivity)
         _ = _ := by ring

#print axioms exists_local_original_class
#print axioms exists_chart_displacement_budget
end CriticalEmbedding.Installation.PulseWindowChartBudget
