import CriticalEmbedding.Installation.PulseWindowChartBudget
import CriticalEmbedding.Installation.PulseGlobalStability
import CriticalEmbedding.Endpoint.IntrinsicChartBudget

/-! # Uniform physical widths on the original compact manifold

Every chart receives its common class from the germ of the original map,
phase and weighted material. A finite cover compares these actual charts
to the independently prescribed metric before either scalar parameter.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold Topology
open scoped ContDiff Topology NNReal BigOperators
namespace CriticalEmbedding.Installation.PulseWindowGlobalBudget
open PulseChartConsistency PulseGlobalRegularity PulseWindowChartBudget PulsePhysicalStage PulseProfileBudget
variable {n N m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Y" => E N
local notation "I" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IR" => 𝓘(ℝ,ℝ)

omit [IsManifold 𝓘(ℝ,E n) ∞ M] in
/-- The actual acceleration on the material-angle product is jointly smooth
even at weights zero. Only the weighted weak fields are differentiated. -/
theorem acceleration_smooth (p : M → Y) (w : Fin m → M → ℝ) (v : Fin m → M → Y)
    (hp : ContMDiff I IY ∞ p) (hw : ∀ i, ContMDiff I IR ∞ (w i))
    (hv : ∀ i, ContMDiff I IY ∞ (fun y => w i y • v i y)) :
    ContMDiff (𝓘(ℝ,X).prod IR) IY ∞ (fun z : M × ℝ =>
      PulseWindowAcceleration.acceleration (p z.1) (fun i => w i z.1) (fun i => v i z.1) z.2) := by
  let d (i : Fin m) := -(PulsePrimitive.periodMean (2*Real.pi) (fun t => (PulseWindows.profile i t)^2))⁻¹
  let k (i : Fin m) (q : M × ℝ) := PulseWindows.profile i q.2
  have hk (i : Fin m) : ContMDiff (𝓘(ℝ,X).prod IR) IR ∞ (k i) :=
    (PulseWindows.profile_smooth i).contMDiff.comp contMDiff_snd
  have hs (i : Fin m) : ContMDiff (𝓘(ℝ,X).prod IR) IY ∞ (fun z : M × ℝ =>
      (((w i z.1*d i)*(k i z)^2) • p z.1 + (k i z) • (w i z.1 • v i z.1))) :=
    ((((hw i).comp contMDiff_fst).mul contMDiff_const).mul ((hk i).pow 2)).smul (hp.comp contMDiff_fst)
      |>.add ((hk i).smul ((hv i).comp contMDiff_fst))
  have he (z : M × ℝ) := PulseRotationBudget.modelAcceleration_actual (p z.1)
    (fun i => w i z.1) (fun i => v i z.1) z.2
  simp only [← he,PulseRotationBudget.modelAcceleration]
  exact (hp.comp contMDiff_fst).add (ContMDiff.sum fun i _ => hs i)

omit [IsManifold 𝓘(ℝ,E n) ∞ M] in
private theorem rep_smooth {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (F : M → Z) (hf : ContMDiff I 𝓘(ℝ,Z) ∞ F) (e : OpenPartialHomeomorph M X)
    (he : e ∈ IsManifold.maximalAtlas I ∞ M) {z : X} (hz : z ∈ e.target) :
    ContDiffAt ℝ ∞ (F ∘ e.symm) z :=
  ((hf _).comp z (contMDiffAt_symm_of_mem_maximalAtlas he hz)).contDiffAt

omit [IsManifold 𝓘(ℝ,E n) ∞ M] in
private theorem rep_injective (F : M → Y) (hf : ContMDiff I IY ∞ F)
    (hi : ∀ x, Function.Injective (mfderiv I IY F x)) (e : OpenPartialHomeomorph M X)
    (he : e ∈ IsManifold.maximalAtlas I ∞ M) {z : X} (hz : z ∈ e.target) :
    Function.Injective (fderiv ℝ (F ∘ e.symm) z) := by
  have hei : e.MDifferentiable I I :=
    ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩
  have h := (hi (e.symm z)).comp (hei.symm.mfderiv_injective hz)
  have eqn := mfderiv_comp z ((hf _).mdifferentiableAt (by simp)) (hei.mdifferentiableAt_symm hz)
  rw [mfderiv_eq_fderiv] at eqn
  change Function.Injective ((mfderiv I IY F (e.symm z)).comp (mfderiv I I e.symm z)) at h
  rwa [← eqn] at h

variable [CompactSpace M]

/-- After fixing the original immersion and smooth weighted data, the same
intrinsic cost works for every width up to one and every signed scale of
magnitude up to one and every real angular offset, with C⁰ weight r|μ| and intrinsic C¹ weight |μ|. -/
theorem exists_global_displacement_budget (g : Reference.Draft.Metric n M)
    (F p : M → Y) (w : Fin m → M → ℝ) (v : Fin m → M → Y) (amp ψ : M → ℝ)
    (hF : ContMDiff I IY ∞ F) (hi : ∀ x, Function.Injective (mfderiv I IY F x))
    (hp : ContMDiff I IY ∞ p) (hw : ∀ i, ContMDiff I IR ∞ (w i))
    (hv : ∀ i, ContMDiff I IY ∞ (fun y => w i y • v i y))
    (ha : ContMDiff I IR ∞ amp) (hψ : ContMDiff I IR ∞ ψ) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let K := fun z : M × ℝ => PulseWindowAcceleration.acceleration
      (p z.1) (fun i => w i z.1) (fun i => v i z.1) z.2
    ∃ C > (0:ℝ), ∀ (r : {b : ℝ // 0<b}) (μ θ : ℝ), (r:ℝ)≤1 → |μ|≤1 →
      let d := globalMap (n := n) F (2*Real.pi) K amp (fun y => ψ y+(r:ℝ)*θ) r μ - F
      ContMDiff I IY ∞ d ∧ ∀ x, ‖d x‖ ≤ C*((r:ℝ)*|μ|) ∧ ‖mfderiv I IY d x‖ ≤ C*|μ| := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro K
  let P := {r : ℝ // 0<r ∧ r≤1} × {μ : ℝ // |μ|≤1} × ℝ
  let rad := fun i : P => (⟨i.1.val,i.1.property.1⟩ : {b : ℝ // 0<b})
  let phase := fun (i : P) (y : M) => ψ y + (rad i:ℝ)*i.2.2
  have hphase (i : P) : ContMDiff I IR ∞ (phase i) := hψ.add contMDiff_const
  let U := fun i : P => globalMap (n := n) F (2*Real.pi) K amp (phase i) (rad i) i.2.1.val-F
  let A := fun i : P => i.1.val*|i.2.1.val|
  let B := fun i : P => |i.2.1.val|
  have hA (i : P) : 0≤A i := mul_nonneg i.1.property.1.le (abs_nonneg _)
  have hB (i : P) : 0≤B i := abs_nonneg _
  let material := fun y : M => ((p y,fun i => w i y,fun i => w i y • v i y,amp y) : Raw Y m)
  have hmat : ContMDiff I 𝓘(ℝ,Raw Y m) ∞ material :=
    hp.prodMk_space ((contMDiff_pi_module_iff.mpr hw).prodMk_space
      ((contMDiff_pi_module_iff.mpr hv).prodMk_space ha))
  obtain ⟨C,hC,hbudget⟩ := Endpoint.exists_uniform_intrinsic_chart_budget g U A B hA hB (by
    intro x
    let e := chartAt X x
    have he : e ∈ IsManifold.maximalAtlas I ∞ M := IsManifold.chart_mem_maximalAtlas x
    have hx : e x ∈ e.target := e.map_source (mem_chart_source X x)
    let F₀ := F ∘ e.symm
    let ψ₀ := ψ ∘ e.symm
    let u := material ∘ e.symm
    have hFu := (rep_smooth F hF e he hx).of_le (show (2 : ℕ∞ω)≤∞ by simp)
    have hψu := (rep_smooth ψ hψ e he hx).of_le (show (2 : ℕ∞ω)≤∞ by simp)
    obtain ⟨B₀,a,R,M₀,H,ha₀,hh⟩ := exists_local_original_class F₀ ψ₀ u (e x) hFu hψu
      ((rep_smooth material hmat e he hx).of_le (by simp)) (rep_injective F hF hi e he hx)
    obtain ⟨W,hwW,hW,hxW⟩ := mem_nhds_iff.mp (hh.and (e.open_target.mem_nhds hx))
    obtain ⟨D,_,hprice⟩ := exists_chart_displacement_budget (n := n) (N := N) m B₀ a R M₀ H ha₀
    refine ⟨W,hW,hxW,D,D,?_⟩
    intro i z hz
    obtain ⟨⟨hc,hR,hM,hu₁,hF₂,hψ₂⟩,ht⟩ := hwW hz
    let v₀ := fun i => v i ∘ e.symm
    let w₀ := fun i => w i ∘ e.symm
    let amp₀ := amp ∘ e.symm
    let p₀ := p ∘ e.symm
    let c := (rad i:ℝ)*i.2.2
    let φ := fun y => ψ₀ y + c
    have hφ : ContDiffAt ℝ 2 φ z := ((rep_smooth ψ hψ e he ht).of_le (by simp)).add contDiffAt_const
    have hφD : fderiv ℝ φ = fderiv ℝ ψ₀ := funext fun _ => fderiv_add_const c
    have hφ₂ : ‖iteratedFDeriv ℝ 2 φ z‖ = ‖iteratedFDeriv ℝ 2 ψ₀ z‖ := by
      rw [← norm_iteratedFDeriv_fderiv (n := 1),hφD,norm_iteratedFDeriv_fderiv]
    have hprice' := hprice F₀ p₀ w₀ v₀ amp₀ φ z
      ((rep_smooth F hF e he ht).of_le (by simp)) hφ
      hc (hφD ▸ hR) hM ((rep_smooth p hp e he ht).differentiableAt (by simp))
      (fun j => (rep_smooth (w j) (hw j) e he ht).differentiableAt (by simp))
      (fun j => (rep_smooth (fun y => w j y • v j y) (hv j) e he ht).differentiableAt (by simp))
      ((rep_smooth amp ha e he ht).differentiableAt (by simp)) (rad i) i.2.1.val i.2.1.property
      ((mul_le_of_le_one_left (norm_nonneg _) i.1.property.2).trans hu₁)
      ((mul_le_of_le_one_left (norm_nonneg _) i.1.property.2).trans hF₂)
      ((mul_le_of_le_one_left (norm_nonneg _) i.1.property.2).trans (hφ₂ ▸ hψ₂))
    let V₀ := chartMap F (2*Real.pi) K amp (phase i) (rad i) i.2.1.val e-F₀
    have heq : (U i ∘ (extChartAt I x).symm) =ᶠ[𝓝 z] V₀ := by
      filter_upwards [e.open_target.mem_nhds ht] with y hy
      change globalMap (n := n) F (2*Real.pi) K amp (phase i) (rad i) i.2.1.val (e.symm y)-F (e.symm y) =
        chartMap F (2*Real.pi) K amp (phase i) (rad i) i.2.1.val e y - F (e.symm y)
      rw [globalMap_in_chart F _ K amp (phase i) (rad i) i.2.1.val (e.symm y) e he (e.map_target hy)
        ((hF _).mdifferentiableAt (by simp)) ((hphase i _).mdifferentiableAt (by simp)) (hi _),e.right_inv hy]
    refine ⟨hprice'.1.congr_of_eventuallyEq heq,?_,?_⟩
    · rw [heq.eq_of_nhds]
      exact hprice'.2.1
    · rw [heq.fderiv_eq]
      exact hprice'.2.2)
  refine ⟨C+1,by linarith,?_⟩
  intro r μ θ hr hμ d
  let i : P := (⟨r.val,r.property,hr⟩,⟨μ,hμ⟩,θ)
  have hs := globalMap_smooth (n := n) F (2*Real.pi) (by positivity) K amp (phase i) r μ hF
    (acceleration_smooth p w v hp hw hv) ha (hphase i) hi
  refine ⟨hs.sub hF,fun x => ⟨(hbudget i x).1.trans ?_,(hbudget i x).2.trans ?_⟩⟩
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (hA i)
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (hB i)

#print axioms acceleration_smooth
#print axioms exists_global_displacement_budget
end CriticalEmbedding.Installation.PulseWindowGlobalBudget
