import CriticalEmbedding.Installation.PulseWindowGlobalBudget

/-! # One signed pulse threshold for all smaller physical widths

The prescribed metric measures the derivative loss and the intrinsic height
margin. The old immersion supplies the lower differential floor on the
compact source. A single threshold is selected before r, μ, and the
unrestricted angular offset θ.
-/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold Topology
open scoped ContDiff Topology NNReal
namespace CriticalEmbedding.Installation.PulseWindowEmbedding
open PulseGlobalRegularity PulseWindowGlobalBudget Reference
variable {n N m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [CompactSpace M] [T2Space M]
local notation "X" => E n
local notation "Y" => E N
local notation "I" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- One threshold works for every width in (0,1], with arbitrary angular
offset. Each resulting actual global graph retains the same immersion
floor and the two original height margins. The threshold may depend on the old graph and material. -/
theorem exists_uniform_width_embedding (g : Draft.Metric n M) (F p : M → Y)
    (w : Fin m → M → ℝ) (v : Fin m → M → Y) (amp ψ : M → ℝ)
    (hF : ContMDiff I IY ∞ F) (hi : ∀ x, Function.Injective (mfderiv I IY F x))
    (hp : ContMDiff I IY ∞ p) (hw : ∀ i, ContMDiff I IR ∞ (w i))
    (hv : ∀ i, ContMDiff I IY ∞ (fun y => w i y • v i y))
    (ha : ContMDiff I IR ∞ amp) (hψ : ContMDiff I IR ∞ ψ) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let d := fun x y : M => (riemannianEDist I x y).toReal
    let K := fun z : M × ℝ => PulseWindowAcceleration.acceleration
      (p z.1) (fun i => w i z.1) (fun i => v i z.1) z.2
    ∀ cb db : ℝ, Draft.heightMargins F d cb db →
    ∃ δ > (0:ℝ), ∃ b > (0:ℝ), ∀ (r : {t:ℝ // 0<t}) (μ θ : ℝ), (r:ℝ)≤1 → |μ|<δ →
      let G := globalMap (n := n) F (2*Real.pi) K amp (fun y => ψ y+(r:ℝ)*θ) r μ
      ContMDiff I IY ∞ G ∧ IsClosedEmbedding G ∧ Draft.heightMargins G d (cb/2) (db/2) ∧
      (∀ x, Function.Injective (mfderiv I IY G x)) ∧ ∀ x v, b*‖v‖ ≤ ‖mvfderiv I G x v‖ := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro d K cb db hheight
  obtain ⟨C,hC,hprice⟩ := exists_global_displacement_budget g F p w v amp ψ hF hi hp hw hv ha hψ
  obtain ⟨σ,hσ,hbase⟩ := exists_uniform_immersion_gram_lower g F hF hi
  let b := Real.sqrt σ/2
  have hb : 0<b := half_pos (Real.sqrt_pos.mpr hσ)
  have hcb := hheight.1
  have hdb := hheight.2.1
  let s := min b (min (cb/2) (db/4))
  have hs : 0<s := lt_min hb (lt_min (by positivity) (by positivity))
  refine ⟨min 1 (s/C),lt_min zero_lt_one (div_pos hs hC),b,hb,?_⟩
  intro r μ θ hr hμ G
  have hμ₁ : |μ|≤1 := hμ.le.trans (min_le_left _ _)
  have hcost : C*|μ| ≤ s := by
    rw [mul_comm]
    exact (le_div_iff₀ hC).mp (hμ.le.trans (min_le_right _ _))
  have hCb := hcost.trans (min_le_left _ _)
  have hCc := hcost.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hCd := hcost.trans ((min_le_right _ _).trans (min_le_right _ _))
  let e := G-F
  obtain ⟨he,heprice⟩ := hprice r μ θ hr hμ₁
  have hC₀ (x : M) : ‖e x‖ ≤ C*|μ| :=
    ((heprice x).1).trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg μ) hr) hC.le)
  have hsG : ContMDiff I IY ∞ G := globalMap_smooth (n := n) F _ (by positivity) K amp (fun y => ψ y+(r:ℝ)*θ) r μ hF
    (acceleration_smooth p w v hp hw hv) ha (hψ.add contMDiff_const) hi
  let Cμ : ℝ≥0 := ⟨C*|μ|,mul_nonneg hC.le (abs_nonneg μ)⟩
  have hl := height_norm_sub_le_intrinsic g (f := e) (he.of_le (by simp)) Cμ (fun x => (heprice x).2)
  have hm := heightMargins_add hheight (L := cb/2) (η := db/4) (by linarith) (by linarith)
    (fun x y hxy => (hl x y hxy).trans (mul_le_mul_of_nonneg_right hCc ENNReal.toReal_nonneg))
    (fun x => (hC₀ x).trans hCd)
  have heq : (fun x => F x+e x) = G := by funext x; dsimp [e]; abel
  rw [heq,show cb-cb/2=cb/2 by ring,show db-2*(db/4)=db/2 by ring] at hm
  have hfloor (x : M) (v : TangentSpace I x) : b*‖v‖ ≤ ‖mvfderiv I G x v‖ := by
    have hs₀ := hbase x v
    change σ*g.inner x v v ≤ inner ℝ (mvfderiv I F x v) (mvfderiv I F x v) at hs₀
    have hv₀ : g.inner x v v = ‖v‖^2 := real_inner_self_eq_norm_sq v
    rw [hv₀,real_inner_self_eq_norm_sq,← Real.sq_sqrt hσ.le,← mul_pow] at hs₀
    have hlow := (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg σ) (norm_nonneg v)) (norm_nonneg _)).mp hs₀
    have hd₀ := (mfderiv I IY e x).le_opNorm v
    rw [norm_tangentSpace_vectorSpace] at hd₀
    have hval : ‖mvfderiv I (G-F) x v‖ ≤ b*‖v‖ :=
      hd₀.trans (mul_le_mul_of_nonneg_right (((heprice x).2).trans hCb) (norm_nonneg _))
    rw [mvfderiv_sub ((hsG x).mdifferentiableAt (by simp)) ((hF x).mdifferentiableAt (by simp)),
      sub_apply,norm_sub_rev] at hval
    have ht := (norm_sub_norm_le (mvfderiv I F x v) (mvfderiv I G x v)).trans hval
    dsimp only [b] at *
    linarith
  refine ⟨hsG,hsG.continuous.isClosedEmbedding (injective_of_heightMargins hm),hm,?_,hfloor⟩
  intro x v₁ v₂ he₀
  have hz : mvfderiv I G x (v₁-v₂) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact congrArg (tangentSpaceCastModel IY (G x)) he₀
  have hf := hfloor x (v₁-v₂)
  rw [hz,norm_zero] at hf
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg (v₁-v₂)]

#print axioms exists_uniform_width_embedding
end CriticalEmbedding.Installation.PulseWindowEmbedding
