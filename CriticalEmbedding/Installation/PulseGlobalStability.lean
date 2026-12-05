import CriticalEmbedding.Installation.PulseGlobalRegularity
import CriticalEmbedding.Reference.MetricReserve
import CriticalEmbedding.Reference.HeightPathControl

/-! # Fixed-width stability of the genuine global pulse

A compact prescribed metric prices the two actual coefficient fields of
a fixed physical pulse. The signed scale is selected afterwards. Both
the value and actual intrinsic derivative of the global displacement
are bounded, so a strict old height reserve yields a closed embedding.
-/

set_option autoImplicit false
noncomputable section
open Bundle Set Manifold Topology
open scoped ContDiff Topology NNReal
namespace CriticalEmbedding.Installation.PulseGlobalStability
open PulseGlobalRegularity Reference

variable {n N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [CompactSpace M]
local notation "X" => E n
local notation "Y" => E N
local notation "I" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IR" => 𝓘(ℝ,ℝ)

private theorem compact_field_bounds (g : Draft.Metric n M) (u : M → Y)
    (hu : ContMDiff I IY ∞ u) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ C > (0:ℝ), ∀ x, ‖u x‖ ≤ C ∧ ‖mvfderiv I u x‖ ≤ C := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨B,hB,heq⟩ := exists_smooth_height_gram u hu
  obtain ⟨A,hA,hb⟩ := exists_uniform_tensor_upper g B hB
  obtain ⟨D,hval⟩ := isCompact_univ.exists_bound_of_continuousOn (f := u) hu.continuous.continuousOn
  let C := max D (A+1)
  have hC : 0 < C := lt_of_lt_of_le (by linarith : 0 < A+1) (le_max_right _ _)
  refine ⟨C,hC,fun x => ⟨(hval x (mem_univ _)).trans (le_max_left _ _),?_⟩⟩
  apply (mvfderiv I u x).opNorm_le_bound hC.le
  intro v
  have hs := hb x v
  rw [heq] at hs
  change inner ℝ (mvfderiv I u x v) (mvfderiv I u x v) ≤ A*g.inner x v v at hs
  have hv : g.inner x v v = ‖v‖^2 := real_inner_self_eq_norm_sq v
  rw [real_inner_self_eq_norm_sq,hv] at hs
  have hcoef : A ≤ C ^ 2 := by
    have hh : A+1 ≤ C := le_max_right _ _
    nlinarith [sq_nonneg (C-1)]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC.le (norm_nonneg _))).mp
  rw [mul_pow]
  exact hs.trans (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _))

/-- With the actual physical data and width fixed, a single C controls
the value and intrinsic derivative for every signed scale of magnitude ≤1. -/
theorem exists_fixed_width_displacement_bound (g : Draft.Metric n M)
    (F : M → Y) (T : ℝ) (hT : T ≠ 0) (K : M × ℝ → Y)
    (a ψ : M → ℝ) (r : {b : ℝ // 0<b}) (hF : ContMDiff I IY ∞ F)
    (hK : ContMDiff (𝓘(ℝ,E n).prod IR) IY ∞ K) (ha : ContMDiff I IR ∞ a) (hψ : ContMDiff I IR ∞ ψ)
    (hi : ∀ x, Function.Injective (mfderiv I IY F x)) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ C > (0:ℝ), ∀ μ : ℝ, |μ| ≤ 1 →
      let e := fun x => globalMap (n := n) F T K a ψ r μ x-F x
      ContMDiff I IY ∞ e ∧ ∀ x, ‖e x‖ ≤ C*|μ| ∧ ‖mfderiv I IY e x‖ ≤ C*|μ| := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let G := globalMap (n := n) F T K a ψ r
  have hg (μ : ℝ) : ContMDiff I IY ∞ (G μ) := globalMap_smooth (n := n) F T hT K a ψ r μ hF hK ha hψ hi
  let U := fun x => (1/2:ℝ) • (G 1 x-G (-1) x)
  let W := fun x => (1/2:ℝ) • (G 1 x+G (-1) x)-F x
  have hhalf : ContMDiff I IR ∞ (fun _ : M => (1/2:ℝ)) := contMDiff_const
  have hu : ContMDiff I IY ∞ U := hhalf.smul ((hg 1).sub (hg (-1)))
  have hw : ContMDiff I IY ∞ W := (hhalf.smul ((hg 1).add (hg (-1)))).sub hF
  obtain ⟨A,hA,hU⟩ := compact_field_bounds g U hu
  obtain ⟨B,hB,hW⟩ := compact_field_bounds g W hw
  refine ⟨A+B,add_pos hA hB,?_⟩
  intro μ hμ e
  have he : e = fun x => μ • U x + μ^2 • W x := by
    funext x
    have h := globalMap_scale_identity (n := n) F T K a ψ r μ x
    change G μ x = F x + μ • U x + μ^2 • W x at h
    change G μ x-F x = _
    rw [h]
    abel
  have sqμ : |μ^2| ≤ |μ| := by
    rw [abs_pow,pow_two]
    exact mul_le_of_le_one_right (abs_nonneg μ) hμ
  have est {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      (u w : Z) (hu' : ‖u‖ ≤ A) (hw' : ‖w‖ ≤ B) : ‖μ • u+μ^2 • w‖ ≤ (A+B)*|μ| := by
    calc ‖μ • u+μ^2 • w‖ ≤ ‖μ • u‖+‖μ^2 • w‖ := norm_add_le _ _
         _ ≤ |μ| * A+|μ| * B := by
           simp only [norm_smul,Real.norm_eq_abs]
           exact add_le_add (mul_le_mul_of_nonneg_left hu' (abs_nonneg _))
             (mul_le_mul sqμ hw' (norm_nonneg _) (abs_nonneg _))
         _ = _ := by ring
  rw [he]
  have hm₁ : ContMDiff I IR ∞ (fun _ : M => μ) := contMDiff_const
  have hm₂ : ContMDiff I IR ∞ (fun _ : M => μ^2) := contMDiff_const
  refine ⟨(hm₁.smul hu).add (hm₂.smul hw),fun x => ⟨est _ _ (hU x).1 (hW x).1,?_⟩⟩
  let f := fun y => μ • U y+μ^2 • W y
  have hUμ : MDifferentiableAt I IY (fun y => μ • U y) x := (hm₁.smul hu).mdifferentiableAt (by simp)
  have hWμ : MDifferentiableAt I IY (fun y => μ^2 • W y) x := (hm₂.smul hw).mdifferentiableAt (by simp)
  have hD : mvfderiv I f x = μ • mvfderiv I U x+μ^2 • mvfderiv I W x := by
    change mvfderiv I ((fun y => μ • U y)+(fun y => μ^2 • W y)) x = _
    rw [mvfderiv_add hUμ hWμ,
      mvfderiv_const_scale U μ hu,mvfderiv_const_scale W (μ^2) hw]
  have hb : ‖mvfderiv I f x‖ ≤ (A+B)*|μ| := by
    rw [hD]
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (add_pos hA hB).le (abs_nonneg μ))
    intro v
    simp only [add_apply,smul_apply]
    have h₁ := ((mvfderiv I U x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hU x).2 (norm_nonneg v))
    have h₂ := ((mvfderiv I W x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hW x).2 (norm_nonneg v))
    calc _ ≤ ‖μ • mvfderiv I U x v‖+‖μ^2 • mvfderiv I W x v‖ := norm_add_le _ _
         _ ≤ |μ| * (A*‖v‖)+|μ| * (B*‖v‖) := by
           simp only [norm_smul,Real.norm_eq_abs]
           exact add_le_add (mul_le_mul_of_nonneg_left h₁ (abs_nonneg μ))
             (mul_le_mul sqμ h₂ (norm_nonneg _) (abs_nonneg μ))
         _ = _ := by ring
  change ‖mfderiv I IY f x‖ ≤ _
  apply le_trans _ hb
  apply (mfderiv I IY f x).opNorm_le_bound (mvfderiv I f x).opNorm_nonneg
  intro v
  rw [norm_tangentSpace_vectorSpace]
  exact (mvfderiv I f x).le_opNorm v

/-- An actual original height reserve on the intrinsic distance of g
survives a sufficiently small signed pulse on the same global map. -/
theorem exists_fixed_width_embedding_radius [T2Space M] (g : Draft.Metric n M)
    (F : M → Y) (T : ℝ) (hT : T ≠ 0) (K : M × ℝ → Y) (a ψ : M → ℝ)
    (r : {b : ℝ // 0<b}) (hF : ContMDiff I IY ∞ F) (hK : ContMDiff (𝓘(ℝ,E n).prod IR) IY ∞ K)
    (ha : ContMDiff I IR ∞ a) (hψ : ContMDiff I IR ∞ ψ)
    (hi : ∀ x, Function.Injective (mfderiv I IY F x)) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let d := fun x y : M => (riemannianEDist I x y).toReal
    ∀ cb db : ℝ, Draft.heightMargins F d cb db →
      ∃ δ > (0:ℝ), ∀ μ : ℝ, |μ| < δ →
        Draft.heightMargins (globalMap (n := n) F T K a ψ r μ) d (cb/2) (db/2) ∧
          IsClosedEmbedding (globalMap (n := n) F T K a ψ r μ) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro d cb db hheight
  obtain ⟨C,hC,hbound⟩ := exists_fixed_width_displacement_bound g F T hT K a ψ r hF hK ha hψ hi
  have hcb := hheight.1
  have hdb := hheight.2.1
  let δ := min 1 (min ((cb/2)/C) ((db/4)/C))
  refine ⟨δ,lt_min zero_lt_one (lt_min (by positivity) (by positivity)),?_⟩
  intro μ hμ
  have hμ1 : |μ| ≤ 1 := hμ.le.trans (min_le_left _ _)
  have hμc : C*|μ| ≤ cb/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hC).mp (hμ.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hμd : C*|μ| ≤ db/4 := by
    rw [mul_comm]
    exact (le_div_iff₀ hC).mp (hμ.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
  let G := globalMap (n := n) F T K a ψ r μ
  let e := fun x => G x-F x
  obtain ⟨he,hb⟩ := hbound μ hμ1
  let Cμ : ℝ≥0 := ⟨C*|μ|,mul_nonneg hC.le (abs_nonneg μ)⟩
  have hl := height_norm_sub_le_intrinsic g (f := e) (he.of_le (by simp)) Cμ (fun x => (hb x).2)
  have hm := heightMargins_add hheight (L := cb/2) (η := db/4) (by linarith) (by linarith)
    (fun x y hxy => (hl x y hxy).trans (mul_le_mul_of_nonneg_right hμc ENNReal.toReal_nonneg))
    (fun x => (hb x).1.trans hμd)
  have heq : (fun x => F x+e x) = G := by funext x; dsimp [e]; abel
  rw [heq,show cb-cb/2=cb/2 by ring,show db-2*(db/4)=db/2 by ring] at hm
  exact ⟨hm, (globalMap_smooth (n := n) F T hT K a ψ r μ hF hK ha hψ hi).continuous.isClosedEmbedding
    (injective_of_heightMargins hm)⟩

/-- The true original Gram lower bound and the same displacement budget
also retain immersion. Smooth topological embedding and a positive
differential floor both hold on this single interval of signed scales. -/
theorem exists_fixed_width_immersive_embedding [T2Space M] (g : Draft.Metric n M)
    (F : M → Y) (T : ℝ) (hT : T ≠ 0) (K : M × ℝ → Y) (a ψ : M → ℝ)
    (r : {b : ℝ // 0<b}) (hF : ContMDiff I IY ∞ F) (hK : ContMDiff (𝓘(ℝ,E n).prod IR) IY ∞ K)
    (ha : ContMDiff I IR ∞ a) (hψ : ContMDiff I IR ∞ ψ)
    (hi : ∀ x, Function.Injective (mfderiv I IY F x)) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let d := fun x y : M => (riemannianEDist I x y).toReal
    ∀ cb db : ℝ, Draft.heightMargins F d cb db →
    ∃ δ > (0:ℝ), ∃ b > (0:ℝ), ∀ μ : ℝ, |μ| < δ →
      let G := globalMap (n := n) F T K a ψ r μ
      ContMDiff I IY ∞ G ∧ IsClosedEmbedding G ∧ Draft.heightMargins G d (cb/2) (db/2) ∧
      (∀ x, Function.Injective (mfderiv I IY G x)) ∧
        ∀ x v, b*‖v‖ ≤ ‖mvfderiv I G x v‖ := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro d cb db hm
  obtain ⟨r₀,hr₀,htop⟩ := exists_fixed_width_embedding_radius g F T hT K a ψ r hF hK ha hψ hi cb db hm
  obtain ⟨C,hC,hdis⟩ := exists_fixed_width_displacement_bound g F T hT K a ψ r hF hK ha hψ hi
  obtain ⟨σ,hσ,hbase⟩ := exists_uniform_immersion_gram_lower g F hF hi
  let b := Real.sqrt σ / 2
  have hb : 0 < b := half_pos (Real.sqrt_pos.mpr hσ)
  refine ⟨min r₀ (min 1 (b/C)),lt_min hr₀ (lt_min zero_lt_one (div_pos hb hC)),b,hb,?_⟩
  intro μ hμ G
  obtain ⟨hm',he⟩ := htop μ (hμ.trans_le (min_le_left _ _))
  have hsmall := hμ.le.trans (min_le_right _ _)
  have hμb : C*|μ| ≤ b := by rw [mul_comm]; exact (le_div_iff₀ hC).mp (hsmall.trans (min_le_right _ _))
  obtain ⟨_,hD⟩ := hdis μ (hsmall.trans (min_le_left _ _))
  have hG := globalMap_smooth (n := n) F T hT K a ψ r μ hF hK ha hψ hi
  have hfloor (x : M) (v : TangentSpace I x) : b*‖v‖ ≤ ‖mvfderiv I G x v‖ := by
    have hs := hbase x v
    change σ*g.inner x v v ≤ inner ℝ (mvfderiv I F x v) (mvfderiv I F x v) at hs
    have hv : g.inner x v v = ‖v‖^2 := real_inner_self_eq_norm_sq v
    rw [hv,real_inner_self_eq_norm_sq,← Real.sq_sqrt hσ.le,← mul_pow] at hs
    have hlow := (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg σ) (norm_nonneg v)) (norm_nonneg _)).mp hs
    let e := G-F
    have hval : ‖mvfderiv I e x v‖ ≤ b*‖v‖ := by
      have h := (mfderiv I IY e x).le_opNorm v
      rw [norm_tangentSpace_vectorSpace] at h
      exact h.trans (mul_le_mul_of_nonneg_right (((hD x).2).trans hμb) (norm_nonneg _))
    change ‖mvfderiv I (G-F) x v‖ ≤ b*‖v‖ at hval
    rw [mvfderiv_sub ((hG x).mdifferentiableAt (by simp)) ((hF x).mdifferentiableAt (by simp)),
      sub_apply,norm_sub_rev] at hval
    have ht := (norm_sub_norm_le (mvfderiv I F x v) (mvfderiv I G x v)).trans hval
    dsimp only [b] at *
    linarith
  refine ⟨hG,he,hm',?_,hfloor⟩
  intro x v w hvw
  have hzero : mvfderiv I G x (v-w) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact congrArg (tangentSpaceCastModel IY (G x)) hvw
  have hz := hfloor x (v-w)
  rw [hzero,norm_zero] at hz
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg (v-w)]

#print axioms exists_fixed_width_immersive_embedding
#print axioms exists_fixed_width_displacement_bound
#print axioms exists_fixed_width_embedding_radius
end CriticalEmbedding.Installation.PulseGlobalStability
