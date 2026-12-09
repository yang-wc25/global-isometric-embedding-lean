import CriticalEmbedding.Installation.PulseWindowGlobalBudget
import CriticalEmbedding.Installation.H1FixedCoverTransport

/-! # One signed pulse threshold for all smaller physical widths

The prescribed metric measures the derivative loss and the intrinsic height
margin. A floor from the fixed height survives finite position and derivative
expenditures. Each amplitude threshold precedes the physical width, pulse
amplitude and unrestricted angular offset.
-/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold Topology
open scoped ContDiff Topology NNReal BigOperators
namespace CriticalEmbedding.Installation.PulseWindowEmbedding
open PulseGlobalRegularity PulseWindowGlobalBudget Reference
variable {n N m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [CompactSpace M] [T2Space M]
local notation "X" => E n
local notation "Y" => E N
local notation "I" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IR" => 𝓘(ℝ,ℝ)

private theorem injective_of_derivative_floor (g : Draft.Metric n M) (F : M → Y)
    {a : ℝ} (ha : 0 < a) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    (∀ x v, a*‖v‖ ≤ ‖mvfderiv I F x v‖) → ∀ x, Function.Injective (mfderiv I IY F x) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro lower x v₁ v₂ heq
  have hz : mvfderiv I F x (v₁-v₂) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact congrArg (tangentSpaceCastModel IY (F x)) heq
  have hf := lower x (v₁-v₂)
  rw [hz,norm_zero] at hf
  apply sub_eq_zero.mp
  by_contra hne
  exact (not_le_of_gt (mul_pos ha (norm_pos_iff.mpr hne))) hf

/-- A differential floor paid before the material fixes the floor of every
physical width pulse. Only the amplitude threshold depends on the material. -/
theorem exists_uniform_width_embedding_of_lower (g : Draft.Metric n M) (F p : M → Y)
    (w : Fin m → M → ℝ) (v : Fin m → M → Y) (amp ψ : M → ℝ)
    (hF : ContMDiff I IY ∞ F)
    (hp : ContMDiff I IY ∞ p) (hw : ∀ i, ContMDiff I IR ∞ (w i))
    (hv : ∀ i, ContMDiff I IY ∞ (fun y => w i y • v i y))
    (ha : ContMDiff I IR ∞ amp) (hψ : ContMDiff I IR ∞ ψ) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let d := fun x y : M => (riemannianEDist I x y).toReal
    let K := fun z : M × ℝ => PulseWindowAcceleration.acceleration
      (p z.1) (fun i => w i z.1) (fun i => v i z.1) z.2
    ∀ b > (0:ℝ), (∀ x u, (2*b)*‖u‖ ≤ ‖mvfderiv I F x u‖) →
    ∀ cb db : ℝ, Draft.heightMargins F d cb db →
    ∃ δ > (0:ℝ), ∀ (r : {t:ℝ // 0<t}) (μ θ : ℝ), (r:ℝ)≤1 → |μ|<δ →
      let G := globalMap (n := n) F (2*Real.pi) K amp (fun y => ψ y+(r:ℝ)*θ) r μ
      ContMDiff I IY ∞ G ∧ IsClosedEmbedding G ∧ Draft.heightMargins G d (cb/2) (db/2) ∧
      (∀ x, Function.Injective (mfderiv I IY G x)) ∧ ∀ x v, b*‖v‖ ≤ ‖mvfderiv I G x v‖ := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro d K b hb lower cb db hheight
  have hi := injective_of_derivative_floor g F (by positivity : 0 < 2*b) lower
  obtain ⟨C,hC,hprice⟩ := exists_global_displacement_budget g F p w v amp ψ hF hi hp hw hv ha hψ
  have hcb := hheight.1
  have hdb := hheight.2.1
  let s := min b (min (cb/2) (db/4))
  have hs : 0<s := lt_min hb (lt_min (by positivity) (by positivity))
  refine ⟨min 1 (s/C),lt_min zero_lt_one (div_pos hs hC),?_⟩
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
    have hd₀ := (mfderiv I IY e x).le_opNorm v
    rw [norm_tangentSpace_vectorSpace] at hd₀
    have hval : ‖mvfderiv I (G-F) x v‖ ≤ b*‖v‖ :=
      hd₀.trans (mul_le_mul_of_nonneg_right (((heprice x).2).trans hCb) (norm_nonneg _))
    rw [mvfderiv_sub ((hsG x).mdifferentiableAt (by simp)) ((hF x).mdifferentiableAt (by simp)),
      sub_apply,norm_sub_rev] at hval
    have ht := (norm_sub_norm_le (mvfderiv I F x v) (mvfderiv I G x v)).trans hval
    linarith [lower x v]
  exact ⟨hsG,hsG.continuous.isClosedEmbedding (injective_of_heightMargins hm),hm,
    injective_of_derivative_floor g G hb hfloor,hfloor⟩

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
  obtain ⟨a,ha₀,lower,_⟩ := exists_metric_normal_gap_radius g F hF hi
  obtain ⟨δ,hδ,steps⟩ := exists_uniform_width_embedding_of_lower g F p w v amp ψ hF
    hp hw hv ha hψ (a/2) (half_pos ha₀) (by rwa [show 2*(a/2)=a by ring])
    cb db hheight
  exact ⟨δ,hδ,a/2,half_pos ha₀,steps⟩

/-- The fixed height pays one floor before the horizontal map and the finite
history. Each actual preceding step spends a position and derivative budget.
The last graph supplies the base for the genuine width pulse, with a common
floor and margins for every admissible history and angular offset. -/
theorem exists_fixed_height_history_width_embedding
    (hn : 7 ≤ n) (g : Draft.Metric n M) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let d := fun x y : M => (riemannianEDist I x y).toReal
    ∃ (b : M → E (2*n+1)) (δ cb db a₀ : ℝ),
      0 < δ ∧ 0 < cb ∧ 0 < db ∧ 0 < a₀ ∧
      ∀ (u : M → E (2*n-1)), ContMDiff I 𝓘(ℝ,E (2*n-1)) ∞ u →
      ∀ (P : ℕ → M → E (criticalDim n)) (k : ℕ) (τ ε : ℕ → ℝ≥0),
        P 0 = initialCriticalGraph hn δ u b → ContMDiff I 𝓘(ℝ,E (criticalDim n)) ∞ (P k) →
        (∀ j < k, ∀ x, ‖P (j+1) x - P j x‖ ≤ (ε j : ℝ)) →
        (∀ j < k, ∀ x z, ‖mvfderiv I (P (j+1)) x z - mvfderiv I (P j) x z‖ ≤ (τ j : ℝ)*‖z‖) →
        (∑ j ∈ Finset.range k, (ε j : ℝ)) ≤ db/4 →
        (∑ j ∈ Finset.range k, (τ j : ℝ)) ≤ min (a₀/2) (cb/2) →
        ∀ (rows : ℕ) (p : M → E (criticalDim n)) (w : Fin rows → M → ℝ)
          (v : Fin rows → M → E (criticalDim n)) (amp ψ : M → ℝ),
        ContMDiff I 𝓘(ℝ,E (criticalDim n)) ∞ p → (∀ i, ContMDiff I IR ∞ (w i)) →
        (∀ i, ContMDiff I 𝓘(ℝ,E (criticalDim n)) ∞ (fun x => w i x • v i x)) →
        ContMDiff I IR ∞ amp → ContMDiff I IR ∞ ψ →
        let K := fun z : M × ℝ => PulseWindowAcceleration.acceleration
          (p z.1) (fun i => w i z.1) (fun i => v i z.1) z.2
        ∃ μ₀ > (0:ℝ), ∀ (r : {t:ℝ // 0<t}) (μ θ : ℝ), (r:ℝ) ≤ 1 → |μ| < μ₀ →
          let G := globalMap (n := n) (P k) (2*Real.pi) K amp (fun y => ψ y+(r:ℝ)*θ) r μ
          ContMDiff I 𝓘(ℝ,E (criticalDim n)) ∞ G ∧ IsClosedEmbedding G ∧
          Draft.heightMargins G d (cb/4) (db/4) ∧
          (∀ x, Function.Injective (mfderiv I 𝓘(ℝ,E (criticalDim n)) G x)) ∧
          ∀ x z, (a₀/4)*‖z‖ ≤ ‖mvfderiv I G x z‖ := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro d
  obtain ⟨b,δ,_,cb,db,a₀,hδ,hcb,hdb,ha₀,_,_,graph⟩ := exists_fixed_height_normal_gap_radius hn g
  refine ⟨b,δ,cb,db,a₀,hδ,hcb,hdb,ha₀,?_⟩
  intro u hu P k τ ε hzero hPk stepValue stepDer valueCap derCap
  obtain ⟨hP₀,_,height,_,lower,_⟩ := graph u hu
  rw [← hzero] at hP₀ height lower
  have step (j : ℕ) (x : M) (z : TangentSpace I x) :
      ‖mvfderiv I (P (min (j+1) k)) x z - mvfderiv I (P (min j k)) x z‖ ≤ (τ j : ℝ)*‖z‖ := by
    by_cases hj : j < k
    · simpa only [min_eq_left (Nat.succ_le_of_lt hj),min_eq_left hj.le] using stepDer j hj x z
    · simp only [min_eq_right (show k ≤ j+1 by omega),min_eq_right (show k ≤ j by omega),
        sub_self,norm_zero]
      exact mul_nonneg (τ j).property (norm_nonneg z)
  have drift (x : M) (z : TangentSpace I x) :
      ‖mvfderiv I (P k) x z - mvfderiv I (P 0) x z‖ ≤ (∑ j ∈ Finset.range k, (τ j : ℝ))*‖z‖ := by
    simpa using derivative_displacement_of_stage_bounds g (fun j => P (min j k))
      (fun j => (τ j : ℝ)) step k x z
  have current (x : M) (z : TangentSpace I x) : (2*(a₀/4))*‖z‖ ≤ ‖mvfderiv I (P k) x z‖ := by
    have loss := (drift x z).trans (mul_le_mul_of_nonneg_right
      (derCap.trans (min_le_left _ _)) (norm_nonneg z))
    rw [norm_sub_rev] at loss
    have rev := (norm_sub_norm_le (mvfderiv I (P 0) x z) (mvfderiv I (P k) x z)).trans loss
    linarith [lower x z]
  have posDrift (x : M) (j : ℕ) (hj : j ≤ k) :
      ‖P j x - P 0 x‖ ≤ ∑ i ∈ Finset.range j, (ε i : ℝ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        ‖P (j+1) x - P 0 x‖ = ‖(P (j+1) x - P j x) + (P j x - P 0 x)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖P (j+1) x - P j x‖ + ‖P j x - P 0 x‖ := norm_add_le _ _
        _ ≤ (ε j : ℝ) + ∑ i ∈ Finset.range j, (ε i : ℝ) := add_le_add (stepValue j (by omega) x) (ih (by omega))
        _ = _ := by rw [Finset.sum_range_succ,add_comm]
  let C : ℝ≥0 := ⟨cb/2, (half_pos hcb).le⟩
  have dbound (x : M) : ‖mfderiv I 𝓘(ℝ,E (criticalDim n)) (P k - P 0) x‖ ≤ (C : ℝ) := by
    apply ContinuousLinearMap.opNorm_le_bound _ C.property
    intro z
    rw [norm_tangentSpace_vectorSpace]
    change ‖mvfderiv I (P k - P 0) x z‖ ≤ (C : ℝ)*‖z‖
    rw [mvfderiv_sub (hPk.mdifferentiableAt (by simp)) (hP₀.mdifferentiableAt (by simp)),sub_apply]
    exact (drift x z).trans (mul_le_mul_of_nonneg_right (derCap.trans (min_le_right _ _)) (norm_nonneg z))
  have hm := heightMargins_add_of_mfderiv_bound g (b := P 0) (e := P k - P 0)
    (cb := cb) (db := db) (η := db/4) ((hPk.sub hP₀).of_le (by simp)) C
    (by change cb/2 < cb; linarith) (by linarith : 2*(db/4) < db)
    (fun x => (posDrift x k le_rfl).trans valueCap) dbound height
  have restore : (fun x => P 0 x + (P k - P 0) x) = P k := by
    funext x
    change P 0 x + (P k x - P 0 x) = P k x
    abel
  rw [restore,show cb - (C : ℝ) = cb/2 by change cb - cb/2 = cb/2; ring,
    show db - 2*(db/4) = db/2 by ring] at hm
  intro rows p w v amp ψ hp hw hv ha hψ K
  simpa only [show cb/2/2 = cb/4 by ring,show db/2/2 = db/4 by ring] using
    exists_uniform_width_embedding_of_lower g (P k) p w v amp ψ hPk hp hw hv ha hψ
      (a₀/4) (by positivity) current (cb/2) (db/2) hm

#print axioms exists_uniform_width_embedding_of_lower
#print axioms exists_uniform_width_embedding
#print axioms exists_fixed_height_history_width_embedding
end CriticalEmbedding.Installation.PulseWindowEmbedding
