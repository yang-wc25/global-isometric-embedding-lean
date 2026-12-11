import CriticalEmbedding.Endpoint.GaussianGrowingTail
import CriticalEmbedding.Convergence.PhysicalPrimaryProfileBudgets

/-! Uniform jets of the two actual cutoff Gaussian *positions*, including
the real quadratic phase. The growing native offset is never put into a
compact set. Positive quadratic damping pays the polynomial moments
at every prescribed order before selecting the shrinking cutoff scale. -/

noncomputable section
open Set Filter Function Metric Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal SchwartzMap
namespace CriticalEmbedding.Convergence
open Endpoint Endpoint.GaussianPrimary Smoothing
variable {n k : ℕ} {P J : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [Fintype J]
set_option quotPrecheck false
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Form" => X →L[ℝ] X →L[ℝ] ℝ
local notation "Pos" => {d : ℝ // 0 < d}
local notation "oneWidth" => (⟨1,one_pos⟩ : Pos)
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false
@[reducible] private local instance growChartFormNorm (n : ℕ) : NormedAddCommGroup (ChartForm (E n)) :=
  inferInstanceAs (NormedAddCommGroup (E n →L[ℝ] StrongDual ℝ (E n)))
@[reducible] private local instance growChartFormSpace (n : ℕ) : NormedSpace ℝ (ChartForm (E n)) :=
  inferInstanceAs (NormedSpace ℝ (E n →L[ℝ] StrongDual ℝ (E n)))

private local instance growFinMetric (N : ℕ) : MetricSpace (Fin N) :=
  (MetricSpace.induced (fun i : Fin N => (i.val : ℝ)) (Nat.cast_injective.comp Fin.val_injective) inferInstance).replaceTopology
    (by ext s; simp [isOpen_discrete])

/-- Freezing the material coordinates costs at most one at every
derivative order. This remains valid for order zero. -/
theorem primary_section_norm_le {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (F : A × X → B) (sm : ContDiff ℝ ∞ F)
    (p : A) (y : X) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun x ↦ F (p,x)) y‖ ≤ ‖iteratedFDeriv ℝ j F (p,y)‖ := by
  let L := ContinuousLinearMap.inr ℝ A X
  let a := (p,(0:X))
  let G := fun z : A × X ↦ F (a+z)
  have iden : (fun x ↦ F (p,x)) = G ∘ L := by funext x; simp [G,a,L]
  have hG : ContDiff ℝ ∞ G := sm.comp (contDiff_const.add contDiff_id)
  have changePoint : a+L y = (p,y) := by simp [a,L]
  have single : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖((0:A),x)‖ ≤ 1*‖x‖
    simp
  rw [iden,L.iteratedFDeriv_comp_right hG y (by simp : (j:ℕ∞ω) ≤ ∞)]
  apply ((iteratedFDeriv ℝ j G (L y)).norm_compContinuousLinearMap_le (fun _ ↦ L)).trans
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have bd := mul_le_of_le_one_right (norm_nonneg (iteratedFDeriv ℝ j G (L y))) (pow_le_one₀ (n := j) (norm_nonneg L) single)
  apply bd.trans_eq
  rw [show iteratedFDeriv ℝ j G (L y) = iteratedFDeriv ℝ j F (a+L y) from iteratedFDeriv_comp_add_left j a (L y),
    changePoint]

/-- A finite scalar monomial is temperate, with repetitions of a
coordinate dictated by its actual integer power. -/
private theorem primary_monomial_growth {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (f : Fin n → A → ℝ) (g : ∀ i, Function.HasTemperateGrowth (f i)) (multi : Fin n → ℕ) :
    Function.HasTemperateGrowth (fun t ↦ ∏ i, (f i t)^(multi i)) := by
  classical
  have finite (s : Finset (Fin n)) : Function.HasTemperateGrowth (fun t ↦ ∏ i ∈ s,(f i t)^(multi i)) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using (Function.HasTemperateGrowth.const (E := A) (1:ℝ))
    | insert j s out ih => simpa only [Finset.prod_insert out] using! ((g j).pow (multi j)).mul ih
  exact finite Finset.univ

/-- Remove the growing cutoff only in the explicit scalar factor when
uncut positions are requested. In both cases the actual vector profile
is the two-branch chirped polynomial times exp(-Q/2). -/
def growingPrimaryProfile («D» : PolynomialMark J n (criticalDim n)) (χ : X → ℝ)
    (coordinates : Fin n → X →L[ℝ] ℝ) (grades : J → ℕ) (powers : J → Fin n → ℕ)
    (cut im : Bool) (ρ : ℝ) (y : X) : Y :=
  GaussianPrimary.envelope y • «D».chartAmplitude χ coordinates grades powers cut im ρ y

theorem growingPrimaryProfile_eq («D» : PolynomialMark J n (criticalDim n)) (χ : X → ℝ)
    (coordinates : Fin n → X →L[ℝ] ℝ) (grades : J → ℕ) (powers : J → Fin n → ℕ)
    (cut im : Bool) (ρ : ℝ) (y : X) :
    growingPrimaryProfile «D» χ coordinates grades powers cut im ρ y =
      Real.exp (-(«D».damping y y/2)) • ((if cut then χ (ρ • y) else 1) • «D».chirped coordinates grades powers im y) := by
  have eq : GaussianPrimary.envelope y*relativeFactor (fun t ↦ «D».damping t t) y = Real.exp (-(«D».damping y y/2)) := by
    rw [GaussianPrimary.envelope,relativeFactor,← Real.exp_add]
    congr 1; ring
  cases cut <;> simp only [growingPrimaryProfile,PolynomialMark.chartAmplitude,Bool.false_eq_true,if_false,if_true,
    one_smul,smul_smul,← mul_assoc,eq]

private theorem profileGrowthApply {«D» G F : Type*} [NormedAddCommGroup «D»] [NormedSpace ℝ «D»]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : «D» → G →L[ℝ] F} {b : «D» → G} (ha : Function.HasTemperateGrowth a)
    (hb : Function.HasTemperateGrowth b) : Function.HasTemperateGrowth (fun t ↦ a t (b t)) :=
  (ContinuousLinearMap.apply ℝ F).flip.bilinear_hasTemperateGrowth ha hb

/-- The scalar Gaussian estimate applies to each original output
coordinate of either position. Localizing the *material* coefficient
map makes it temperate without restricting any spatial offset. -/
theorem growingPrimary_coordinate_moment (G : P → PolynomialMark J n (criticalDim n)) (regular : PolynomialMarkSmooth G)
    (χ : X → ℝ) (compactχ : HasCompactSupport χ) (smoothχ : ContDiff ℝ ∞ χ)
    (coordinate : Fin n → X →L[ℝ] ℝ) (grade : J → ℕ) (multi : J → Fin n → ℕ)
    (K : Set P) (compactK : IsCompact K) («λ» : ℝ) («hλ» : 0 < «λ»)
    (floor : ∀ p ∈ K, ∀ y, «λ»*‖y‖^2 ≤ (G p).damping y y) (N moment : ℕ)
    (cut im : Bool) (c : Fin (criticalDim n)) :
    ∃ C > 0, ∀ ρ ∈ Icc (0:ℝ) 1, ∀ p ∈ K, ∀ y, ∀ j ≤ N,
      ‖y‖^moment*‖iteratedFDeriv ℝ j (fun z ↦ growingPrimaryProfile (G p) χ coordinate grade multi cut im ρ z c) y‖ ≤
        C*Real.exp (-(«λ»/4)*‖y‖^2) := by
  classical
  let T := (ℝ × P) × X
  obtain ⟨r,hr⟩ := compactK.exists_bound_of_continuousOn (f := id) continuous_id.continuousOn
  let η : ContDiffBump (0:P) := ⟨|r|+1,|r|+2,by positivity,by linarith⟩
  have unit (p : P) (hp : p ∈ K) : η p = 1 := by
    apply (η.eventuallyEq_one_of_mem_ball _).eq_of_nhds
    rw [Metric.mem_ball,dist_zero_right]
    change ‖p‖ < |r|+1
    have upper : ‖p‖ ≤ r := hr p hp
    linarith only [upper,le_abs_self r]
  let mark := fun p ↦ (G p).localize (η p)
  have unchanged (p : P) (hp : p ∈ K) : mark p = G p := by simp only [mark,unit p hp,PolynomialMark.localize_one]
  let mat := fun t : T ↦ t.1.2
  let y := fun t : T ↦ t.2
  let ρ := fun t : T ↦ t.1.1
  have mG : Function.HasTemperateGrowth mat :=
    ((ContinuousLinearMap.snd ℝ ℝ P).comp (ContinuousLinearMap.fst ℝ (ℝ × P) X)).hasTemperateGrowth
  have yG : Function.HasTemperateGrowth y := (ContinuousLinearMap.snd ℝ (ℝ × P) X).hasTemperateGrowth
  have ρG : Function.HasTemperateGrowth ρ :=
    ((ContinuousLinearMap.fst ℝ ℝ P).comp (ContinuousLinearMap.fst ℝ (ℝ × P) X)).hasTemperateGrowth
  have lift {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : P → W) (sm : ContDiff ℝ ∞ f) :
      Function.HasTemperateGrowth (fun t : T ↦ η (mat t) • f (mat t)) :=
    (η.hasCompactSupport.smul_right.hasTemperateGrowth (η.contDiff.smul sm)).comp mG
  have form (f : P → Form) (sm : ContDiff ℝ ∞ f) :
      Function.HasTemperateGrowth (fun t : T ↦ (η (mat t) • f (mat t)) (y t) (y t)) :=
    profileGrowthApply (profileGrowthApply (lift f sm) yG) yG
  let Q := fun t : T ↦ (mark (mat t)).damping (y t) (y t)/2
  let H := fun t : T ↦ (mark (mat t)).chirp (y t) (y t)/2
  have qG : Function.HasTemperateGrowth Q := by
    simp only [Q, div_eq_mul_inv]
    exact (form (fun p ↦ (G p).damping) regular.damping).mul (Function.HasTemperateGrowth.const ((2:ℝ)⁻¹))
  have hG : Function.HasTemperateGrowth H := by
    simp only [H, div_eq_mul_inv]
    exact (form (fun p ↦ (G p).chirp) regular.chirp).mul (Function.HasTemperateGrowth.const ((2:ℝ)⁻¹))
  have mo (j : J) : Function.HasTemperateGrowth (fun t : T ↦ ∏ i,(coordinate i (y t))^(multi j i)) :=
    primary_monomial_growth _ (fun i ↦ (coordinate i).hasTemperateGrowth.comp yG) (multi j)
  let width := fun t : T ↦ (mark (mat t)).width
  have wG : Function.HasTemperateGrowth width := by
    simpa only [width,mark,PolynomialMark.localize,smul_eq_mul] using lift (fun p ↦ (G p).width) regular.width
  have pol (f : J → T → Y) (fg : ∀ j, Function.HasTemperateGrowth (f j)) :
      Function.HasTemperateGrowth (fun t : T ↦ ∑ j,(width t^(grade j)*∏ i,(coordinate i (y t))^(multi j i)) • f j t) :=
    Function.HasTemperateGrowth.sum (fun j _ ↦ ((wG.pow _).mul (mo j)).smul (fg j))
  let re := fun t : T ↦ (mark (mat t)).polynomial coordinate grade multi (mark (mat t)).realCoeff (y t)
  let ii := fun t : T ↦ (mark (mat t)).polynomial coordinate grade multi (mark (mat t)).imagCoeff (y t)
  have rG : Function.HasTemperateGrowth re := pol _ (fun j ↦ lift _ (regular.realCoeff j))
  have iG : Function.HasTemperateGrowth ii := pol _ (fun j ↦ lift _ (regular.imagCoeff j))
  let rot := fun t : T ↦ (mark (mat t)).chirped coordinate grade multi im (y t)
  have rotG : Function.HasTemperateGrowth rot := by
    have co := Real.hasTemperateGrowth_cos.comp hG
    have si := Real.hasTemperateGrowth_sin.comp hG
    cases im
    · exact (co.smul rG).sub (si.smul iG)
    · exact (si.smul rG).add (co.smul iG)
  let filter := fun t : T ↦ if cut then χ (ρ t • y t) else 1
  have fG : Function.HasTemperateGrowth filter := by
    cases cut
    · exact Function.HasTemperateGrowth.const 1
    · exact (compactχ.hasTemperateGrowth smoothχ).comp (ρG.smul yG)
  let A := fun t : T ↦ filter t * rot t c
  have aG : Function.HasTemperateGrowth A := fG.mul ((EuclideanSpace.proj c : Y →L[ℝ] ℝ).hasTemperateGrowth.comp rotG)
  have floor' (v : ℝ × P) (hv : v ∈ Icc (0:ℝ) 1 ×ˢ K) (u : X) : («λ»/2)*‖u‖^2 ≤ Q (v,u) := by
    change («λ»/2)*‖u‖^2 ≤ (mark v.2).damping u u/2
    rw [unchanged _ hv.2]
    linarith only [floor _ hv.2 u]
  obtain ⟨C,hC,paid⟩ := gaussian_mixed_moment A Q aG qG (Icc (0:ℝ) 1 ×ˢ K) (isCompact_Icc.prod compactK)
    (half_pos «hλ») floor' N moment
  refine ⟨C,hC,?_⟩
  intro u hu p hp z j hj
  let f := fun t : T ↦ A t*Real.exp (-(Q t))
  have ident : (fun v ↦ growingPrimaryProfile (G p) χ coordinate grade multi cut im u v c) =
      fun v ↦ f ((u,p),v) := by
    funext v
    rw [growingPrimaryProfile_eq]
    change Real.exp (-((G p).damping v v/2))*((if cut then χ (u • v) else 1)*((G p).chirped coordinate grade multi im v c)) =
      ((if cut then χ (u • v) else 1)*((mark p).chirped coordinate grade multi im v c))*Real.exp (-((mark p).damping v v/2))
    rw [unchanged p hp,mul_comm]
  rw [ident]
  apply (mul_le_mul_of_nonneg_left (primary_section_norm_le f (aG.1.mul qG.1.neg.exp) (u,p) z j)
    (pow_nonneg (norm_nonneg _) _)).trans
  simpa only [show «λ»/2/2 = «λ»/4 by ring] using paid (u,p) ⟨hu,hp⟩ z j hj

/-- The signed branch is globally smooth as an offset function. -/
theorem growingPrimaryProfile_smooth («D» : PolynomialMark J n (criticalDim n)) (χ : X → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (coordinate : Fin n → X →L[ℝ] ℝ) (grade : J → ℕ) (multi : J → Fin n → ℕ)
    (cut im : Bool) (ρ : ℝ) : ContDiff ℝ ∞ (growingPrimaryProfile «D» χ coordinate grade multi cut im ρ) := by
  have poly (a : J → Y) : ContDiff ℝ ∞ («D».polynomial coordinate grade multi a) := by unfold PolynomialMark.polynomial; fun_prop
  have phase : ContDiff ℝ ∞ (fun y : X ↦ «D».chirp y y/2) := by fun_prop
  have rot : ContDiff ℝ ∞ («D».chirped coordinate grade multi im) := by
    cases im
    · exact (phase.cos.smul (poly _)).sub (phase.sin.smul (poly _))
    · exact (phase.sin.smul (poly _)).add (phase.cos.smul (poly _))
  have c : ContDiff ℝ ∞ (fun y : X ↦ if cut then χ (ρ • y) else 1) := by
    cases cut <;> first | exact contDiff_const | exact hχ.comp (contDiff_id.const_smul ρ)
  have q : ContDiff ℝ ∞ (fun y : X ↦ Real.exp (-(«D».damping y y/2))) := by fun_prop
  rw [show growingPrimaryProfile «D» χ coordinate grade multi cut im ρ = _ from
    funext (growingPrimaryProfile_eq «D» χ coordinate grade multi cut im ρ)]
  exact q.smul (c.smul rot)

/-- A finite Euclidean vector is reconstructed before taking the norm.
Both the argument norm powers and the exponential remain on the same
side of the estimate for every spatial derivative order. -/
private theorem primary_vector_jet_from_coordinates (f : X → Y) (smooth : ContDiff ℝ ∞ f)
    (j : ℕ) (y : X) (v b : ℝ) (hv : 0 ≤ v) (C : Fin (criticalDim n) → ℝ)
    (bounds : ∀ c, v*‖iteratedFDeriv ℝ j (fun z ↦ f z c) y‖ ≤ C c*b) :
    let axis := fun c : Fin (criticalDim n) ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight
      ((EuclideanSpace.basisFun (Fin (criticalDim n)) ℝ) c)
    v*‖iteratedFDeriv ℝ j f y‖ ≤ (∑ c,‖axis c‖*C c)*b := by
  classical
  intro axis
  let part := fun c : Fin (criticalDim n) ↦ fun z : X ↦ axis c (f z c)
  have eq : f = fun z ↦ ∑ c,part c z := by
    funext z
    exact ((EuclideanSpace.basisFun (Fin (criticalDim n)) ℝ).sum_repr (f z)).symm
  have reg (c : Fin (criticalDim n)) : ContDiffAt ℝ j (fun z ↦ f z c) y :=
    (((EuclideanSpace.proj c : Y →L[ℝ] ℝ).contDiff.comp smooth).contDiffAt).of_le (by simp)
  have components (c : Fin (criticalDim n)) (_ : c ∈ (Finset.univ : Finset (Fin (criticalDim n)))) :
      ContDiffAt ℝ j (part c) y := (axis c).contDiff.contDiffAt.comp y (reg c)
  calc
    v*‖iteratedFDeriv ℝ j f y‖ = v*‖∑ c,iteratedFDeriv ℝ j (part c) y‖ := by
      conv_lhs => rw [eq,iteratedFDeriv_fun_sum_apply components]
    _ ≤ v*(∑ c,‖iteratedFDeriv ℝ j (part c) y‖) := mul_le_mul_of_nonneg_left (norm_sum_le _ _) hv
    _ ≤ _ := by
      rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_le_sum
      intro c _
      change v*‖iteratedFDeriv ℝ j (axis c ∘ (fun z ↦ f z c)) y‖ ≤ _
      rw [(axis c).iteratedFDeriv_comp_left (reg c) le_rfl]
      calc
        _ ≤ v*(‖axis c‖*‖iteratedFDeriv ℝ j (fun z ↦ f z c) y‖) :=
          mul_le_mul_of_nonneg_left ((axis c).norm_compContinuousMultilinearMap_le _) hv
        _ = ‖axis c‖*(v*‖iteratedFDeriv ℝ j (fun z ↦ f z c) y‖) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left (bounds c) (norm_nonneg _)).trans_eq (by ring)

/-- A common Schwartz seminorm price for the uncut and cut positions
and for both quadratures. Compactness is only in the original material
parameter. The offset ranges over the whole Euclidean space. -/
theorem growingPrimary_position_moments (G : P → PolynomialMark J n (criticalDim n)) (sm : PolynomialMarkSmooth G)
    (χ : X → ℝ) (hc : HasCompactSupport χ) (hs : ContDiff ℝ ∞ χ)
    (coordinate : Fin n → X →L[ℝ] ℝ) (grade : J → ℕ) (multi : J → Fin n → ℕ)
    (K : Set P) (hk : IsCompact K) («λ» : ℝ) («hλ» : 0 < «λ»)
    (floor : ∀ p ∈ K, ∀ y, «λ»*‖y‖^2 ≤ (G p).damping y y) (N moment : ℕ) :
    ∃ C > 0, ∀ cut im ρ, ρ ∈ Icc (0:ℝ) 1 → ∀ p ∈ K, ∀ y, ∀ j ≤ N,
      ‖y‖^moment*‖iteratedFDeriv ℝ j (growingPrimaryProfile (G p) χ coordinate grade multi cut im ρ) y‖ ≤
        C*Real.exp (-(«λ»/4)*‖y‖^2) := by
  classical
  choose C hC bound using (fun cut im c ↦ growingPrimary_coordinate_moment G sm χ hc hs coordinate grade multi K hk
    «λ» «hλ» floor N moment cut im c)
  let axis := fun c : Fin (criticalDim n) ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight
    ((EuclideanSpace.basisFun (Fin (criticalDim n)) ℝ) c)
  let price := fun a : Bool × Bool ↦ ∑ c, ‖axis c‖*C a.1 a.2 c
  have p0 (a) : 0 ≤ price a := Finset.sum_nonneg fun c _ ↦ mul_nonneg (norm_nonneg _) (hC _ _ c).le
  refine ⟨1+∑ a,price a,add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun a _ ↦ p0 a),?_⟩
  intro cut im ρ hρ p hp y j hj
  have result := primary_vector_jet_from_coordinates (growingPrimaryProfile (G p) χ coordinate grade multi cut im ρ)
    (growingPrimaryProfile_smooth _ _ hs _ _ _ _ _ _) j y (‖y‖^moment) (Real.exp (-(«λ»/4)*‖y‖^2))
    (pow_nonneg (norm_nonneg _) _) (C cut im) (fun c ↦ bound cut im c ρ hρ p hp y j hj)
  apply result.trans
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have single : price (cut,im) ≤ ∑ a, price a := Finset.single_le_sum (fun a _ ↦ p0 a) (Finset.mem_univ _)
  change price (cut,im) ≤ _
  linarith

/-- The genuine two-position cutoff error gains arbitrarily many
powers of ρ: all its derivatives vanish on the plateau. -/
theorem growingPrimary_position_tail (G : P → PolynomialMark J n (criticalDim n)) (sm : PolynomialMarkSmooth G)
    (χ : X → ℝ) (hc : HasCompactSupport χ) (hs : ContDiff ℝ ∞ χ) (plateau : ∀ y, ‖y‖ < 1 → χ y = 1)
    (coordinate : Fin n → X →L[ℝ] ℝ) (grade : J → ℕ) (multi : J → Fin n → ℕ)
    (K : Set P) (hk : IsCompact K) («λ» : ℝ) («hλ» : 0 < «λ»)
    (floor : ∀ p ∈ K, ∀ y, «λ»*‖y‖^2 ≤ (G p).damping y y) (N tail : ℕ) :
    ∃ C > 0, ∀ im ρ, ρ ∈ Icc (0:ℝ) 1 → ∀ p ∈ K, ∀ y, ∀ j ≤ N,
      let A := fun cut ↦ growingPrimaryProfile (G p) χ coordinate grade multi cut im ρ
      ‖iteratedFDeriv ℝ j (A true-A false) y‖ ≤ ρ^tail*(C*Real.exp (-(«λ»/4)*‖y‖^2)) := by
  obtain ⟨C,hC,paid⟩ := growingPrimary_position_moments G sm χ hc hs coordinate grade multi K hk «λ» «hλ» floor N tail
  refine ⟨2*C,by positivity,?_⟩
  intro im ρ hρ p hp y j hj A
  have reg (cut : Bool) : ContDiffAt ℝ j (A cut) y :=
    (growingPrimaryProfile_smooth _ _ hs _ _ _ _ _ _).contDiffAt.of_le (by simp)
  by_cases «near» : ‖ρ • y‖ < 1
  · have openPatch : ∀ᶠ t : X in 𝓝 y, ‖ρ • t‖ < 1 :=
      (show Continuous (fun t : X ↦ ‖ρ • t‖) by fun_prop).continuousAt.eventually_lt continuousAt_const «near»
    have zero : A true-A false =ᶠ[𝓝 y] (fun _ : X ↦ (0:Y)) := by
      filter_upwards [openPatch] with t ht
      change growingPrimaryProfile (G p) χ coordinate grade multi true im ρ t -
        growingPrimaryProfile (G p) χ coordinate grade multi false im ρ t = 0
      simp only [growingPrimaryProfile_eq,if_true,Bool.false_eq_true,if_false,plateau (ρ • t) ht,one_smul,sub_self]
    rw [(zero.iteratedFDeriv ℝ j).eq_of_nhds,iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero]
    exact mul_nonneg (pow_nonneg hρ.1 _) (mul_nonneg (by positivity) (Real.exp_pos _).le)
  · have large : 1 ≤ ρ*‖y‖ := by simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hρ.1] using le_of_not_gt «near»
    have one := one_le_pow₀ large (n := tail)
    rw [mul_pow] at one
    have both := add_le_add (paid true im ρ hρ p hp y j hj) (paid false im ρ hρ p hp y j hj)
    let d := Real.exp (-(«λ»/4)*‖y‖^2)
    have estimate : ‖y‖^tail*‖iteratedFDeriv ℝ j (A true-A false) y‖ ≤ (2*C)*d := by
      rw [iteratedFDeriv_sub_apply (reg true) (reg false)]
      apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (pow_nonneg (norm_nonneg y) _)).trans
      rw [mul_add]
      exact both.trans_eq (by dsimp [d]; ring)
    calc
      _ ≤ (ρ^tail*‖y‖^tail)*‖iteratedFDeriv ℝ j (A true-A false) y‖ :=
        le_mul_of_one_le_left (norm_nonneg _) one
      _ = ρ^tail*(‖y‖^tail*‖iteratedFDeriv ℝ j (A true-A false) y‖) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left estimate (pow_nonneg hρ.1 _)

/-- Dilating the fixed cutoff grows its support while retaining
compactness at each positive ρ. This set is exactly the cutoff used by
the physical grid count. -/
theorem growingPrimary_cutoff_compact {χ : X → ℝ} (hc : HasCompactSupport χ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasCompactSupport (fun y : X ↦ χ (ρ • y)) := by
  let K := (fun y : X ↦ ρ⁻¹ • y) '' tsupport χ
  have compact : IsCompact K := hc.image (show Continuous (fun y : X ↦ ρ⁻¹ • y) by fun_prop)
  apply compact.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ compact.isClosed
  intro y hy
  exact ⟨ρ • y,subset_tsupport χ hy,by simp [smul_smul,hρ.ne']⟩

/-- Select the cutoff price on its original compact support. Every
h-dependent dilation uses the same constant, everywhere in space. -/
theorem growingPrimary_cutoff_price (χ : X → ℝ) (hc : HasCompactSupport χ) (hs : ContDiff ℝ ∞ χ) (N : ℕ) :
    ∃ C : ℝ≥0, ∀ ρ ∈ Icc (0:ℝ) 1, ∀ Z : Set X, ForcingJet N oneWidth univ Z (fun y ↦ χ (ρ • y)) C := by
  obtain ⟨C,buy⟩ := exists_primary_section_jet_price (fun t : ℝ × X ↦ χ t.2) (hs.comp contDiff_snd)
    ({0}:Set ℝ) isCompact_singleton (tsupport χ) hc N
  have src := buy 0 (by simp) (tsupport χ) Subset.rfl
  have atAll (i : ℕ) (hi : i ≤ N) (y : X) : ‖iteratedFDeriv ℝ i χ y‖ ≤ C := by
    by_cases hin : y ∈ tsupport χ
    · simpa only [one_pow,one_mul] using src.budget.2.2 i hi y hin
    · have zero : χ =ᶠ[𝓝 y] (fun _ : X ↦ (0:ℝ)) := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hin] with z hz
        exact image_eq_zero_of_notMem_tsupport hz
      rw [(zero.iteratedFDeriv ℝ i).eq_of_nhds,iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero]
      exact C.2
  refine ⟨C,?_⟩
  intro ρ hρ Z
  have reg : ContDiff ℝ ∞ (fun y : X ↦ χ (ρ • y)) := hs.comp (contDiff_id.const_smul ρ)
  refine ⟨reg.contDiffOn,reg.contDiffOn.of_le (by simp),C.2,?_⟩
  intro i hi y _
  change (1:ℝ)^i*‖iteratedFDeriv ℝ i (fun z ↦ χ (ρ • z)) y‖ ≤ C
  rw [one_pow,one_mul,iteratedFDeriv_comp_const_smul ρ (hs.of_le (by simp) : ContDiff ℝ i χ),
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hρ.1 _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hρ.1 hρ.2)).trans (atAll i hi _)

/-- One early pair of constants for cutoff and two projected profiles.
The second part holds on every subset and for the signed cutoff as
well as the uncut normalized positions. -/
theorem growingPrimary_profile_prices (G : P → PolynomialMark J n (criticalDim n)) (sm : PolynomialMarkSmooth G)
    (χ : X → ℝ) (hc : HasCompactSupport χ) (hs : ContDiff ℝ ∞ χ)
    (coordinate : Fin n → X →L[ℝ] ℝ) (grade : J → ℕ) (multi : J → Fin n → ℕ)
    (K : Set P) (hk : IsCompact K) («λ» : ℝ) («hλ» : 0 < «λ»)
    (floor : ∀ p ∈ K, ∀ y, «λ»*‖y‖^2 ≤ (G p).damping y y) (N : ℕ) :
    ∃ cutPrice profilePrice : ℝ≥0, ∀ ρ ∈ Icc (0:ℝ) 1, ∀ p ∈ K, ∀ Z : Set X,
      ForcingJet N oneWidth univ Z (fun y ↦ χ (ρ • y)) cutPrice ∧
      ∀ cut im, ForcingJet N oneWidth univ Z (growingPrimaryProfile (G p) χ coordinate grade multi cut im ρ) profilePrice := by
  obtain ⟨c,cutoff⟩ := growingPrimary_cutoff_price χ hc hs N
  obtain ⟨C,hC,all⟩ := growingPrimary_position_moments G sm χ hc hs coordinate grade multi K hk «λ» «hλ» floor N 0
  refine ⟨c,⟨C,hC.le⟩,?_⟩
  intro ρ hρ p hp Z
  refine ⟨cutoff ρ hρ Z,?_⟩
  intro cut im
  have reg := growingPrimaryProfile_smooth (G p) χ hs coordinate grade multi cut im ρ
  refine ⟨reg.contDiffOn,reg.contDiffOn.of_le (by simp),hC.le,?_⟩
  intro j hj y _
  have e : Real.exp (-(«λ»/4)*‖y‖^2) ≤ 1 := Real.exp_le_one_iff.mpr (by have := sq_nonneg ‖y‖; nlinarith)
  change (1:ℝ)^j * ‖iteratedFDeriv ℝ j (growingPrimaryProfile (G p) χ coordinate grade multi cut im ρ) y‖ ≤ C
  simpa only [pow_zero,one_pow,one_mul] using (all cut im ρ hρ p hp y j hj).trans
    (mul_le_of_le_one_right hC.le e)

/-- If the original polynomial coefficients carry b^{-grade}, the
parameter of the polynomial becomes d/b. The damping, chirp and
physical position wavelength still use the original material mark. -/
theorem polynomialMark_buffer_reading («D» : PolynomialMark J n (criticalDim n)) (b : Pos)
    (coordinate : Fin n → X →L[ℝ] ℝ) (grade : J → ℕ) (multi : J → Fin n → ℕ) (im : Bool) (y : X) :
    let normalized := {«D» with width := «D».width/(b:ℝ)}
    let physical := { «D» with
      realCoeff := fun j ↦ (b:ℝ)⁻¹^(grade j) • «D».realCoeff j
      imagCoeff := fun j ↦ (b:ℝ)⁻¹^(grade j) • «D».imagCoeff j }
    normalized.chirped coordinate grade multi im y = physical.chirped coordinate grade multi im y := by
  intro normalized physical
  have poly (f : J → Y) : normalized.polynomial coordinate grade multi f y =
      physical.polynomial coordinate grade multi (fun j ↦ (b:ℝ)⁻¹^(grade j) • f j) y := by
    apply Finset.sum_congr rfl
    intro j _
    change ((«D».width/(b:ℝ))^(grade j)*_) • f j = («D».width^(grade j)*_) • ((b:ℝ)⁻¹^(grade j) • f j)
    rw [smul_smul,div_eq_mul_inv,mul_pow]
    congr 1; ring
  have re : normalized.polynomial coordinate grade multi normalized.realCoeff y =
      physical.polynomial coordinate grade multi physical.realCoeff y := poly «D».realCoeff
  have ii : normalized.polynomial coordinate grade multi normalized.imagCoeff y =
      physical.polynomial coordinate grade multi physical.imagCoeff y := poly «D».imagCoeff
  cases im <;> simp only [PolynomialMark.chirped,Bool.false_eq_true,if_false,if_true,re,ii] <;> rfl

section Placed
variable {M «ι» : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    [T2Space M] [Fintype «ι»]
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M

private theorem smoothRelativeDamping {Q : X → ℝ} (hQ : ContDiff ℝ ∞ Q) :
    ContDiff ℝ ∞ (relativeFactor Q) := by
  unfold relativeFactor
  have hsq : ContDiff ℝ ∞ (fun y : X => ‖y‖ ^ 2) := by
    have heq : (fun y : X => ‖y‖ ^ 2) = fun y : X => inner ℝ y y :=
      funext fun y => (real_inner_self_eq_norm_sq y).symm
    rw [heq]
    exact (contDiff_id (E := X)).inner ℝ contDiff_id
  exact (contDiff_const.mul (hsq.sub hQ)).exp

/-- The true chart amplitude without the cutoff. The isotropic
Gaussian is accounted for just once, in positionAmplitude. -/
private theorem growingPrimary_uncut_smooth («D» : PolynomialMark J n (criticalDim n)) (χ : X → ℝ)
    (coordinate : Fin n → X →L[ℝ] ℝ) (grade : J → ℕ) (multi : J → Fin n → ℕ) (im : Bool) (ρ : ℝ) :
    ContDiff ℝ ∞ («D».chartAmplitude χ coordinate grade multi false im ρ) := by
  have poly (f : J → Y) : ContDiff ℝ ∞ («D».polynomial coordinate grade multi f) := by
    unfold PolynomialMark.polynomial; fun_prop
  have angle : ContDiff ℝ ∞ (fun y : X ↦ «D».chirp y y/2) := by fun_prop
  have rot : ContDiff ℝ ∞ («D».chirped coordinate grade multi im) := by
    cases im
    · exact (angle.cos.smul (poly _)).sub (angle.sin.smul (poly _))
    · exact (angle.sin.smul (poly _)).add (angle.cos.smul (poly _))
  have damping : ContDiff ℝ ∞ (relativeFactor (fun t : X ↦ «D».damping t t)) :=
    smoothRelativeDamping («D».damping.contDiff.clm_apply contDiff_id)
  exact damping.smul rot

/-- Install the actual chart amplitude of C's polynomial mark, after
the growing cutoff has been applied. The physical radius d is separate
from its normalized polynomial width (which can be d/b). -/
def growingPrimary_material («D» : PolynomialMark J n (criticalDim n)) (χ : X → ℝ) (hc : HasCompactSupport χ)
    (hs : ContDiff ℝ ∞ χ) (coordinate : Fin n → X →L[ℝ] ℝ) (grade : J → ℕ) (multi : J → Fin n → ℕ)
    (site : Site) (s : «ι») (center : X) (d ρ : Pos)
    (target : primaryCutoffBody (fun y ↦ χ ((ρ:ℝ) • y)) center d ⊆ (site.chart s).target)
    (window : (site.chart s).symm '' primaryCutoffBody (fun y ↦ χ ((ρ:ℝ) • y)) center d ⊆ site.window s) :
    FixedGaussianMaterial site where
  source := s
  center := center
  width := d
  frequency := «D».frequency
  cutoff := fun y ↦ χ ((ρ:ℝ) • y)
  regular := hs.comp (contDiff_id.const_smul _)
  compact := growingPrimary_cutoff_compact hc ρ.property
  cosine := «D».chartAmplitude χ coordinate grade multi false false ρ
  sine := «D».chartAmplitude χ coordinate grade multi false true ρ
  cosine_regular := growingPrimary_uncut_smooth «D» χ coordinate grade multi false ρ
  sine_regular := growingPrimary_uncut_smooth «D» χ coordinate grade multi true ρ
  target := target
  window := window

/-- The two native positions still have the exact original growing
chart amplitudes. This is an identity of the actual positions, before
any derivative or Gram calculation. -/
theorem growingPrimary_material_fields («D» : PolynomialMark J n (criticalDim n)) (χ : X → ℝ)
    (hc : HasCompactSupport χ) (hs : ContDiff ℝ ∞ χ) (coordinate : Fin n → X →L[ℝ] ℝ)
    (grade : J → ℕ) (multi : J → Fin n → ℕ) (site : Site) (s : «ι») (center : X) (d ρ : Pos)
    (target : primaryCutoffBody (fun y ↦ χ ((ρ:ℝ) • y)) center d ⊆ (site.chart s).target)
    (window : (site.chart s).symm '' primaryCutoffBody (fun y ↦ χ ((ρ:ℝ) • y)) center d ⊆ site.window s) :
    let B := growingPrimary_material «D» χ hc hs coordinate grade multi site s center d ρ target window
    B.realShape = «D».chartAmplitude χ coordinate grade multi true false ρ ∧
      B.imagShape = «D».chartAmplitude χ coordinate grade multi true true ρ := by
  intro B
  have eq (im : Bool) : (fun y ↦ χ ((ρ:ℝ) • y) • «D».chartAmplitude χ coordinate grade multi false im ρ y) =
      «D».chartAmplitude χ coordinate grade multi true im ρ := by
    funext y
    change χ ((ρ:ℝ) • y) • (_ • _) = _ • (χ ((ρ:ℝ) • y) • _)
    exact smul_comm _ _ _
  exact ⟨eq false,eq true⟩

end Placed

/-- The preselected polynomial coefficient family, with a fixed
positive quadratic floor on the parameter menu. The cutoff has
compact support before dilution. -/
structure GrowingPrimaryMenu (J P : Type*) [Fintype J] [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] (n : ℕ) where
  mark : P → PolynomialMark J n (criticalDim n)
  smoothMark : PolynomialMarkSmooth mark
  cutoff : E n → ℝ
  compactCutoff : HasCompactSupport cutoff
  smoothCutoff : ContDiff ℝ ∞ cutoff
  coordinate : Fin n → E n →L[ℝ] ℝ
  grade : J → ℕ
  powers : J → Fin n → ℕ
  parameters : Set P
  compactParameters : IsCompact parameters
  dampingFloor : ℝ
  positive : 0 < dampingFloor
  coercive : ∀ p ∈ parameters, ∀ y, dampingFloor*‖y‖^2 ≤ (mark p).damping y y

namespace GrowingPrimaryMenu
variable (A : GrowingPrimaryMenu J P n)
private theorem buy (N : ℕ) :
    ∃ c g : ℝ≥0, ∀ ρ ∈ Icc (0:ℝ) 1, ∀ p ∈ A.parameters, ∀ Z : Set X,
      ForcingJet N oneWidth univ Z (fun y ↦ A.cutoff (ρ • y)) c ∧
      ∀ cut im, ForcingJet N oneWidth univ Z
        (growingPrimaryProfile (A.mark p) A.cutoff A.coordinate A.grade A.powers cut im ρ) g :=
  growingPrimary_profile_prices A.mark A.smoothMark A.cutoff A.compactCutoff A.smoothCutoff A.coordinate
    A.grade A.powers A.parameters A.compactParameters A.dampingFloor A.positive A.coercive N

def cutoffPrice (N : ℕ) : ℝ≥0 := (A.buy N).choose
def positionPrice (N : ℕ) : ℝ≥0 := (A.buy N).choose_spec.choose

theorem paid (N : ℕ) {ρ : ℝ} (hρ : ρ ∈ Icc (0:ℝ) 1) {p : P} (hp : p ∈ A.parameters) (Z : Set X) :
    ForcingJet N oneWidth univ Z (fun y ↦ A.cutoff (ρ • y)) (A.cutoffPrice N) ∧
      ∀ cut im, ForcingJet N oneWidth univ Z
        (growingPrimaryProfile (A.mark p) A.cutoff A.coordinate A.grade A.powers cut im ρ) (A.positionPrice N) :=
  (A.buy N).choose_spec.choose_spec ρ hρ p hp Z

/-- The two uncut positions are Schwartz at every reached parameter.
The preceding moment theorem supplies uniform constants on the whole
compact material menu for every prescribed finite list of seminorms. -/
def schwartz (p : P) (hp : p ∈ A.parameters) (ρ : ℝ) (hρ : ρ ∈ Icc (0:ℝ) 1) (cut im : Bool) : 𝓢(X,Y) where
  toFun := growingPrimaryProfile (A.mark p) A.cutoff A.coordinate A.grade A.powers cut im ρ
  smooth' := growingPrimaryProfile_smooth _ _ A.smoothCutoff _ _ _ _ _ _
  decay' moment j := by
    obtain ⟨C,hC,all⟩ := growingPrimary_position_moments A.mark A.smoothMark A.cutoff A.compactCutoff A.smoothCutoff
      A.coordinate A.grade A.powers A.parameters A.compactParameters A.dampingFloor A.positive A.coercive j moment
    refine ⟨C,fun y ↦ (all cut im ρ hρ p hp y j le_rfl).trans ?_⟩
    apply mul_le_of_le_one_right hC.le
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith [A.positive]) (sq_nonneg _))

section Material
variable {M «ι» : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    [T2Space M] [Fintype «ι»]
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M

abbrev material
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (s : «ι») (p : P) (center : E n) (d ρ : {x : ℝ // 0 < x})
    (target : primaryCutoffBody (fun y ↦ A.cutoff ((ρ:ℝ) • y)) center d ⊆ (site.chart s).target)
    (window : (site.chart s).symm '' primaryCutoffBody (fun y ↦ A.cutoff ((ρ:ℝ) • y)) center d ⊆ site.window s) := growingPrimary_material (A.mark p) A.cutoff A.compactCutoff A.smoothCutoff
  A.coordinate A.grade A.powers site s center d ρ target window

/-- Fill each normalized material profile and both unweighted global
position identities, including the moving cutoff boundary. The
uniform positionPrice already includes the differentiated cutoff. -/
def sampled
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (s : «ι») (p : P) (center : E n) (d ρ : {x : ℝ // 0 < x})
    (target : primaryCutoffBody (fun y ↦ A.cutoff ((ρ:ℝ) • y)) center d ⊆ (site.chart s).target)
    (window : (site.chart s).symm '' primaryCutoffBody (fun y ↦ A.cutoff ((ρ:ℝ) • y)) center d ⊆ site.window s)
    (hp : p ∈ A.parameters) (small : (ρ:ℝ) ≤ 1) (N : ℕ) :
    let B : FixedGaussianMaterial site := A.material site s p center d ρ target window
    SampledGaussianMaterial B.chart B.body (B.onManifold B.nativeReal) (B.onManifold B.nativeImag)
      (B.extension.phase ∘ (B.chart.symm : X → M)) ((d:ℝ)^2) N := by
  intro B
  let Z := GaussianPrimary.offset B.center B.width '' B.body
  have ready := A.paid (N+1) (ρ := (ρ:ℝ)) ⟨ρ.property.le,small⟩ hp Z
  have fields := growingPrimary_material_fields (A.mark p) A.cutoff A.compactCutoff A.smoothCutoff A.coordinate A.grade
    A.powers site s center d ρ target window
  refine ⟨center,(A.mark p).frequency,d,rfl,B.realShape,B.imagShape,B.extension.buffer,univ,
    B.extension.openBuffer,isOpen_univ,B.extension.bodyIn,B.extension.domainIn,(fun _ _ ↦ mem_univ _),
    B.extension.agrees,(fun x hx ↦ (B.real_spec.2.2 x (B.extension.domainIn hx)).eq_of_nhds),
    (fun x hx ↦ (B.imag_spec.2.2 x (B.extension.domainIn hx)).eq_of_nhds),A.positionPrice (N+1),?_,?_⟩
  · rw [show B.realShape = _ from fields.1]
    exact ready.2 true false
  · rw [show B.imagShape = _ from fields.2]
    exact ready.2 true true

/-- The very same mark satisfies the primary moment rule's raw
slots, on the selected sample body or any other sampling set. -/
theorem material_profile
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (s : «ι») (p : P) (center : E n) (d ρ : {x : ℝ // 0 < x})
    (target : primaryCutoffBody (fun y ↦ A.cutoff ((ρ:ℝ) • y)) center d ⊆ (site.chart s).target)
    (window : (site.chart s).symm '' primaryCutoffBody (fun y ↦ A.cutoff ((ρ:ℝ) • y)) center d ⊆ site.window s)
    (hp : p ∈ A.parameters) (small : (ρ:ℝ) ≤ 1) (N : ℕ) (Z : Set X) :
    let B : FixedGaussianMaterial site := A.material site s p center d ρ target window
    ForcingJet N oneWidth univ Z B.cutoff (A.cutoffPrice N) ∧
      ForcingJet N oneWidth univ Z (fun y ↦ GaussianPrimary.envelope y • B.cosine y) (A.positionPrice N) ∧
      ForcingJet N oneWidth univ Z (fun y ↦ GaussianPrimary.envelope y • B.sine y) (A.positionPrice N) := by
  intro B
  have raw := A.paid N (ρ := (ρ:ℝ)) ⟨ρ.property.le,small⟩ hp Z
  exact ⟨raw.1,raw.2 false false,raw.2 false true⟩

end Material

section PhysicalRule
variable {M «ι» Θ V : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    [T2Space M] [Fintype «ι»] [MeasurableSpace Θ] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {μ : Measure Θ} {moment : Θ → V} {labels : ℕ}
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M
variable (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (ν : ℝ) (hν : 0 ≤ ν)
local notation "ρₚ" => (⟨site.amplitude^ν,Real.rpow_pos_of_pos site.positive _⟩ : Pos)
local notation "χₚ" => (fun y : X ↦ A.cutoff (site.amplitude^ν • y))
variable (source : Θ → «ι») (center : Θ → E n) (spatial : Θ → {x : ℝ // 0 < x}) (parameter : Θ → P)
    (target : ∀ θ, primaryCutoffBody (fun y ↦ A.cutoff (site.amplitude^ν • y)) (center θ) (spatial θ) ⊆ (site.chart (source θ)).target)
    (window : ∀ θ, (site.chart (source θ)).symm '' primaryCutoffBody (fun y ↦ A.cutoff (site.amplitude^ν • y)) (center θ) (spatial θ) ⊆ site.window (source θ))
variable (R : PositiveMomentRule μ moment labels) (other : (ℕ ⊕ ℕ) → M → ℝ) (wOther : (ℕ ⊕ ℕ) → ℝ)
local notation "Dₚ" => (fun θ ↦ A.material site (source θ) (parameter θ) (center θ) (spatial θ) ρₚ (target θ) (window θ))
local notation "Lₚ" => site.withMaterialPhases (fixedGaussianMaterial_phases site Dₚ R other)
  (fixedGaussianMaterial_waves site Dₚ R wOther)
local notation "waveₚ" => (fun i : Fin labels ↦ ((spatial (R.node i)):ℝ)^2)
local notation "cellsₚ" => fixedLabelCells labels
local notation "Gₚ" => ((FixedGaussianMaterial.family Dₚ).select R.node)
variable {m depth : ℕ} {K fee : ℝ}

include hν in
/-- With ρ=h^ν, the cutoff radius is actually 1/ρ. Its growth changes
the spatial overlap price, whereas the single angular rule's two
full physical position tables use the uniform preselected prices. -/
theorem fixedMomentWindow
    (cost : SampledPrimaryCosts cellsₚ R.indexMass id Gₚ waveₚ Lₚ m depth K fee)
    (order k : ℕ) (grade : k ≤ order)
    (a β η : ℝ) (ha : 0 ≤ a) (hβ : 0 ≤ β) (hη : 0 ≤ η)
    (x : Fin labels → ℝ) (radii : ∀ i, ((spatial (R.node i)):ℝ) = Real.sqrt (site.amplitude^(x i)))
    (kinds : ∀ i, x i = a ∨ x i = a+2*β) (y : ℝ) (kind : y = a ∨ y = a+2*β)
    (membership : ∀ i, parameter (R.node i) ∈ A.parameters)
    (frequency chart : ℝ≥0) (freq : ∀ i, ‖(A.mark (parameter (R.node i))).frequency‖ ≤ frequency)
    (charts : returnedVelocityChartPrice (site.atlas.returnedVelocityTransition site.window site.closed site.inside k) k ≤ chart)
    (b : «ι») (z : X) (hz : z ∈ (Lₚ).obs b) :
    let cover := fixedGaussianMaterial_primaryCover site Dₚ R other wOther cost
    let U := (cost.components cellsₚ R.indexMass id Gₚ waveₚ).selected
    let ell : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
    let C := (2:ℝ≥0)^(order+1)*A.cutoffPrice (order+1)*A.positionPrice (order+1)
    let rate := sampledPrimarySeedRate (ForcingSeedRate.fixed labels) 1 C frequency chart order
    1 ≤ (site.amplitude^ν)⁻¹ ∧ cover.countRate = labels ∧ cover.loss = 0 ∧
      (Lₚ).observedVelocityWindow U b k ell rate (β+η) 0 z := by
  intro cover U ell C rate
  have small : site.amplitude^ν ≤ 1 := Real.rpow_le_one site.positive.le site.small hν
  refine ⟨(one_le_inv₀ (Real.rpow_pos_of_pos site.positive ν)).2 small,?_⟩
  exact fixedGaussianMaterial_primary_window site Dₚ R other wOther cost order k grade a β η ha hβ hη x radii kinds
    y kind (A.cutoffPrice (order+1)) (A.positionPrice (order+1)) frequency chart
    (fun i ↦ A.material_profile site (source (R.node i)) (parameter (R.node i)) (center (R.node i)) (spatial (R.node i))
      ρₚ (target (R.node i)) (window (R.node i)) (membership i) small (order+1) _) freq charts b z hz

end PhysicalRule
section FiniteLaw
variable {M «ι» Θ : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    [T2Space M] [Fintype «ι»] [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M
variable (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (ν : ℝ) (hν : 0 ≤ ν)
local notation "ρₛ" => (⟨site.amplitude^ν,Real.rpow_pos_of_pos site.positive _⟩ : Pos)
local notation "χₛ" => (fun y : X ↦ A.cutoff (site.amplitude^ν • y))
variable (source : Θ → «ι») (center : Θ → E n) (spatial : Θ → {x : ℝ // 0 < x}) (parameter : Θ → P)
  (target : ∀ θ, primaryCutoffBody (fun y ↦ A.cutoff (site.amplitude^ν • y)) (center θ) (spatial θ) ⊆ (site.chart (source θ)).target)
  (window : ∀ θ, (site.chart (source θ)).symm '' primaryCutoffBody (fun y ↦ A.cutoff (site.amplitude^ν • y)) (center θ) (spatial θ) ⊆ site.window (source θ))
local notation "Dₛ" => (fun θ ↦ A.material site (source θ) (parameter θ) (center θ) (spatial θ) ρₛ (target θ) (window θ))
variable {radius : ℝ} (cells : MeanSamplingCells Θ radius) (law : Measure Θ) [IsFiniteMeasure law]
  (pick : Fin cells.count → Θ) (intensity : Θ → ℝ) (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
local notation "Lₛ" => site.withMaterialPhases phase wave
local notation "wₛ" => (fun i : Fin cells.count ↦ ((spatial (pick i)):ℝ)^2)
local notation "Gₛ" => FixedGaussianMaterial.family Dₛ
local notation "Wₛ" => (Gₛ).reweight intensity
variable {m depth : ℕ} {K fee : ℝ}

include hν in
/-- All spatial centers may share one finite, unnormalized atomic
measure. Each real and imaginary position carries the same atom mass
and the same original material intensity. The supplied geometric
cover can carry the actual grid/angle multiplicity. -/
theorem window_of_cover
    (cost : SampledPrimaryCosts cells law pick Wₛ wₛ Lₛ m depth K fee)
    (cover : MixedPrimaryCover Lₛ (cost.components cells law pick Wₛ wₛ).selected)
    (src : ∀ i, cover.source i = source (pick i))
    (body : ∀ i, cover.body i = (Dₛ (pick i)).body)
    (letters : ∀ i, phase (.inl i.val) = (Dₛ (pick i)).extension.phase)
    (waves : ∀ i, wave (.inl i.val) = wₛ i)
    (order k : ℕ) (grade : k ≤ order)
    (a β η : ℝ) (ha : 0 ≤ a) (hβ : 0 ≤ β) (hη : 0 ≤ η)
    (x : Fin cells.count → ℝ) (radii : ∀ i, ((spatial (pick i)):ℝ) = Real.sqrt (site.amplitude^(x i)))
    (kinds : ∀ i, x i = a ∨ x i = a+2*β) (y : ℝ) (kind : y = a ∨ y = a+2*β)
    (membership : ∀ i, parameter (pick i) ∈ A.parameters)
    (count : ForcingSeedRate) (atom freq chart : ℝ≥0)
    (countBound : cover.countRate ≤ count.coefficient) (loss : (cover.loss:ℝ) ≤ (count.loss:ℝ)*(β+η))
    (mass : ∀ i, cells.weight law i * intensity (pick i) ≤ (atom:ℝ)^2)
    (frequency : ∀ i, ‖(A.mark (parameter (pick i))).frequency‖ ≤ freq)
    (charts : returnedVelocityChartPrice (site.atlas.returnedVelocityTransition site.window site.closed site.inside k) k ≤ chart)
    (b : «ι») (z : X) (hz : z ∈ (Lₛ).obs b) :
    let U := (cost.components cells law pick Wₛ wₛ).selected
    let v : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
    let rate := sampledPrimarySeedRate count atom (A.positionPrice (order+1)) freq chart order
    (Lₛ).observedVelocityWindow U b k v rate (β+η) 0 z := by
  intro U v rate
  have small : site.amplitude^ν ≤ 1 := Real.rpow_le_one site.positive.le site.small hν
  have produce (i : Fin cells.count) :
      ∃ raw : SampledGaussianMaterial ((Lₛ).chart (cover.source i)) (cover.body i)
          ((Gₛ).realPosition (pick i)) ((Gₛ).imagPosition (pick i)) ((Lₛ).phase (cover.source i) (.inl i.val)) (wave (.inl i.val)) order,
        raw.spatial = spatial (pick i) ∧ raw.profile = A.positionPrice (order+1) ∧
          raw.frequency = (A.mark (parameter (pick i))).frequency := by
    rw [src i,body i,waves i]
    change ∃ raw : SampledGaussianMaterial (site.chart (source (pick i))) (Dₛ (pick i)).body
        ((Gₛ).realPosition (pick i)) ((Gₛ).imagPosition (pick i))
        (phase (.inl i.val) ∘ ((site.chart (source (pick i))).symm : X → M)) (wₛ i) order,
      raw.spatial = spatial (pick i) ∧ raw.profile = A.positionPrice (order+1) ∧
        raw.frequency = (A.mark (parameter (pick i))).frequency
    rw [letters i]
    refine ⟨A.sampled site (source (pick i)) (parameter (pick i)) (center (pick i)) (spatial (pick i))
      ρₛ (target (pick i)) (window (pick i)) (membership i) small order,rfl,rfl,rfl⟩
  choose raw widths capped directions using produce
  have coeff (i : Fin cells.count) : Real.sqrt (cells.weight law i)*Real.sqrt (intensity (pick i)) ≤ atom := by
    rw [← Real.sqrt_mul (cells.weight_nonneg law i)]
    exact (Real.sqrt_le_sqrt (mass i)).trans_eq (Real.sqrt_sq atom.2)
  exact sampledPrimary_observed_velocity_window cells law pick Gₛ intensity wₛ site phase wave cost cover order k grade raw
    (fun i ↦ by rw [src i,body i]; exact window (pick i)) a β η ha hβ hη x
    (fun i ↦ by rw [widths i]; exact radii i) kinds y kind count atom (A.positionPrice (order+1)) freq chart
    countBound loss coeff (fun i ↦ (capped i).le) (fun i ↦ by rw [directions i]; exact frequency i) charts b z hz

end FiniteLaw
end GrowingPrimaryMenu


/-- Every point of the growing body lies within the purchased outer
window. The radius price is paid in physical rather than offset coordinates. -/
theorem growingPrimary_body_in_ball (χ : X → ℝ) {R ρ r w : ℝ} (hρ : 0 < ρ)
    (bounded : ∀ y ∈ tsupport χ, ‖y‖ ≤ R) (c p : X) (d : Pos)
    (nearCenter : dist c p ≤ r) (fits : (d:ℝ)*R ≤ ρ*(w-r)) :
    primaryCutoffBody (fun y ↦ χ (ρ • y)) c d ⊆ Metric.closedBall p w := by
  have sub : tsupport (fun y : X ↦ χ (ρ • y)) ⊆ (fun y : X ↦ ρ • y) ⁻¹' tsupport χ := by
    have hc : Continuous (fun y : X ↦ ρ • y) := continuous_id.const_smul ρ
    refine closure_minimal ?_ ((isClosed_tsupport χ).preimage hc)
    intro y hy
    change ρ • y ∈ tsupport χ
    apply subset_tsupport
    exact hy
  intro z hz
  have small := bounded (ρ • GaussianPrimary.offset c d z)
    (sub ((primaryCutoffBody_offset _ c d z).mp hz))
  have coord : (d:ℝ) • (ρ • GaussianPrimary.offset c d z) = ρ • (z-c) := by
    rw [smul_comm (d:ℝ) ρ]
    apply congrArg (fun z : X ↦ ρ • z)
    rw [GaussianPrimary.offset,smul_smul,mul_inv_cancel₀ d.property.ne',one_smul]
  have radius : dist z c ≤ w-r := by
    apply le_of_mul_le_mul_left _ hρ
    calc
      ρ * dist z c = ‖ρ • (z-c)‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hρ,dist_eq_norm]
      _ = (d:ℝ) * ‖ρ • GaussianPrimary.offset c d z‖ := by
        rw [← coord,norm_smul,Real.norm_eq_abs,abs_of_pos d.property]
      _ ≤ (d:ℝ)*R := mul_le_mul_of_nonneg_left small d.property.le
      _ ≤ ρ*(w-r) := fits
  exact Metric.mem_closedBall.mpr ((dist_triangle z c p).trans
    ((add_le_add radius nearCenter).trans_eq (sub_add_cancel _ _)))

section OuterPlatform
variable {M «ι» : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [Fintype «ι»]
  {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M}

private theorem sameMaterialOfComponents (a b : FixedGaussianMaterial site)
    (src : a.source = b.source) (center : a.center = b.center)
    (width : a.width = b.width) (freq : a.frequency = b.frequency)
    (cut : a.cutoff = b.cutoff) (re : a.cosine = b.cosine) (im : a.sine = b.sine) :
    a = b := by
  cases a
  cases b
  dsimp only at src center width freq cut re im
  subst_vars
  rfl

/-- A genuine outer plateau preserves the complete data, including the
cutoff, its support, and the two fields used by the projection. -/
theorem FixedGaussianMaterial.masked_eq_of_plateau (B : FixedGaussianMaterial site)
    (θ : X → ℝ) (reg : ContDiff ℝ ∞ θ) (one : ∀ z ∈ B.body, θ z = 1) :
    B.masked θ reg = B := by
  refine sameMaterialOfComponents _ _ rfl rfl rfl rfl ?_ rfl rfl
  funext y
  change θ (B.center+(B.width:ℝ) • y) * B.cutoff y = B.cutoff y
  by_cases hy : B.cutoff y = 0
  · rw [hy,mul_zero]
  have body : B.center + (B.width:ℝ) • y ∈ B.body := by
    apply (primaryCutoffBody_offset B.cutoff B.center B.width _).mpr
    rw [GaussianPrimary.offset,add_sub_cancel_left,smul_smul,inv_mul_cancel₀ B.width.property.ne',one_smul]
    exact subset_tsupport B.cutoff hy
  rw [one _ body,one_mul]

theorem FixedGaussianMaterial.masked_eq_of_growing_window (B : FixedGaussianMaterial site)
    (θ : X → ℝ) (reg : ContDiff ℝ ∞ θ) (χ : X → ℝ) {R ρ r w : ℝ} (hρ : 0 < ρ)
    (bounded : ∀ y ∈ tsupport χ, ‖y‖ ≤ R) (p : X) (nearCenter : dist B.center p ≤ r)
    (fits : (B.width:ℝ)*R ≤ ρ*(w-r)) (cut : B.cutoff = fun y ↦ χ (ρ • y))
    (one : ∀ z ∈ Metric.closedBall p w, θ z = 1) : B.masked θ reg = B := by
  apply B.masked_eq_of_plateau θ reg
  intro z hz
  have member : z ∈ primaryCutoffBody (fun y ↦ χ (ρ • y)) B.center B.width := by
    rw [← cut]
    exact hz
  exact one _ (growingPrimary_body_in_ball χ hρ bounded B.center p B.width nearCenter fits member)

end OuterPlatform

#print axioms growingPrimary_position_moments
#print axioms growingPrimary_position_tail
#print axioms polynomialMark_buffer_reading
#print axioms GrowingPrimaryMenu.sampled
#print axioms GrowingPrimaryMenu.fixedMomentWindow
#print axioms GrowingPrimaryMenu.window_of_cover

end CriticalEmbedding.Convergence
end
