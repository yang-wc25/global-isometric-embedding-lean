import CriticalEmbedding.Feedback.FreshGridMode
import CriticalEmbedding.Feedback.FreshGridStencil

noncomputable section
open Set Filter MeasureTheory Metric
open scoped BigOperators ContDiff Topology MatrixOrder ComplexOrder
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint CriticalEmbedding.Endpoint.GaussianPrimary
open CriticalEmbedding.NewBatch09 CriticalEmbedding.Installation.NativeAccelerationJets
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {n m : ℕ} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
local notation "X₀" => CriticalEmbedding.E n
local notation "Jₜ" => (((ℝ × Z) × X₀) × X₀)
local notation "Pos₀" => {v : ℝ // 0 < v}



local notation "T₀" => (((ℝ × (X₀ × Z)) × X₀) × X₀)
local notation "w₁" => (⟨1,one_pos⟩ : Pos₀)



open CriticalEmbedding.Endpoint.PrimaryGaussianTransport
local notation "Matrix₀" => Fin n → Fin n → ℂ
local notation "H₀" => Matrix₀ × X₀

private theorem fresh_temperate_prod {I : Type*} (S : Finset I) (f : I → H₀ → ℝ)
    (growth : ∀ i,Function.HasTemperateGrowth (f i)) :
    Function.HasTemperateGrowth (fun q => ∏ i ∈ S, f i q) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (Function.HasTemperateGrowth.const (E:=H₀) (1:ℝ))
  | insert i s off ih =>
    simp only [Finset.prod_insert off]
    exact (growth i).mul ih

theorem fresh_stencil_temperate {p : ℕ} (a : FreshStencilWord n p → ℝ)
    (L : H₀ →L[ℝ] X₀) : Function.HasTemperateGrowth (fun t => freshStencilWeight a (L t)) := by
  simp only [freshStencilWeight,fresh_stencil_eval,freshStencilValue]
  apply Function.HasTemperateGrowth.sum
  intro i _
  exact (fresh_temperate_prod Finset.univ (fun j t => L t (i.2 j))
    (fun j => ((PiLp.proj 2 (fun _ : Fin n => ℝ) (i.2 j)).comp L).hasTemperateGrowth)).mul
      (Function.HasTemperateGrowth.const _)

theorem fresh_quadratic_temperate :
    Function.HasTemperateGrowth (fun t : H₀ => 2*primaryDamping (Matrix.of t.1) t.2) := by
  let col := fun i : Fin n =>
    Complex.ofRealCLM.comp ((PiLp.proj 2 (fun _ : Fin n => ℝ) i).comp
      (ContinuousLinearMap.snd ℝ Matrix₀ X₀))
  let field := fun i l : Fin n => (ContinuousLinearMap.proj l).comp
    ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ Matrix₀ X₀))
  have eq : (fun t : H₀ => 2*primaryDamping (Matrix.of t.1) t.2) =
      (fun t => (∑ i,∑ l,field i l t*col i t*col l t).im) := by
    funext t
    unfold primaryDamping
    rw [primaryHessian_apply]
    change 2*((∑ i,∑ l,field i l t*col i t*col l t).im/2)=_
    ring
  rw [eq]
  exact Complex.imCLM.hasTemperateGrowth.comp (Function.HasTemperateGrowth.sum
    fun i _ => Function.HasTemperateGrowth.sum fun l _ =>
      ((field i l).hasTemperateGrowth.mul (col i).hasTemperateGrowth).mul
        (col l).hasTemperateGrowth)

def freshGridEnvelope {p q : ℕ} (a : FreshStencilWord n p → ℝ)
    (b : FreshStencilWord n q → ℝ) (H : Matrix₀) (Y : X₀) :=
  freshStencilWeight a (-Y) * freshStencilWeight b Y *
    Real.exp (-(2*primaryDamping (Matrix.of H) Y))

/-- High derivatives only in Y. Material and observer variables enter
here through the preselected compact set of Hessians, not through their
derivatives. Both finite stencils are exact polynomial factors. -/
theorem fresh_grid_envelope {p q : ℕ} (a : FreshStencilWord n p → ℝ)
    (b : FreshStencilWord n q → ℝ) (K : Set Matrix₀) (ck : IsCompact K)
    {c : ℝ} (cp : 0 < c)
    (damp : ∀ H ∈ K, ∀ Y, c*‖Y‖^2 ≤ 2*primaryDamping (Matrix.of H) Y)
    (N : ℕ) :
    ∃ C>0,∀ H∈K, ContDiff ℝ ∞ (freshGridEnvelope a b H) ∧
      ∀ i≤N,∀ Y, ‖iteratedFDeriv ℝ i (freshGridEnvelope a b H) Y‖ ≤
        C*Real.exp (-(c/2)*‖Y‖^2) := by
  let A := fun t:H₀ => freshStencilWeight a (-t.2) * freshStencilWeight b t.2
  let Q := fun t:H₀ => 2*primaryDamping (Matrix.of t.1) t.2
  let V := ContinuousLinearMap.snd ℝ Matrix₀ X₀
  have ag : Function.HasTemperateGrowth A :=
    (fresh_stencil_temperate a (-V)).mul (fresh_stencil_temperate b V)
  have qg : Function.HasTemperateGrowth Q := fresh_quadratic_temperate
  obtain ⟨C,hc,all⟩ := gaussian_mixed_moment A Q ag qg K ck cp damp N 0
  let E := fun t => A t*Real.exp (-Q t)
  have smooth : ContDiff ℝ ∞ E := ag.1.mul (Real.contDiff_exp.comp qg.1.neg)
  let inc := ContinuousLinearMap.inr ℝ Matrix₀ X₀
  have small : ‖inc‖ ≤ 1 := by
    apply inc.opNorm_le_bound zero_le_one
    intro Y
    change ‖((0:Matrix₀),Y)‖ ≤ 1*‖Y‖
    simp [Prod.norm_def]
  refine ⟨C,hc,?_⟩
  intro H hH
  have eq : freshGridEnvelope a b H = (fun Y => E ((H,0)+inc Y)) := by
    funext Y
    simp [freshGridEnvelope,E,A,Q,inc]
  rw [eq]
  refine ⟨smooth.comp (contDiff_const.add inc.contDiff),?_⟩
  intro i hi Y
  apply (fresh_slice_jet E inc (H,0) Y smooth.contDiffAt i).trans
  apply (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) small)).trans
  have hit : (H,0)+inc Y = (H,Y) := by simp [inc]
  rw [hit]
  simpa only [pow_zero,one_mul] using all H hH Y i hi


local notation "Jetₘ" => (X₀ [×m]→L[ℝ] ℝ)

/-- Recover a full multilinear derivative from a single, common table of
offset samples, not a separate table for each choice of directions. -/
theorem fresh_grid_recover {p q : ℕ} (a : FreshStencilWord n p → ℝ)
    (T : Finset X₀) (b : X₀ → FreshStencilWord n q → ℝ)
    (exact₀ : ∀ Y : X₀, FreshMoment q T Y 1 (fun v => freshStencilWeight (b v) Y))
    (H : Matrix₀) (W : X₀ → Jetₘ)
    (mode : ∀ t, FreshScalar q (fun Y =>
      Real.exp (2*primaryDamping (Matrix.of H) Y) * W Y t)) :
    (fun Y => freshStencilWeight a (-Y) • W Y) =
      fun Y => ∑ v ∈ T, freshGridEnvelope a (b v) H Y •
        (Real.exp (2*primaryDamping (Matrix.of H) v) • W v) := by
  funext Y
  apply ContinuousMultilinearMap.ext
  intro t
  have h := mode t T Y 1 _ (exact₀ Y)
  rw [one_mul] at h
  have eq := congrArg (fun r => freshStencilWeight a (-Y) *
    (Real.exp (-(2*primaryDamping (Matrix.of H) Y)) * r)) h
  dsimp only at eq
  rw [←mul_assoc (Real.exp _),←Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul,
    Finset.mul_sum, Finset.mul_sum] at eq
  rw [ContinuousMultilinearMap.smul_apply,smul_eq_mul,eq]
  simp only [ContinuousMultilinearMap.sum_apply, ContinuousMultilinearMap.smul_apply,
    smul_eq_mul, freshGridEnvelope]
  apply Finset.sum_congr rfl
  intro v _
  ring

private theorem fresh_price_vector {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (f : X₀ → ℝ) (sf : ContDiff ℝ ∞ f) (z : B) (j : ℕ) (Y : X₀) :
    ‖iteratedFDeriv ℝ j (fun y => f y • z) Y‖ ≤ ‖z‖ * ‖iteratedFDeriv ℝ j f Y‖ := by
  let A := ContinuousLinearMap.toSpanSingleton ℝ z
  have cap : ‖A‖ ≤ ‖z‖ := A.opNorm_le_bound (norm_nonneg z) <| by
    intro r
    change ‖r • z‖ ≤ _
    rw [norm_smul,mul_comm]
  exact (A.norm_iteratedFDeriv_comp_left (x:=Y) sf.contDiffAt
    (n:=j) (by simp)).trans (mul_le_mul_of_nonneg_right cap (norm_nonneg _))

theorem fresh_grid_recovered_decay {p : ℕ} (q : ℕ)
    (a : FreshStencilWord n p → ℝ) (K : Set Matrix₀) (ck : IsCompact K)
    {c : ℝ} (cp : 0 < c)
    (damp : ∀ H ∈ K, ∀ Y, c*‖Y‖^2 ≤ 2*primaryDamping (Matrix.of H) Y)
    (N : ℕ) :
    ∃ C>0,∀ H∈K, ∀ W : X₀ → Jetₘ, ∀ A:ℝ, 0 ≤ A →
      (∀ Y, ‖W Y‖ ≤ A) →
      (∀ t, FreshScalar q (fun Y => Real.exp (2*primaryDamping (Matrix.of H) Y) * W Y t)) →
      ContDiff ℝ ∞ (fun Y => freshStencilWeight a (-Y) • W Y) ∧
      ∀ j≤N,∀ Y, ‖iteratedFDeriv ℝ j (fun y => freshStencilWeight a (-y) • W y) Y‖ ≤
        C*A*Real.exp (-(c/2)*‖Y‖^2) := by
  classical
  obtain ⟨T,b,moments⟩ := fresh_stencil_image_exists n q
  have exact₀ (Y : X₀) : FreshMoment q T Y 1 (fun v => freshStencilWeight (b v) Y) := by
    intro k hk word
    rw [one_mul]
    exact moments Y k hk word
  let cost := fun (v:X₀) (H:Matrix₀) => Real.exp (2*primaryDamping (Matrix.of H) v)
  have paid (v : X₀) : ∃ B > (0:ℝ), ∀ H∈K,cost v H ≤ B := by
    have reg : Continuous (cost v) :=
      Real.continuous_exp.comp (fresh_quadratic_temperate.1.continuous.comp
        (continuous_id.prodMk continuous_const))
    obtain ⟨B,hb⟩ := ck.exists_bound_of_continuousOn reg.continuousOn
    exact ⟨max 1 B, lt_max_of_lt_left one_pos, fun H hH =>
      (le_abs_self _).trans ((hb H hH).trans (le_max_right _ _))⟩
  choose B bp hb using paid
  choose C cp' hc using fun v : X₀ => fresh_grid_envelope a (b v) K ck cp damp N
  refine ⟨1+∑ v ∈ T, B v*C v, by positivity, ?_⟩
  intro H hH W A an bound mode
  let R := fun v => cost v H • W v
  let f := fun (v:X₀) Y => freshGridEnvelope a (b v) H Y • R v
  have smooth (v:X₀) : ContDiff ℝ ∞ (f v) := (hc v H hH).1.smul contDiff_const
  rw [fresh_grid_recover a T b exact₀ H W mode]
  refine ⟨ContDiff.sum (fun v _ => smooth v),?_⟩
  intro j hj Y
  rw [iteratedFDeriv_fun_sum_apply (f:=f) (fun v _ => (smooth v).contDiffAt.of_le (by simp))]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ v ∈ T, B v*C v * A * Real.exp (-(c/2)*‖Y‖^2) := by
      refine Finset.sum_le_sum fun v _ => ?_
      have vc : ‖R v‖ ≤ B v*A := by
        dsimp only [R]
        rw [norm_smul,Real.norm_of_nonneg (show 0 ≤ cost v H by unfold cost; positivity)]
        exact mul_le_mul (hb v H hH) (bound v) (norm_nonneg _) (bp v).le
      apply (fresh_price_vector _ (hc v H hH).1 (R v) j Y).trans
      exact (mul_le_mul vc ((hc v H hH).2 j hj Y) (norm_nonneg _)
        (mul_nonneg (bp v).le an)).trans_eq (by ring)
    _ ≤ _ := by
      rw [← Finset.sum_mul,← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) an)
        (Real.exp_pos _).le


theorem fresh_grid_observed_cut (E : T₀ → ℝ) (w : Pos₀) (h : ℝ) (x : X₀) (z : Z)
    (f : X₀ → ℝ) (Y u : X₀)
    (smooth : ContDiffAt ℝ ∞ E (((h,(x+(w:ℝ) • u,z)),x),Y)) :
    freshSpatialCut E w h x z f m Y u = f (x+(w:ℝ) • u) •
      iteratedFDeriv ℝ m (fun r : X₀ =>
        E (((h,(x+(w:ℝ) • u,z)),x+((w:ℝ)*h) • r),Y+r)) 0 := by
  let U := freshCenterZoom E w x (x,z)
  let y : T₀ := (((h,(u,0)),0),Y)
  let base : T₀ := (((0,(0,0)),0),Y)
  let F := fun t:T₀ => U (base+t)
  have hit : ContDiffAt ℝ ∞ U y := by
    apply ContDiffAt.comp (g:=E)
      (f:=fun t:T₀ => (((t.1.1.1,(x,z)+(w:ℝ) • t.1.1.2),x+(w:ℝ) • t.1.2),t.2))
    · simpa only [y,Prod.smul_mk,Prod.mk_add_mk,smul_zero,add_zero] using smooth
    · fun_prop
  have reg : ContDiffAt ℝ ∞ F (((h,(u,0)),(0:X₀)+h • (0:X₀)),(0:X₀)) := by
    apply ContDiffAt.comp (g:=U) (f:=fun t => base+t)
    · simpa [base,y] using hit
    · fun_prop
  have tr := fresh_track_affine F (u,(0:Z)) 0 0 h h m reg
  have track : (fun r:X₀ => F (((h,(u,0)),0+h • r),r)) =
      fun r => E (((h,(x+(w:ℝ) • u,z)),x+((w:ℝ)*h) • r),Y+r) := by
    funext r
    simp [F,base,U,freshCenterZoom,smul_smul]
  rw [track] at tr
  simp only [F,iteratedFDeriv_comp_add_left,base,Prod.mk_add_mk,zero_add,
    smul_zero,add_zero] at tr
  rw [tr]
  simp [freshSpatialCut,freshReceiverAxis,freshGridObservation,freshGridCenter,U]


/-- A mode at a sampled centre can vanish because the full smooth
coefficient vanishes. In that case a dummy matrix is not requested. -/
def FreshGridModes (q : ℕ) (K : Set Matrix₀) (W : X₀ → Jetₘ) : Prop :=
  (∀ Y,W Y=0) ∨ ∃ H ∈ K, ∀ t, FreshScalar q (fun Y =>
    Real.exp (2*primaryDamping (Matrix.of H) Y) * W Y t)

theorem fresh_grid_interpolant_cost {p : ℕ} (S : Finset X₀)
    (a : X₀ → FreshStencilWord n p → ℝ) (K : Set Matrix₀) (ck : IsCompact K)
    {c : ℝ} (cp : 0 < c)
    (damp : ∀ H ∈ K, ∀ Y, c*‖Y‖^2 ≤ 2*primaryDamping (Matrix.of H) Y)
    (q N : ℕ) :
    ∃ C>0,∀ W : X₀ → X₀ → Jetₘ, ∀ A:ℝ, 0 ≤ A →
      (∀ u ∈ S, ∀ Y, ‖W u Y‖ ≤ A) →
      (∀ u ∈ S, FreshGridModes q K (W u)) →
      let g := fun Y => ∑ u ∈ S, freshStencilWeight (a u) (-Y) • W u Y
      ContDiff ℝ ∞ g ∧ ∀ j≤N,∀ Y, ‖iteratedFDeriv ℝ j g Y‖ ≤
        C*A*Real.exp (-(c/2)*‖Y‖^2) := by
  classical
  choose C pos price using fun u : X₀ => fresh_grid_recovered_decay (m:=m)
    q (a u) K ck cp damp N
  refine ⟨1+∑ u ∈ S,C u, by positivity,?_⟩
  intro W A an bound mode g
  let f := fun (u:X₀) (Y:X₀) => freshStencilWeight (a u) (-Y) • W u Y
  have slot (u:X₀) (hu:u∈S) : ContDiff ℝ ∞ (f u) ∧ ∀ j≤N,∀ Y,
      ‖iteratedFDeriv ℝ j (f u) Y‖ ≤ C u*A*Real.exp (-(c/2)*‖Y‖^2) := by
    rcases mode u hu with dead|⟨H,hH,law⟩
    · have zero : f u = fun _ => 0 := by funext Y; simp [f,dead]
      rw [zero]
      refine ⟨contDiff_const,?_⟩
      intro j hj Y
      rw [iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero]
      positivity
    · exact price u H hH (W u) A an (bound u hu) law
  refine ⟨ContDiff.sum (fun u hu => (slot u hu).1),?_⟩
  intro j hj Y
  unfold g
  rw [iteratedFDeriv_fun_sum_apply (f:=f) (fun u hu => (slot u hu).1.contDiffAt.of_le (by simp))]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun u hu => (slot u hu).2 j hj Y)).trans ?_)
  rw [← Finset.sum_mul,← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) an) (Real.exp_pos _).le


/-- Uniform Schwartz prices after taking the *same* angular law. This
uses no derivative in an angular direction and no further derivative of
the original density. -/
theorem fresh_grid_schwartz {Θ : Type*} [MetricSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] [FiniteDimensional ℝ Z]
    (ν : Measure Θ) [IsProbabilityMeasure ν] (key : Θ → Z) (ck : Continuous key)
    (J : Z × X₀ → Jetₘ) (smooth : ContDiff ℝ ∞ J)
    {c : ℝ} (cp : 0 < c)
    (price : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ θ Y,
      ‖iteratedFDeriv ℝ j (fun y => J (key θ,y)) Y‖ ≤ C*Real.exp (-c*‖Y‖^2)) :
    ∃ p : SchwartzMap X₀ Jetₘ, (∀ Y,p Y = ∫ θ, J (key θ,Y) ∂ν) ∧
    ∀ (N : ℕ) (C:ℝ), (∀ j≤N, ∀ θ Y,
      ‖iteratedFDeriv ℝ j (fun y => J (key θ,y)) Y‖ ≤ C*Real.exp (-c*‖Y‖^2)) →
    (∑ j ∈ Finset.range (N+1), ∫ Y, ‖iteratedFDeriv ℝ j p Y‖) ≤
      ((N+1:ℕ):ℝ) * C * (∫ Y : X₀, Real.exp (-c*‖Y‖^2)) := by
  let g := fun Y => ∫ θ, J (key θ,Y) ∂ν
  obtain ⟨sg,read⟩ := fresh_grid_on_law J smooth ν key ck
  have jet (j:ℕ) (C:ℝ)
      (bound : ∀ θ Y, ‖iteratedFDeriv ℝ j (fun y => J (key θ,y)) Y‖ ≤ C*Real.exp (-c*‖Y‖^2))
      (Y : X₀) : ‖iteratedFDeriv ℝ j g Y‖ ≤ C*Real.exp (-c*‖Y‖^2) := by
    unfold g
    rw [read]
    have mass : ν.real univ = 1 := by simp
    conv_rhs => rw [← mul_one (C*_), ←mass]
    exact norm_integral_le_of_norm_le_const (ae_of_all _ fun θ => bound θ Y)
  have decays (k j:ℕ) : ∃ B:ℝ, ∀ Y, ‖Y‖^k*‖iteratedFDeriv ℝ j g Y‖ ≤ B := by
    obtain ⟨C,cn,control⟩ := price j
    refine ⟨C*((k.factorial:ℝ)*Real.exp (1+1/(2*c))),?_⟩
    intro Y
    apply (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) k)
      (jet j C control Y) (norm_nonneg _) (by positivity)).trans
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ cn
    refine (absorb_gaussian_power k cp ‖Y‖ (norm_nonneg _)).trans ?_
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)))
  refine ⟨⟨g,sg,decays⟩,fun _ => rfl,?_⟩
  intro N C control
  have good : Integrable (fun Y:X₀ => C*Real.exp (-c*‖Y‖^2)) :=
    (integrable_floor_gaussian n cp).const_mul _
  calc
    _ ≤ ∑ _j ∈ Finset.range (N+1), ∫ Y:X₀,C*Real.exp (-c*‖Y‖^2) := by
      refine Finset.sum_le_sum fun j hj =>
        integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) good ?_
      exact ae_of_all _ (jet j C (control j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))))
    _ = _ := by
      rw [Finset.sum_const, Finset.card_range,nsmul_eq_mul,integral_const_mul,mul_assoc]


section RealMark
open Module (Basis)
open GlobalEmbedding.Paper GlobalEmbedding.Offline CriticalEmbedding.NewBatch06
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.SignedPencils.P04
variable {S τ : Type*} [FiniteDimensional ℝ Z]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [Fintype τ] {k : ℕ}
local notation "Y₀" => CriticalEmbedding.E (criticalDim n)
local notation "I₀" => Fin n
local notation "A₀" => Fin (criticalDim n)
local notation "Mat₀" => Matrix I₀ I₀ ℂ
local notation "Pol₀" => MvPolynomial I₀ ℂ
local notation "Col₀" => Fin n → Pol₀
local notation "N₀" => CriticalEmbedding.E k

/-- At every retained spatial stencil address use exactly the same
physical pair as in the angular law. The formula includes the legitimate
zero coefficient case, not an auxiliary lower bound on the mask. -/
theorem fresh_grid_real_mark (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (μ α : ℝ) (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (H : X₀ × Z → Mat₀) (ξ : X₀ × Z → StrongDual ℝ X₀)
    (fs : List (X₀ × Z → Col₀)) (w : Pos₀) (weight : X₀ × Z → ℝ)
    («D» : ℕ) (Ω : Set (X₀ × Z)) (O : Set X₀) (opΩ : IsOpen Ω) (op : IsOpen O)
    (phys : PhysicalShapeRowSource μ α G frame strength O) (imm : ∀ x∈O,Function.Injective (fderiv ℝ G x))
    (hf : ContDiffOn ℝ ∞ frame O) (ht : ContDiffOn ℝ ∞ strength O)
    (normal : ∀ x∈O,∀ v : N₀,frame x (strength x v)∈(LinearMap.range (fderiv ℝ G x).toLinearMap)ᗮ)
    (sH : ∀ a l,ContDiffOn ℝ ∞ (fun p => H p a l) Ω) (sξ : ContDiffOn ℝ ∞ ξ Ω)
    (symm : ∀ p∈Ω,(H p).transpose=H p) (positive : ∀ p∈Ω,(phaseImaginaryWeight (H p)).PosDef)
    (sw : ContDiffOn ℝ ∞ weight Ω)
    (sf : ∀ f∈fs,SmoothColumnOn Ω f) (i l : I₀)
    (h : ℝ) (x : X₀) (hx : x∈O) (z:Z)
    (K : Set Matrix₀) (f : X₀ → ℝ) (u:X₀)
    (live : (x+(w:ℝ) • u,z) ∈ Ω)
    (box : (fun a b => H (x+(w:ℝ) • u,z) a b) ∈ K) :
    let E := ratioReceiverEnergy basis j μ G frame strength H ξ fs (fun _ => (w:ℝ)) weight «D» i l
    (∀ Y, ContDiffAt ℝ ∞ E (((h,(x+(w:ℝ) • u,z)),x),Y)) →
    FreshGridModes (freshModeDegree n «D» + m*2) K
      (fun Y => freshSpatialCut E w h x z f m Y u) := by
  intro E smooth
  let p := ((h,(x+(w:ℝ) • u,z)),x)
  have core : p ∈ ((univ ×ˢ Ω) ×ˢ O) := ⟨⟨mem_univ _,live⟩,hx⟩
  obtain ⟨actual,num,den⟩ := fresh_center_patch basis j μ α G frame strength H ξ fs w weight
    «D» Ω O opΩ op phys imm hf ht normal sH sξ symm positive sw sf i l
  right
  refine ⟨_,box,?_⟩
  intro t
  have ready := fresh_mode_observe basis j μ G frame strength H ξ fs «D» w weight i l
    ((isOpen_univ.prod opΩ).prod op) p core actual num den ((w:ℝ)*h) m t
  have scaled := ready.scalar (f (x+(w:ℝ) • u))
  have match₀ (Y:X₀) := fresh_grid_observed_cut (m:=m) E w h x z f Y u (smooth Y)
  simp only [match₀,ContinuousMultilinearMap.smul_apply,smul_eq_mul]
  simpa only [p, mul_left_comm (f (x+(w:ℝ) • u))] using scaled

end RealMark

#print axioms fresh_grid_real_mark

#print axioms fresh_grid_envelope
#print axioms fresh_grid_recover
#print axioms fresh_grid_interpolant_cost
#print axioms fresh_grid_schwartz

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
