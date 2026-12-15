import CriticalEmbedding.Feedback.FreshTotalStencil
import CriticalEmbedding.Feedback.FreshCenterGridAxis

noncomputable section
open Set Filter MeasureTheory Metric
open scoped BigOperators ContDiff Topology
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


def freshGridCenter : X₀ →L[ℝ] T₀ :=
  (((0 : X₀ →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ X₀).prod
    (0 : X₀ →L[ℝ] Z))).prod (0 : X₀ →L[ℝ] X₀)).prod (0 : X₀ →L[ℝ] X₀)

theorem fresh_grid_center_norm : ‖freshGridCenter (n:=n) (Z:=Z)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  change ‖((((0:ℝ),(u,(0:Z))),(0:X₀)),(0:X₀))‖ ≤ 1*‖u‖
  simp only [Prod.norm_def,norm_zero,one_mul,max_le_iff]
  exact ⟨⟨⟨norm_nonneg _,le_rfl,norm_nonneg _⟩,norm_nonneg _⟩,norm_nonneg _⟩

def freshSpatialCut (E : T₀ → ℝ) (w : Pos₀) (h : ℝ) (x : X₀) (z : Z)
    (f : X₀ → ℝ) (k : ℕ) (Y v : X₀) :=
  f (x+(w:ℝ) • v) • freshReceiverAxis (freshCenterZoom E w x (x,z))
    (freshGridObservation h) freshGridCenter (((h,0),0),Y) k v

/-- Derivatives here are taken only in the first, normalized, centre
coordinate. The offset Y, the actual angular mark and the observed
component remain fixed. In particular no high-order angular or shifted
lattice derivative is required from the p-th Picard iterate. -/
theorem fresh_spatial_cut (E : T₀ → ℝ) (w : Pos₀) {h : ℝ} (hh : h ∈ Icc (0:ℝ) 1)
    (x : X₀) (z : Z) (f : X₀ → ℝ)
    (smooth : ∀ c Y, ContDiffAt ℝ ∞ E (((h,(c,z)),x),Y))
    (k N : ℕ) {c F C : ℝ} (cn : 0 ≤ C)
    (sf : ContDiff ℝ ∞ f) (price : WeightedJetBound N w univ f F)
    (paid : ∀ v : X₀ × Z, ∀ Y : X₀, ∀ i ≤ N+k,
      ‖iteratedFDeriv ℝ i (freshCenterZoom E w x (x,z)) (((h,v),0),Y)‖ ≤
        C * Real.exp (-c*‖Y‖^2)) (Y : X₀) :
    ContDiff ℝ ∞ (freshSpatialCut E w h x z f k Y) ∧
    ∀ y, ‖iteratedFDeriv ℝ N (freshSpatialCut E w h x z f k Y) y‖ ≤
      ((2:ℝ)^N*F*C) * Real.exp (-c*‖Y‖^2) := by
  let U := freshCenterZoom E w x (x,z)
  let A := freshGridCenter (Z:=Z) (n:=n)
  let B := freshGridObservation (Z:=Z) (n:=n) h
  let p : T₀ := (((h,0),0),Y)
  let g := freshReceiverAxis U B A p k
  have bd := (fresh_grid_axes (n:=n) (Z:=Z) hh).1
  have ad := fresh_grid_center_norm (n:=n) (Z:=Z)
  have base (v : X₀) : p+A v = (((h,(v,0)),0),Y) := by
    simp [p,A,freshGridCenter]
  have reg (v : X₀) : ContDiffAt ℝ ∞ U (p+A v) := by
    rw [base]
    apply ContDiffAt.comp (g:=E)
      (f:=fun t:T₀ => (((t.1.1.1,(x,z)+(w:ℝ) • t.1.1.2),x+(w:ℝ) • t.1.2),t.2))
    · simpa only [Prod.smul_mk,Prod.mk_add_mk,smul_zero,add_zero] using
        smooth (x+(w:ℝ) • v) Y
    · fun_prop
  have sg : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.mpr (fun v =>
    (fresh_receiver_axis U B A p k v (reg v) 0).1)
  have ga : ContDiff ℝ ∞ (fun u:X₀ => f (x+(w:ℝ) • u)) := sf.comp (by fun_prop)
  have bounds (y : X₀) : JetBudget N w₁ univ {y} g (C * Real.exp (-c*‖Y‖^2)) := by
    refine ⟨sg.contDiffOn.of_le (by simp),by positivity,?_⟩
    intro i hi r hr
    have same : r=y := hr
    subst r
    simp only [one_pow,one_mul]
    refine (fresh_receiver_axis U B A p k y (reg y) i).2.trans ?_
    refine (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) bd)).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ad)).trans ?_
    rw [base]
    exact paid _ _ _ (Nat.add_le_add_right hi k)

  refine ⟨ga.smul sg,?_⟩
  intro y
  let L := (w:ℝ) • ContinuousLinearMap.id ℝ X₀
  have nl : ‖L‖ ≤ (w:ℝ) := by
    unfold L
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos w.property]
    exact mul_le_of_le_one_right w.property.le ContinuousLinearMap.norm_id_le
  have fj : JetBudget N w₁ univ {y} (fun v => f (x+(w:ℝ) • v)) F := by
    refine ⟨(ga.of_le (by simp)).contDiffOn,price.1,?_⟩
    intro i hi r hr
    simp only [one_pow,one_mul]
    exact (fresh_slice_jet f L x r sf.contDiffAt i).trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) nl i)
        (norm_nonneg _)).trans (by rw [mul_comm]; exact price.2 i hi _ (mem_univ _)))
  have full := JetBudget.bilinear isOpen_univ (subset_univ _)
    (ContinuousLinearMap.lsmul ℝ ℝ) ContinuousLinearMap.opNorm_lsmul_le fj (bounds y)
  have out := full.2.2 N le_rfl y (mem_singleton y)
  rw [mul_assoc ((2:ℝ)^N*F) C]
  simp only [one_pow,one_mul,ContinuousLinearMap.lsmul_apply] at out
  exact out


def freshSpatialInterpolant (E : T₀ → ℝ) (w : Pos₀) (h : ℝ) (x : X₀) (z : Z)
    (f : X₀ → ℝ) (k : ℕ) {P : ℕ} (S : Finset X₀) (a : X₀ → FreshStencilWord n P → ℝ)
    (Y : X₀) : X₀ [×k]→L[ℝ] ℝ :=
  ∑ u ∈ S, freshStencilWeight (a u) (-Y) • freshSpatialCut E w h x z f k Y (h • u)

/-- The footprint is not clipped in Y. The same frozen stencil
works for every integration offset, angular sample and flight. -/
theorem fresh_spatial_stencil (P : ℕ) :
    ∃ (S : Finset X₀) (a : X₀ → FreshStencilWord n P → ℝ),
    ∀ (E : T₀ → ℝ) (w : Pos₀) (h : ℝ), h ∈ Icc (0:ℝ) 1 →
    ∀ (x : X₀) (z : Z) (H : X₀ × X₀ → ℝ) (f : X₀ → ℝ),
    (∀ y : X₀, let v := x-((w:ℝ)*h) • y
      (fun s => H (v,s)) =ᶠ[𝓝 y]
        (fun s => f v * E (((h,(v,z)),v+((w:ℝ)*h) • s),s))) →
    (∀ v Y, ContDiffAt ℝ ∞ E (((h,(v,z)),x),Y)) →
    ∀ (k : ℕ) (c F C : ℝ), 0 < c → 0 ≤ C →
    ContDiff ℝ ∞ f → WeightedJetBound (P+1) w univ f F →
    (∀ v : X₀ × Z, ∀ Y : X₀, ∀ i ≤ P+1+k,
      ‖iteratedFDeriv ℝ i (freshCenterZoom E w x (x,z)) (((h,v),0),Y)‖ ≤
        C * Real.exp (-c*‖Y‖^2)) → ∀ Y : X₀,
    ‖shiftedBanachSource (frozenSiteTensor H k) ((w:ℝ)*h) x Y -
      freshSpatialInterpolant E w h x z f k S a Y‖ ≤
      (freshStencilCost S a * ((2:ℝ)^(P+1) * F * C / (P.factorial:ℝ)) *
        (((P+1).factorial:ℝ)*Real.exp (1+1/(2*c)))) *
        h^(P+1) * Real.exp (-(c/2)*‖Y‖^2) := by
  obtain ⟨S,a,moments⟩ := fresh_stencil_image_exists n P
  refine ⟨S,a,?_⟩
  intro E w h hh x z H f matchE smooth k c F C cp cn sf price paid Y
  have eq : shiftedBanachSource (frozenSiteTensor H k) ((w:ℝ)*h) x Y =
      freshSpatialCut E w h x z f k Y (h • (-Y)) := by
    rw [fresh_grid_fiber E w h x z H f matchE smooth k]
    simp only [freshSpatialCut,freshReceiverAxis,freshGridMotion,freshGridCenter,
      ContinuousLinearMap.prod_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply,ContinuousLinearMap.zero_apply,
      Prod.mk_add_mk,zero_add,add_zero,neg_smul,smul_neg,smul_smul,sub_eq_add_neg]
  rw [eq]
  obtain ⟨reg,jet⟩ := fresh_spatial_cut E w hh x z f smooth k (P+1) cn sf price paid Y
  have fnn := price.1
  have sn : 0 ≤ freshStencilCost S a := by unfold freshStencilCost; positivity
  have estimate := fresh_stencil_remainder S a moments _ 0 h (-Y) hh.1 _ (by
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) fnn) cn) (Real.exp_pos _).le) reg jet
  simp only [zero_add,norm_neg] at estimate
  refine estimate.trans ?_
  calc
    _ = (freshStencilCost S a * ((2:ℝ)^(P+1) * F * C / (P.factorial:ℝ)) * h^(P+1)) *
          ((1+‖Y‖)^(P+1)*Real.exp (-c*‖Y‖^2)) := by ring
    _ ≤ _ := by
      have hn := hh.1
      rw [mul_right_comm _ (((P+1).factorial:ℝ)*_) (h^(P+1)),mul_assoc _ _ (Real.exp (-(c/2)*‖Y‖^2))]
      exact mul_le_mul_of_nonneg_left (absorb_gaussian_power (P+1) cp ‖Y‖ (norm_nonneg _))
        (by positivity)


/-- The j-th Picard increment has size F*h^j. When j < q use a
total-degree q-j-1 stencil with a single mixed derivative budget q-j+k.
For j ≥ q the interpolant is identically zero; no centre derivative
is spent. The common finite radius is chosen before every later
physical chart and is measured relative to the true 1/64 collar. -/
theorem fresh_spatial_order (q j : ℕ) :
    let P := q-j-1
    ∃ (S : Finset X₀) (a : X₀ → FreshStencilWord n P → ℝ) (R : ℝ),
    0 < R ∧ (∀ (o x : X₀) (r d : ℝ), 0 ≤ d → d*R ≤ r/64 →
        x ∈ closedBall o (r/8) → ∀ u ∈ S, x + d • u ∈ closedBall o (9*r/64)) ∧
    ∀ (c F C : ℝ), 0 < c → 0 ≤ F → 0 ≤ C → ∃ K ≥ (0:ℝ),
    ∀ (E : T₀ → ℝ) (w : Pos₀) (h : ℝ), h ∈ Icc (0:ℝ) 1 →
    ∀ (x : X₀) (z : Z) (H : X₀ × X₀ → ℝ) (f : X₀ → ℝ),
    (∀ y : X₀, let v := x-((w:ℝ)*h) • y
      (fun s => H (v,s)) =ᶠ[𝓝 y]
        (fun s => f v * E (((h,(v,z)),v+((w:ℝ)*h) • s),s))) →
    (∀ v Y, ContDiffAt ℝ ∞ E (((h,(v,z)),x),Y)) →
    ∀ k : ℕ, ContDiff ℝ ∞ f → WeightedJetBound (q-j) w univ f (F*h^j) →
    (∀ v : X₀ × Z, ∀ Y : X₀, ∀ i ≤ (q-j)+k,
      ‖iteratedFDeriv ℝ i (freshCenterZoom E w x (x,z)) (((h,v),0),Y)‖ ≤
        C * Real.exp (-c*‖Y‖^2)) → ∀ Y : X₀,
    ‖shiftedBanachSource (frozenSiteTensor H k) ((w:ℝ)*h) x Y -
      freshSpatialInterpolant E w h x z f k S a Y‖ ≤ K * h^q * Real.exp (-(c/2)*‖Y‖^2) := by
  intro P
  by_cases early : j < q
  · have count : q-j=P+1 := by dsimp only [P]; omega
    obtain ⟨S,a,rule⟩ := fresh_spatial_stencil (n:=n) (Z:=Z) P
    obtain ⟨R,rp,fit⟩ := fresh_stencil_clearance S
    refine ⟨S,a,R,rp,fit,?_⟩
    intro c F C cp fnn cn
    have sn : 0 ≤ freshStencilCost S a := by unfold freshStencilCost; positivity
    refine ⟨(freshStencilCost S a * ((2:ℝ)^(P+1) * F * C / (P.factorial:ℝ)) *
        (((P+1).factorial:ℝ)*Real.exp (1+1/(2*c)))),by positivity,?_⟩
    intro E w h hh x z H f matchE smooth k sf price paid Y
    rw [count] at price paid
    apply (rule E w h hh x z H f matchE smooth k c (F*h^j) C cp cn sf price paid Y).trans
    rw [show q=j+(P+1) by omega,pow_add]
    exact le_of_eq (by ring)
  have jq : q ≤ j := le_of_not_gt early
  refine ⟨∅,fun _ _ => 0,1,one_pos,by simp,?_⟩
  intro c F C cp fnn cn
  refine ⟨F*C,mul_nonneg fnn cn,?_⟩
  intro E w h hh x z H f matchE smooth k sf price paid Y
  have eq : shiftedBanachSource (frozenSiteTensor H k) ((w:ℝ)*h) x Y =
      freshSpatialCut E w h x z f k Y (h • (-Y)) := by
    rw [fresh_grid_fiber E w h x z H f matchE smooth k]
    simp only [freshSpatialCut,freshReceiverAxis,freshGridMotion,freshGridCenter,
      ContinuousLinearMap.prod_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply,ContinuousLinearMap.zero_apply,
      Prod.mk_add_mk,zero_add,add_zero,neg_smul,smul_neg,smul_smul,sub_eq_add_neg]
  have low := fresh_spatial_cut E w hh x z f smooth k (q-j) cn sf price paid Y
  have bound := low.2 (h • (-Y))
  rw [Nat.sub_eq_zero_of_le jq,norm_iteratedFDeriv_zero,pow_zero,one_mul] at bound
  rw [eq]
  simp only [freshSpatialInterpolant,Finset.sum_empty,sub_zero]
  refine bound.trans ?_
  rw [mul_right_comm F]
  apply mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hh.1 hh.2 jq) (mul_nonneg fnn cn)) _ (Real.exp_pos _).le
    (mul_nonneg (mul_nonneg fnn cn) (pow_nonneg hh.1 q))
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

#print axioms fresh_spatial_order
#print axioms fresh_spatial_cut
#print axioms fresh_spatial_stencil
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
