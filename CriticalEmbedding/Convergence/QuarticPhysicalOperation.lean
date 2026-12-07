import CriticalEmbedding.Convergence.PhysicalSeriesBudgetSchedule
import CriticalEmbedding.Convergence.SmoothedPhysicalExit
import CriticalEmbedding.Correction.Phase1.QuarticLowDefectBounds
import CriticalEmbedding.Correction.Phase1.QuarticExponents

/-! One finite quartic displacement for the comparison tensor, its native
velocity and its physical placement (TeX 3103–3108, 3252–3275, 3353–3369).
The input fields and the four low coefficient estimates belong to the finite
return problem on the chosen comparison. -/

noncomputable section
open Manifold Bundle Set Filter MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff BigOperators Topology NNReal
namespace CriticalEmbedding.Convergence
open Correction.Phase1 Smoothing Installation

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local instance (priority := 2100) quarticFormSeminorm {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] : SeminormedAddCommGroup (ChartForm X) :=
  inferInstanceAs (SeminormedAddCommGroup (X →L[ℝ] (X →L[ℝ] ℝ)))

/-- The four individual exponents retain a uniform loss of at most 1/20.
Keeping the degree in this bound is needed when two velocities are paired. -/
theorem quartic_coefficient_power (r : ℕ) (i : Fin 4) {h β : ℝ}
    (hh : 0 < h) (h1 : h ≤ 1) (hβ : 2 * β ≤ blockExponent r / 4096) :
    h ^ (((i.val : ℝ) + 1) / 2 - 1 / 40) *
      (h ^ (blockExponent r + 2 * β)) ^ (-3 * (i.val : ℝ) / 2) ≤
        h ^ (((i.val : ℝ) + 1) / 2 - 1 / 20) := by
  rw [← Real.rpow_mul hh.le, ← Real.rpow_add hh]
  apply Real.rpow_le_rpow_of_exponent_ge hh h1
  have hsmall : blockExponent r + 2 * β ≤ 1 / 1000 := by
    linarith only [blockExponent_le r, hβ]
  have hi : (i.val : ℝ) ≤ 3 := by exact_mod_cast (show i.val ≤ 3 by omega)
  have hinon : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
  nlinarith only [mul_le_mul_of_nonneg_right hsmall hinon, hi]

/-- Bound the linear combination and every quadratic term of degrees five
through eight. Constants are independent of the realized amplitude and of
the four individual prices, which may depend on that amplitude. -/
theorem quartic_prices_of_degree_bounds {h K : ℝ} (hh : 0 < h) (h1 : h ≤ 1)
    (hK : 0 ≤ K) (t : ℝ) (p : Fin 4 → ℝ) (hp : ∀ i, 0 ≤ p i)
    (book : ∀ i : Fin 4, |t| ^ (i.val + 1) * p i ≤
      K * h ^ (((i.val : ℝ) + 1) / 2 - 1 / 20)) :
    (|t| * p 0 + |t|^2 * p 1 + |t|^3 * p 2 + |t|^4 * p 3 ≤ 4 * K * h ^ (2 / 5 : ℝ)) ∧
      quarticTailPrice t (p 0) (p 1) (p 2) (p 3) ≤ 10 * K^2 * h ^ (2 + 1 / 8 : ℝ) := by
  have single (i : Fin 4) : |t| ^ (i.val+1) * p i ≤ K * h ^ (2 / 5 : ℝ) :=
    (book i).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh h1
      (by linarith only [Nat.cast_nonneg (R := ℝ) i.val])) hK)
  have pair (i j : Fin 4) (d : 3 ≤ i.val + j.val) :
      |t| ^ (i.val+1+j.val+1) * (p i * p j) ≤ K^2 * h ^ (2 + 1 / 8 : ℝ) := by
    let e := fun l : Fin 4 ↦ ((l.val : ℝ)+1)/2-1/20
    have hd : (3 : ℝ) ≤ (i.val : ℝ) + (j.val : ℝ) := by exact_mod_cast d
    have exponent : (2 + 1 / 8 : ℝ) ≤ e i + e j := by dsimp [e]; linarith
    calc
      _ = (|t| ^ (i.val+1) * p i) * (|t| ^ (j.val+1) * p j) := by
        rw [show i.val+1+j.val+1 = (i.val+1)+(j.val+1) by omega, pow_add]
        ring
      _ ≤ (K * h ^ e i) * (K * h ^ e j) := mul_le_mul (book i) (book j)
        (mul_nonneg (pow_nonneg (abs_nonneg _) _) (hp j))
        (mul_nonneg hK (Real.rpow_nonneg hh.le _))
      _ = K^2 * h ^ (e i + e j) := by rw [Real.rpow_add hh]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh h1 exponent) (sq_nonneg _)
  constructor
  · have a := single 0
    have b := single 1
    have c := single 2
    have d := single 3
    norm_num at a b c d ⊢
    linarith only [a,b,c,d]
  · have ad := pair 0 3 (by decide)
    have bc := pair 1 2 (by decide)
    have bd := pair 1 3 (by decide)
    have cc := pair 2 2 (by decide)
    have cd := pair 2 3 (by decide)
    have dd := pair 3 3 (by decide)
    norm_num [quarticTailPrice] at ad bc bd cc cd dd ⊢
    linarith only [ad,bc,bd,cc,cd,dd]

private theorem velocity_lower {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {m k : ℕ}
    {O : Set E} {x : E} {δ p : ℝ} {f : E → V}
    (h : NativeVelocityTable m O x δ f p) (hk : k ≤ m) : NativeVelocityTable k O x δ f p :=
  ⟨h.1.of_le (add_le_add (by exact_mod_cast hk : (k : ℕ∞ω) ≤ (m : ℕ∞ω)) le_rfl),
    fun i hi ↦ h.2 i (hi.trans hk)⟩

/-- Convert the within-velocity on the open material chart to the usual
Fréchet jet. No extension or global differentiability assumption is used. -/
private theorem norm_open_velocity {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (f : E → V) (k : ℕ)
    {O : Set E} (ho : IsOpen O) {z : E} (hz : z ∈ O) :
    ‖iteratedFDerivWithin ℝ k (fderivWithin ℝ f O) O z‖ = ‖iteratedFDeriv ℝ (k+1) f z‖ := by
  have eq : EqOn (fderivWithin ℝ f O) (fderiv ℝ f) O :=
    fun _ hy ↦ fderivWithin_of_isOpen ho hy
  rw [eq.iteratedFDerivWithin (𝕜 := ℝ) k hz, iteratedFDerivWithin_of_isOpen k ho hz,
    norm_iteratedFDeriv_fderiv]

variable {n : ℕ} {M ι : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "MetricData" => ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _)

/-- The three measured prices for one actual quartic position: placement,
velocity through `m+2`, and the complete comparison tensor through `m`.
Only the four separate low coefficient errors need analytic input. -/
theorem quartic_material_full_return
    (e : OpenPartialHomeomorph M X) (he : e ∈ IsManifold.maximalAtlas IM ∞ M) (z : X) (hz : z ∈ e.target)
    (m : ℕ) (t μ δ : ℝ) (hδ : 0 < δ) (T : SymmetricTensorSection (I := IM) (M := M))
    (F : M → Y) (hF : ContMDiff IM IY ∞ F) (A : Fin 4 → M → Y)
    (hA : ∀ i, ContMDiff IM IY ∞ (A i)) (hT : ContDiffOn ℝ ∞ (chartTensorField e T.val) e.target)
    (p : Fin 4 → ℝ) (hp : ∀ i, 0 ≤ p i) (point : ∀ i, ‖A i (e.symm z)‖ ≤ p i)
    (vel : ∀ i, NativeVelocityTable (m+2) e.target z δ (A i ∘ (e.symm : X → M)) (p i))
    (error : ℕ → Fin 4 → ℝ)
    (reg : ∀ k ≤ m, ∀ i u w, ContDiffWithinAt ℝ k
      (materialTensorComponent (e.symm : X → M) (quarticDefectCoefficient μ T F (A 0) (A 1) (A 2) (A 3) i) u w)
        e.target z)
    (bound : ∀ k ≤ m, ∀ i u w, δ^k * ‖iteratedFDerivWithin ℝ k
      (materialTensorComponent (e.symm : X → M) (quarticDefectCoefficient μ T F (A 0) (A 1) (A 2) (A 3) i) u w)
        e.target z‖ ≤ error k i * (‖u‖ * ‖w‖))
    {valuePrice comparisonPrice : ℝ} (hcmp : 0 ≤ comparisonPrice)
    (pv : |t| * p 0 + |t|^2 * p 1 + |t|^3 * p 2 + |t|^4 * p 3 ≤ valuePrice)
    (pc : ∀ k ≤ m, (∑ i : Fin 4, |t|^(i.val+1) * error k i) +
      2^k * quarticTailPrice t (p 0) (p 1) (p 2) (p 3) ≤ comparisonPrice) :
    let V := quarticPosition t (A 0) (A 1) (A 2) (A 3)
    ‖V (e.symm z)‖ ≤ valuePrice ∧
    (∀ k ≤ m+2, δ^k * ‖iteratedFDeriv ℝ (k+1) (V ∘ (e.symm : X → M)) z‖ ≤ valuePrice) ∧
    (∀ k ≤ m, δ^k * ‖iteratedFDeriv ℝ k (chartTensorField e (comparisonResidual (I := IM) (t^2) μ T F V)) z‖ ≤
      comparisonPrice) := by
  intro V
  have smoothSmul (c : ℝ) (i : Fin 4) : ContMDiff IM IY ∞ (c • A i) :=
    (show ContDiff ℝ ∞ (fun y : Y ↦ c • y) from contDiff_id.const_smul c).contMDiff.comp (hA i)
  have smoothV : ContMDiff IM IY ∞ V :=
    (((smoothSmul t 0).add (smoothSmul (t^2) 1)).add (smoothSmul (t^3) 2)).add (smoothSmul (t^4) 3)
  have hd := chartTensorField_comparisonResidual_contDiffOn e he (t^2) μ T hT F V hF smoothV
  refine ⟨(norm_quarticPosition_le t (A 0) (A 1) (A 2) (A 3) (e.symm z)).trans (le_trans ?_ pv), ?_, ?_⟩
  · gcongr <;> apply point
  · intro k hk
    have v := weighted_quarticPosition_velocity_jet_le e.open_target hz t hδ.le
      (velocity_lower (vel 0) hk) (velocity_lower (vel 1) hk)
      (velocity_lower (vel 2) hk) (velocity_lower (vel 3) hk)
    change δ^k * ‖iteratedFDerivWithin ℝ k (fderivWithin ℝ (V ∘ (e.symm : X → M)) e.target) e.target z‖ ≤ _ at v
    rw [norm_open_velocity _ k e.open_target hz] at v
    exact v.trans pv
  · intro k hk
    apply weighted_bilinear_jet_norm_le ((hd.contDiffAt (e.open_target.mem_nhds hz)).of_le (by simp)) hδ hcmp
    intro u w
    let E₀ := fun i => error k i * (‖u‖ * ‖w‖)
    have v := (materialQuartic_return_bound_of_four e.open_target hz t μ T (e.symm : X → M) F
      (A 0) (A 1) (A 2) (A 3) u w hδ.le
      (fun y hy => (contMDiffAt_symm_of_mem_maximalAtlas he hy).mdifferentiableAt (by simp))
      (hA 0) (hA 1) (hA 2) (hA 3)
      (velocity_lower (vel 0) (Nat.add_le_add_right hk 2))
      (velocity_lower (vel 1) (Nat.add_le_add_right hk 2))
      (velocity_lower (vel 2) (Nat.add_le_add_right hk 2))
      (velocity_lower (vel 3) (Nat.add_le_add_right hk 2))
      E₀ (fun i => reg k hk i u w) (fun i => bound k hk i u w)).2
    rw [iteratedFDerivWithin_of_isOpen k e.open_target hz] at v
    change δ^k * ‖iteratedFDeriv ℝ k (materialTensorComponent (e.symm : X → M)
      (comparisonResidual (I := IM) (t^2) μ T F V) u w) z‖ ≤ _
    apply v.trans
    calc
      _ = ((∑ i : Fin 4, |t|^(i.val+1) * error k i) +
          2^k * quarticTailPrice t (p 0) (p 1) (p 2) (p 3)) * (‖u‖ * ‖w‖) := by
        simp only [E₀, add_mul, Finset.sum_mul, mul_assoc]
      _ ≤ comparisonPrice * (‖u‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_right (pc k hk) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = _ := by ring

/-- Construct the comparison and placement inputs for a block directly on
its coupled smoothing. The same four fields determine the undifferentiated
position, the high native velocity and the full comparison return. -/
theorem quartic_operation_on_smoothed_pair [Fintype ι]
    (A : TransferAtlas n M ι) (b : TransferBlock) (r m : ℕ) (hm : b.grade ≤ m)
    (g : MetricData) (Fstar W : M → Y) (hstar : ContMDiff IM IY ∞ Fstar)
    (hW : ContMDiff IM IY ∞ W) (Φ : Fin 4 → M → Y) (smooth : ∀ i, ContMDiff IM IY ∞ (Φ i))
    (e : OpenPartialHomeomorph M X) (he : e ∈ IsManifold.maximalAtlas IM ∞ M) (z : X) (hz : z ∈ e.target)
    {t μ h u β K L : ℝ} (ht : t^2 = h) (hh : 0 < h) (h1 : h ≤ 1)
    (hβ : 2 * β ≤ blockExponent r / 4096) (hK : 0 ≤ K)
    (p : Fin 4 → ℝ) (hp : ∀ i, 0 ≤ p i) (cost : ℕ → Fin 4 → ℝ)
    (pv : 4 * K ≤ b.velocityPrice) (pc : 4 * L + 2^m * (10 * K^2) ≤ b.comparisonPrice) :
    let v := h ^ (blockExponent r + 2 * β)
    let demand := originalTransferDemand g (installedPosition Fstar W μ) μ h
    let pair := smoothedCorrectionPair b.grade (u * h ^ b.ε) A.part A.chart A.cutoff W demand
    let Fs := installedPosition Fstar pair.1 μ
    let V := quarticPosition t (Φ 0) (Φ 1) (Φ 2) (Φ 3)
    (∀ i : Fin 4, |t| ^ (i.val + 1) * p i ≤
      K * (h ^ (((i.val : ℝ) + 1) / 2 - 1 / 40) * v ^ (-3 * (i.val : ℝ) / 2))) →
    (∀ i, ‖Φ i (e.symm z)‖ ≤ p i) →
    (∀ i, NativeVelocityTable (m+2) e.target z v (Φ i ∘ (e.symm : X → M)) (p i)) →
    (∀ k ≤ m, ∀ i : Fin 4, |t|^(i.val+1) * cost k i ≤ L * h ^ (2 + 1 / 8 : ℝ)) →
    (∀ k ≤ m, ∀ i a d, ContDiffWithinAt ℝ k (materialTensorComponent (e.symm : X → M)
      (quarticDefectCoefficient μ pair.2 Fs (Φ 0) (Φ 1) (Φ 2) (Φ 3) i) a d) e.target z) →
    (∀ k ≤ m, ∀ i a d, v^k * ‖iteratedFDerivWithin ℝ k (materialTensorComponent (e.symm : X → M)
      (quarticDefectCoefficient μ pair.2 Fs (Φ 0) (Φ 1) (Φ 2) (Φ 3) i) a d) e.target z‖ ≤
        cost k i * (‖a‖ * ‖d‖)) →
    ‖V (e.symm z)‖ ≤ b.velocityPrice * h ^ (2 / 5 : ℝ) ∧
      ExitCorrectionAt A b m g Fstar W V μ h u v e z ∧
      TransferCorrectionAt A b g Fstar W V μ h u v e z := by
  intro v demand pair Fs V price point vel low reg bound
  have hv : 0 < v := Real.rpow_pos_of_pos hh _
  have books := quartic_prices_of_degree_bounds hh h1 hK t p hp
    (fun i ↦ (price i).trans (mul_le_mul_of_nonneg_left (quartic_coefficient_power r i hh h1 hβ) hK))
  have f0 : ContMDiff IM IY ∞ (installedPosition Fstar W μ) := hstar.add
    ((show ContDiff ℝ ∞ (fun y : Y ↦ μ • y) from contDiff_id.const_smul μ).contMDiff.comp hW)
  have hDemand := incoming_tensor_total_contMDiff g (installedPosition Fstar W μ) f0 hh.ne' demand
    (originalTransferDemand_spec g (installedPosition Fstar W μ) μ h hh)
  have spec := smoothedCorrectionPair_spec b.grade (u * h ^ b.ε) A.part A.chart A.maximal A.subordinate A.cutoff
    (fun i ↦ (A.regular i).1) (fun i ↦ (A.regular i).2.1) (fun i ↦ (A.regular i).2.2) W hW demand hDemand
  have hFs : ContMDiff IM IY ∞ Fs := hstar.add
    ((show ContDiff ℝ ∞ (fun y : Y ↦ μ • y) from contDiff_id.const_smul μ).contMDiff.comp spec.2.2.1)
  have hT := chartTensorField_contDiffOn e he pair.2.val spec.2.2.2
  have hvPrice := books.1.trans (mul_le_mul_of_nonneg_right pv (Real.rpow_nonneg hh.le (2/5 : ℝ)))
  have hPrice (k : ℕ) (hk : k ≤ m) :
      (∑ i : Fin 4, |t|^(i.val+1) * cost k i) + 2^k * quarticTailPrice t (p 0) (p 1) (p 2) (p 3) ≤
        b.comparisonPrice * h ^ (2 + 1 / 8 : ℝ) := by
    let H := h ^ (2 + 1 / 8 : ℝ)
    have hH : 0 ≤ H := Real.rpow_nonneg hh.le _
    have hs : (∑ i : Fin 4, |t|^(i.val+1) * cost k i) ≤ 4 * L * H := by
      calc
        _ ≤ ∑ _i : Fin 4, L * H := Finset.sum_le_sum fun i _ ↦ low k hk i
        _ = _ := by simp <;> ring
    calc
      _ ≤ 4 * L * H + 2^k * (10 * K^2 * H) :=
        add_le_add hs (mul_le_mul_of_nonneg_left books.2 (by positivity))
      _ ≤ 4 * L * H + 2^m * (10 * K^2 * H) := add_le_add_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk) (by positivity)) _
      _ = (4 * L + 2^m * (10 * K^2)) * H := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right pc hH
  have ret := quartic_material_full_return e he z hz m t μ v hv pair.2 Fs hFs Φ smooth hT p hp point vel
    cost reg bound (mul_nonneg b.comparisonPrice.property (Real.rpow_nonneg hh.le _)) hvPrice hPrice
  obtain ⟨hpos, hvel, hcmp⟩ := ret
  have hcomp (k : ℕ) (hk : k ≤ m) : v^k * ‖iteratedFDeriv ℝ k
      (chartTensorField e (comparisonResidual (I := IM) h μ pair.2 Fs V)) z‖ ≤
      b.comparisonPrice * h ^ (2 + 1 / 8 : ℝ) := by simpa only [ht] using hcmp k hk
  have high : ExitCorrectionAt A b m g Fstar W V μ h u v e z := ⟨hcomp, hvel⟩
  exact ⟨hpos, high, ExitCorrectionAt.current A b high hm⟩

#print axioms quartic_coefficient_power
#print axioms quartic_prices_of_degree_bounds
#print axioms quartic_material_full_return
#print axioms quartic_operation_on_smoothed_pair

/-- Produce the native windows used by the scheduler from the four
coefficient fields of each realized finite operation. The native coefficients
are the source-dilated, target-divided representatives of those actual
fields. The center and spatial scale remain fixed across the history. -/
def quartic_material_operation_windows {S : Type*} {x : M} (obs : MaterialObservation x)
    (inside : obs.window ⊆ obs.material.target) (s : {v : ℝ // 0 < v}) (μ : ℝ) (c : X)
    (raw : ℕ → S → S → Prop) (amplitude : S → ℝ) (β C : ℕ → ℝ)
    (t : ℕ → S → S → ℝ) (Φ : ℕ → S → S → Fin 4 → M → Y)
    (smooth : ∀ r p q, raw r p q → ∀ i, ContMDiff IM IY ∞ (Φ r p q i))
    (hβ : ∀ r, 2 * β r ≤ blockExponent r / 4096) :
    let affine := fun y : X ↦ c + (s : ℝ) • y
    let O := affine ⁻¹' obs.window
    let atom := fun r p q i (z : X) ↦ (s : ℝ)⁻¹ • Φ r p q i (obs.material.symm (affine z))
    let move := fun r p q ↦ quarticPosition (t r p q) (Φ r p q 0) (Φ r p q 1) (Φ r p q 2) (Φ r p q 3)
    (∀ r p q, raw r p q →
      0 < amplitude p ∧ amplitude p ≤ 1 ∧ ∀ z ∈ O, ∃ (K : ℝ) (price : Fin 4 → ℝ),
        0 ≤ K ∧ 4 * K ≤ C r ∧ (∀ i, 0 ≤ price i) ∧
        (∀ i, ‖atom r p q i z‖ ≤ price i) ∧
        (∀ i, NativeVelocityTable (Checks.outputGrade (blockExponent (r+1))+2) O z
          (amplitude p ^ (blockExponent r + 2 * β r)) (atom r p q i) (price i)) ∧
        (∀ i : Fin 4, |t r p q|^(i.val+1) * price i ≤ K *
          (amplitude p ^ (((i.val : ℝ)+1)/2-1/40) *
            (amplitude p ^ (blockExponent r + 2 * β r)) ^ (-3 * (i.val : ℝ)/2)))) →
    MaterialOperationWindows obs s μ raw move amplitude C β := by
  intro affine O atom move measured
  have haff : ContDiff ℝ ∞ affine := contDiff_const.add (contDiff_id.const_smul (s : ℝ))
  have hop : IsOpen O := obs.open_window.preimage haff.continuous
  have cancel (w : X) : affine ((s : ℝ)⁻¹ • (w - c)) = w := by
    dsimp only [affine]
    rw [smul_smul, mul_inv_cancel₀ s.property.ne', one_smul]
    abel
  refine ⟨c, O, hop, fun w hw ↦ (show affine ((s : ℝ)⁻¹ • (w-c)) ∈ obs.window by rwa [cancel]), ?_⟩
  intro r p q legal
  let a := Φ r p q
  let v := atom r p q
  let τ := t r p q
  let f := quarticPosition τ (v 0) (v 1) (v 2) (v 3)
  have hv (i : Fin 4) : ContDiffOn ℝ ∞ (v i) O := by
    have hf := ((smooth r p q legal i).comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas obs.maximal)).contDiffOn
    exact (hf.comp haff.contDiffOn (fun _ hz ↦ inside hz)).const_smul (s : ℝ)⁻¹
  have hreg : ContDiffOn ℝ ∞ f O :=
    ((((hv 0).const_smul τ).add ((hv 1).const_smul (τ^2))).add
      ((hv 2).const_smul (τ^3))).add ((hv 3).const_smul (τ^4))
  have actual (y : X) : f y = (s : ℝ)⁻¹ • move r p q (obs.material.symm (affine y)) := by
    simp only [f, move, v, atom, τ, quarticPosition, Pi.smul_apply, Pi.add_apply,
      smul_add, smul_comm (s : ℝ)⁻¹]
  obtain ⟨hp, hle, bounds⟩ := measured r p q legal
  have native (z : X) (hz : z ∈ O) :
      ‖f z‖ ≤ C r * amplitude p ^ (2/5 : ℝ) ∧
      ∀ k ≤ Checks.outputGrade (blockExponent (r+1))+2,
        (amplitude p ^ (blockExponent r + 2 * β r))^k *
          ‖iteratedFDeriv ℝ k (fderiv ℝ f) z‖ ≤ C r * amplitude p ^ (2/5 : ℝ) := by
    obtain ⟨K, P, hK, hcost, hP, pos, vel, book⟩ := bounds z hz
    have charge := (quartic_prices_of_degree_bounds hp hle hK τ P hP
      (fun i ↦ (book i).trans (mul_le_mul_of_nonneg_left (quartic_coefficient_power r i hp hle (hβ r)) hK))).1
    have final := charge.trans (mul_le_mul_of_nonneg_right hcost (Real.rpow_nonneg hp.le _))
    constructor
    · exact (norm_quarticPosition_le τ (v 0) (v 1) (v 2) (v 3) z).trans (le_trans (by gcongr <;> apply pos) final)
    · intro k hk
      have jet := weighted_quarticPosition_velocity_jet_le hop hz τ (Real.rpow_nonneg hp.le _)
        (velocity_lower (vel 0) hk) (velocity_lower (vel 1) hk)
        (velocity_lower (vel 2) hk) (velocity_lower (vel 3) hk)
      change _ * ‖iteratedFDerivWithin ℝ k (fderivWithin ℝ f O) O z‖ ≤ _ at jet
      rw [norm_open_velocity f k hop hz, ← norm_iteratedFDeriv_fderiv] at jet
      exact jet.trans final
  refine ⟨f, hreg, ?_, fun z hz ↦ (native z hz).1, fun z hz ↦ (native z hz).2⟩
  intro w _
  change μ • move r p q (obs.material.symm w) =
    ((s : ℝ) * μ) • f ((s : ℝ)⁻¹ • (w - c))
  rw [actual, cancel, smul_smul, show ((s : ℝ) * μ) * (s : ℝ)⁻¹ = μ by field_simp]

#print axioms quartic_material_operation_windows

end CriticalEmbedding.Convergence
end
