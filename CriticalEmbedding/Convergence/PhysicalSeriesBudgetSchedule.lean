import CriticalEmbedding.Convergence.PrefixBudget
import CriticalEmbedding.Convergence.ScaleDecay
import CriticalEmbedding.Endpoint.ChartBuffer
import CriticalEmbedding.Endpoint.NativeHeightBudget
import CriticalEmbedding.Endpoint.ScheduledNativeSeries

/-! The velocity, block entrances, and height of the same physical displacement
in manuscript lines 3349–3369, 3570–3590 and 3636–3715. -/

noncomputable section

open Filter Manifold Bundle Set Topology GlobalEmbedding.Offline
open scoped ContDiff BigOperators NNReal ENNReal

namespace CriticalEmbedding.Convergence

/-- Remove the outgoing weights from the actual velocity table. At order zero
the correction's separate placement estimate is essential. At order `k+1`
the velocity table pays for exactly `k` inverse outgoing widths. -/
theorem native_placement_of_finite_velocity {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : X → Y) (z : X) (r : ℕ) {β h C : ℝ}
    (hβ₀ : 0 ≤ β) (hβ : 2 * β ≤ blockExponent r / 4096)
    (hp : 0 < h) (h₁ : h ≤ 1) (hC : 0 ≤ C)
    (value : ‖f z‖ ≤ C * h ^ (2 / 5 : ℝ))
    (velocity : ∀ i ≤ Checks.outputGrade (blockExponent (r + 1)) + 2,
      (h ^ (blockExponent r + 2 * β)) ^ i * ‖iteratedFDeriv ℝ i (fderiv ℝ f) z‖ ≤
        C * h ^ (2 / 5 : ℝ)) :
    ∀ k ≤ Checks.observedGrade (blockExponent r),
      ‖iteratedFDeriv ℝ k f z‖ ≤ C * h ^ (1 / 3 : ℝ) := by
  intro k hk
  cases k with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact value.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hp h₁ (by norm_num)) hC)
  | succ i =>
    let A := blockExponent r + 2 * β
    have hA : 0 ≤ A := by dsimp [A]; linarith only [blockExponent_pos r, hβ₀]
    have hi : i ≤ Checks.observedGrade (blockExponent r) := by omega
    have hmax := observedGrade_le_nextOutput r
    have hv := velocity i (by omega)
    rw [norm_iteratedFDeriv_fderiv] at hv
    have hpos : 0 < (h ^ A) ^ i := pow_pos (Real.rpow_pos_of_pos hp _) _
    have hcost : ‖iteratedFDeriv ℝ (i + 1) f z‖ ≤ C * h ^ (2 / 5 : ℝ) / (h ^ A) ^ i :=
      (le_div_iff₀ hpos).mpr (by simpa only [A, mul_comm ‖iteratedFDeriv ℝ (i+1) f z‖] using hv)
    have hB : (0 : ℝ) ≤ blockExponent r * ((64 / 129) * (1 + 1 / 4096)) :=
      mul_nonneg (blockExponent_pos r).le (by norm_num)
    have hgrade := (operation_decay_powers (B := 0) hp h₁ hβ₀ hβ hB).2.2.2
    have hexp : A * (i : ℝ) ≤ A * (Checks.observedGrade (blockExponent r) : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hi) hA
    calc
      _ ≤ C * h ^ (2 / 5 : ℝ) / (h ^ A) ^ i := hcost
      _ = C * h ^ ((2 / 5 : ℝ) - A * i) := by
        rw [Real.rpow_sub hp, Real.rpow_mul hp.le, Real.rpow_natCast]
        ring
      _ ≤ C * h ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_ge hp h₁ (sub_le_sub_left hexp _)).trans hgrade) hC

/-- Entrance amplitudes below this positive threshold pay for arbitrarily many
repetitions. A scheduler may take the minimum with its other entry thresholds. -/
def movementThreshold (C ρ : ℝ) (hρ : 0 < ρ) (r : ℕ) : ℝ :=
  Classical.choose (exists_block_budget_threshold C
    (show 0 < movementQuota ρ r by unfold movementQuota; positivity))

theorem movementThreshold_spec (C ρ : ℝ) (hρ : 0 < ρ) (r : ℕ) :
    0 < movementThreshold C ρ hρ r ∧ movementThreshold C ρ hρ r < 1 ∧
    ∀ x : ℝ, 0 < x → x ≤ movementThreshold C ρ hρ r →
      C * x ^ (1 / 3 : ℝ) / (1 - x ^ ((1 / 3 : ℝ) * (65 / 32 - 1))) ≤ movementQuota ρ r :=
  Classical.choose_spec (exists_block_budget_threshold C
    (show 0 < movementQuota ρ r by unfold movementQuota; positivity))

/-- The total of the manuscript's quotas is exactly one quarter of the
reserved radius, independently of the actual block lengths. -/
theorem hasSum_movementQuota (ρ : ℝ) : HasSum (movementQuota ρ) (ρ / 4) := by
  have h := (hasSum_geometric_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) < 1 by norm_num)).mul_left (ρ / 8)
  convert h using 1 <;> first | rfl | norm_num <;> ring

/-- One charge, with its actual finite blocks, total and summability. -/
theorem scheduled_movement_budget (entry : ℕ → ℕ) (he : StrictMono entry) (hz : entry 0 = 0)
    (h C : ℕ → ℝ) (h₀ : 0 < h 0) (h₁ : h 0 < 1)
    (next : ∀ j, h (j + 1) = h j ^ (65 / 32 : ℝ)) (hC : ∀ r, 0 ≤ C r)
    (ρ : ℝ) (hρ : 0 < ρ) (entrance : ∀ r, h (entry r) ≤ movementThreshold (C r) ρ hρ r) :
    let t := fun j ↦ C (stageIndex entry j) * h j ^ (1 / 3 : ℝ)
    0 ≤ t ∧ (∀ r, ∑ j ∈ Finset.Ico (entry r) (entry (r+1)), t j ≤ movementQuota ρ r) ∧
      Summable t ∧ (∑' j, t j) ≤ ρ / 4 := by
  intro t
  have hp (j : ℕ) : 0 < h j := by
    rw [amplitude_closed_form h h₀ next j]
    exact Real.rpow_pos_of_pos h₀ _
  obtain ⟨ht, hblock⟩ := Endpoint.scheduled_control_bounds entry he hz h C (movementQuota ρ)
    h₀ h₁ next hC (fun r ↦ (movementThreshold_spec (C r) ρ hρ r).2.2 _ (hp _) (entrance r))
  have hquota := hasSum_movementQuota ρ
  obtain ⟨hs, htotal⟩ := Endpoint.tsum_le_of_finite_block_quotas t (movementQuota ρ)
    (fun r ↦ Finset.Ico (entry r) (entry (r+1))) ht hquota.summable
    (Endpoint.scheduled_block_cover entry he hz) hblock
  exact ⟨ht, hblock, hs, htotal.trans_eq hquota.tsum_eq⟩

universe u
variable {n N : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (E n) M]
local notation "IM" => 𝓘(ℝ, E n)
local notation "V" => E (criticalDim n)
local notation "IV" => 𝓘(ℝ, V)

/-- A material coordinate neighborhood fixed before the physical scales,
block constants, and corrections are selected. -/
structure MaterialObservation (x : M) where
  material : OpenPartialHomeomorph M (E n)
  maximal : material ∈ IsManifold.maximalAtlas IM ∞ M
  source_mem : x ∈ material.source
  window : Set (E n)
  open_window : IsOpen window
  center_mem : material x ∈ window

/-- The raw finite estimate on the native representative of the actual global
increment. The native window and center are allowed to depend on the physical
scale. The same `native j` occurs in placement, velocity and representation. -/
structure MaterialVelocityTable {x : M} (obs : MaterialObservation x)
    (U : ℕ → M → E N) (s : {v : ℝ // 0 < v}) (μ : ℝ)
    (stage : ℕ → ℕ) (h C β : ℕ → ℝ) where
  c : E n
  domain : Set (E n)
  open_domain : IsOpen domain
  scaled : MapsTo (fun z ↦ (s : ℝ)⁻¹ • (z - c)) obs.window domain
  native : ℕ → E n → E N
  smooth : ∀ j, ContDiffOn ℝ ∞ (native j) domain
  represents : ∀ j, EqOn (U j ∘ obs.material.symm)
    (fun z ↦ ((s : ℝ) * μ) • native j ((s : ℝ)⁻¹ • (z - c))) obs.window
  placement : ∀ j z, z ∈ domain → ‖native j z‖ ≤ C (stage j) * h j ^ (2 / 5 : ℝ)
  velocity : ∀ j z, z ∈ domain → ∀ i ≤ Checks.outputGrade (blockExponent (stage j + 1)) + 2,
    (h j ^ (blockExponent (stage j) + 2 * β (stage j))) ^ i *
      ‖iteratedFDeriv ℝ i (fderiv ℝ (native j)) z‖ ≤ C (stage j) * h j ^ (2 / 5 : ℝ)

variable [IsManifold IM ∞ M]

/-- A fixed physical atlas receives every order of the same sequence. The
order-dependent physical factors in `chartJets_of_material_atlas` are
`(s * μ) * (s⁻¹)^i` times the bounded material transition costs. -/
theorem chart_jets_of_scheduled_velocity
    (obs : ∀ x : M, MaterialObservation x) (U : ℕ → M → E N)
    (s : {v : ℝ // 0 < v}) (μ : ℝ) (hμ : 0 ≤ μ)
    (entry : ℕ → ℕ) (he : StrictMono entry) (hz : entry 0 = 0)
    (h C β : ℕ → ℝ) (hp : ∀ j, 0 < h j) (h₁ : ∀ j, h j ≤ 1)
    (hC : ∀ r, 0 ≤ C r) (hβ₀ : ∀ r, 0 ≤ β r) (hβ : ∀ r, 2 * β r ≤ blockExponent r / 4096)
    (table : ∀ x, MaterialVelocityTable (obs x) U s μ (stageIndex entry) h C β) :
    ∀ x : M, ∃ W : Set (E n), IsOpen W ∧ extChartAt IM x x ∈ W ∧
      (∀ j, ContDiffOn ℝ ∞ (U j ∘ (extChartAt IM x).symm) W) ∧
      (∀ k : ℕ, ∃ D : ℝ, ∀ r, k ≤ Checks.observedGrade (blockExponent r) →
        ∀ j ∈ Finset.Ico (entry r) (entry (r+1)), ∀ y ∈ W,
        ‖iteratedFDerivWithin ℝ k (U j ∘ (extChartAt IM x).symm) W y‖ ≤
          D * (C (stageIndex entry j) * h j ^ (1 / 3 : ℝ))) := by
  intro x
  let a := obs x
  let v := table x
  apply Endpoint.chartJets_of_material_atlas x a.material a.maximal a.source_mem U v.native s μ hμ
    v.c a.open_window a.center_mem v.open_domain v.scaled v.smooth v.represents
    (fun j ↦ C (stageIndex entry j) * h j ^ (1 / 3 : ℝ))
    (fun j ↦ mul_nonneg (hC _) (Real.rpow_nonneg (hp j).le _))
    (fun r ↦ Finset.Ico (entry r) (entry (r+1))) (fun r ↦ Checks.observedGrade (blockExponent r))
  intro k
  refine ⟨1, ?_⟩
  intro r hk j hj z hdom
  have hstage := (stageIndex_eq_iff entry he hz j r).mpr (Finset.mem_Ico.mp hj)
  rw [one_mul]
  exact native_placement_of_finite_velocity (v.native j) z (stageIndex entry j)
    (hβ₀ _) (hβ _) (hp j) (h₁ j) (hC _) (v.placement j z hdom) (v.velocity j z hdom)
    k (hstage.symm ▸ hk)

/-- Choose the height price from material windows and the auxiliary metric
before choosing the radius, scales, operations or their constants. The two
orders use their respective physical factors `s * μ` and `μ`. -/
theorem exists_material_velocity_height_price [CompactSpace M]
    (auxiliary : Reference.Draft.Metric n M) (obs : ∀ x : M, MaterialObservation x) (N : ℕ) :
    ∃ price : ℝ, 0 < price ∧
      ∀ (U : ℕ → M → E N) (s : {v : ℝ // 0 < v}) (μ : ℝ), 0 ≤ μ →
      ∀ (stage : ℕ → ℕ) (h C β : ℕ → ℝ), (∀ j, 0 < h j) → (∀ j, h j ≤ 1) →
      (∀ r, 0 ≤ C r) → (∀ x, MaterialVelocityTable (obs x) U s μ stage h C β) →
      letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
      ∀ j x, let t := C (stage j) * h j ^ (1 / 3 : ℝ)
        ‖U j x‖ ≤ price * (((s : ℝ) * μ) * t) ∧
        ∀ v : TangentSpace IM x, ‖mfderiv IM 𝓘(ℝ, E N) (U j) x v‖ₑ ≤
          ENNReal.ofReal (price * (μ * t)) * ‖v‖ₑ := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  choose K _ hcenter _ hback hmap hreg T _ htrans using fun x ↦
    Endpoint.exists_compact_chart_buffer x (obs x).material (obs x).maximal (obs x).source_mem
      (obs x).open_window (obs x).center_mem
  obtain ⟨price, hprice, hbound⟩ := Endpoint.exists_physical_chart_operator_bound auxiliary
    (fun x ↦ interior (K x)) (fun _ ↦ 1) (fun x ↦ T x 1) (fun _ ↦ isOpen_interior) hcenter N
  refine ⟨price, hprice, ?_⟩
  intro U s μ hμ stage h C β hp h₁ hC table j x
  let t := C (stage j) * h j ^ (1 / 3 : ℝ)
  have ht : 0 ≤ t := mul_nonneg (hC _) (Real.rpow_nonneg (hp j).le _)
  have hraw : C (stage j) * h j ^ (2 / 5 : ℝ) ≤ t := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge (hp j) (h₁ j) (by norm_num)) (hC _)
  have member : Endpoint.HasPhysicalChartBounds (fun y ↦ interior (K y)) (fun _ ↦ 1)
      (fun y ↦ T y 1) (U j) (((s : ℝ) * μ) * t) (μ * t) := by
    refine ⟨mul_nonneg (mul_nonneg s.property.le hμ) ht, mul_nonneg hμ ht, ?_⟩
    intro y z hz
    let a := obs y
    let v := table y
    let transition := a.material ∘ (extChartAt IM y).symm
    let w := (s : ℝ)⁻¹ • (transition z - v.c)
    have hw : w ∈ v.domain := v.scaled (hmap y (interior_subset hz))
    have hid : U j ∘ (extChartAt IM y).symm =ᶠ[𝓝 z]
        fun p ↦ ((s : ℝ) * μ) • v.native j ((s : ℝ)⁻¹ • (transition p - v.c)) := by
      filter_upwards [isOpen_interior.mem_nhds hz] with p hpin
      exact (congrArg (U j) (a.material.left_inv (hback y (interior_subset hpin))).symm).trans
        (v.represents j (hmap y (interior_subset hpin)))
    have hT : ‖fderiv ℝ transition z‖ ≤ T y 1 := by
      simpa only [norm_iteratedFDeriv_one] using htrans y 1 z (interior_subset hz)
    have hD : ‖fderiv ℝ (v.native j) w‖ ≤ C (stage j) * h j ^ (2 / 5 : ℝ) := by
      simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using
        v.velocity j w hw 0 (Nat.zero_le _)
    have est := Endpoint.native_germ_value_and_derivative
      (U j ∘ (extChartAt IM y).symm) (v.native j) transition v.c z
      (t := t) (A := 1) (B := 1) s.property hμ hid
      (((hreg y).contDiffAt (isOpen_interior.mem_nhds hz)).differentiableAt (by simp)) hT
      (((v.smooth j).contDiffAt (v.open_domain.mem_nhds hw)).differentiableAt (by simp))
      (by simpa only [one_mul] using (v.placement j w hw).trans hraw)
      (by simpa only [one_mul] using hD.trans hraw)
    simpa only [one_mul] using est
  exact ⟨(hbound _ _ _ member x).1, (hbound _ _ _ member x).2.2⟩

/-- The fixed-chart divided residual controls the original prescribed metric in
a basis of each actual tangent space. This is the remaining metric input of
the increment-budget endpoint. -/
theorem original_basis_bounds_of_fixed_chart
    (g : Reference.Draft.Metric n M) (F : ℕ → M → V) (μ : ℝ) (hμ : 0 < μ)
    (h : ℕ → ℝ) (hp : ∀ j, 0 < h j) (hres : Endpoint.FixedChartResidualBounds g F μ h) :
    ∀ x : M, ∃ b : Module.Basis (Fin n) ℝ (TangentSpace IM x),
      ∀ i k, ∃ C : ℝ, ∀ᶠ j in atTop,
        ‖Installation.originalResidual g (F j) x (b i) (b k)‖ ≤ (μ ^ 2 * h j) * C := by
  intro x
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map (tangentSpaceCastModel IM x).symm.toLinearEquiv
  obtain ⟨e, he, hx, hcomponents⟩ := hres x
  refine ⟨b, ?_⟩
  intro i k
  obtain ⟨C, hc⟩ := tangent_eventually_bound_of_chartComponents (physicalDividedResidual g F μ h)
    e he x hx hcomponents (b i) (b k)
  refine ⟨C, hc.mono fun j hj ↦ ?_⟩
  have hw : 0 ≤ μ ^ 2 * h j := mul_nonneg (sq_nonneg _) (hp j).le
  calc
    _ = (μ ^ 2 * h j) * ‖physicalDividedResidual g F μ h j x (b i) (b k)‖ := by
      conv_lhs => rw [Endpoint.originalResidual_eq_smul_normalized g (F j) μ (h j) hμ (hp j) x]
      simpa only [LinearMap.smul_apply, smul_eq_mul, norm_mul, Real.norm_of_nonneg hw]
    _ ≤ _ := mul_le_mul_of_nonneg_left hj hw

/-- From the finite velocity estimates of the corrections actually installed,
price and sum all the endpoint budgets. The radius and every operation come
after the atlas price. The displayed margins use the distinct physical prices
for first derivatives and for values; the height at time zero is the installed
height. The residual and the series concern exactly the same physical maps. -/
theorem exists_price_for_scheduled_physical_embedding [CompactSpace M] [T2Space M]
    (g auxiliary : Reference.Draft.Metric n M) (obs : ∀ x : M, MaterialObservation x) :
    ∃ price : ℝ, 0 < price ∧
      ∀ (ρ : ℝ) (hρ : 0 < ρ)
        (entry : ℕ → ℕ) (he : StrictMono entry) (hz : entry 0 = 0)
        (h C β : ℕ → ℝ) (h₀ : 0 < h 0) (h₁ : h 0 < 1)
        (next : ∀ j, h (j + 1) = h j ^ (65 / 32 : ℝ)) (hC : ∀ r, 0 ≤ C r)
        (hβ₀ : ∀ r, 0 ≤ β r) (hβ : ∀ r, 2 * β r ≤ blockExponent r / 4096)
        (entrance : ∀ r, h (entry r) ≤ movementThreshold (C r) ρ hρ r)
        (s : {v : ℝ // 0 < v}) (μ : ℝ) (hμ : 0 < μ)
        (F U : ℕ → M → V) (step : ∀ j x, F (j + 1) x = F j x + U j x)
        (smooth₀ : ContMDiff IM IV ∞ (F 0))
        (table : ∀ x, MaterialVelocityTable (obs x) U s μ (stageIndex entry) h C β)
        (residual : Endpoint.FixedChartResidualBounds g F μ h)
        {a : ℕ} (project : V →L[ℝ] E a) {cb db : ℝ},
        letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
        Reference.Draft.heightMargins (fun x ↦ project (F 0 x))
          (fun x y ↦ (riemannianEDist IM x y).toReal) cb db →
        ‖project‖ * (price * μ * (ρ / 4)) < cb →
        2 * (‖project‖ * (price * ((s : ℝ) * μ) * (ρ / 4))) < db →
        let P := fun x ↦ F 0 x + ∑' j, U j x
        ContMDiff IM IV ∞ P ∧ IsEmbedding P ∧
          (∀ x : M, Function.Injective (mfderiv IM IV P x)) ∧
          GlobalEmbedding.Paper.inducedMetric (I := IM) P = (fun x ↦ (g.inner x).toLinearMap₁₂) := by
  obtain ⟨price, hprice, physical⟩ := exists_material_velocity_height_price auxiliary obs (criticalDim n)
  refine ⟨price, hprice, ?_⟩
  intro ρ hρ entry he hz h C β h₀ h₁ next hC hβ₀ hβ entrance s μ hμ F U step smooth₀
    table residual a project cb db
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  intro hb hchord hvalue
  let t := fun j ↦ C (stageIndex entry j) * h j ^ (1 / 3 : ℝ)
  have hp (j : ℕ) : 0 < h j := by
    rw [amplitude_closed_form h h₀ next j]
    exact Real.rpow_pos_of_pos h₀ _
  have hle (j : ℕ) : h j ≤ 1 := by
    rw [amplitude_closed_form h h₀ next j]
    exact Real.rpow_le_one h₀.le h₁.le (by positivity)
  obtain ⟨ht, hblock, hsum, htotal⟩ :=
    scheduled_movement_budget entry he hz h C h₀ h₁ next hC ρ hρ entrance
  have hjet := chart_jets_of_scheduled_velocity obs U s μ hμ.le entry he hz
    h C β hp hle hC hβ₀ hβ table
  have prices := physical U s μ hμ.le (stageIndex entry) h C β hp hle hC table
  let deriv := fun j ↦ (price * μ * t j).toNNReal
  let val := fun j ↦ price * ((s : ℝ) * μ) * t j
  have hd (j : ℕ) : (deriv j : ℝ) = price * μ * t j :=
    Real.coe_toNNReal _ (mul_nonneg (mul_nonneg hprice.le hμ.le) (ht j))
  have hs : Summable t := hsum
  have hdSum : Summable (fun j ↦ (deriv j : ℝ)) := by
    simpa only [hd] using hs.mul_left (price * μ)
  have hvSum : Summable val := hs.mul_left (price * ((s : ℝ) * μ))
  have hdTotal : (∑' j, (deriv j : ℝ)) ≤ price * μ * (ρ / 4) := by
    simp only [hd, hs.tsum_mul_left]
    exact mul_le_mul_of_nonneg_left htotal (mul_nonneg hprice.le hμ.le)
  have hvTotal : (∑' j, val j) ≤ price * ((s : ℝ) * μ) * (ρ / 4) := by
    rw [show (∑' j, val j) = (price * ((s : ℝ) * μ)) * ∑' j, t j from hs.tsum_mul_left _]
    exact mul_le_mul_of_nonneg_left htotal (mul_nonneg hprice.le (mul_nonneg s.property.le hμ.le))
  exact Endpoint.physicalSeries_embedding_of_derivative_budgets g auxiliary F U step smooth₀
    t (movementQuota ρ) (fun r ↦ Finset.Ico (entry r) (entry (r+1))) blockExponent
    blockExponent_zero blockExponent_succ ht (hasSum_movementQuota ρ).summable
    (Endpoint.scheduled_block_cover entry he hz) hblock hjet μ hμ h h₀ h₁ next
    (original_basis_bounds_of_fixed_chart g F μ hμ h hp residual) project deriv val
    (fun j ↦ mul_nonneg (mul_nonneg hprice.le (mul_nonneg s.property.le hμ.le)) (ht j))
    hdSum hvSum (mul_le_mul_of_nonneg_left hdTotal (norm_nonneg _))
    (mul_le_mul_of_nonneg_left hvTotal (norm_nonneg _))
    (fun j x ↦ by simpa only [val, mul_assoc] using (prices j x).1) hb hchord hvalue
    (fun j x v ↦ by
      change _ ≤ ENNReal.ofReal (price * μ * t j) * ‖v‖ₑ
      simpa only [mul_assoc] using (prices j x).2 v)

#print axioms native_placement_of_finite_velocity
#print axioms scheduled_movement_budget
#print axioms chart_jets_of_scheduled_velocity
#print axioms exists_material_velocity_height_price
#print axioms original_basis_bounds_of_fixed_chart
#print axioms exists_price_for_scheduled_physical_embedding

end CriticalEmbedding.Convergence
end
