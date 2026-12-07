import CriticalEmbedding.Convergence.ManifoldScalarSmoothing
import CriticalEmbedding.Convergence.PhysicalSeriesBudgetSchedule
import CriticalEmbedding.Convergence.UnsmoothedPhysicalMetricLimit
import CriticalEmbedding.Endpoint.PhysicalAssembly

/-!
# Physical jets from moving material observations

The finite atlas and its compact observation bodies are the atlas used for
smoothing. A single actual increment can use different material charts and
different native centers at different observation points. The chart index,
center, domain, and native representative can all change again at the next
operation. Only an equality of germs is needed to differentiate the update.

At each preferred chart we shrink once to handle all material charts that can
occur there. Every derivative order of their transitions is bounded there.
The low-order intrinsic price is fixed before the spatial scale, amplitude
or physical increments. The high-order constants can use the fixed spatial
scale of the attained sequence.
-/

noncomputable section

open Manifold Bundle Filter Set Topology GlobalEmbedding.Offline
open scoped ContDiff BigOperators NNReal ENNReal

namespace CriticalEmbedding.Endpoint

open Convergence.Smoothing

universe u v

variable {n N : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]

local notation "X" => E n
local notation "IM" => 𝓘(ℝ, X)
local notation "V" => E (criticalDim n)
local notation "IV" => 𝓘(ℝ, V)

/-- A single preferred neighborhood serves every derivative order and every
eligible material chart. A chart whose closed observation body misses the
center is excluded on that neighborhood, even when its source closure meets
the center. Positive membership also supplies a smooth neighborhood of the
transition through the point in question. -/
theorem finite_atlas_transition_jets {ι : Type v} [Finite ι]
    (atlas : ι → OpenPartialHomeomorph M X) (smooth : ∀ i, atlas i ∈ IsManifold.maximalAtlas IM ∞ M)
    (body : ι → Set M) (closed : ∀ i, IsClosed (body i)) (source : ∀ i, body i ⊆ (atlas i).source)
    (x : M) :
    ∃ W : Set X, IsOpen W ∧ extChartAt IM x x ∈ W ∧ W ⊆ (chartAt X x).target ∧
      ∃ T : ℕ → ℝ, (∀ k, 0 ≤ T k) ∧ ∀ z ∈ W, ∀ i, (extChartAt IM x).symm z ∈ body i →
        let f := atlas i ∘ (extChartAt IM x).symm
        (∃ O : Set X, IsOpen O ∧ z ∈ O ∧ ContDiffOn ℝ ∞ f O) ∧
        ∀ k, ‖iteratedFDeriv ℝ k f z‖ ≤ T k := by
  classical
  letI := Fintype.ofFinite ι
  let base := extChartAt IM x x
  let back := (extChartAt IM x).symm
  let f (i : ι) := atlas i ∘ back
  let good (i : ι) (T : ℕ → ℝ) := {z : X | back z ∈ body i →
    (∃ O : Set X, IsOpen O ∧ z ∈ O ∧ ContDiffOn ℝ ∞ (f i) O) ∧
      ∀ k, ‖iteratedFDeriv ℝ k (f i) z‖ ≤ T k}
  have localPrice (i : ι) : ∃ T : ℕ → ℝ, (∀ k, 0 ≤ T k) ∧ good i T ∈ 𝓝 base := by
    by_cases hxi : x ∈ body i
    · obtain ⟨K, _, hK, _, _, _, hreg, T, hT, hjet⟩ := exists_compact_chart_buffer
        x (atlas i) (smooth i) (source i hxi) isOpen_univ (mem_univ _)
      refine ⟨T, hT, ?_⟩
      filter_upwards [isOpen_interior.mem_nhds hK] with z hz
      exact fun _ ↦ ⟨⟨interior K, isOpen_interior, hz, hreg⟩,
        fun k ↦ hjet k z (interior_subset hz)⟩
    · have havoid : back base ∈ (body i)ᶜ := by
        change (extChartAt IM x).symm (extChartAt IM x x) ∉ body i
        rwa [extChartAt_to_inv]
      refine ⟨fun _ ↦ 0, fun _ ↦ le_rfl, ?_⟩
      have hnear : back ⁻¹' (body i)ᶜ ∈ 𝓝 base :=
        (continuousAt_extChartAt_symm (I := IM) x).preimage_mem_nhds
          ((closed i).isOpen_compl.mem_nhds havoid)
      filter_upwards [hnear] with z hz
      exact fun h ↦ (hz h).elim
  choose D hD hnear using localPrice
  have hall : {z : X | ∀ i, z ∈ good i (D i)} ∈ 𝓝 base := eventually_all.mpr hnear
  have hbase : base ∈ (chartAt X x).target := (chartAt X x).map_source (mem_chart_source _ _)
  obtain ⟨W, hW, hopen, hx⟩ := mem_nhds_iff.mp
    (Filter.inter_mem ((chartAt X x).open_target.mem_nhds hbase) hall)
  refine ⟨W, hopen, hx, fun z hz ↦ (hW hz).1, fun k ↦ ∑ i, D i k,
    fun k ↦ Finset.sum_nonneg (fun i _ ↦ hD i k), ?_⟩
  intro z hz i hi
  obtain ⟨hreg, hjet⟩ := (hW hz).2 i hi
  exact ⟨hreg, fun k ↦ (hjet k).trans (Finset.single_le_sum
    (fun i _ ↦ hD i k) (Finset.mem_univ i))⟩

/-- A local velocity table attached to an actual physical germ at p.
The final derivative is the derivative of the same native function whose
values occur in the representation. The closed body identifies a permissible
material chart for comparison throughout the fixed atlas. -/
structure MovingVelocityGerm {ι : Type v} (atlas : ι → OpenPartialHomeomorph M X)
    (body : ι → Set M) (u : M → E N) (s : {r : ℝ // 0 < r}) (μ : ℝ)
    (r : ℕ) (h C β : ℝ) (p : M) where
  chart : ι
  member : p ∈ body chart
  center : X
  native : X → E N
  domain : Set X
  open_domain : IsOpen domain
  observed : (s : ℝ)⁻¹ • (atlas chart p - center) ∈ domain
  smooth : ContDiffOn ℝ ∞ native domain
  represents : u =ᶠ[𝓝 p] fun y ↦ ((s : ℝ) * μ) • native ((s : ℝ)⁻¹ • (atlas chart y - center))
  placement : ‖native ((s : ℝ)⁻¹ • (atlas chart p - center))‖ ≤ C * h ^ (2 / 5 : ℝ)
  velocity : ∀ i ≤ Convergence.Checks.outputGrade (Convergence.blockExponent (r + 1)) + 2,
    (h ^ (Convergence.blockExponent r + 2 * β)) ^ i *
      ‖iteratedFDeriv ℝ i (fderiv ℝ native) ((s : ℝ)⁻¹ • (atlas chart p - center))‖ ≤
        C * h ^ (2 / 5 : ℝ)

/-- Pull the germ back to the preferred coordinate. This uses continuity only
on the chart target, where the inverse coordinate map is a true inverse. -/
theorem MovingVelocityGerm.preferred {ι : Type v} {atlas : ι → OpenPartialHomeomorph M X}
    {body : ι → Set M} {u : M → E N} {s : {r : ℝ // 0 < r}} {μ h C β : ℝ} {r : ℕ}
    (x : M) {z : X} (hz : z ∈ (chartAt X x).target)
    (G : MovingVelocityGerm atlas body u s μ r h C β ((extChartAt IM x).symm z)) :
    u ∘ (extChartAt IM x).symm =ᶠ[𝓝 z] fun y ↦ ((s : ℝ) * μ) •
      G.native ((s : ℝ)⁻¹ • ((atlas G.chart ∘ (extChartAt IM x).symm) y - G.center)) := by
  have hc : ContinuousAt (extChartAt IM x).symm z :=
    (chartAt X x).symm.continuousOn.continuousAt ((chartAt X x).open_target.mem_nhds hz)
  exact G.represents.comp_tendsto hc.tendsto

/-- At order k the same scaled native germ and the same actual transition
control the entire composite jet. Shrinking for this computation may depend
on the germ; only the derivative bounds at the observed point enter the
constant. The common width factor is the largest one through order k. -/
theorem moving_germ_jet_le {u : X → E N} (native : X → E N) (f : X → X)
    (c z : X) (s : {r : ℝ // 0 < r}) (μ : ℝ) (hμ : 0 ≤ μ) (O Q : Set X)
    (hO : IsOpen O) (hQ : IsOpen Q) (hz : z ∈ Q)
    (hw : (s : ℝ)⁻¹ • (f z - c) ∈ O) (hn : ContDiffOn ℝ ∞ native O)
    (hf : ContDiffOn ℝ ∞ f Q)
    (hgerm : u =ᶠ[𝓝 z] fun y ↦ ((s : ℝ) * μ) • native ((s : ℝ)⁻¹ • (f y - c)))
    (T : ℕ → ℝ) (hT : ∀ k, 0 ≤ T k)
    (hinner : ∀ i, ‖iteratedFDeriv ℝ i f z‖ ≤ T i)
    (k : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (houter : ∀ i ≤ k, ‖iteratedFDeriv ℝ i native ((s : ℝ)⁻¹ • (f z - c))‖ ≤ t) :
    ContDiffAt ℝ ∞ u z ∧
    ‖iteratedFDeriv ℝ k u z‖ ≤
      ((k.factorial : ℝ) * (∑ i ∈ Finset.range (k + 1), ((s : ℝ) * μ) * ((s : ℝ)⁻¹) ^ i) *
        bufferedTransitionPrefix T k ^ k) * t := by
  let scale (y : X) := (s : ℝ)⁻¹ • (y - c)
  let P := scale ⁻¹' O
  let physical (y : X) := ((s : ℝ) * μ) • native (scale y)
  have hscale : ContDiff ℝ ∞ scale := by
    dsimp only [scale]
    exact (contDiff_id.sub contDiff_const).const_smul ((s : ℝ)⁻¹)
  have hP : IsOpen P := hO.preimage hscale.continuous
  have hactual : ContDiffOn ℝ ∞ physical P :=
    ((hn.comp hscale.contDiffOn (fun _ hy ↦ hy)).const_smul ((s : ℝ) * μ))
  have hnf : f ⁻¹' P ∈ 𝓝 z := (hf.continuousOn.continuousAt (hQ.mem_nhds hz)).preimage_mem_nhds
    (hP.mem_nhds hw)
  obtain ⟨S, hsubset, hS, hzS⟩ := mem_nhds_iff.mp (Filter.inter_mem (hQ.mem_nhds hz) hnf)
  have hreg := hf.mono (show S ⊆ Q from fun _ hy ↦ (hsubset hy).1)
  have hmap : MapsTo f S P := fun _ hy ↦ (hsubset hy).2
  have heq : u =ᶠ[𝓝 z] physical ∘ f := hgerm
  refine ⟨((hactual.comp hreg hmap).contDiffAt (hS.mem_nhds hzS)).congr_of_eventuallyEq heq, ?_⟩
  let factor := fun i : ℕ ↦ ((s : ℝ) * μ) * ((s : ℝ)⁻¹) ^ i
  let price := ∑ i ∈ Finset.range (k + 1), factor i
  have hf0 (i : ℕ) : 0 ≤ factor i := mul_nonneg (mul_nonneg s.property.le hμ)
    (pow_nonneg (inv_nonneg.mpr s.property.le) i)
  have hjet (i : ℕ) (hi : i ≤ k) : ‖iteratedFDeriv ℝ i physical (f z)‖ ≤ price * t := by
    have hraw := physicalIncrement_iteratedFDeriv s μ c native i hO (hn.of_le (by simp)) hw
    change iteratedFDeriv ℝ i physical (f z) = factor i • _ at hraw
    rw [hraw, norm_smul, Real.norm_of_nonneg (hf0 i)]
    exact (mul_le_mul_of_nonneg_left (houter i hi) (hf0 i)).trans
      (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun l _ ↦ hf0 l)
        (Finset.mem_range_succ_iff.mpr hi)) ht)
  rw [(heq.iteratedFDeriv ℝ k).eq_of_nhds]
  exact (buffered_composition_jet_le T hT hS hP hreg hactual hmap hzS k (price * t) hjet
    (fun i _ _ ↦ hinner i)).trans_eq (by dsimp [price, factor]; ring)

variable {ι : Type v} [Fintype ι]

/-- Use the finite-order table of each selected germ on the fixed preferred
buffer. Its first derivatives enter the velocity-to-placement bound on exactly
the attained block. No single material center needs to represent two steps. -/
theorem chart_jets_of_moving_velocity
    (atlas : ι → OpenPartialHomeomorph M X) (smooth : ∀ i, atlas i ∈ IsManifold.maximalAtlas IM ∞ M)
    (body : ι → Set M) (closed : ∀ i, IsClosed (body i)) (source : ∀ i, body i ⊆ (atlas i).source)
    (U : ℕ → M → E N) (s : {r : ℝ // 0 < r}) (μ : ℝ) (hμ : 0 ≤ μ)
    (entry : ℕ → ℕ) (he : StrictMono entry) (hz : entry 0 = 0)
    (h C β : ℕ → ℝ) (hp : ∀ j, 0 < h j) (h1 : ∀ j, h j ≤ 1)
    (hC : ∀ r, 0 ≤ C r) (hβ₀ : ∀ r, 0 ≤ β r)
    (hβ : ∀ r, 2 * β r ≤ Convergence.blockExponent r / 4096)
    (germ : ∀ j p, MovingVelocityGerm atlas body (U j) s μ (stageIndex entry j)
      (h j) (C (stageIndex entry j)) (β (stageIndex entry j)) p) :
    ∀ x : M, ∃ W : Set X, IsOpen W ∧ extChartAt IM x x ∈ W ∧
      (∀ j, ContDiffOn ℝ ∞ (U j ∘ (extChartAt IM x).symm) W) ∧
      (∀ k : ℕ, ∃ D : ℝ, ∀ r, k ≤ Convergence.Checks.observedGrade (Convergence.blockExponent r) →
        ∀ j ∈ Finset.Ico (entry r) (entry (r + 1)), ∀ y ∈ W,
          ‖iteratedFDerivWithin ℝ k (U j ∘ (extChartAt IM x).symm) W y‖ ≤
            D * (C (stageIndex entry j) * h j ^ (1 / 3 : ℝ))) := by
  intro x
  obtain ⟨W, hW, hx, hback, T, hT, htrans⟩ := finite_atlas_transition_jets
    atlas smooth body closed source x
  let price := fun k : ℕ ↦ (k.factorial : ℝ) *
    (∑ i ∈ Finset.range (k + 1), ((s : ℝ) * μ) * ((s : ℝ)⁻¹) ^ i) *
    bufferedTransitionPrefix T k ^ k
  let t := fun j ↦ C (stageIndex entry j) * h j ^ (1 / 3 : ℝ)
  have point (j k : ℕ) (hk : k ≤ Convergence.Checks.observedGrade
      (Convergence.blockExponent (stageIndex entry j))) (z : X) (hzW : z ∈ W) :
      ContDiffAt ℝ ∞ (U j ∘ (extChartAt IM x).symm) z ∧
      ‖iteratedFDeriv ℝ k (U j ∘ (extChartAt IM x).symm) z‖ ≤ price k * t j := by
    let G := germ j ((extChartAt IM x).symm z)
    obtain ⟨⟨Q, hQ, hzQ, hf⟩, hinner⟩ := htrans z hzW G.chart G.member
    have native := Convergence.native_placement_of_finite_velocity G.native
      ((s : ℝ)⁻¹ • (atlas G.chart ((extChartAt IM x).symm z) - G.center))
      (stageIndex entry j) (hβ₀ _) (hβ _) (hp j) (h1 j) (hC _) G.placement G.velocity
    exact moving_germ_jet_le G.native (atlas G.chart ∘ (extChartAt IM x).symm) G.center z
      s μ hμ G.domain Q G.open_domain hQ hzQ G.observed G.smooth hf (G.preferred x (hback hzW))
      T hT hinner k (mul_nonneg (hC _) (Real.rpow_nonneg (hp j).le _))
      (fun i hi ↦ native i (hi.trans hk))
  refine ⟨W, hW, hx, fun j z hzW ↦ (point j 0 (Nat.zero_le _) z hzW).1.contDiffWithinAt, ?_⟩
  intro k
  refine ⟨price k, ?_⟩
  intro r hk j hj z hzW
  have hs := (stageIndex_eq_iff entry he hz j r).mpr (Finset.mem_Ico.mp hj)
  rw [iteratedFDerivWithin_of_isOpen k hW hzW]
  exact (point j k (hs.symm ▸ hk) z hzW).2

/-- Choose the physical low-order chart class and its global price from the
smoothing atlas before any history. The same moving germs that control
every high jet also pay both low-order costs, with one less spatial power
for a derivative than for a value. -/
theorem exists_moving_velocity_chart_price [CompactSpace M] [T2Space M]
    (auxiliary : Reference.Draft.Metric n M) (A : BufferedScalarAtlas ι n M) (N : ℕ) :
    ∃ (O : M → Set X) (B : M → ℝ) (price : ℝ), 0 < price ∧
      PhysicalChartOperatorBound auxiliary O (fun _ ↦ 1) B N price ∧
      ∀ (U : ℕ → M → E N) (s : {r : ℝ // 0 < r}) (μ : ℝ), 0 ≤ μ →
        ∀ (stage : ℕ → ℕ) (h C β : ℕ → ℝ), (∀ j, 0 < h j) → (∀ j, h j ≤ 1) →
          (∀ r, 0 ≤ C r) →
          (∀ j p, MovingVelocityGerm A.chart A.observationBody (U j) s μ (stage j)
            (h j) (C (stage j)) (β (stage j)) p) →
          ∀ j, let t := C (stage j) * h j ^ (1 / 3 : ℝ)
            HasPhysicalChartBounds O (fun _ ↦ 1) B (U j) (((s : ℝ) * μ) * t) (μ * t) := by
  classical
  choose O hopen hcenter hback T hT htrans using fun x ↦ finite_atlas_transition_jets
    A.chart A.smoothChart A.observationBody (fun i ↦ (A.compact_observationBody i).isClosed)
    A.observationBody_subset_source x
  obtain ⟨price, hp, operator⟩ := exists_physical_chart_operator_bound auxiliary O
    (fun _ ↦ 1) (fun x ↦ T x 1) hopen hcenter N
  refine ⟨O, fun x ↦ T x 1, price, hp, operator, ?_⟩
  intro U s μ hμ stage h C β hpos hsmall hC germs j t
  have ht : 0 ≤ t := mul_nonneg (hC _) (Real.rpow_nonneg (hpos j).le _)
  have hslack : C (stage j) * h j ^ (2 / 5 : ℝ) ≤ t := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge (hpos j) (hsmall j) (by norm_num)) (hC _)
  refine ⟨mul_nonneg (mul_nonneg s.property.le hμ) ht, mul_nonneg hμ ht, ?_⟩
  intro x z hz
  let G := germs j ((extChartAt IM x).symm z)
  let transition := A.chart G.chart ∘ (extChartAt IM x).symm
  let w := (s : ℝ)⁻¹ • (transition z - G.center)
  obtain ⟨⟨Q, hQ, hzQ, hf⟩, hjet⟩ := htrans x z hz G.chart G.member
  have hD : ‖fderiv ℝ transition z‖ ≤ T x 1 := by
    simpa only [norm_iteratedFDeriv_one] using hjet 1
  have hV : ‖fderiv ℝ G.native w‖ ≤ C (stage j) * h j ^ (2 / 5 : ℝ) := by
    simpa only [w, transition, Function.comp_apply, pow_zero, one_mul,
      norm_iteratedFDeriv_zero] using G.velocity 0 (Nat.zero_le _)
  have bound := native_germ_value_and_derivative (U j ∘ (extChartAt IM x).symm)
    G.native transition G.center z (t := t) (A := 1) (B := 1) s.property hμ
    (G.preferred x (hback x hz)) ((hf.contDiffAt (hQ.mem_nhds hzQ)).differentiableAt (by simp))
    hD ((G.smooth.contDiffAt (G.open_domain.mem_nhds G.observed)).differentiableAt (by simp))
    (by simpa only [transition, Function.comp_apply, one_mul] using G.placement.trans hslack)
    (by simpa only [one_mul] using hV.trans hslack)
  simpa only [one_mul] using bound

/-- With the smoothing atlas fixed, preprice the allowable native motion.
The only per-operation value and velocity estimates required below are the
table on the attained germ. The entrance theorem sums those tables on this
schedule. The outgoing metric estimates on the same maps can select an
independent chart of the same finite atlas at every operation. -/
theorem exists_moving_atlas_physical_series [CompactSpace M] [T2Space M]
    (g auxiliary : Reference.Draft.Metric n M) (A : BufferedScalarAtlas ι n M) :
    ∃ price : ℝ, 0 < price ∧ ∀ (ρ : ℝ) (hρ : 0 < ρ)
      (entry : ℕ → ℕ) (he : StrictMono entry) (hz : entry 0 = 0)
      (h C β loss : ℕ → ℝ) (h0 : 0 < h 0) (h1 : h 0 < 1)
      (next : ∀ j, h (j + 1) = h j ^ (65 / 32 : ℝ))
      (hC : ∀ r, 0 ≤ C r) (hβ₀ : ∀ r, 0 ≤ β r)
      (hβ : ∀ r, 2 * β r ≤ Convergence.blockExponent r / 4096)
      (hloss : ∀ r, 0 ≤ loss r)
      (entrance : ∀ r, h (entry r) ≤ Convergence.movementThreshold (C r) ρ hρ r ∧
        loss r * h (entry r) ^ (1 / 64 : ℝ) ≤ 1)
      (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1) (μ : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
      (F U : ℕ → M → V) (step : ∀ j x, F (j + 1) x = F j x + U j x)
      (smoothStart : ContMDiff IM IV ∞ (F 0))
      (germs : ∀ j p, MovingVelocityGerm A.chart A.observationBody (U j) s μ (stageIndex entry j)
        (h j) (C (stageIndex entry j)) (β (stageIndex entry j)) p)
      (outgoing : OutgoingAtlasTransfer g F A.chart entry μ h loss)
      {a : ℕ} (project : V →L[ℝ] E a) {cb db : ℝ},
      letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
      let allowance := price * (ρ / 4)
      Reference.Draft.heightMargins (fun x ↦ project (F 0 x))
        (fun x y ↦ (riemannianEDist IM x y).toReal) cb db →
      ‖project‖ * allowance < cb → 2 * (‖project‖ * allowance) < db →
      let P := fun x ↦ F 0 x + ∑' j, U j x
      ContMDiff IM IV ∞ P ∧ IsEmbedding P ∧ (∀ x, Function.Injective (mfderiv IM IV P x)) ∧
        GlobalEmbedding.Paper.inducedMetric (I := IM) P = fun x ↦ (g.inner x).toLinearMap₁₂ := by
  obtain ⟨O, B, price, hprice, operator, low⟩ := exists_moving_velocity_chart_price
    auxiliary A (criticalDim n)
  refine ⟨price, hprice, ?_⟩
  intro ρ hρ entry he hz h C β loss h0 h1 next hC hβ₀ hβ hloss entrance
    s hs μ hμ hμ1 F U step smoothStart germs outgoing a project cb db
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  intro allowance hb hchord hvalue
  let t := fun j ↦ C (stageIndex entry j) * h j ^ (1 / 3 : ℝ)
  have hp (j : ℕ) : 0 < h j := by
    rw [Convergence.amplitude_closed_form h h0 next]
    exact Real.rpow_pos_of_pos h0 _
  have hsmall (j : ℕ) : h j ≤ 1 := by
    rw [Convergence.amplitude_closed_form h h0 next]
    exact Real.rpow_le_one h0.le h1.le (by positivity)
  obtain ⟨ht, hblock, hsum, htotal⟩ := Convergence.scheduled_movement_budget entry he hz
    h C h0 h1 next hC ρ hρ (fun r ↦ (entrance r).1)
  have hjet := chart_jets_of_moving_velocity A.chart A.smoothChart A.observationBody
    (fun i ↦ (A.compact_observationBody i).isClosed) A.observationBody_subset_source
    U s μ hμ.le entry he hz h C β hp hsmall hC hβ₀ hβ germs
  have hres := originalResidual_basis_of_outgoing_atlas g F A.chart A.smoothChart entry hz
    μ hμ h loss h0 h1 next hloss (fun r ↦ (entrance r).2) outgoing
  have fees := ambient_budgets_of_physical_chart_weights auxiliary hprice.le operator
    (show 0 ≤ ρ / 4 by positivity) (show price * (ρ / 4) ≤ allowance from le_rfl)
    s.property.le hs hμ.le hμ1 t ht hsum htotal U
    (low U s μ hμ.le (stageIndex entry) h C β hp hsmall hC germs)
  exact physicalSeries_embedding_of_derivative_budgets g auxiliary F U step smoothStart
    t (Convergence.movementQuota ρ) (fun r ↦ Finset.Ico (entry r) (entry (r + 1)))
    Convergence.blockExponent Convergence.blockExponent_zero Convergence.blockExponent_succ
    ht (Convergence.hasSum_movementQuota ρ).summable (scheduled_block_cover entry he hz) hblock
    hjet μ hμ h h0 h1 next hres project _ _ fees.valueNonneg fees.derivativeSummable fees.valueSummable
    (mul_le_mul_of_nonneg_left fees.derivativeBudget (norm_nonneg project))
    (mul_le_mul_of_nonneg_left fees.valueBudget (norm_nonneg project))
    fees.valueStep hb hchord hvalue fees.derivativeStep

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local instance (priority := 2100) movingAtlasFormSeminorm
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    SeminormedAddCommGroup (ChartForm Y) :=
  inferInstanceAs (SeminormedAddCommGroup (Y →L[ℝ] (Y →L[ℝ] ℝ)))

/-- Keep the smoothing atlas, its partition, cutoffs and common radius when
using the full unsmoothed-transfer theorem. The index and chart maps are
definitionally the same as those of the moving velocity observations. -/
def transferAtlasOfBuffered (A : BufferedScalarAtlas ι n M) : Convergence.TransferAtlas n M ι where
  chart := A.chart
  maximal := A.smoothChart
  part := A.part
  subordinate := A.subordinate
  cutoff := A.cutoff
  radius := A.radius
  radius_pos := A.radius_pos
  regular := fun i ↦ ⟨A.smoothCutoff i, A.compactCutoff i, A.supportCutoff i⟩
  plateau := A.plateau

/-- Feed the actual unsmoothed transfer into the moving-atlas endpoint. The
source table is shared by all charts at this operation. The comparison
correction and observation tables need only be available in one eligible
chart at an observed point, and only eventually there. The output includes
both the original-metric bound and its scalar charge at every entrance. -/
theorem outgoingAtlasTransfer_of_unsmoothed_corrections
    (A : BufferedScalarAtlas ι n M) (block : ℕ → Convergence.TransferBlock)
    (g : Reference.Draft.Metric n M) (Fstar : M → V) (W velocity : ℕ → M → V)
    (hstar : ContMDiff IM IV ∞ Fstar) (hW0 : ContMDiff IM IV ∞ (W 0))
    (hV : ∀ j, ContMDiff IM IV ∞ (velocity j)) (step : ∀ j, W (j + 1) = W j + velocity j)
    (μ : ℝ) (hμ : 0 < μ) (entry : ℕ → ℕ) (hz : entry 0 = 0)
    (h u v : ℕ → ℝ) (h0 : 0 < h 0) (h1 : h 0 ≤ 1)
    (next : ∀ j, h (j + 1) = h j ^ (65 / 32 : ℝ))
    (hu : ∀ j, 0 < u j) (hu1 : ∀ j, u j ≤ 1) (hv : ∀ j, 0 < v j)
    (ratio : ∀ j, v j / u j ≤ h j ^ (block (stageIndex entry j)).ε)
    (entrance : ∀ r, h (entry r) ≤ Convergence.unsmoothedTransferThreshold
      (transferAtlasOfBuffered A) (block r))
    (source : ∀ j, Convergence.TransferSourceTables (transferAtlasOfBuffered A)
      (block (stageIndex entry j)) g Fstar (W j) μ (h j) (u j))
    (observations : ∀ x : M, ∀ᶠ j in atTop, ∃ i, x ∈ (A.chart i).source ∧
      Convergence.TransferObservation (transferAtlasOfBuffered A) (block (stageIndex entry j))
        (A.chart i) (A.chart i x) ∧
      Convergence.TransferCorrectionAt (transferAtlasOfBuffered A) (block (stageIndex entry j))
        g Fstar (W j) (velocity j) μ (h j) (u j) (v j) (A.chart i) (A.chart i x)) :
    let F := fun j ↦ Convergence.installedPosition Fstar (W j) μ
    let loss := fun r ↦ max 0 (Convergence.unsmoothedTransferPrice (transferAtlasOfBuffered A) (block r))
    (∀ j x, F (j + 1) x = F j x + μ • velocity j x) ∧
    (∀ r, 0 ≤ loss r) ∧ (∀ r, loss r * h (entry r) ^ (1 / 64 : ℝ) ≤ 1) ∧
    OutgoingAtlasTransfer g F A.chart entry μ h loss := by
  intro F loss
  have hp (j : ℕ) : 0 < h j := by
    rw [Convergence.amplitude_closed_form h h0 next]
    exact Real.rpow_pos_of_pos h0 _
  refine ⟨fun j x ↦ congrFun (Convergence.installedPosition_step Fstar W velocity μ step j) x,
    fun r ↦ le_max_left _ _, ?_, ?_⟩
  · intro r
    dsimp only [loss]
    by_cases hs : 0 ≤ Convergence.unsmoothedTransferPrice (transferAtlasOfBuffered A) (block r)
    · rw [max_eq_right hs]
      exact Convergence.transferPrice_paid (transferAtlasOfBuffered A) (block r)
        (hp (entry r)) (entrance r)
    · rw [max_eq_left (lt_of_not_ge hs).le, zero_mul]
      exact zero_le_one
  · intro x
    filter_upwards [observations x] with j hj
    obtain ⟨i, hx, obs, corr⟩ := hj
    let e := A.chart i
    let r := stageIndex entry j
    have jet := (Convergence.unsmoothedPhysicalSeries_jet (transferAtlasOfBuffered A) (block r)
      g Fstar W velocity hstar hW0 hV step hμ.ne' h h0 h1 next
      (stageIndex_entered entry hz j) (entrance r) (hu j) (hu1 j) (hv j) (ratio j) (source j)
      e (A.smoothChart i) (e x) (e.map_source hx) obs corr 0 (Nat.zero_le _)).1
    change (v j) ^ 0 * ‖iteratedFDeriv ℝ 0 (chartTensorField e
      (fun p ↦ (μ ^ 2)⁻¹ • Installation.originalResidual g (F (j + 1)) p)) (e x)‖ ≤ _ at jet
    have ident : chartTensorField e (fun p ↦ (μ ^ 2)⁻¹ • Installation.originalResidual g (F (j + 1)) p) =
        Convergence.chartHistoryTensor g μ (F (j + 1)) e := chartTensorField_smul e _ _
    have actual : ‖Convergence.chartHistoryTensor g μ (F (j + 1)) e (e x)‖ ≤
        Convergence.unsmoothedTransferPrice (transferAtlasOfBuffered A) (block r) *
          h j ^ (65 / 32 + 1 / 64 : ℝ) := by
      simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero, ident] using jet
    exact ⟨i, hx, actual.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (hp j).le _))⟩

end CriticalEmbedding.Endpoint
