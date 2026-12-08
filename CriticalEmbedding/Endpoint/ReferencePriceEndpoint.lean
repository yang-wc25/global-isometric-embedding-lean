import CriticalEmbedding.Endpoint.InstalledQuarticEndpoint
import CriticalEmbedding.Convergence.ReferenceCoefficientThresholds

/-!
# Pay the attained reference without changing the installed entrance

The installation has already paid its actual initial amplitude when its
terminal map becomes available. Higher derivatives of that map can then be
priced on the same compact observation sets. These later prices must leave
the initial block, scale, origins and amplitude unchanged.

The endpoint cap is pointwise in the block index. Refining only its positive
indices therefore preserves the initial entrance exactly. The new caps are
also below all the earlier analytic allowances. The first-array estimates
below are read from the same reference and, on a run, the actual incoming
width and amplitude of each executed edge.
-/

noncomputable section

open Set Manifold Bundle Filter Topology GlobalEmbedding.Offline
open scoped BigOperators ContDiff NNReal

namespace CriticalEmbedding.Endpoint

open Convergence Convergence.Smoothing Installation

universe u v

variable {n a : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] {ι : Type v} [Fintype ι]

local notation "X" => E n
local notation "V" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IV" => 𝓘(ℝ, V)
local notation "MetricData" => Reference.Draft.Metric n M
local notation "State" => PhysicalIterationState (n := n) (M := M)

/-- An endpoint allowance uses the analytic input at this very block.
Changing a future allowance does not retrospectively change an earlier one. -/
theorem finiteExitCap_congr_at (A : BufferedScalarAtlas ι n M) (B : PhysicalTransferBlocks A)
    (analytic initial : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (r : ℕ)
    (same : analytic r = initial r) :
    finiteExitCap A B analytic ρ hρ r = finiteExitCap A B initial ρ hρ r := by
  simp only [finiteExitCap, localConstructionCap, PhysicalTransferBlocks.analyticCap,
    physicalUniformThreshold, same]

/-- Every original analytic allowance remains paid when further source
coefficient requirements are imposed at the same block. -/
theorem finiteExitCap_mono (A : BufferedScalarAtlas ι n M) (B : PhysicalTransferBlocks A)
    (analytic initial : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (le : ∀ r, analytic r ≤ initial r) :
    ∀ r, finiteExitCap A B analytic ρ hρ r ≤ finiteExitCap A B initial ρ hρ r := by
  intro r
  dsimp only [finiteExitCap, localConstructionCap, PhysicalTransferBlocks.analyticCap,
    physicalUniformThreshold]
  exact min_le_min (min_le_min (min_le_min (le r) le_rfl) le_rfl) le_rfl

theorem finiteExitCap_le_uniform (A : BufferedScalarAtlas ι n M) (B : PhysicalTransferBlocks A)
    (analytic : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (r : ℕ) :
    finiteExitCap A B analytic ρ hρ r ≤ physicalUniformThreshold A B.block analytic ρ hρ r := by
  exact (min_le_left _ _).trans (min_le_left _ _)

/-- This is equality of the actual amplitude already used by the finite
installer, including every endpoint reserve in its defining minimum. -/
theorem installedQuarticAmplitude_initial_congr (A : BufferedScalarAtlas ι n M)
    (B : PhysicalTransferBlocks A) (analytic initial : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (same : analytic 0 = initial 0) :
    installedQuarticAmplitude A B analytic ρ hρ = installedQuarticAmplitude A B initial ρ hρ := by
  apply physicalInitialAmplitude_initial_congr A B.block B.block
    (finiteExitCap A B analytic ρ hρ) (finiteExitCap A B initial ρ hρ) ρ hρ rfl
  exact finiteExitCap_congr_at A B analytic initial ρ hρ 0 same

/-- The high first-array entries of the attained reference at every later
block. The unweighted low entries and block zero retain their original
geometric requirements; no amplitude refinement can pay those entries. -/
def EndpointReferenceTable (A : BufferedScalarAtlas ι n M) (B : PhysicalTransferBlocks A)
    (c : ι → X) (s : {r : ℝ // 0 < r}) (Fstar : M → V)
    (analytic : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) : Prop :=
  ∀ r (h u : ℝ), 0 < h → h ≤ finiteExitCap A B analytic ρ hρ (r + 1) →
    0 < u → u ≤ 1 → ∀ i j, 2 ≤ j → j ≤ (B.block (r + 2)).grade →
    ∀ z ∈ A.observationSet c s i,
      (u * h ^ (B.block (r + 1)).ε) ^ (j - 1) *
        ‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap A c s Fstar i)) z‖ ≤ 1

/-- The fixed installed map and scale supply all later source prices.
The elected sequence is no larger than the old analytic sequence and
agrees with it at zero, before any future incoming state is selected. -/
theorem exists_refined_endpoint_reference_tail (A : BufferedScalarAtlas ι n M)
    (B : PhysicalTransferBlocks A) (c : ι → X) (s : {r : ℝ // 0 < r})
    (Fstar : M → V) (smooth : ContMDiff IM IV ∞ Fstar)
    (initial : ℕ → ℝ) (positive : ∀ r, 0 < initial r) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ analytic : ℕ → ℝ, (∀ r, 0 < analytic r) ∧ analytic 0 = initial 0 ∧
      (∀ r, analytic r ≤ initial r) ∧
      installedQuarticAmplitude A B analytic ρ hρ = installedQuarticAmplitude A B initial ρ hρ ∧
      EndpointReferenceTable A B c s Fstar analytic ρ hρ := by
  obtain ⟨extra, first, extraPositive, table⟩ := exists_reference_tail_caps A c s Fstar smooth
    (fun r ↦ (B.block (r + 1)).grade) (fun r ↦ (B.block r).ε)
    (fun r ↦ (B.block r).ε_pos) (initial 0) (positive 0)
  let analytic := fun r ↦ min (initial r) (extra r)
  have pos : ∀ r, 0 < analytic r := fun r ↦ lt_min (positive r) (extraPositive r)
  have same : analytic 0 = initial 0 := by simp only [analytic, first, min_self]
  refine ⟨analytic, pos, same, fun r ↦ min_le_left _ _,
    installedQuarticAmplitude_initial_congr A B analytic initial ρ hρ same, ?_⟩
  intro r h u hh ht hu hu₁ i j hj hgrade z hz
  have cap := finiteExitCap_spec A B (fun _ ↦ 0) ⟨1, zero_lt_one⟩ le_rfl
    analytic pos ρ hρ (r + 1)
  have bound : h ≤ extra (r + 1) := ht.trans (cap.2.1.trans (min_le_right _ _))
  exact table r h u hh bound hu hu₁ i j hj hgrade z hz

/-- The reference price is evaluated on the incoming state of the actual
edge. Its width is inherited from that state, not selected anew for the
coefficient estimate. -/
theorem EndpointReferenceTable.on_edge {A : BufferedScalarAtlas ι n M}
    {B : PhysicalTransferBlocks A} {c : ι → X} {s : {r : ℝ // 0 < r}}
    {Fstar : M → V} {analytic : ℕ → ℝ} {ρ : ℝ} {hρ : 0 < ρ}
    (table : EndpointReferenceTable A B c s Fstar analytic ρ hρ)
    {hs : (s : ℝ) ≤ 1} {g : MetricData} {μ : ℝ} {β : ℕ → ℝ}
    {r : ℕ} {p q : State}
    (op : PhysicalFiniteStep A c s hs B.block g Fstar ((s : ℝ) * μ) β
      (finiteExitCap A B analytic ρ hρ) ρ r p q) (later : 0 < r) :
    ∀ i j, 2 ≤ j → j ≤ (B.block (r + 1)).grade → ∀ z ∈ A.observationSet c s i,
      (p.width * p.amplitude ^ (B.block r).ε) ^ (j - 1) *
        ‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap A c s Fstar i)) z‖ ≤ 1 := by
  cases r with
  | zero => omega
  | succ r =>
    exact table r p.amplitude p.width p.positive op.entry p.width_pos p.width_le_one

/-- Every executed edge in a later block uses the same reference table.
No uniform bound over unrelated reference maps is required. -/
theorem EndpointReferenceTable.on_run {A : BufferedScalarAtlas ι n M}
    {B : PhysicalTransferBlocks A} {c : ι → X} {s : {r : ℝ // 0 < r}}
    {Fstar : M → V} {analytic : ℕ → ℝ} {ρ : ℝ} {hρ : 0 < ρ}
    (table : EndpointReferenceTable A B c s Fstar analytic ρ hρ)
    {hs : (s : ℝ) ≤ 1} {g : MetricData} {μ : ℝ} {β : ℕ → ℝ} {start : State}
    (H : AttainedLocalRun
      (finiteExitSystem A c s hs B.block g Fstar ((s : ℝ) * μ) β
        (finiteExitCap A B analytic ρ hρ) ρ)
      (finiteExitCap A B analytic ρ hρ) ρ start) :
    ∀ k, 0 < stageIndex H.entry k → ∀ i j, 2 ≤ j →
      j ≤ (B.block (stageIndex H.entry k + 1)).grade → ∀ z ∈ A.observationSet c s i,
      ((H.state k).width * (H.state k).amplitude ^ (B.block (stageIndex H.entry k)).ε) ^ (j - 1) *
        ‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap A c s Fstar i)) z‖ ≤ 1 := by
  intro k later
  exact table.on_edge (H.edge k) later

/-- A later source table can be combined with its genuine two unweighted
low entries. The zeroth and first entries are not inferred from compactness
or small amplitude. -/
theorem EndpointReferenceTable.full_on_edge {A : BufferedScalarAtlas ι n M}
    {B : PhysicalTransferBlocks A} {c : ι → X} {s : {r : ℝ // 0 < r}}
    {Fstar : M → V} {analytic : ℕ → ℝ} {ρ : ℝ} {hρ : 0 < ρ}
    (table : EndpointReferenceTable A B c s Fstar analytic ρ hρ)
    {hs : (s : ℝ) ≤ 1} {g : MetricData} {μ : ℝ} {β : ℕ → ℝ}
    {r : ℕ} {p q : State}
    (op : PhysicalFiniteStep A c s hs B.block g Fstar ((s : ℝ) * μ) β
      (finiteExitCap A B analytic ρ hρ) ρ r p q) (later : 0 < r)
    (low : ∀ i j, j ≤ 1 → j ≤ (B.block (r + 1)).grade →
      ∀ z ∈ A.observationSet c s i,
        ‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap A c s Fstar i)) z‖ ≤ 1) :
    ∀ i j, j ≤ (B.block (r + 1)).grade → ∀ z ∈ A.observationSet c s i,
      (p.width * p.amplitude ^ (B.block r).ε) ^ (j - 1) *
        ‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap A c s Fstar i)) z‖ ≤ 1 := by
  intro i j hgrade z hz
  by_cases small : j ≤ 1
  · simpa only [Nat.sub_eq_zero_of_le small, pow_zero, one_mul] using low i j small hgrade z hz
  · exact table.on_edge op later i j (by omega) hgrade z hz

section Installed

variable [CompactSpace M] [T2Space M]

/-- The initial finite installation has already been performed at `initial`.
Its same amplitude, same history and same final map are kept while later
source prices are added. The return provider only sees the resulting caps
after the reference is fixed. -/
def ReferencePricedInstalledResult (g auxiliary : MetricData) (A : BufferedScalarAtlas ι n M)
    (B : PhysicalTransferBlocks A) (P : V →L[ℝ] E a) (raw : M → V) (cb db : ℝ)
    (initial β : ℕ → ℝ) (positive : ∀ r, 0 < initial r) (ρ : ℝ) (hρ : 0 < ρ) (allowance : ℝ)
    (T : QuarticInstallationPath A g raw (B.block 0).grade
      (installedQuarticAmplitude A B initial ρ hρ) allowance) : Prop :=
  let h := installedQuarticAmplitude A B initial ρ hρ
  let seed := installedQuarticAmplitude_spec A B initial positive ρ hρ
  ∃ analytic : ℕ → ℝ, (∀ r, 0 < analytic r) ∧ analytic 0 = initial 0 ∧
    (∀ r, analytic r ≤ initial r) ∧
    installedQuarticAmplitude A B analytic ρ hρ = h ∧
    EndpointReferenceTable A B T.c T.s (T.F T.m) analytic ρ hρ ∧
    ∃ I : FiniteInstallationTo auxiliary (P ∘ T.F 0) P (T.F T.m) (cb / 2) (db / 4),
      I.K = T.m ∧ I.F = T.F ∧ I.U = (fun j ↦ T.F (j + 1) - T.F j) ∧
      (QuarticReturnAvailable A T.c T.s T.scale_le_one B.block g (T.F T.m)
        ((T.s : ℝ) * T.μ) β (finiteExitCap A B analytic ρ hρ) ρ →
        FixedScaleQuarticResult A B.block g (T.F T.m) T.c T.s T.scale_le_one T.μ β
          (finiteExitCap A B analytic ρ hρ) ρ h seed.1 seed.2.1)

/-- The endpoint permits high reference coefficients to be priced after
the installation. The height allowance and the initial amplitude still
precede the entire path. Its scale and origins are never changed. -/
theorem FixedScaleQuarticEndpoint.installed_reference_prices
    (g auxiliary : MetricData) (A : BufferedScalarAtlas ι n M) {price : ℝ}
    (fixed : FixedScaleQuarticEndpoint g auxiliary A price) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    ∀ {a : ℕ} (P : V →L[ℝ] E a) (raw : M → V), ContMDiff IM IV ∞ raw →
      ∀ cb db : ℝ, Reference.Draft.heightMargins (P ∘ raw)
        (fun x y ↦ (riemannianEDist IM x y).toReal) cb db →
      ∃ reserve : ℝ, 0 < reserve ∧ (‖P‖ * price) * reserve < cb / 2 ∧
        2 * ((‖P‖ * price) * reserve) < db / 2 ∧
        ∀ comparison velocity : ℕ → ℝ≥0, ∃ B : PhysicalTransferBlocks A,
          QuarticBlockPrices B comparison velocity ∧
          ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ reserve →
          ∀ (initial β : ℕ → ℝ) (positive : ∀ r, 0 < initial r),
            (∀ r, 0 ≤ β r) → (∀ r, 2 * β r ≤ blockExponent r / 4096) →
            ∃ allowance : ℝ, 0 < allowance ∧
              ∀ T : QuarticInstallationPath A g raw (B.block 0).grade
                (installedQuarticAmplitude A B initial ρ hρ) allowance,
                ReferencePricedInstalledResult g auxiliary A B P raw cb db initial β positive
                  ρ hρ allowance T := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  intro a P raw hraw cb db height
  obtain ⟨reserve, hr, hc, hv, family⟩ := fixed P (half_pos height.1) (half_pos height.2.1)
  refine ⟨reserve, hr, hc, hv, ?_⟩
  intro comparison velocity
  obtain ⟨B, prices, use⟩ := family comparison velocity
  refine ⟨B, prices, ?_⟩
  intro ρ hρ within initial β positive hβ₀ hβ
  let cap := finiteExitCap A B initial ρ hρ
  have capPositive (r : ℕ) : 0 < cap r :=
    (finiteExitCap_spec A B (fun _ ↦ 0) ⟨1, zero_lt_one⟩ le_rfl initial positive ρ hρ r).1
  obtain ⟨C, _, install⟩ :=
    exists_finite_installation_height_and_entry_at_scale g auxiliary A B.block cap ρ hρ capPositive a
  obtain ⟨allowance, ha, _, _, applyInstall⟩ := install P cb db height.1 height.2.1
  refine ⟨allowance, ha, ?_⟩
  intro T
  have smooth₀ : ContMDiff IM IV ∞ (T.F 0) := by rw [T.first]; exact hraw
  have height₀ : Reference.Draft.heightMargins (P ∘ T.F 0)
      (fun x y ↦ (riemannianEDist IM x y).toReal) cb db := by rw [T.first]; exact height
  obtain ⟨I, stages, maps, increments, smooth, terminalHeight, entrance⟩ :=
    applyInstall T.F T.debit T.width T.slope T.cost T.m T.μ T.c T.s T.scale_le_one smooth₀
      height₀ T.μ_pos T.slope_pos T.debit_smooth T.steps T.derivative T.value T.remainder T.stage
  obtain ⟨analytic, pos, first, smaller, sameAmplitude, table⟩ :=
    exists_refined_endpoint_reference_tail A B T.c T.s (T.F T.m) smooth initial positive ρ hρ
  refine ⟨analytic, pos, first, smaller, sameAmplitude, table, I, stages, maps, increments, ?_⟩
  intro packets
  let h := installedQuarticAmplitude A B initial ρ hρ
  have seed := installedQuarticAmplitude_spec A B initial positive ρ hρ
  have paid : h ≤ finiteExitCap A B analytic ρ hρ 0 := by
    rw [finiteExitCap_congr_at A B analytic initial ρ hρ 0 first]
    exact seed.2.2
  have terminal : Reference.Draft.heightMargins (P ∘ T.F T.m)
      (fun x y ↦ (riemannianEDist IM x y).toReal) (cb / 2) (db / 2) := by
    have sameMap : installedPosition (T.F T.m) (fun _ ↦ 0) ((T.s : ℝ) * T.μ) = T.F T.m := by
      funext x
      simp [installedPosition]
    have projected :
        (fun x : M ↦ P (installedPosition (T.F T.m) (fun _ ↦ 0) ((T.s : ℝ) * T.μ) x)) =
          (P : V → CriticalEmbedding.E a) ∘ T.F T.m := by
      funext x
      exact congrArg P (congrFun sameMap x)
    rw [← projected]
    exact terminalHeight
  exact use ρ hρ within analytic β pos hβ₀ hβ (T.F T.m) smooth T.c T.s T.scale_le_one
    T.μ T.μ_pos T.μ_le_one h seed.1 seed.2.1 entrance.1 paid packets terminal

/-- The preliminary geometric price precedes the terminal reference and
all later derivative prices. Only the actual first finite installation and
the finite correction producers remain to be supplied. -/
theorem exists_reference_priced_installed_endpoint (g auxiliary : MetricData)
    (A : BufferedScalarAtlas ι n M) (hA : ∀ i z, |A.cutoff i z| ≤ 1) :
    ∃ price : ℝ, 0 < price ∧
      letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
      ∀ {a : ℕ} (P : V →L[ℝ] E a) (raw : M → V), ContMDiff IM IV ∞ raw →
        ∀ cb db : ℝ, Reference.Draft.heightMargins (P ∘ raw)
          (fun x y ↦ (riemannianEDist IM x y).toReal) cb db →
        ∃ reserve : ℝ, 0 < reserve ∧ (‖P‖ * price) * reserve < cb / 2 ∧
          2 * ((‖P‖ * price) * reserve) < db / 2 ∧
          ∀ comparison velocity : ℕ → ℝ≥0, ∃ B : PhysicalTransferBlocks A,
            QuarticBlockPrices B comparison velocity ∧
            ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ reserve →
            ∀ (initial β : ℕ → ℝ) (positive : ∀ r, 0 < initial r),
              (∀ r, 0 ≤ β r) → (∀ r, 2 * β r ≤ blockExponent r / 4096) →
              ∃ allowance : ℝ, 0 < allowance ∧
                ∀ T : QuarticInstallationPath A g raw (B.block 0).grade
                  (installedQuarticAmplitude A B initial ρ hρ) allowance,
                  ReferencePricedInstalledResult g auxiliary A B P raw cb db initial β positive
                    ρ hρ allowance T := by
  obtain ⟨price, positive, fixed⟩ := exists_fixed_scale_quartic_endpoint g auxiliary A hA
  exact ⟨price, positive, FixedScaleQuarticEndpoint.installed_reference_prices g auxiliary A fixed⟩

/-- The same explicit physical series is accompanied by its attained
later source tables. The producer may use those tables when constructing
the finite return at each state; no different map is used in the metric
identity or in the embedding conclusion. -/
theorem ReferencePricedInstalledResult.realizes
    {g auxiliary : MetricData} {A : BufferedScalarAtlas ι n M} {B : PhysicalTransferBlocks A}
    {P : V →L[ℝ] E a} {raw : M → V} {cb db : ℝ} {initial β : ℕ → ℝ}
    {positive : ∀ r, 0 < initial r} {ρ : ℝ} {hρ : 0 < ρ} {allowance : ℝ}
    {T : QuarticInstallationPath A g raw (B.block 0).grade
      (installedQuarticAmplitude A B initial ρ hρ) allowance}
    (result : ReferencePricedInstalledResult g auxiliary A B P raw cb db initial β positive
      ρ hρ allowance T)
    (produce : ∀ (analytic : ℕ → ℝ), (∀ r, 0 < analytic r) → analytic 0 = initial 0 →
      (∀ r, analytic r ≤ initial r) → EndpointReferenceTable A B T.c T.s (T.F T.m) analytic ρ hρ →
      QuarticReturnAvailable A T.c T.s T.scale_le_one B.block g (T.F T.m) ((T.s : ℝ) * T.μ)
        β (finiteExitCap A B analytic ρ hρ) ρ) :
    let h := installedQuarticAmplitude A B initial ρ hρ
    let seed := installedQuarticAmplitude_spec A B initial positive ρ hρ
    ∃ (analytic : ℕ → ℝ), (∀ r, 0 < analytic r) ∧ analytic 0 = initial 0 ∧
      (∀ r, analytic r ≤ initial r) ∧
      ∃ run : AttainedLocalRun
        (finiteExitSystem A T.c T.s T.scale_le_one B.block g (T.F T.m) ((T.s : ℝ) * T.μ) β
          (finiteExitCap A B analytic ρ hρ) ρ)
        (finiteExitCap A B analytic ρ hρ) ρ (PhysicalIterationState.first h seed.1 seed.2.1),
        let F : M → E (criticalDim n) := installedQuarticSeries (T.F T.m) run.state T.s T.μ
        PrescribedMetricWitness g F ∧
          (∀ x, Tendsto (fun j ↦ installedPosition (T.F T.m) ((T.s : ℝ) • (run.state j).position) T.μ x)
            atTop (𝓝 (F x)) ∧ ‖F x - T.F T.m x‖ ≤ ((T.s : ℝ) * T.μ) * (ρ / 4)) ∧
          ∀ k, 0 < stageIndex run.entry k → ∀ i j, 2 ≤ j →
            j ≤ (B.block (stageIndex run.entry k + 1)).grade → ∀ z ∈ A.observationSet T.c T.s i,
            ((run.state k).width * (run.state k).amplitude ^ (B.block (stageIndex run.entry k)).ε) ^
              (j - 1) * ‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap A T.c T.s (T.F T.m) i)) z‖ ≤ 1 := by
  intro h seed
  obtain ⟨analytic, pos, first, smaller, sameAmplitude, table, I, stages, maps, increments, use⟩ := result
  obtain ⟨run, smooth, embedded, injective, metric⟩ := use (produce analytic pos first smaller table)
  refine ⟨analytic, pos, first, smaller, run, ⟨smooth, embedded, injective, metric⟩, ?_, ?_⟩
  · exact fun x ↦ (installedQuarticSeries_of_run A B g (T.F T.m) T.c T.s T.scale_le_one
      T.μ T.μ_pos.le analytic β pos ρ hρ h seed.1 seed.2.1 run x).2
  · exact table.on_run run

end Installed

#print axioms finiteExitCap_congr_at
#print axioms installedQuarticAmplitude_initial_congr
#print axioms exists_refined_endpoint_reference_tail
#print axioms EndpointReferenceTable.on_run
#print axioms exists_reference_priced_installed_endpoint
#print axioms ReferencePricedInstalledResult.realizes

end CriticalEmbedding.Endpoint
end
