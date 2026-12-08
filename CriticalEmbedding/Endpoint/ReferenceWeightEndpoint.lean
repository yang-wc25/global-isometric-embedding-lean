import CriticalEmbedding.Endpoint.QuarticWeightEndpoint
import CriticalEmbedding.Endpoint.ReferencePriceEndpoint

/-!
# Reference coefficients for the successive weight solves on reachable prefixes

The installed terminal map fixes the common scale and the initial amplitude.
Later blocks can now be charged for its higher native derivatives. At an
incoming prefix, before a finite correction has been found, these charges
and the original low and block-zero measurements give the full reference
row. The physical path, its selected four weights and their displacements
are retained when the refined sequence of caps is used.
-/

noncomputable section

open Set Manifold Bundle Filter Topology GlobalEmbedding.Offline
open scoped ContDiff BigOperators NNReal

namespace CriticalEmbedding.Endpoint

open Convergence Convergence.Smoothing Installation Correction.Phase1

universe u v
variable {n a : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] {ι : Type v} [Fintype ι]
local notation "X" => E n
local notation "V" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IV" => 𝓘(ℝ, V)
local notation "MetricData" => Reference.Draft.Metric n M
local notation "State" => PhysicalIterationState (n := n) (M := M)

/-- The grade cannot exceed the number of recorded operations. The exact
incoming amplitude is the power of the installed initial amplitude for that
number of operations, whether the last step stayed or advanced a grade. -/
theorem LocalCorrectionSystem.Reached.amplitude_power {S L : Type*} [PseudoMetricSpace L]
    {D : LocalCorrectionSystem S L} {record : ℕ → S → S → Prop} {start : S}
    (hstart : 0 ≤ D.amplitude start)
    (power : ∀ r p q, D.raw r p q → D.amplitude q = D.amplitude p ^ (65 / 32 : ℝ))
    {r : ℕ} {p : S} (chain : D.Reached record start r p) :
    ∃ j : ℕ, r ≤ j ∧ D.amplitude p = D.amplitude start ^ ((65 / 32 : ℝ) ^ j) := by
  have next {r : ℕ} {p q : S} {j : ℕ} (op : D.raw r p q)
      (eq : D.amplitude p = D.amplitude start ^ ((65 / 32 : ℝ) ^ j)) :
      D.amplitude q = D.amplitude start ^ ((65 / 32 : ℝ) ^ (j + 1)) := by
    rw [power r p q op, eq, ← Real.rpow_mul hstart, pow_succ]
  induction chain with
  | initial => exact ⟨0, le_rfl, by simp⟩
  | step _ op _ ih =>
    obtain ⟨j, bound, eq⟩ := ih
    exact ⟨j + 1, bound.trans (Nat.le_succ _), next op eq⟩
  | exit _ op _ _ _ ih =>
    obtain ⟨j, bound, eq⟩ := ih
    exact ⟨j + 1, Nat.succ_le_succ bound, next op eq⟩

/-- The zeroth and first derivative rows carry their actual physical prices
on each observing support. On the first block the remaining rows are paid
at the installed amplitude and its initial incoming width one. -/
structure InstalledReferenceRows (A : BufferedScalarAtlas ι n M) (b : ℕ → TransferBlock)
    (c : ι → X) (s : {r : ℝ // 0 < r}) (Fstar : M → V) (h : ℝ)
    (low first : ι → ℕ → ℝ) : Prop where
  lowRow : ∀ i j, j ≤ 1 → ∀ z ∈ A.observationSet c s i,
    ‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap A c s Fstar i)) z‖ ≤ low i j
  firstHigh : ∀ i j, 2 ≤ j → j ≤ (b 1).grade → ∀ z ∈ A.observationSet c s i,
    (h ^ (b 0).ε) ^ (j - 1) * ‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap A c s Fstar i)) z‖ ≤
      first i j

/-- Once the reference is fixed there exist finite prices on the compact
windows even if a particular geometric solver has not supplied its own
smaller allowances. These prices are for this particular map and scale. -/
theorem exists_measured_installed_reference_rows (A : BufferedScalarAtlas ι n M) (b : ℕ → TransferBlock)
    (c : ι → X) (s : {r : ℝ // 0 < r}) (Fstar : M → V) (smooth : ContMDiff IM IV ∞ Fstar)
    {h : ℝ} (hp : 0 ≤ h) (h1 : h ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ InstalledReferenceRows A b c s Fstar h (fun _ _ ↦ C) (fun _ _ ↦ C) := by
  obtain ⟨C, hC, price⟩ := exists_compact_coefficient_jet_price (A.observationSet c s)
    (fun i ↦ nativeOuterCutoff_hasCompactSupport (A.compactCutoff i) (c i) s)
    (nativeReferenceMap A c s Fstar) (nativeReferenceMap_smooth A c s Fstar smooth)
    1 (max 1 (b 1).grade)
  have paid (i : ι) (j : ℕ) (hj : j ≤ max 1 (b 1).grade) (z : X) (hz : z ∈ A.observationSet c s i) :
      ‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap A c s Fstar i)) z‖ ≤ C := by
    rw [norm_iteratedFDeriv_fderiv]
    exact price i j hj z hz
  refine ⟨C, hC, ⟨fun i j hj z hz ↦ paid i j (hj.trans (le_max_left _ _)) z hz, ?_⟩⟩
  intro i j _ hj z hz
  have hh : h ^ (b 0).ε ≤ 1 := Real.rpow_le_one hp h1 (b 0).ε_pos.le
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (Real.rpow_nonneg hp _) hh)).trans
    (paid i j (hj.trans (le_max_right _ _)) z hz)

/-- The unit price applies only to positive-weight rows after the initial
block. Order zero and one keep their original unweighted measurements. -/
def installedReferenceRowPrice (low first : ι → ℕ → ℝ) (r : ℕ) (i : ι) (j : ℕ) : ℝ :=
  if j ≤ 1 then low i j else if r = 0 then first i j else 1

/-- The source table for the unsolved incoming state. It uses the precise
width at which that state's original metric and position will be smoothed. -/
def IncomingReferenceRows (A : BufferedScalarAtlas ι n M) (b : ℕ → TransferBlock)
    (c : ι → X) (s : {r : ℝ // 0 < r}) (Fstar : M → V) (low first : ι → ℕ → ℝ)
    (r : ℕ) (p : State) : Prop :=
  ∀ i j, j ≤ (b (r + 1)).grade → ∀ z ∈ A.observationSet c s i,
    (p.width * p.amplitude ^ (b r).ε) ^ (j - 1) *
      ‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap A c s Fstar i)) z‖ ≤
        installedReferenceRowPrice low first r i j

/-- The later reference rows are already available before selecting the
next correction. In the initial grade, contraction from the installed
amplitude lets the same paid first-block rows serve every finite prefix. -/
theorem EndpointReferenceTable.at_amplitude {A : BufferedScalarAtlas ι n M} {B : PhysicalTransferBlocks A}
    {c : ι → X} {s : {r : ℝ // 0 < r}} {Fstar : M → V}
    {ρ h : ℝ} {hρ : 0 < ρ} {analytic : ℕ → ℝ} {low first : ι → ℕ → ℝ}
    (table : EndpointReferenceTable A B c s Fstar analytic ρ hρ)
    (original : InstalledReferenceRows A B.block c s Fstar h low first) {r : ℕ} {p : State}
    (ampLe : p.amplitude ≤ h)
    (entry : p.amplitude ≤ finiteExitCap A B analytic ρ hρ r) :
    IncomingReferenceRows A B.block c s Fstar low first r p := by
  intro i j grade z hz
  by_cases small : j ≤ 1
  · simpa only [installedReferenceRowPrice, if_pos small, Nat.sub_eq_zero_of_le small, pow_zero, one_mul] using
      original.lowRow i j small z hz
  have large : 2 ≤ j := by omega
  cases r with
  | zero =>
    have fromFirst : p.width * p.amplitude ^ (B.block 0).ε ≤ h ^ (B.block 0).ε :=
      (mul_le_of_le_one_left (Real.rpow_nonneg p.positive.le _) p.width_le_one).trans
        (Real.rpow_le_rpow p.positive.le ampLe (B.block 0).ε_pos.le)
    have coeff := pow_le_pow_left₀ (mul_nonneg p.width_pos.le (Real.rpow_nonneg p.positive.le _)) fromFirst (j - 1)
    simpa only [installedReferenceRowPrice, if_neg small, if_pos rfl, ite_true] using
      (mul_le_mul_of_nonneg_right coeff (norm_nonneg _)).trans (original.firstHigh i j large grade z hz)
  | succ r =>
    simpa only [installedReferenceRowPrice, if_neg small, if_neg (Nat.succ_ne_zero r)] using
      table r p.amplitude p.width p.positive entry p.width_pos p.width_le_one i j large grade z hz

/-- Reference rows at a finite recorded prefix depend only on its incoming
state. No existence assumption on a next physical correction is used. -/
theorem EndpointReferenceTable.before_step {A : BufferedScalarAtlas ι n M} {B : PhysicalTransferBlocks A}
    {c : ι → X} {s : {r : ℝ // 0 < r}} {hs : (s : ℝ) ≤ 1} {g : MetricData} {Fstar : M → V}
    {σ ρ : ℝ} {hρ : 0 < ρ} {analytic β : ℕ → ℝ} {h : ℝ} {hp : 0 < h} {hsmall : h < 1}
    {record : ℕ → State → State → Prop} {low first : ι → ℕ → ℝ}
    (table : EndpointReferenceTable A B c s Fstar analytic ρ hρ)
    (original : InstalledReferenceRows A B.block c s Fstar h low first) {r : ℕ} {p : State}
    (chain : (finiteExitSystem A c s hs B.block g Fstar σ β (finiteExitCap A B analytic ρ hρ) ρ).Reached
      record (PhysicalIterationState.first h hp hsmall) r p)
    (entry : p.amplitude ≤ finiteExitCap A B analytic ρ hρ r) :
    IncomingReferenceRows A B.block c s Fstar low first r p := by
  let D := finiteExitSystem A c s hs B.block g Fstar σ β (finiteExitCap A B analytic ρ hρ) ρ
  obtain ⟨j, _, amp⟩ := LocalCorrectionSystem.Reached.amplitude_power (D := D) (start :=
    PhysicalIterationState.first h hp hsmall) hp.le
    (fun r p q op ↦ (show PhysicalFiniteStep A c s hs B.block g Fstar σ β
      (finiteExitCap A B analytic ρ hρ) ρ r p q from op).amplitude) chain
  change p.amplitude = h ^ ((65 / 32 : ℝ) ^ j) at amp
  apply table.at_amplitude original _ entry
  rw [amp]
  calc
    h ^ ((65 / 32 : ℝ) ^ j) ≤ h ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hp hsmall.le
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 65 / 32))
    _ = h := Real.rpow_one h

/-- A solver at the next weight may use all rows of the fixed reference
along the same finite physical prefix. The finite modes and their costs
are still computed against the actual tensor at that prefix. -/
def ReferenceWeightComponentSupply (A : BufferedScalarAtlas ι n M) (B : PhysicalTransferBlocks A)
    (c : ι → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1)
    (g : MetricData) (Fstar : M → V) (σ : ℝ) (K L : ℕ → Fin 4 → ℝ≥0)
    (β analytic : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (start : State) (low first : ι → ℕ → ℝ) : Prop :=
  let cap := finiteExitCap A B analytic ρ hρ
  let D := finiteExitSystem A c s hs B.block g Fstar σ β cap ρ
  let record := ExecutedQuarticWeights A c s hs B.block g Fstar σ K L β
  ∀ r p, D.Reached record start r p → D.standard r p → p.amplitude ≤ cap r → ‖p.low A c s‖ < ρ →
    IncomingReferenceRows A B.block c s Fstar low first r p →
    ∃ selected, PhysicalQuarticComponentSolves A c s hs B.block g Fstar σ r (β r) p (K r) (L r) selected

theorem EndpointReferenceTable.reachable_components {A : BufferedScalarAtlas ι n M}
    {B : PhysicalTransferBlocks A} {c : ι → X} {s : {r : ℝ // 0 < r}} {hs : (s : ℝ) ≤ 1}
    {g : MetricData} {Fstar : M → V} {σ ρ : ℝ} {hρ : 0 < ρ} {K L : ℕ → Fin 4 → ℝ≥0}
    {analytic β : ℕ → ℝ} {h : ℝ} {hp : 0 < h} {hsmall : h < 1} {low first : ι → ℕ → ℝ}
    (table : EndpointReferenceTable A B c s Fstar analytic ρ hρ)
    (original : InstalledReferenceRows A B.block c s Fstar h low first)
    (solve : ReferenceWeightComponentSupply A B c s hs g Fstar σ K L β analytic ρ hρ
      (PhysicalIterationState.first h hp hsmall) low first) :
    ReachableQuarticComponentSupply A c s hs B.block g Fstar σ K L β
      (finiteExitCap A B analytic ρ hρ) ρ (PhysicalIterationState.first h hp hsmall) := by
  intro r p chain std entry near
  exact solve r p chain std entry near (table.before_step original chain entry)

/-- An attained run inherits the incoming estimates, including on steps
that keep the initial grade for several iterations. -/
theorem EndpointReferenceTable.full_on_weight_run {A : BufferedScalarAtlas ι n M}
    {B : PhysicalTransferBlocks A} {c : ι → X} {s : {r : ℝ // 0 < r}} {hs : (s : ℝ) ≤ 1}
    {g : MetricData} {Fstar : M → V} {σ ρ : ℝ} {hρ : 0 < ρ} {analytic β : ℕ → ℝ}
    {h : ℝ} {hp : 0 < h} {hsmall : h < 1} {low first : ι → ℕ → ℝ}
    (table : EndpointReferenceTable A B c s Fstar analytic ρ hρ)
    (original : InstalledReferenceRows A B.block c s Fstar h low first)
    (H : AttainedLocalRun (finiteExitSystem A c s hs B.block g Fstar σ β (finiteExitCap A B analytic ρ hρ) ρ)
      (finiteExitCap A B analytic ρ hρ) ρ (PhysicalIterationState.first h hp hsmall)) :
    ∀ j, IncomingReferenceRows A B.block c s Fstar low first (stageIndex H.entry j) (H.state j) := by
  intro j
  have op : PhysicalFiniteStep A c s hs B.block g Fstar σ β (finiteExitCap A B analytic ρ hρ) ρ
      (stageIndex H.entry j) (H.state j) (H.state (j + 1)) := H.edge j
  have amp := amplitude_closed_form (fun k ↦ (H.state k).amplitude) (H.state 0).positive H.next j
  rw [H.initial] at amp
  change (H.state j).amplitude = h ^ ((65 / 32 : ℝ) ^ j) at amp
  apply table.at_amplitude original _ op.entry
  rw [amp]
  calc
    h ^ ((65 / 32 : ℝ) ^ j) ≤ h ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hp hsmall.le
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 65 / 32))
    _ = h := Real.rpow_one h

/-- After observing the installed map one can reduce all future caps,
retain the measured low and first-block prices, and run the local
construction with any paid choice of those initial rows. -/
def ReferenceWeightPreparation (g auxiliary : MetricData) (A : BufferedScalarAtlas ι n M)
    (B : PhysicalTransferBlocks A) (P : V →L[ℝ] E a) (raw : M → V) (cb db : ℝ)
    (K L : ℕ → Fin 4 → ℝ≥0) (initial β : ℕ → ℝ) (positive : ∀ r, 0 < initial r)
    (ρ : ℝ) (hρ : 0 < ρ) (allowance : ℝ)
    (T : QuarticInstallationPath A g raw (B.block 0).grade (installedQuarticAmplitude A B initial ρ hρ)
      allowance) : Prop :=
  let h := installedQuarticAmplitude A B initial ρ hρ
  let seed : 0 < h ∧ h < 1 ∧ h ≤ finiteExitCap A B initial ρ hρ 0 := by
    have caps := fun r ↦ (finiteExitCap_spec A B (fun _ ↦ 0) ⟨1, zero_lt_one⟩
      le_rfl initial positive ρ hρ r).1
    have original := physicalInitialAmplitude_spec A B.block
      (finiteExitCap A B initial ρ hρ) ρ hρ caps
    exact ⟨original.1, original.2.1.trans_lt (by norm_num),
      original.2.2.trans (min_le_left _ _)⟩
  ∃ analytic : ℕ → ℝ, (∀ r, 0 < analytic r) ∧ analytic 0 = initial 0 ∧ (∀ r, analytic r ≤ initial r) ∧
    installedQuarticAmplitude A B analytic ρ hρ = h ∧ EndpointReferenceTable A B T.c T.s (T.F T.m) analytic ρ hρ ∧
    (∃ C : ℝ, 0 ≤ C ∧ InstalledReferenceRows A B.block T.c T.s (T.F T.m) h (fun _ _ ↦ C) (fun _ _ ↦ C)) ∧
    ∃ I : FiniteInstallationTo auxiliary (P ∘ T.F 0) P (T.F T.m) (cb / 2) (db / 4),
      I.K = T.m ∧ I.F = T.F ∧ I.U = (fun j ↦ T.F (j + 1) - T.F j) ∧
      ∀ low first : ι → ℕ → ℝ, InstalledReferenceRows A B.block T.c T.s (T.F T.m) h low first →
        ReferenceWeightComponentSupply A B T.c T.s T.scale_le_one g (T.F T.m) ((T.s : ℝ) * T.μ) K L β
          analytic ρ hρ (PhysicalIterationState.first h seed.1 seed.2.1) low first →
        RecordedWeightResult A T.c T.s T.scale_le_one B.block g (T.F T.m) K L β
          (finiteExitCap A B analytic ρ hρ) ρ T.μ h seed.1 seed.2.1

variable [CompactSpace M] [T2Space M]

/-- The external fees chosen before the installation are the same fees used
on the individual weights of every subsequent operation. Higher reference
rows at positive grades are priced after the installation, before any solve. -/
def ReferenceWeightEndpoint (g auxiliary : MetricData) (A : BufferedScalarAtlas ι n M) (price : ℝ) : Prop :=
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  ∀ {a : ℕ} (P : V →L[ℝ] E a) (raw : M → V), ContMDiff IM IV ∞ raw →
    ∀ cb db : ℝ, Reference.Draft.heightMargins (P ∘ raw) (fun x y ↦ (riemannianEDist IM x y).toReal) cb db →
    ∃ reserve : ℝ, 0 < reserve ∧ (‖P‖ * price) * reserve < cb / 2 ∧ 2 * ((‖P‖ * price) * reserve) < db / 2 ∧
      ∀ K L : ℕ → Fin 4 → ℝ≥0, ∃ B : PhysicalTransferBlocks A,
        QuarticBlockPrices B (fun r ↦ quarticBlockComparisonPrice (Convergence.Checks.outputGrade
          (blockExponent (r + 1))) (K r) (L r)) (fun r ↦ quarticBlockVelocityPrice (K r)) ∧
        ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ reserve → ∀ (initial β : ℕ → ℝ) (positive : ∀ r, 0 < initial r),
          (∀ r, 0 ≤ β r) → (∀ r, 2 * β r ≤ blockExponent r / 4096) →
          ∃ allowance : ℝ, 0 < allowance ∧
            ∀ T : QuarticInstallationPath A g raw (B.block 0).grade (installedQuarticAmplitude A B initial ρ hρ)
              allowance, ReferenceWeightPreparation g auxiliary A B P raw cb db K L initial β positive ρ hρ allowance T

/-- The endpoint price is uniform over the installed reference. Each fixed
terminal map and its fixed scale determine a single refined cap sequence
valid simultaneously for every reachable prefix at its own incoming width. -/
theorem exists_reference_weight_endpoint (g auxiliary : MetricData) (A : BufferedScalarAtlas ι n M)
    (hA : ∀ i z, |A.cutoff i z| ≤ 1) : ∃ price : ℝ, 0 < price ∧ ReferenceWeightEndpoint g auxiliary A price := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  obtain ⟨price, hp, fixed⟩ := exists_fixed_weight_endpoint g auxiliary A hA
  refine ⟨price, hp, ?_⟩
  intro a P raw rawSmooth cb db height
  obtain ⟨reserve, hr, chord, value, family⟩ := fixed P (half_pos height.1) (half_pos height.2.1)
  refine ⟨reserve, hr, chord, value, ?_⟩
  intro K L
  obtain ⟨B, prices, use⟩ := family K L
  refine ⟨B, prices, ?_⟩
  intro ρ hρ within initial β positive hβ₀ hβ
  let cap := finiteExitCap A B initial ρ hρ
  have capPos (r : ℕ) : 0 < cap r :=
    (finiteExitCap_spec A B (fun _ ↦ 0) ⟨1, zero_lt_one⟩ le_rfl initial positive ρ hρ r).1
  obtain ⟨_, _, install⟩ := exists_finite_installation_height_and_entry_at_scale g auxiliary A B.block cap ρ hρ capPos a
  obtain ⟨allowance, hallow, _, _, applyInstall⟩ := install P cb db height.1 height.2.1
  refine ⟨allowance, hallow, ?_⟩
  intro T
  have smooth₀ : ContMDiff IM IV ∞ (T.F 0) := by rw [T.first]; exact rawSmooth
  have height₀ : Reference.Draft.heightMargins (P ∘ T.F 0)
      (fun x y ↦ (riemannianEDist IM x y).toReal) cb db := by rw [T.first]; exact height
  obtain ⟨I, stages, maps, moves, smooth, installedHeight, entrance⟩ :=
    applyInstall T.F T.debit T.width T.slope T.cost T.m T.μ T.c T.s T.scale_le_one smooth₀ height₀
      T.μ_pos T.slope_pos T.debit_smooth T.steps T.derivative T.value T.remainder T.stage
  let h := installedQuarticAmplitude A B initial ρ hρ
  have seed := installedQuarticAmplitude_spec A B initial positive ρ hρ
  obtain ⟨analytic, pos, first, smaller, sameAmplitude, table⟩ :=
    exists_refined_endpoint_reference_tail A B T.c T.s (T.F T.m) smooth initial positive ρ hρ
  have measured := exists_measured_installed_reference_rows A B.block T.c T.s (T.F T.m) smooth seed.1.le seed.2.1.le
  refine ⟨analytic, pos, first, smaller, sameAmplitude, table, measured, I, stages, maps, moves, ?_⟩
  intro low firstRows original solve
  have paid : h ≤ finiteExitCap A B analytic ρ hρ 0 := by
    rw [finiteExitCap_congr_at A B analytic initial ρ hρ 0 first]
    exact seed.2.2
  have terminal : Reference.Draft.heightMargins (P ∘ T.F T.m)
      (fun x y ↦ (riemannianEDist IM x y).toReal) (cb / 2) (db / 2) := by
    have same : installedPosition (T.F T.m) (fun _ ↦ 0) ((T.s : ℝ) * T.μ) = T.F T.m := by
      funext x
      simp [installedPosition]
    simpa only [same, Function.comp_def] using installedHeight
  exact use ρ hρ within analytic β pos hβ₀ hβ (T.F T.m) smooth T.c T.s T.scale_le_one T.μ T.μ_pos
    T.μ_le_one h seed.1 seed.2.1 entrance.1 paid (table.reachable_components original solve) terminal

/-- The result keeps the executed finite installation, the observation
scale, and the successive concrete weights. Both the pointwise limit and
the prescribed metric refer to the displayed sum of their displacements. -/
def ReferenceWeightRealization (g auxiliary : MetricData) (A : BufferedScalarAtlas ι n M)
    (B : PhysicalTransferBlocks A) (P : V →L[ℝ] E a) (raw : M → V) (cb db : ℝ)
    (K L : ℕ → Fin 4 → ℝ≥0) (initial β : ℕ → ℝ) (positive : ∀ r, 0 < initial r)
    (ρ : ℝ) (hρ : 0 < ρ) (allowance : ℝ)
    (T : QuarticInstallationPath A g raw (B.block 0).grade (installedQuarticAmplitude A B initial ρ hρ)
      allowance) : Prop :=
  let h := installedQuarticAmplitude A B initial ρ hρ
  let seed := installedQuarticAmplitude_spec A B initial positive ρ hρ
  let σ := (T.s : ℝ) * T.μ
  ∃ (analytic : ℕ → ℝ), (∀ r, 0 < analytic r) ∧ analytic 0 = initial 0 ∧
    (∀ r, finiteExitCap A B analytic ρ hρ r ≤ finiteExitCap A B initial ρ hρ r) ∧
    installedQuarticAmplitude A B analytic ρ hρ = h ∧
    ∃ I : FiniteInstallationTo auxiliary (P ∘ T.F 0) P (T.F T.m) (cb / 2) (db / 4),
      I.K = T.m ∧ I.F = T.F ∧ I.U = (fun j ↦ T.F (j + 1) - T.F j) ∧
      let cap := finiteExitCap A B analytic ρ hρ
      let D := finiteExitSystem A T.c T.s T.scale_le_one B.block g (T.F T.m) σ β cap ρ
      ∃ (low first : ι → ℕ → ℝ) (H : AttainedLocalRun D cap ρ (PhysicalIterationState.first h seed.1 seed.2.1))
        (W : ℕ → Fin 4 → QuarticWeight n M),
        InstalledReferenceRows A B.block T.c T.s (T.F T.m) h low first ∧
        (∀ j, let r := stageIndex H.entry j
              IncomingReferenceRows A B.block T.c T.s (T.F T.m) low first r (H.state j) ∧
              PricedQuarticWeights A T.c T.s T.scale_le_one B.block g (T.F T.m) σ r (β r) (H.state j)
                (K r) (L r) (W j)) ∧
        (∀ j, (H.state j).move (H.state (j + 1)) =
          (QuarticPacketFamily.ofWeights (W j)).displacement (Real.sqrt (H.state j).amplitude)) ∧
        let U := fun j ↦ (QuarticPacketFamily.ofWeights (W j)).displacement (Real.sqrt (H.state j).amplitude)
        let F := fun x ↦ T.F T.m x + ∑' j, σ • U j x
        PrescribedMetricWitness g F ∧ ∀ x, Summable (fun j ↦ σ • U j x) ∧
          Tendsto (fun j ↦ installedPosition (T.F T.m) ((T.s : ℝ) • (H.state j).position) T.μ x)
            atTop (𝓝 (F x)) ∧ ‖F x - T.F T.m x‖ ≤ σ * (ρ / 4)

/-- The geometric producers receive the first row measurements and the high
tail for this terminal map before making their finite component selections.
Their own tighter measured prices may be used in the resulting run. -/
theorem ReferenceWeightPreparation.realizes {g auxiliary : MetricData} {A : BufferedScalarAtlas ι n M}
    {B : PhysicalTransferBlocks A} {P : V →L[ℝ] E a} {raw : M → V} {cb db : ℝ}
    {K L : ℕ → Fin 4 → ℝ≥0} {initial β : ℕ → ℝ} {positive : ∀ r, 0 < initial r}
    {ρ : ℝ} {hρ : 0 < ρ} {allowance : ℝ}
    {T : QuarticInstallationPath A g raw (B.block 0).grade (installedQuarticAmplitude A B initial ρ hρ)
      allowance}
    (prepared : ReferenceWeightPreparation g auxiliary A B P raw cb db K L initial β positive ρ hρ allowance T)
    (produce : let h := installedQuarticAmplitude A B initial ρ hρ
      let seed := installedQuarticAmplitude_spec A B initial positive ρ hρ
      ∀ analytic : ℕ → ℝ, (∀ r, 0 < analytic r) → analytic 0 = initial 0 → (∀ r, analytic r ≤ initial r) →
        installedQuarticAmplitude A B analytic ρ hρ = h → EndpointReferenceTable A B T.c T.s (T.F T.m) analytic ρ hρ →
        ∀ C : ℝ, 0 ≤ C → InstalledReferenceRows A B.block T.c T.s (T.F T.m) h (fun _ _ ↦ C) (fun _ _ ↦ C) →
        ∃ low first : ι → ℕ → ℝ, InstalledReferenceRows A B.block T.c T.s (T.F T.m) h low first ∧
          ReferenceWeightComponentSupply A B T.c T.s T.scale_le_one g (T.F T.m) ((T.s : ℝ) * T.μ)
            K L β analytic ρ hρ (PhysicalIterationState.first h seed.1 seed.2.1) low first) :
    ReferenceWeightRealization g auxiliary A B P raw cb db K L initial β positive ρ hρ allowance T := by
  classical
  let h := installedQuarticAmplitude A B initial ρ hρ
  have seed := installedQuarticAmplitude_spec A B initial positive ρ hρ
  let σ := (T.s : ℝ) * T.μ
  obtain ⟨analytic, pos, atZero, smaller, sameAmplitude, table, ⟨C, hC, measured⟩, I, stages, maps, moves, use⟩ :=
    prepared
  obtain ⟨low, first, original, supply⟩ := produce analytic pos atZero smaller sameAmplitude table C hC measured
  have result := use low first original supply
  obtain ⟨H, W, fees, move, metric⟩ := RecordedWeightResult.packetSeries A T.c T.s T.scale_le_one
    B.block g (T.F T.m) result
  refine ⟨analytic, pos, atZero, finiteExitCap_mono A B analytic initial ρ hρ smaller,
    sameAmplitude, I, stages, maps, moves, low, first, H, W, original,
    fun j ↦ ⟨table.full_on_weight_run original H j, fees j⟩, move, metric, ?_⟩
  intro x
  let U := fun j ↦ (QuarticPacketFamily.ofWeights (W j)).displacement (Real.sqrt (H.state j).amplitude)
  have terms (j : ℕ) : σ • ((H.state (j + 1)).position x - (H.state j).position x) = σ • U j x :=
    congrArg (fun f : M → V ↦ σ • f x) (move j)
  have sameTerms : (fun j ↦ σ • ((H.state (j + 1)).position x - (H.state j).position x)) =
      (fun j ↦ σ • U j x) := funext terms
  have sameSum : installedQuarticSeries (T.F T.m) H.state T.s T.μ x =
      T.F T.m x + ∑' j, σ • U j x := congrArg (T.F T.m x + ·) (tsum_congr terms)
  obtain ⟨summable, limit, bound⟩ := installedQuarticSeries_of_run A B g (T.F T.m) T.c T.s T.scale_le_one
    T.μ T.μ_pos.le analytic β pos ρ hρ h seed.1 seed.2.1 H x
  refine ⟨?_, ?_, ?_⟩
  · exact sameTerms ▸ summable
  · rw [sameSum] at limit
    exact limit
  · rw [sameSum] at bound
    exact bound

end CriticalEmbedding.Endpoint

