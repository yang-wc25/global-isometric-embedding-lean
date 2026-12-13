import CriticalEmbedding.Coefficients.NativeSmoothedShapeElection
import CriticalEmbedding.Endpoint.NativeOriginalCubature

noncomputable section
open Manifold Bundle Set Filter GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators NNReal
namespace CriticalEmbedding.Convergence
open Correction.Phase1 Installation Smoothing

/-- Only for the outgoing width and the independent fourth correction.
The determinant and quadrature exponents of the earlier frequency bands are unchanged. -/
def fourthExitSlope (r : ℕ) : ℝ := blockExponent r / 8192

theorem fourthExitSlope_spec (r : ℕ) :
    0 < fourthExitSlope r ∧ 2 * fourthExitSlope r ≤ blockExponent r / 4096 :=
  ⟨div_pos (blockExponent_pos r) (by norm_num), by unfold fourthExitSlope; linarith⟩

theorem fourthExitSlope_order (n r m : ℕ) :
    let e := blockExponent r
    let d := nativeGridFeedbackDepth n r
    let p := d - 520
    m + p + 5 ≤ quarticFeedbackSourceOrder m d 2 ∧
    1/8 + 3*e + e/32 + 1/40 < ((p+1:ℕ):ℝ) * fourthExitSlope r := by
  intro e d p
  have paid := (nativeGridFeedbackDepth_spec n r).1
  change 4 < ((d+1:ℕ):ℝ) * ((32/10000)*e) at paid
  have he : e ≤ 1/32768 := blockExponent_le r
  have hd : 520 ≤ d := by
    by_contra! small
    have cap : ((d+1:ℕ):ℝ) ≤ 520 := by exact_mod_cast (show d+1 ≤ 520 by omega)
    have hit := mul_le_mul_of_nonneg_right cap (show 0 ≤ (32/10000)*e from
      mul_nonneg (by norm_num) (blockExponent_pos r).le)
    linarith only [hit,paid,he]
  have count : ((d+1:ℕ):ℝ) = ((p+1:ℕ):ℝ) + 520 := by
    dsimp only [p]
    exact_mod_cast (show d+1 = d-520+1+520 by omega)
  rw [count] at paid
  constructor
  · rw [(quarticFeedbackSourceOrder_values m d).2.2]
    dsimp only [p]
    omega
  · change _ < ((p+1:ℕ):ℝ) * (e/8192)
    linarith only [paid,he]

/-- The paid coarse order gives a spare power after undoing the normalization
of the fourth tensor. The domain widths here are square roots of wavelengths. -/
theorem fourthExitSlope_zero_price (n r : ℕ) {h : ℝ} (hh : 0 < h) (small : h ≤ 1) :
    let e := blockExponent r
    let p := nativeGridFeedbackDepth n r - 520
    let gain := (h^e)^(-3:ℝ)*h^(-(e/32))
    let coarse := Real.sqrt (h^e)
    let fine := Real.sqrt (h^(e + 2*fourthExitSlope r))
    gain * (fine / coarse)^(p+1) ≤ h^(1/8+1/40:ℝ) := by
  intro e p gain coarse fine
  have ratio : fine / coarse = h^(fourthExitSlope r) := by
    dsimp only [fine,coarse]
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hh.le,
      ← Real.rpow_mul hh.le, ← Real.rpow_sub hh]
    congr 1
    ring
  have order : 1/8 + 3*e + e/32 + 1/40 < ((p+1:ℕ):ℝ) * fourthExitSlope r :=
    (fourthExitSlope_order n r 0).2
  rw [ratio]
  dsimp only [gain]
  rw [← Real.rpow_natCast (h ^ fourthExitSlope r), ← Real.rpow_mul hh.le,
    ← Real.rpow_mul hh.le, ← Real.rpow_add hh, ← Real.rpow_add hh]
  apply Real.rpow_le_rpow_of_exponent_ge hh small
  linarith only [order]

theorem fourthExitSlope_width {n r : ℕ} (P : PhysicalFeedbackParameters n r)
    {h : ℝ} (hh : 0 < h) (small : h ≤ 1) :
    h^(blockExponent r + 2*fourthExitSlope r) ≤ h^(blockExponent r + 2*P.β) :=
  Real.rpow_le_rpow_of_exponent_ge hh small
    (by unfold fourthExitSlope; linarith only [P.fine_width])

#print axioms fourthExitSlope_order
#print axioms fourthExitSlope_zero_price
#print axioms fourthExitSlope_width
end CriticalEmbedding.Convergence
end

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Reference Endpoint Convergence Convergence.Smoothing Correction.Phase1 Installation
open Installation.TerminalMetricBudget Installation.TerminalMetricBudget.InstalledPacket
open scoped ContDiff Topology NNReal

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M]
  {L : Type*} [Fintype L]

/-- The exit comparison uses only this upper bound. Angular prices
and the material determinant still read the original parameters. -/
abbrev RegisteredExitRule (d : ℕ) :=
  ∀ k : ℕ, PhysicalFeedbackParameters d k → {x : ℝ // 0 ≤ x ∧ 2*x ≤ blockExponent k / 4096}

def registeredOriginalExit (d : ℕ) : RegisteredExitRule d :=
  fun _ p => ⟨p.β,p.beta_pos.le,p.fine_width⟩

def registeredFineExit (d : ℕ) : RegisteredExitRule d :=
  fun k _ => ⟨fourthExitSlope k,(fourthExitSlope_spec k).1.le,(fourthExitSlope_spec k).2⟩

/-- The endpoint first reserves the height margins. On the chosen blocks,
the same terminal map supplies the reference rows of each incoming state.
A packet solve on these states suffices for the physical series at that
map, with the analytic budget restricted by the installed amplitude. -/
theorem exists_registered_quartic_return_using (route : RegisteredExitRule n)
    (g : Reference.Draft.Metric n M) (h₇ : 7 ≤ n)
    (atlas : BufferedScalarAtlas L n M) (cutoff : ∀ i y, |atlas.cutoff i y| ≤ 1)
    {cb db : ℝ} (cbPos : 0 < cb) (dbPos : 0 < db) :
    ∃ price > (0:ℝ), ∃ reserve > (0:ℝ),
    (‖criticalHeightReadout n h₇‖*price)*reserve < cb/2 ∧
    2*((‖criticalHeightReadout n h₇‖*price)*reserve) < db/2 ∧
    ∀ comparison velocity : ℕ → ℝ≥0, ∀ chosen : PhysicalTransferBlocks atlas,
    ObservedQuarticBlockPrices chosen comparison velocity →
    ∀ room : ℝ, ∀ positive : 0 < room, room ≤ reserve →
    ∀ initial : ℕ → ℝ, ∀ hp : (∀ k, 0 < initial k),
    ∀ (parAt : ∀ k, PhysicalFeedbackParameters n k)
      (height₀ : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
      (Fout : M → CriticalEmbedding.E (criticalDim n))
      (e : {v : ℝ // 0 < v}) (μ : ℝ), 0 < μ → μ ≤ 1 →
    EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=chosen) (analytic:=initial)
      (hα:=hp) (guard:=room) (hg:=positive) height₀ cb db Fout e μ →
    ∀ (centers : L → CriticalEmbedding.E n) (small : (e:ℝ) ≤ 1) (caps : ℕ → ℝ),
    (∀ k, 0 < caps k) → caps 0 = initial 0 →
    EndpointReferenceTable atlas chosen centers e Fout caps room positive →
    let h₀ := installedQuarticAmplitude atlas chosen initial room positive
    let spec := installedQuarticAmplitude_spec atlas chosen initial hp room positive
    let σ := (e:ℝ)*μ
    let β := fun k => (route k (parAt k) : ℝ)
    let cap := finiteExitCap atlas chosen caps room positive
    let clipped := fun k => min (caps k) h₀
    ∃ C ≥ (0:ℝ), InstalledReferenceRows atlas chosen.block centers e Fout h₀
      (fun _ _ => C) (fun _ _ => C) ∧
    ((∀ k (state : PhysicalIterationState (n:=n) (M:=M)),
       PhysicalIterationStandard atlas centers e small chosen.block g Fout σ k state →
       state.amplitude ≤ h₀ → state.amplitude ≤ cap k → ‖state.low atlas centers e‖ < room →
       IncomingReferenceRows atlas chosen.block centers e Fout (fun _ _ => C) (fun _ _ => C) k state →
       PhysicalQuarticPacketSolve atlas centers e small chosen.block g Fout σ k (β k) state) →
     FixedScaleQuarticResult atlas chosen.block g Fout centers e small μ β
       (finiteExitCap atlas chosen clipped room positive) room h₀ spec.1 spec.2.1 ∧
     ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness g F) := by
  obtain ⟨price,pricePos,endpoint⟩ := exists_observed_fixed_quartic_endpoint g g atlas cutoff
  obtain ⟨reserve,reservePos,chord,value,run⟩ :=
    endpoint (criticalHeightReadout n h₇) (half_pos cbPos) (half_pos dbPos)
  refine ⟨price,pricePos,reserve,reservePos,chord,value,?_⟩
  intro comparison velocity chosen observed room positive fits initial hp parAt
    height₀ Fout e μ μpos μone installed centers small caps capsPos atZero table
    h₀ spec σ β cap clipped
  obtain ⟨_,_,entered,_,_,_⟩ := installed.2.2.2.2 centers
  have standard : PhysicalIterationStandard atlas centers e small chosen.block g Fout σ 0
      (PhysicalIterationState.first h₀ spec.1 spec.2.1) := entered.1
  have first : h₀ ≤ cap 0 := by
    change h₀ ≤ finiteExitCap atlas chosen caps room positive 0
    rw [finiteExitCap_congr_at atlas chosen caps initial room positive 0 atZero]
    exact entered.2.2.2.1
  obtain ⟨C,hC,rows⟩ := exists_measured_installed_reference_rows atlas chosen.block centers e
    Fout installed.1 spec.1.le spec.2.1.le
  refine ⟨C,hC,rows,?_⟩
  intro solve
  obtain ⟨paid,start,available⟩ :=
    quarticReturnAvailable_at_installed_amplitude atlas chosen centers e small g Fout σ β caps
      capsPos room positive h₀ spec.1 first (fun k state std init exit low =>
        solve k state std init exit low (table.at_amplitude (r:=k) (p:=state) rows init exit))
  have result := run comparison velocity chosen observed room positive fits clipped β paid
    (fun k => (route k (parAt k)).property.1) (fun k => (route k (parAt k)).property.2)
    Fout installed.1 centers e small μ μpos μone h₀ spec.1 spec.2.1
    standard start available installed.2.2.1
  obtain ⟨H,witness⟩ := result
  exact ⟨⟨H,witness⟩,installedQuarticSeries Fout H.state e μ,witness⟩

#print axioms exists_registered_quartic_return_using

theorem exists_registered_quartic_return
    (g : Reference.Draft.Metric n M) (h₇ : 7 ≤ n)
    (atlas : BufferedScalarAtlas L n M) (cutoff : ∀ i y, |atlas.cutoff i y| ≤ 1)
    {cb db : ℝ} (cbPos : 0 < cb) (dbPos : 0 < db) :
    ∃ price > (0:ℝ), ∃ reserve > (0:ℝ),
    (‖criticalHeightReadout n h₇‖*price)*reserve < cb/2 ∧
    2*((‖criticalHeightReadout n h₇‖*price)*reserve) < db/2 ∧
    ∀ comparison velocity : ℕ → ℝ≥0, ∀ chosen : PhysicalTransferBlocks atlas,
    ObservedQuarticBlockPrices chosen comparison velocity →
    ∀ room : ℝ, ∀ positive : 0 < room, room ≤ reserve →
    ∀ initial : ℕ → ℝ, ∀ hp : (∀ k, 0 < initial k),
    ∀ (parAt : ∀ k, PhysicalFeedbackParameters n k)
      (height₀ : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
      (Fout : M → CriticalEmbedding.E (criticalDim n))
      (e : {v : ℝ // 0 < v}) (μ : ℝ), 0 < μ → μ ≤ 1 →
    EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=chosen) (analytic:=initial)
      (hα:=hp) (guard:=room) (hg:=positive) height₀ cb db Fout e μ →
    ∀ (centers : L → CriticalEmbedding.E n) (small : (e:ℝ) ≤ 1) (caps : ℕ → ℝ),
    (∀ k, 0 < caps k) → caps 0 = initial 0 →
    EndpointReferenceTable atlas chosen centers e Fout caps room positive →
    let h₀ := installedQuarticAmplitude atlas chosen initial room positive
    let spec := installedQuarticAmplitude_spec atlas chosen initial hp room positive
    let σ := (e:ℝ)*μ
    let β := fun k => (parAt k).β
    let cap := finiteExitCap atlas chosen caps room positive
    let clipped := fun k => min (caps k) h₀
    ∃ C ≥ (0:ℝ), InstalledReferenceRows atlas chosen.block centers e Fout h₀
      (fun _ _ => C) (fun _ _ => C) ∧
    ((∀ k (state : PhysicalIterationState (n:=n) (M:=M)),
       PhysicalIterationStandard atlas centers e small chosen.block g Fout σ k state →
       state.amplitude ≤ h₀ → state.amplitude ≤ cap k → ‖state.low atlas centers e‖ < room →
       IncomingReferenceRows atlas chosen.block centers e Fout (fun _ _ => C) (fun _ _ => C) k state →
       PhysicalQuarticPacketSolve atlas centers e small chosen.block g Fout σ k (β k) state) →
     FixedScaleQuarticResult atlas chosen.block g Fout centers e small μ β
       (finiteExitCap atlas chosen clipped room positive) room h₀ spec.1 spec.2.1 ∧
     ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness g F) := by
  exact exists_registered_quartic_return_using (registeredOriginalExit n) g h₇ atlas cutoff cbPos dbPos
#print axioms exists_registered_quartic_return

/-- The incoming reference data, prices and cutoffs all belong to a single
state. Even the zeroth stage must enter through the actual installed cap. -/
structure RegisteredFailedStage
    (atlas : BufferedScalarAtlas L n M) (chosen : PhysicalTransferBlocks atlas)
    (centers : L → CriticalEmbedding.E n) (e : {v : ℝ // 0 < v}) (small : (e:ℝ) ≤ 1)
    (g : Reference.Draft.Metric n M) (Fout : M → CriticalEmbedding.E (criticalDim n))
    (σ : ℝ) (β : ℕ → ℝ) (h₀ room : ℝ) (cap : ℕ → ℝ) where
  C : ℝ
  nonneg : 0 ≤ C
  reference : InstalledReferenceRows atlas chosen.block centers e Fout h₀
    (fun _ _ => C) (fun _ _ => C)
  stage : ℕ
  state : PhysicalIterationState (n:=n) (M:=M)
  standard : PhysicalIterationStandard atlas centers e small chosen.block g Fout σ stage state
  initial : state.amplitude ≤ h₀
  exit : state.amplitude ≤ cap stage
  low : ‖state.low atlas centers e‖ < room
  rows : IncomingReferenceRows atlas chosen.block centers e Fout
    (fun _ _ => C) (fun _ _ => C) stage state
  failure : ¬ PhysicalQuarticPacketSolve atlas centers e small chosen.block g Fout σ stage (β stage) state

/-- Only the three atlas prices change. The smoothing pair, grade and
width are unchanged. -/
def registeredIntegralBlocks (B aux : ℕ → TransferBlock) (k : ℕ) : TransferBlock :=
  { (B k) with
    overlap := (aux k).overlap, partitionPrice := (aux k).partitionPrice,
    transitionPrice := (aux k).transitionPrice }

/-- The ordinary receipt is unchanged when the extra observations are
omitted. The enlarged receipt records both on the same witnesses. -/
abbrev RegisteredSourceFields (retain : Bool) (ordinary extra : Prop) : Prop :=
  match retain with
  | false => ordinary
  | true => ordinary ∧ extra

theorem RegisteredSourceFields.mk (retain : Bool) {ordinary extra : Prop}
    (old : ordinary) (more : extra) : RegisteredSourceFields retain ordinary extra := by
  cases retain with
  | false => exact old
  | true => exact ⟨old,more⟩

theorem registered_integral_observation_lower
    {atlas : BufferedScalarAtlas L n M} {B : TransferBlock} {j m : ℕ}
    (obs : CorrectionSourceObservation atlas B m) (hj : j ≤ m) :
    CorrectionSourceObservation atlas B j := by
  intro c s hs i z hz
  exact (obs c s hs i z hz).lower_grade hj

#print axioms registered_integral_observation_lower

set_option maxHeartbeats 12000000 in
/-- Book the integral orders before requesting the first amplitude. The
unweighted rows of the elected map are used only at stage zero. Later
thresholds can be intersected with the material schedule after election. -/
theorem exists_registered_integral_purchase_with_atlas
    (atlas : BufferedScalarAtlas L n M) (unit : ∀ i w, |atlas.cutoff i w| ≤ 1)
    (chosen : PhysicalTransferBlocks atlas) {comparison velocity : ℕ → ℝ≥0}
    (prices : ObservedQuarticBlockPrices chosen comparison velocity)
    (room : ℝ) (pos : 0 < room) (wanted : ℕ → ℕ) :
    let orders := fun k => max (chosen.block (k+1)).grade (wanted k)
    ∃ (aux : ℕ → TransferBlock) (firstCap : ℝ),
    (∀ k, CorrectionSourceObservation atlas (registeredIntegralBlocks chosen.block aux k) (orders k)) ∧
    0 < firstCap ∧
    ∀ {initial : ℕ → ℝ}, initial 0 ≤ firstCap →
    ∀ (g : Reference.Draft.Metric n M) (F : M → CriticalEmbedding.E (criticalDim n))
      (c : L → CriticalEmbedding.E n) (e : {v : ℝ // 0 < v}) (small : (e:ℝ) ≤ 1)
      (μ weightL α : ℝ), 0 < μ → μ ≤ 1 →
      ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ F →
    ∀ G : ℕ, orders 0 ≤ G →
    (∀ i y, y ∈ atlas.observationSet c e i → ∀ j : ℕ, 1 ≤ j → j ≤ G →
      ‖iteratedFDeriv ℝ (j+1) (nativePosition (F ∘ ((atlas.chart i).symm :
        CriticalEmbedding.E n → M)) (c i) e) y‖ ≤ 1/2) →
    OriginalFeedbackRefinement atlas chosen g F c e small μ weightL α room pos initial G →
    let h₀ := installedQuarticAmplitude atlas chosen initial room pos
    ∃ tail : ℕ → ℝ, (∀ r, 0 < tail r ∧ tail r ≤ initial r) ∧ tail 0 = initial 0 ∧
      installedQuarticAmplitude atlas chosen tail room pos = h₀ ∧
      EndpointReferenceTable atlas chosen c e F tail room pos ∧
      ∀ r (p : PhysicalIterationState (n:=n) (M:=M)),
      PhysicalIterationStandard atlas c e small chosen.block g F ((e:ℝ)*μ) r p →
      p.amplitude ≤ h₀ → p.amplitude ≤ finiteExitCap atlas chosen tail room pos r →
      ‖p.low atlas c e‖ ≤ room →
      PhysicalCorrectionOrderAt atlas c e chosen.block g F μ weightL α room r
        (firstMeasuredFeedbackOrder chosen G r) p ∧
      PhysicalCorrectionOrderAt atlas c e (registeredIntegralBlocks chosen.block aux)
        g F μ weightL α room r (orders r) p := by
  intro orders
  have enough (r : ℕ) : (chosen.block (r+1)).grade ≤ orders r := le_max_left _ _
  have increasing (r : ℕ) : (chosen.block r).grade ≤ (chosen.block (r+1)).grade := by
    rw [(prices.prices r).1,(prices.prices (r+1)).1]
    exact physicalOutputGrade_mono r
  have book (r : ℕ) : ∃ Q : TransferBlock, CorrectionSourceObservation atlas
      (registeredIntegralBlocks chosen.block (fun _ => Q) r) (orders r) := by
    obtain ⟨P,T,hP,hT,price⟩ := atlas.exists_native_observation_prices (orders r+1)
    refine ⟨{ (chosen.block r) with
      overlap := Fintype.card L, partitionPrice := ⟨P,hP⟩,
      transitionPrice := ⟨T,zero_le_one.trans hT⟩ },?_⟩
    intro c s hs i z hz
    have atPoint := price c s hs i z hz
    exact ⟨Finset.card_le_univ _,fun t ht => (atPoint t ht).1,fun t ht => (atPoint t ht).2⟩
  choose aux obs using book
  let B := registeredIntegralBlocks chosen.block aux
  let exitCap := physicalUniformThreshold atlas B (fun _ => 1) room pos
  have exitPos (r : ℕ) : 0 < exitCap r :=
    (physicalUniformThreshold_spec atlas B (fun _ => 1) room pos (fun _ => zero_lt_one) r).1
  obtain ⟨_,first,_,firstPos,_,perturb⟩ := exists_physicalComparisonFirstArray_perturbation_cap
    atlas (B 0).grade (orders 0) (B 0).ε_pos pos.le
  refine ⟨aux,min first (exitCap 0),obs,lt_min firstPos (exitPos 0),?_⟩
  intro initial entry g F c e small μ weightL α hμ hμ1 smooth G wide rows paid h₀
  obtain ⟨old,fees,zero,_,table,read⟩ := paid
  choose later laterPos laterBelow laterRows using fun k : ℕ => exists_physicalComparisonFirstArray_cap
    atlas c e small F smooth (B (k+1)).grade (orders (k+1)) (B (k+1)).ε_pos pos.le
  let tail : ℕ → ℝ
    | 0 => old 0
    | k+1 => min (old (k+1)) (min (later k) (exitCap (k+1)))
  have below (r : ℕ) : tail r ≤ old r := by
    cases r with
    | zero => exact le_rfl
    | succ k => exact min_le_left _ _
  have unchanged : tail 0 = initial 0 := zero
  have bounds (r : ℕ) : 0 < tail r ∧ tail r ≤ initial r := by
    refine ⟨?_,(below r).trans (fees r).2⟩
    cases r with
    | zero => exact (fees 0).1
    | succ k => exact lt_min (fees (k+1)).1 (lt_min (laterPos k) (exitPos (k+1)))
  have mono := finiteExitCap_mono atlas chosen tail old room pos below
  refine ⟨tail,bounds,unchanged,
    installedQuarticAmplitude_initial_congr atlas chosen tail initial room pos unchanged,?_,?_⟩
  · intro r amp u ha inside hu hu1 i j hj hJ y hy
    exact table r amp u ha (inside.trans (mono (r+1))) hu hu1 i j hj hJ y hy
  intro r p st smallAmp atSlot lowPaid
  have raw := read r p st smallAmp (atSlot.trans (mono r)) lowPaid
  have slot : p.amplitude ≤ tail r :=
    (atSlot.trans (finiteExitCap_le_uniform atlas chosen tail room pos r)).trans (min_le_left _ _)
  have atExit : p.amplitude ≤ exitCap r := by
    cases r with
    | zero => exact slot.trans ((bounds 0).2.trans (entry.trans (min_le_right _ _)))
    | succ k => exact slot.trans ((min_le_right _ _).trans (min_le_right _ _))
  have nativeCap := atExit.trans
    (physicalUniformThreshold_native atlas B (fun _ => 1) room pos c e small r).2
  have demandAt (N : ℕ) (lo : (B r).grade ≤ N) (hi : N ≤ orders r)
      (i : L) (y : CriticalEmbedding.E n) (hy : y ∈ atlas.observationSet c e i) :=
    nativeComparisonDemand_high_jets atlas unit c e small (B r) N lo g F p.position smooth
      p.smooth μ p.amplitude p.width room p.positive p.width_pos p.width_le_one pos.le nativeCap
      ⟨st.1.tensor,st.1.position⟩ lowPaid i y hy ((obs r c e small i y hy).lower_grade hi)
  refine ⟨raw,⟨raw.1.1,raw.1.2.1,?_⟩,?_⟩
  · intro i y hy
    exact ⟨demandAt _ (increasing r) (enough r) i y hy,(raw.1.2.2 i y hy).2⟩
  intro i y hy
  refine ⟨?_,demandAt _ ((increasing r).trans (enough r)) le_rfl i y hy⟩
  intro j hj hJ
  let σ := (e:ℝ)*μ
  let demand := originalTransferDemand g (installedPosition F p.position σ) σ p.amplitude
  cases r with
  | zero =>
    obtain ⟨_,_,_,test⟩ := perturb p.amplitude p.width p.positive
      (slot.trans ((bounds 0).2.trans (entry.trans (min_le_left _ _)))) p.width_pos p.width_le_one
    have atRef : ‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap atlas c e F i)) y‖ ≤ 1/2 := by
      rw [norm_iteratedFDeriv_fderiv,
        nativeReferenceMap_eq_centered_jet atlas c e _ smooth i y hy (j+1) (by omega)]
      exact rows i y hy j (by omega) (hJ.trans wide)
    have w1 : p.width*p.amplitude^(B 0).ε ≤ 1 :=
      mul_le_one₀ p.width_le_one (Real.rpow_nonneg p.positive.le _)
        (Real.rpow_le_one p.positive.le p.small.le (B 0).ε_pos.le)
    have factor : (p.width*p.amplitude^(B 0).ε)^(j-1) ≤ 1 := pow_le_one₀
      (mul_nonneg p.width_pos.le (Real.rpow_nonneg p.positive.le _)) w1
    have scaled := (mul_le_of_le_one_left (norm_nonneg _) factor).trans atRef
    exact (test c e small μ hμ.le hμ1 p.position p.smooth lowPaid).2 F smooth demand i j hj hJ y hy scaled
  | succ k =>
    exact laterRows k p.amplitude p.width p.positive (slot.trans ((min_le_right _ _).trans (min_le_left _ _)))
      p.width_pos p.width_le_one μ hμ.le hμ1 p.position p.smooth lowPaid demand j hj hJ i y hy

#print axioms exists_registered_integral_purchase_with_atlas

set_option maxHeartbeats 12000000 in
theorem exists_registered_integral_purchase
    (atlas : BufferedScalarAtlas L n M) (unit : ∀ i w, |atlas.cutoff i w| ≤ 1)
    (chosen : PhysicalTransferBlocks atlas) {comparison velocity : ℕ → ℝ≥0}
    (prices : ObservedQuarticBlockPrices chosen comparison velocity)
    (room : ℝ) (pos : 0 < room) (wanted : ℕ → ℕ) :
    let orders := fun k => max (chosen.block (k+1)).grade (wanted k)
    ∃ (aux : ℕ → TransferBlock) (firstCap : ℝ), 0 < firstCap ∧
    ∀ {initial : ℕ → ℝ}, initial 0 ≤ firstCap →
    ∀ (g : Reference.Draft.Metric n M) (F : M → CriticalEmbedding.E (criticalDim n))
      (c : L → CriticalEmbedding.E n) (e : {v : ℝ // 0 < v}) (small : (e:ℝ) ≤ 1)
      (μ weightL α : ℝ), 0 < μ → μ ≤ 1 →
      ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ F →
    ∀ G : ℕ, orders 0 ≤ G →
    (∀ i y, y ∈ atlas.observationSet c e i → ∀ j : ℕ, 1 ≤ j → j ≤ G →
      ‖iteratedFDeriv ℝ (j+1) (nativePosition (F ∘ ((atlas.chart i).symm :
        CriticalEmbedding.E n → M)) (c i) e) y‖ ≤ 1/2) →
    OriginalFeedbackRefinement atlas chosen g F c e small μ weightL α room pos initial G →
    let h₀ := installedQuarticAmplitude atlas chosen initial room pos
    ∃ tail : ℕ → ℝ, (∀ r, 0 < tail r ∧ tail r ≤ initial r) ∧ tail 0 = initial 0 ∧
      installedQuarticAmplitude atlas chosen tail room pos = h₀ ∧
      EndpointReferenceTable atlas chosen c e F tail room pos ∧
      ∀ r (p : PhysicalIterationState (n:=n) (M:=M)),
      PhysicalIterationStandard atlas c e small chosen.block g F ((e:ℝ)*μ) r p →
      p.amplitude ≤ h₀ → p.amplitude ≤ finiteExitCap atlas chosen tail room pos r →
      ‖p.low atlas c e‖ ≤ room →
      PhysicalCorrectionOrderAt atlas c e chosen.block g F μ weightL α room r
        (firstMeasuredFeedbackOrder chosen G r) p ∧
      PhysicalCorrectionOrderAt atlas c e (registeredIntegralBlocks chosen.block aux)
        g F μ weightL α room r (orders r) p := by
  intro orders
  obtain ⟨aux,firstCap,_,positive,paid⟩ :=
    exists_registered_integral_purchase_with_atlas atlas unit chosen prices room pos wanted
  exact ⟨aux,firstCap,positive,paid⟩

#print axioms exists_registered_integral_purchase

theorem RegisteredFailedStage.payment
    {atlas : BufferedScalarAtlas L n M} {chosen : PhysicalTransferBlocks atlas}
    {centers : L → CriticalEmbedding.E n} {e : {v : ℝ // 0 < v}} {small : (e:ℝ) ≤ 1}
    {g : Reference.Draft.Metric n M} {Fout : M → CriticalEmbedding.E (criticalDim n)}
    {σ : ℝ} {β : ℕ → ℝ} {h₀ room : ℝ} {cap : ℕ → ℝ}
    (failure : RegisteredFailedStage atlas chosen centers e small g Fout σ β h₀ room cap)
    {P : ℕ → ℝ → Prop}
    (paid : ∀ k : ℕ, let entry := if k = 0 then h₀ else cap k
      0 < entry ∧ ∀ h : ℝ, 0 < h → h ≤ entry → P k h) :
    P failure.stage failure.state.amplitude := by
  apply (paid failure.stage).2 _ failure.state.positive
  split
  · exact failure.initial
  · exact failure.exit

theorem exists_registered_obstruction_using (route : RegisteredExitRule n)
    (g : Reference.Draft.Metric n M) (h₇ : 7 ≤ n)
    (atlas : BufferedScalarAtlas L n M) (cutoff : ∀ i y, |atlas.cutoff i y| ≤ 1)
    {cb db : ℝ} (cbPos : 0 < cb) (dbPos : 0 < db)
    (absent : ¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness g F) :
    ∃ price > (0:ℝ), ∃ reserve > (0:ℝ),
    (‖criticalHeightReadout n h₇‖*price)*reserve < cb/2 ∧
    2*((‖criticalHeightReadout n h₇‖*price)*reserve) < db/2 ∧
    ∀ comparison velocity : ℕ → ℝ≥0, ∀ chosen : PhysicalTransferBlocks atlas,
    ObservedQuarticBlockPrices chosen comparison velocity →
    ∀ room : ℝ, ∀ positive : 0 < room, room ≤ reserve →
    ∀ initial : ℕ → ℝ, ∀ hp : (∀ k, 0 < initial k),
    ∀ (parAt : ∀ k, PhysicalFeedbackParameters n k)
      (height₀ : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
      (Fout : M → CriticalEmbedding.E (criticalDim n))
      (e : {v : ℝ // 0 < v}) (μ : ℝ), 0 < μ → μ ≤ 1 →
    EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=chosen) (analytic:=initial)
      (hα:=hp) (guard:=room) (hg:=positive) height₀ cb db Fout e μ →
    ∀ (centers : L → CriticalEmbedding.E n) (small : (e:ℝ) ≤ 1) (caps : ℕ → ℝ),
    (∀ k, 0 < caps k) → caps 0 = initial 0 →
    EndpointReferenceTable atlas chosen centers e Fout caps room positive →
    let h₀ := installedQuarticAmplitude atlas chosen initial room positive
    Nonempty (RegisteredFailedStage atlas chosen centers e small g Fout ((e:ℝ)*μ)
      (fun k => (route k (parAt k) : ℝ)) h₀ room (finiteExitCap atlas chosen caps room positive)) := by
  obtain ⟨price,hprice,reserve,hres,chord,value,run⟩ :=
    exists_registered_quartic_return_using route g h₇ atlas cutoff cbPos dbPos
  refine ⟨price,hprice,reserve,hres,chord,value,?_⟩
  intro comparison velocity chosen observed room positive fits initial hp parAt
    height₀ Fout e μ μpos μone installed centers small caps capsPos atZero table h₀
  obtain ⟨C,hC,rows,close⟩ := run comparison velocity chosen observed room positive fits
    initial hp parAt height₀ Fout e μ μpos μone installed centers small caps capsPos atZero table
  by_contra none
  apply absent
  refine (close ?_).2
  intro k state std entered exited low inc
  by_contra noSolve
  exact none ⟨⟨C,hC,rows,k,state,std,entered,exited,low,inc,noSolve⟩⟩

#print axioms RegisteredFailedStage.payment

#print axioms exists_registered_obstruction_using

theorem exists_registered_obstruction
    (g : Reference.Draft.Metric n M) (h₇ : 7 ≤ n)
    (atlas : BufferedScalarAtlas L n M) (cutoff : ∀ i y, |atlas.cutoff i y| ≤ 1)
    {cb db : ℝ} (cbPos : 0 < cb) (dbPos : 0 < db)
    (absent : ¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness g F) :
    ∃ price > (0:ℝ), ∃ reserve > (0:ℝ),
    (‖criticalHeightReadout n h₇‖*price)*reserve < cb/2 ∧
    2*((‖criticalHeightReadout n h₇‖*price)*reserve) < db/2 ∧
    ∀ comparison velocity : ℕ → ℝ≥0, ∀ chosen : PhysicalTransferBlocks atlas,
    ObservedQuarticBlockPrices chosen comparison velocity →
    ∀ room : ℝ, ∀ positive : 0 < room, room ≤ reserve →
    ∀ initial : ℕ → ℝ, ∀ hp : (∀ k, 0 < initial k),
    ∀ (parAt : ∀ k, PhysicalFeedbackParameters n k)
      (height₀ : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
      (Fout : M → CriticalEmbedding.E (criticalDim n))
      (e : {v : ℝ // 0 < v}) (μ : ℝ), 0 < μ → μ ≤ 1 →
    EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=chosen) (analytic:=initial)
      (hα:=hp) (guard:=room) (hg:=positive) height₀ cb db Fout e μ →
    ∀ (centers : L → CriticalEmbedding.E n) (small : (e:ℝ) ≤ 1) (caps : ℕ → ℝ),
    (∀ k, 0 < caps k) → caps 0 = initial 0 →
    EndpointReferenceTable atlas chosen centers e Fout caps room positive →
    let h₀ := installedQuarticAmplitude atlas chosen initial room positive
    Nonempty (RegisteredFailedStage atlas chosen centers e small g Fout ((e:ℝ)*μ)
      (fun k => (parAt k).β) h₀ room (finiteExitCap atlas chosen caps room positive)) := by
  exact exists_registered_obstruction_using (registeredOriginalExit n) g h₇ atlas cutoff cbPos dbPos absent
#print axioms exists_registered_obstruction

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end
