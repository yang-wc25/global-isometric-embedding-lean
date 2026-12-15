import CriticalEmbedding.Feedback.HistoryCompleteSplit
import CriticalEmbedding.Feedback.HistoryFineReturnRead
import CriticalEmbedding.Feedback.HistoryFineReturnClock
import CriticalEmbedding.Feedback.HistoryFineReturnDomain
import CriticalEmbedding.Feedback.HistoryFineReturnMode
import CriticalEmbedding.Feedback.HistoryFineReturnBudget
import CriticalEmbedding.Feedback.HistoryFineReturnGrowth
import CriticalEmbedding.Feedback.HistoryFineReturnLedger
import CriticalEmbedding.Feedback.SpatialOwnerHarmonic

/-! # Single-letter harmonic receipts, book propagation, and stage-0 diagonal isolation

Bridges the unclaimed single-letter / pure-harmonic side of the
`HistoryCompleteSplit -> HistoryFineReturnRead -> HistoryFineReturnBudget ->
RegisteredSplitStage` pipeline:

* **Part A (`HistoryHarmonicReceipts` producers)**:
  - Generalizes `history_fine_return_mode` from the cell origin `o` to an arbitrary
    letter-owner chart `owner` (`history_fine_return_mode_at`).
  - Combines `history_fine_return_clock` / `owner_harmonic_clock` and
    `history_fine_return_domain` (plus `ForcingJet.harmonic_affine_carrier`) to
    automatically construct the harmonic scale `u`, prove `site.δ ≤ 2 * (u : ℝ)^2`,
    and discharge all geometric domain/sample/window/ball inclusions of
    `HistoryHarmonicReceipts` (`historyHarmonicReceipts_of_retained_modes`,
    `historyHarmonicReceipts_of_band_spectrum`), isolating only the exact minimal
    per-harmonic demodulated `ForcingJet` + cubic-scale bound on `historyModeVelocity`.
* **Part B (Book-upgrade & velocity-window propagation)**:
  - Generalizes `history_fine_return_loss` to any `growth ≤ 2 * depth + 3` and chains
    `HistoryHarmonicReceipts` directly through `history_fine_return_read`,
    `history_fine_return_book`, `history_fine_return_parameters`, and
    `historyFineReturnStage` (`history_fine_return_propagate`,
    `history_complete_split_and_propagate`) to produce the upgraded `raised` book and
    stage `B` with full `observedVelocityWindow` for all later stages `k > t.castSucc`,
    while preserving `pricedGridParameters`, all earlier columns `(bookₛ raised).2 a`
    (`a < t.succ`), and `pricedGridAmplitudeCap`.
* **Part C (Stage-0 single-letter structure, diagonal isolation, and bill interface)**:
  - Classifies every active single-letter word at stage `0` (`U, U, U`, `U.weight.mean = 0`):
    every such label is strictly a pure second harmonic `± Finsupp.single l 2` and never
    `± Finsupp.single l 1` (`stage0_single_letter_classification`).
  - Proves exact diagonal isolation for injective primary labels (and specifically for
    `PhysicalBand.total family s` via `sampledPrimaryLabel_injective` and
    `physicalBand_total_mean_zero`): at `± Finsupp.single (primary j₀) 2`,
    `physicalGramCoefficients` and `foldedIntegerSource (L.forcing U U U 0 b u v z)` depend
    exclusively on the unique diagonal self-pairing `(some j₀, some j₀)` with zero
    cross-mode interference (`physicalGramCoefficients_double_diagonal`,
    `stage0_double_harmonic_folded_diagonal`, `physicalBand_stage0_single_letter_unique_mode`).
  - Packages `quarticModeBill` at stage `0` from per-active-cell bounds via
    `RegisteredGridSpectrum.quadratic_single_count` (`stage0_harmonic_mode_bill_of_active_cells`,
    `physicalBand_stage0_harmonic_bill`).
-/

noncomputable section

open Set Function Metric Filter Manifold IsManifold Bundle
  GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology NNReal

namespace CriticalEmbedding.Feedback.NeonHarmonicReceiptsBridge

open CriticalEmbedding.Phase1
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Convergence.RegisteredGridSpectrum
open CriticalEmbedding.Installation
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Correction.IntegerCarriers
open CriticalEmbedding.Feedback.PhysicalBand

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option quotPrecheck false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096

/-! ## Section 1: Parameter-stripped algebraic, geometric, and loss helpers -/

private theorem harmonic_domain_to_receipt_geometry
    {n : ℕ} {M : Type*} [TopologicalSpace M]
    (ob own : OpenPartialHomeomorph M (CriticalEmbedding.E n))
    (window : Set M) (z : CriticalEmbedding.E n) (rad : ℝ)
    (domain sample : Set (CriticalEmbedding.E n)) (held : Set M)
    (hopen : IsOpen domain) (hsub : sample ⊆ domain) (htarget : domain ⊆ own.target)
    (hwin : own.symm '' domain ⊆ window)
    (hball : ∀ y ∈ own.symm '' domain, ob y ∈ closedBall z rad)
    (hcarry : held ⊆ own.symm '' sample) :
    IsOpen domain ∧ sample ⊆ domain ∧ domain ⊆ own.target ∧
      own.symm '' sample ⊆ window ∧
      (∀ y ∈ held, ob y ∈ closedBall z rad) ∧
      held ⊆ own.symm '' sample := by
  refine ⟨hopen, hsub, htarget, (Set.image_mono hsub).trans hwin, ?_, hcarry⟩
  intro y hy
  exact hball y ((Set.image_mono hsub) (hcarry hy))

private theorem single_harmonic_scale_clock
    {δ : ℝ} (mesh d : {s : ℝ // 0 < s})
    (hfit : (d : ℝ) ≤ mesh) (hunit : (mesh : ℝ) ≤ 1)
    (hdelta : δ ≤ (d : ℝ) ^ 2)
    (k : ℤ) (hlo : 0 < k) (hhi : k ≤ 4) :
    ∃ u : {s : ℝ // 0 < s},
      (u : ℝ) = registeredHarmonicScale ((d : ℝ) ^ 2) k ∧
      (k : ℝ) * (u : ℝ) ^ 2 = 2 * (d : ℝ) ^ 2 ∧
      δ ≤ 2 * (u : ℝ) ^ 2 ∧
      (u : ℝ) ≤ 2 * (mesh : ℝ) := by
  obtain ⟨u, hpulse, hlow, _, hmesh, _⟩ := owner_harmonic_clock mesh d hfit hunit k hlo hhi
  have hkp : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hlo
  have hu_eq : (u : ℝ) = registeredHarmonicScale ((d : ℝ) ^ 2) k := by
    have hsq : (u : ℝ) ^ 2 = 2 * (d : ℝ) ^ 2 / (k : ℝ) :=
      (eq_div_iff hkp.ne').mpr (by linarith only [hpulse])
    unfold registeredHarmonicScale
    rw [← hsq, Real.sqrt_sq u.2.le]
  exact ⟨u, hu_eq, hpulse, hdelta.trans hlow, hmesh⟩

private theorem single_two_ne_pm_one {κ : Type*} [DecidableEq κ]
    (l₀ l : κ) :
    Finsupp.single l₀ (2 : ℤ) ≠ Finsupp.single l (1 : ℤ) ∧
    Finsupp.single l₀ (2 : ℤ) ≠ -Finsupp.single l (1 : ℤ) ∧
    -Finsupp.single l₀ (2 : ℤ) ≠ Finsupp.single l (1 : ℤ) ∧
    -Finsupp.single l₀ (2 : ℤ) ≠ -Finsupp.single l (1 : ℤ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> have hval := congrFun (congrArg DFunLike.coe h) l₀ <;>
    simp only [Finsupp.neg_apply, Finsupp.single_apply, ite_true] at hval <;>
    split_ifs at hval <;> omega

private theorem primary_slotLabel_eval_le_one {κ : Type*} [DecidableEq κ] {N : ℕ}
    (primary : Fin N → κ) (slot : Option (Fin N) → (κ →₀ ℤ))
    (hnone : slot none = 0) (hsome : ∀ j, slot (some j) = Finsupp.single (primary j) (1 : ℤ))
    (p : Option (Fin N)) (l : κ) :
    0 ≤ slot p l ∧ slot p l ≤ 1 := by
  cases p with
  | none =>
    rw [hnone]
    simp
  | some j =>
    rw [hsome j, Finsupp.single_apply]
    split_ifs <;> omega

private theorem primary_slotLabel_sub_ne_two {κ : Type*} [DecidableEq κ] {N : ℕ}
    (primary : Fin N → κ) (slot : Option (Fin N) → (κ →₀ ℤ))
    (hnone : slot none = 0) (hsome : ∀ j, slot (some j) = Finsupp.single (primary j) (1 : ℤ))
    (j₀ : Fin N) (p q : Option (Fin N)) :
    slot p - slot q ≠ Finsupp.single (primary j₀) (2 : ℤ) ∧
    slot p - slot q ≠ -Finsupp.single (primary j₀) (2 : ℤ) ∧
    slot p + slot q ≠ -Finsupp.single (primary j₀) (2 : ℤ) := by
  have hp := primary_slotLabel_eval_le_one primary slot hnone hsome p (primary j₀)
  have hq := primary_slotLabel_eval_le_one primary slot hnone hsome q (primary j₀)
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;>
    have hval := congrFun (congrArg DFunLike.coe h) (primary j₀) <;>
    simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.neg_apply,
      Finsupp.single_eq_same] at hval <;>
    omega

private theorem primary_slotLabel_add_eq_two_iff {κ : Type*} [DecidableEq κ] {N : ℕ}
    (primary : Fin N → κ) (hinj : Function.Injective primary)
    (slot : Option (Fin N) → (κ →₀ ℤ))
    (hnone : slot none = 0) (hsome : ∀ j, slot (some j) = Finsupp.single (primary j) (1 : ℤ))
    (j₀ : Fin N) (p q : Option (Fin N)) :
    slot p + slot q = Finsupp.single (primary j₀) (2 : ℤ) ↔
      p = some j₀ ∧ q = some j₀ := by
  constructor
  · intro h
    have hval := congrFun (congrArg DFunLike.coe h) (primary j₀)
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hval
    have hp := primary_slotLabel_eval_le_one primary slot hnone hsome p (primary j₀)
    have hq := primary_slotLabel_eval_le_one primary slot hnone hsome q (primary j₀)
    have hp1 : slot p (primary j₀) = 1 := by omega
    have hq1 : slot q (primary j₀) = 1 := by omega
    have pick (x : Option (Fin N)) (hx : slot x (primary j₀) = 1) : x = some j₀ := by
      cases x with
      | none =>
        rw [hnone] at hx
        simp at hx
      | some j =>
        rw [hsome j, Finsupp.single_apply] at hx
        split_ifs at hx with hEq
        · exact congrArg some (hinj hEq)
        · omega
    exact ⟨pick p hp1, pick q hq1⟩
  · rintro ⟨rfl, rfl⟩
    rw [hsome j₀, ← Finsupp.single_add]
    norm_num

private theorem trigGramCoefficients_option_sum_eval
    {G V : Type*} [AddCommGroup G] [DecidableEq G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {I : Type*} [Fintype I]
    (k : I → G) (fA fB fC fD : I → V) (m : G) :
    let T := trigGramCoefficients (L := I ⊕ I) Finset.univ (Sum.elim k k)
      (Sum.elim fA (fun _ ↦ 0)) (Sum.elim fB (fun _ ↦ 0))
      (Sum.elim (fun _ ↦ 0) fC) (Sum.elim (fun _ ↦ 0) fD)
    T.1 m = ∑ p : I, ∑ q : I,
      ((if k p - k q = m then (inner ℝ (fA p) (fC q) + inner ℝ (fB p) (fD q)) / 2 else 0) +
       (if k p + k q = m then (inner ℝ (fA p) (fC q) - inner ℝ (fB p) (fD q)) / 2 else 0)) ∧
    T.2 m = ∑ p : I, ∑ q : I,
      ((if k p - k q = m then (inner ℝ (fB p) (fC q) - inner ℝ (fA p) (fD q)) / 2 else 0) +
       (if k p + k q = m then (inner ℝ (fB p) (fC q) + inner ℝ (fA p) (fD q)) / 2 else 0)) := by
  intro T
  constructor
  · simp only [T, trigGramCoefficients, Prod.fst_sum, Finsupp.finsetSum_apply,
      Finsupp.add_apply, Finsupp.single_apply]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      inner_zero_left, inner_zero_right, add_zero, sub_zero, zero_div,
      ite_self, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    congr 1
  · simp only [T, trigGramCoefficients, Prod.snd_sum, Finsupp.finsetSum_apply,
      Finsupp.add_apply, Finsupp.single_apply]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      inner_zero_left, inner_zero_right, add_zero, sub_zero, zero_div,
      ite_self, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    congr 1

private theorem double_harmonic_index_unique {N : ℕ} {m : (ℕ ⊕ ℕ) →₀ ℤ} {j₀ j₁ : Fin N}
    (h₀ : m = Finsupp.single (Sum.inl j₀.val) (2 : ℤ) ∨
      m = -Finsupp.single (Sum.inl j₀.val) (2 : ℤ))
    (h₁ : m = Finsupp.single (Sum.inl j₁.val) (2 : ℤ) ∨
      m = -Finsupp.single (Sum.inl j₁.val) (2 : ℤ)) :
    j₁ = j₀ := by
  by_contra hne_j
  have hne_key : (Sum.inl j₁.val : ℕ ⊕ ℕ) ≠ Sum.inl j₀.val :=
    fun h ↦ hne_j (Fin.ext (Sum.inl.inj h))
  rcases h₀ with rfl | rfl <;> rcases h₁ with h | h <;>
    have hval := congrFun (congrArg DFunLike.coe h) (Sum.inl j₀.val) <;>
    simp only [Finsupp.neg_apply, Finsupp.single_apply, ite_true, hne_key, ite_false] at hval <;>
    omega

private theorem actualVelocity_eq_zero_of_notMem_tsupport
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    (F : M → CriticalEmbedding.E (criticalDim n)) (x : M)
    (hx : x ∉ tsupport F) :
    actualVelocity (I := 𝓘(ℝ, CriticalEmbedding.E n)) F x = 0 := by
  have hev : F =ᶠ[𝓝 x] (fun _ : M ↦ (0 : CriticalEmbedding.E (criticalDim n))) :=
    notMem_tsupport_iff_eventuallyEq.mp hx
  have h0 : mfderiv 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, CriticalEmbedding.E (criticalDim n))
      (fun _ : M ↦ (0 : CriticalEmbedding.E (criticalDim n))) x = 0 := by
    simpa only [Function.const] using
      mfderiv_const (I := 𝓘(ℝ, CriticalEmbedding.E n))
        (I' := 𝓘(ℝ, CriticalEmbedding.E (criticalDim n)))
        (c := (0 : CriticalEmbedding.E (criticalDim n))) (x := x)
  have hmf : mfderiv 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, CriticalEmbedding.E (criticalDim n)) F x = 0 := by
    rw [hev.mfderiv_eq, h0, ContinuousLinearMap.comp_zero]
  ext v
  simp [actualVelocity, hmf]

/-! ## Section 2 (Part A): `HistoryHarmonicReceipts` producers -/

section PartA

set_option backward.isDefEq.respectTransparency false

variable {«ι» Cut M : Type*} {S : Type} {n q : ℕ} [DecidableEq Cut] [Fintype Cut]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]

omit [DecidableEq Cut] [CompactSpace M] in
/-- Generalizes `history_fine_return_mode` from the cell origin `o = A.spectrum.origin (cut a)`
to **any** chart `owner : «ι»`. Because `HistoryHarmonicReceipts` solves each harmonic in the
letter's own affine chart `owner`, this directly bridges the retained mode `p b` to
`fullIntegerVelocityOperators` in chart `owner`. -/
theorem history_fine_return_mode_at
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
    (basis : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    {U V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M} {t : Fin 2}
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost U V Z t.castSucc Cut)
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z t.castSucc Cut)
    (harm : QuarticComponentData n «ι» G.count) (p : Fin G.count → QuarticModeField n M)
    (same : A.spectrum = G)
    (retained : ∀ a : Fin A.spectrum.count, (mixedGridLabel A.spectrum.labels a).support.card ≤ 1 →
      ∃ b : Fin G.count, mixedGridCell A.spectrum.labels a = mixedGridCell G.labels b ∧
        mixedGridLabel A.spectrum.labels a = mixedGridLabel G.labels b ∧
        A.modes a = p b ∧ A.data.wavelength a = harm.wavelength b)
    (a : Fin A.spectrum.count) (one : (mixedGridLabel A.spectrum.labels a).support.card ≤ 1)
    (owner : «ι») :
    let live := site.withMaterialPhases phase wave
    let o := A.spectrum.origin (mixedGridCell A.spectrum.labels a)
    let T := WeightCarrierTable.integer A.output.weight A.output.label (live.phase owner) (live.wavelength owner)
    ∃ b : Fin G.count, (mixedGridLabel G.labels b).support.card ≤ 1 ∧
      mixedGridCell A.spectrum.labels a = mixedGridCell G.labels b ∧
      o = G.origin (mixedGridCell G.labels b) ∧
      mixedGridLabel A.spectrum.labels a = mixedGridLabel G.labels b ∧
      A.modes a = p b ∧ A.data.wavelength a = harm.wavelength b ∧
      (fun x ↦ fullIntegerVelocityOperators T (site.chart owner) x (some a)) =
        historyModeVelocity site phase wave owner (mixedGridLabel G.labels b) (p b) := by
  intro live o T
  obtain ⟨b, location, letter, mode, period⟩ := retained a one
  have origin : o = G.origin (mixedGridCell G.labels b) := by
    have sameOrigin := congrArg
      (fun H : RegisteredGridSpectrum live U V Z t.castSucc Cut ↦ H.origin) same
    exact (congrFun sameOrigin (mixedGridCell A.spectrum.labels a)).trans
      (congrArg G.origin location)
  refine ⟨b, letter ▸ one, location, origin, letter, mode, period, ?_⟩
  change historyModeVelocity site phase wave owner (mixedGridLabel A.spectrum.labels a) (A.modes a) = _
  rw [letter, mode]

/-- Combine `history_fine_return_domain` and `owner_harmonic_clock` with
`ForcingJet.harmonic_affine_carrier`: on the affine solving domain `domain` of a retained
letter, the registered carrier `materialIntegerPhase (Finsupp.single key k)` satisfies the
exact affine jet bound at width `u^2` with `2 * d^2 = k * u^2` and `site.δ ≤ 2 * u^2`. -/
theorem harmonic_affine_carrier_on_return_domain
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    {δ_comp A_comp : ℝ} (ep : 0 < δ_comp) (big : 1 ≤ A_comp) :
    ∃ limit : {s : ℝ // 0 < s},
    ∀ (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M)
      (collar : MaterialPhaseCollar site.atlas site.window)
      (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ),
      site.amplitude ≤ (limit : ℝ) →
      (∀ (i j : «ι») (p y : M),
        p ∈ site.window j → p ∈ site.window i → y ∈ (site.chart i).source →
        (site.scale : ℝ) * dist (site.chart i y) (site.chart i p) ≤ δ_comp →
        y ∈ (site.chart j).source ∧
          dist (site.chart j y) (site.chart j p) ≤ A_comp * dist (site.chart i y) (site.chart i p)) →
      (∀ i, tsupport (site.atlas.part i) ⊆ site.window i) →
      let h := site.amplitude
      let e := blockExponent stage
      let u₀ := 33 * h ^ (e / 2 - e / 640) / 128
      ∀ (origin : «ι» → CriticalEmbedding.E n) (mesh : {s : ℝ // 0 < s}),
        (mesh : ℝ) = Real.sqrt (h ^ e) →
        (mesh : ℝ) ≤ 1 →
        2 * materialGridRadius n mesh ≤ site.atlas.radius →
        ∀ (o owner : «ι») (m : Fin n → ℤ) (point room : CriticalEmbedding.E n)
          (d : {s : ℝ // 0 < s}) (key : ℕ ⊕ ℕ) (ξ : StrongDual ℝ (CriticalEmbedding.E n))
          (k : ℤ) (N : ℕ) {cap : ℝ},
          let ob := site.chart o
          let own := site.chart owner
          let mask := physicalGridSourceBody site.atlas site.center site.scale origin mesh o m
          let z := nativeGridCenter (origin o) mesh m
          let Z := ball z (materialGridRadius n mesh)
          let domain := integerModeSolveOverlap ob own Z
          let live := site.withMaterialPhases phase wave
          phase key = (collar.affine site.center site.scale owner ξ (-(ξ point))).phase →
          wave key = (d : ℝ) ^ 2 →
          site.δ ≤ (d : ℝ) ^ 2 →
          (d : ℝ) ≤ (mesh : ℝ) →
          0 < k → k ≤ 4 → ‖ξ‖ ≤ cap →
          point ∈ closedBall room (4 * u₀) →
          closedBall room (8 * u₀) ⊆ own.target ∩ own.symm ⁻¹' site.window owner →
          (∃ y ∈ mask, ob.symm y ∈ site.window owner ∧
            dist (own (ob.symm y)) point ≤ (d : ℝ) * (2 / h ^ par.β)) →
          ∃ u : {s : ℝ // 0 < s},
            (u : ℝ) = registeredHarmonicScale ((d : ℝ) ^ 2) k ∧
            (k : ℝ) * (u : ℝ) ^ 2 = 2 * (d : ℝ) ^ 2 ∧
            site.δ ≤ 2 * (u : ℝ) ^ 2 ∧
            IsOpen domain ∧ domain ⊆ own.target ∧ domain ⊆ closedBall room (8 * u₀) ∧
            own.symm '' domain ⊆ site.window owner ∧
            ob.symm '' mask ⊆ own.symm '' domain ∧
            (∀ y ∈ own.symm '' domain, ob y ∈ closedBall z (materialGridRadius n mesh)) ∧
            ForcingJet N ⟨(u : ℝ) ^ 2, sq_pos_of_pos u.2⟩ domain domain
              (materialIntegerPhase (Finsupp.single key k) (live.phase owner) (live.wavelength owner))
              (‖Complex.ofRealCLM‖ * (max 1 (2 * cap)) ^ N +
                (2 : ℝ) ^ N * (max 1 (2 * cap)) ^ N * ‖Complex.I‖) := by
  obtain ⟨limit, hdom⟩ := history_fine_return_domain (M := M) (L := «ι») par ep big
  refine ⟨limit, ?_⟩
  intro site collar phase wave hsmall hcomp hcar h e u₀ origin mesh hmesh hunit hrad
    o owner m point room d key ξ k N cap ob own mask z Z domain live
    hphase hwave hdelta hfit hlo hhi hcap hcore hinside htouch
  obtain ⟨hopen, htarget, hroom, _, hwin, hmask, hball, hgerm⟩ :=
    hdom site collar hsmall hcomp hcar origin mesh hmesh hrad o owner m point room d ξ
      hfit hcore hinside htouch
  obtain ⟨u, hu_eq, hpulse, hclock, _⟩ :=
    single_harmonic_scale_clock mesh d hfit hunit hdelta k hlo hhi
  let ext := collar.affine site.center site.scale owner ξ (-(ξ point))
  have hsmooth : ContDiffOn ℝ ∞ (live.phase owner key) domain := by
    have hreg : live.phase owner key = ext.phase ∘ (own.symm : CriticalEmbedding.E n → M) := by
      change phase key ∘ (own.symm : CriticalEmbedding.E n → M) = _
      rw [hphase]
    rw [hreg]
    exact ((ext.smooth.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas (nativeChart_mem_maximalAtlas
        (site.atlas.smoothChart owner) (site.center owner) site.scale))).contDiffOn).mono htarget
  have hlocal : ∀ x ∈ domain, live.phase owner key =ᶠ[𝓝 x] fun y ↦ ξ (y - point) := by
    intro x hx
    change phase key ∘ (own.symm : CriticalEmbedding.E n → M) =ᶠ[𝓝 x] _
    rw [hphase]
    exact hgerm x hx
  have hη : (k : ℝ) * (⟨(u : ℝ) ^ 2, sq_pos_of_pos u.2⟩ : {s : ℝ // 0 < s}).1 =
      2 * live.wavelength owner key := by
    change (k : ℝ) * (u : ℝ) ^ 2 = 2 * wave key
    rw [hwave, hpulse]
  have hprice : (max 1 ‖(2 : ℝ) • ξ‖) ^ N ≤ (max 1 (2 * cap)) ^ N := by
    apply pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _))
    apply max_le_max le_rfl
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left hcap (by norm_num)
  have hhigh :
      ‖Complex.ofRealCLM‖ * (max 1 ‖(2 : ℝ) • ξ‖) ^ N +
        (2 : ℝ) ^ N * (max 1 ‖(2 : ℝ) • ξ‖) ^ N * ‖Complex.I‖ ≤
      ‖Complex.ofRealCLM‖ * (max 1 (2 * cap)) ^ N +
        (2 : ℝ) ^ N * (max 1 (2 * cap)) ^ N * ‖Complex.I‖ :=
    add_le_add (mul_le_mul_of_nonneg_left hprice (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprice (by positivity)) (norm_nonneg _))
  have hjet := (ForcingJet.harmonic_affine_carrier key k hlo (live.phase owner) (live.wavelength owner)
    N ⟨(u : ℝ) ^ 2, sq_pos_of_pos u.2⟩ hη ξ point hsmooth hlocal).increase hhigh
  exact ⟨u, hu_eq, hpulse, hclock, hopen, htarget, hroom, hwin, hmask, hball, hjet⟩

/-- Simultaneously discharge `history_fine_return_clock` AND `history_fine_return_domain` for a
single-letter selected word on `PhysicalBand.total family s`. Automatically produces the exact
primary letter `j`, layer width `d ≤ mesh`, harmonic integer `k ∈ [1, i + 2]`, harmonic scale
`u = registeredHarmonicScale (wave l) k` with `site.δ ≤ 2 * (u : ℝ)^2`, AND the affine solving
domain `domain` with all open/target/window/mask/ball/phase-germ properties. -/
theorem history_band_harmonic_clock_and_domain
    {stage levels : ℕ} (par : PhysicalFeedbackParameters n stage) (positive : 0 < levels)
    {δ_comp A_comp : ℝ} (ep : 0 < δ_comp) (big : 1 ≤ A_comp) :
    ∃ limit : {s : ℝ // 0 < s},
    ∀ (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M)
      (collar : MaterialPhaseCollar site.atlas site.window)
      (phase : (ℕ ⊕ ℕ) → M → ℝ)
      (family : Fin levels → PhysicalBand n M) (s : Fin levels → ℝ),
      let tune := historyPad (PhysicalBand.wave family) 1
      let live := site.withMaterialPhases phase tune
      site.amplitude ≤ (limit : ℝ) →
      site.exponent = blockExponent stage + 2 * par.β →
      Real.sqrt (site.amplitude ^ (blockExponent stage)) ≤ 1 / 2 →
      (∀ t j, (family t).wavelength j = (bandWidth par levels site.amplitude (t.val + 1)) ^ 2) →
      (∀ (i j : «ι») (p y : M),
        p ∈ site.window j → p ∈ site.window i → y ∈ (site.chart i).source →
        (site.scale : ℝ) * dist (site.chart i y) (site.chart i p) ≤ δ_comp →
        y ∈ (site.chart j).source ∧
          dist (site.chart j y) (site.chart j p) ≤ A_comp * dist (site.chart i y) (site.chart i p)) →
      (∀ i, tsupport (site.atlas.part i) ⊆ site.window i) →
      ∀ (origin : «ι» → CriticalEmbedding.E n) (mesh : {s : ℝ // 0 < s}),
        (mesh : ℝ) = Real.sqrt (site.amplitude ^ (blockExponent stage)) →
        2 * materialGridRadius n mesh ≤ site.atlas.radius →
        ∀ (cover : MixedPrimaryCover live (PhysicalBand.total family s)),
          (∀ j, cover.primary j = Sum.inl j.val) →
          ∀ (V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) (i : Fin 3) (o : «ι»)
            (m : Fin n → ℤ) (cellRoom : Set (CriticalEmbedding.E n))
            (word : (ℕ ⊕ ℕ) →₀ ℤ),
            let mask := physicalGridSourceBody site.atlas site.center site.scale origin mesh o m
            word ∈ selectedReturnWordSet
              (fourierCellPrimaryPalette live (PhysicalBand.total family s) cover o cellRoom)
              (i.val + 2) mask (live.forcing (PhysicalBand.total family s) V Z i o) →
            word.support.card ≤ 1 →
            ∃ j : Fin (Fintype.card (PhysicalBand.Label family)),
              let l : ℕ ⊕ ℕ := Sum.inl j.val
              let level := (PhysicalBand.read family j).1.val + 1
              let d : ℝ := bandWidth par levels site.amplitude level
              let u₀ := 33 * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128
              let ob := site.chart o
              let z := nativeGridCenter (origin o) mesh m
              let Zball := ball z (materialGridRadius n mesh)
              cover.primary j = l ∧ level ≤ levels ∧
              0 < d ∧ d ≤ (mesh : ℝ) ∧ tune l = d ^ 2 ∧ site.δ ≤ tune l ∧
              ∃ k : ℤ, 1 ≤ k ∧ k ≤ (i.val : ℤ) + 2 ∧ k ≤ 4 ∧
                (word = Finsupp.single l k ∨ word = -Finsupp.single l k) ∧
                ∃ u : {s : ℝ // 0 < s},
                  (u : ℝ) = registeredHarmonicScale (tune l) k ∧
                  (u : ℝ) ^ 2 = 2 * tune l / (k : ℝ) ∧
                  site.δ ≤ 2 * (u : ℝ) ^ 2 ∧
                  ∀ (owner : «ι») (point room : CriticalEmbedding.E n)
                    (ξ : StrongDual ℝ (CriticalEmbedding.E n)),
                    let own := site.chart owner
                    let domain := integerModeSolveOverlap ob own Zball
                    let aff := (collar.affine site.center site.scale owner ξ (-(ξ point))).phase
                    point ∈ closedBall room (4 * u₀) →
                    closedBall room (8 * u₀) ⊆ own.target ∩ own.symm ⁻¹' site.window owner →
                    (∃ y ∈ mask, ob.symm y ∈ site.window owner ∧
                      dist (own (ob.symm y)) point ≤ d * (2 / site.amplitude ^ par.β)) →
                    IsOpen domain ∧ domain ⊆ own.target ∧ domain ⊆ closedBall room (8 * u₀) ∧
                    own.symm '' domain = ob.symm '' Zball ∧ own.symm '' domain ⊆ site.window owner ∧
                    ob.symm '' mask ⊆ own.symm '' domain ∧
                    (∀ y ∈ own.symm '' domain, ob y ∈ closedBall z (materialGridRadius n mesh)) ∧
                    ∀ x ∈ domain, aff ∘ (own.symm : CriticalEmbedding.E n → M) =ᶠ[𝓝 x]
                      fun y ↦ ξ (y - point) := by
  obtain ⟨limit, hdom⟩ := history_fine_return_domain (M := M) (L := «ι») par ep big
  refine ⟨limit, ?_⟩
  intro site collar phase family s tune live hsmall hwidth htiny hsched hcomp hcar
    origin mesh hmesh hrad cover hnamed V Z i o m cellRoom word mask hsel hone
  obtain ⟨j, _, hprim, hcap, hdpos, hdle, hpaid, hdelta, k, hklo, hkhi, hk4, horient, _,
    u, hu_eq, hu_sq, hclock, _, _⟩ :=
    history_fine_return_clock par positive live hwidth htiny family s hsched cover hnamed
      V Z i o cellRoom mask word hsel hone
  have hd_mesh : bandWidth par levels site.amplitude ((PhysicalBand.read family j).1.val + 1) ≤
      (mesh : ℝ) := by
    rw [hmesh]
    exact hdle
  refine ⟨j, hprim, hcap, hdpos, hd_mesh, hpaid, hdelta, k, hklo, hkhi, hk4, horient,
    u, hu_eq, hu_sq, hclock, ?_⟩
  intro owner point room ξ own domain aff hcore hinside htouch
  exact hdom site collar hsmall hcomp hcar origin mesh hmesh hrad o owner m point room
    ⟨bandWidth par levels site.amplitude ((PhysicalBand.read family j).1.val + 1), hdpos⟩
    ξ hd_mesh hcore hinside htouch

omit [DecidableEq Cut] [CompactSpace M] in
/-- General producer of `HistoryHarmonicReceipts` for ANY `RegisteredSplitStage` `A` whose
single-letter modes are retained from `(G, harm, p)` (the exact retention output of
`history_complete_split`). Automatically constructs `u = registeredHarmonicScale (d^2) k`,
proves `site.δ ≤ 2 * (u : ℝ)^2`, and discharges all geometric/ball/window inclusions,
isolating ONLY the exact minimal per-harmonic demodulated `ForcingJet` and cubic-scale bound
on `historyModeVelocity`. -/
theorem historyHarmonicReceipts_of_retained_modes
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
    (basis : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    {U V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M} {t : Fin 2}
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost U V Z t.castSucc Cut)
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z t.castSucc Cut)
    (harm : QuarticComponentData n «ι» G.count) (p : Fin G.count → QuarticModeField n M)
    (same : A.spectrum = G)
    (retained : ∀ a : Fin A.spectrum.count, (mixedGridLabel A.spectrum.labels a).support.card ≤ 1 →
      ∃ b : Fin G.count, mixedGridCell A.spectrum.labels a = mixedGridCell G.labels b ∧
        mixedGridLabel A.spectrum.labels a = mixedGridLabel G.labels b ∧
        A.modes a = p b ∧ A.data.wavelength a = harm.wavelength b)
    (origin : «ι» → CriticalEmbedding.E n) (mesh : {s : ℝ // 0 < s}) (idx : Cut → Fin n → ℤ)
    (hunit : (mesh : ℝ) ≤ 1)
    (fixed growth : ℝ≥0)
    (modes :
      let depthₛ := nativeGridFeedbackDepth n r
      let grade₀ := quarticFeedbackBase m₀ depthₛ t.castSucc
      let ratesₛ := fun l : Fin 3 ↦ (rawRates l).buffered
      let windowsₛ : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
      let pricesₛ := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
      let countₛ := nativeGridCountRate «ι» n
      let parsₛ := pricedGridParameters (κ := ℕ ⊕ ℕ) (q := q) j β basis site.atlas windowsₛ r m₀ rawRates cost
      let tauₛ := parsₛ.β + parsₛ.η
      let bookₛ := prepaidGridBook (κ := ℕ ⊕ ℕ) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ ratesₛ pricesₛ countₛ
      let sourceₛ := (bookₛ.1 t.castSucc).positiveRate
      ∀ b : Fin G.count, (mixedGridLabel G.labels b).support.card ≤ 1 →
        let c := mixedGridCell G.labels b
        let o := G.origin c
        ∃ (owner : «ι») (domain sample : Set (CriticalEmbedding.E n))
          (d : {s : ℝ // 0 < s}) (k : ℤ) (f : ℝ),
          let own := site.chart owner
          let vel := historyModeVelocity site phase wave owner (mixedGridLabel G.labels b) (p b)
          0 < k ∧ k ≤ 4 ∧ (d : ℝ) ≤ (mesh : ℝ) ∧ site.δ ≤ (d : ℝ) ^ 2 ∧
          IsOpen domain ∧ sample ⊆ domain ∧ domain ⊆ own.target ∧
          own.symm '' domain ⊆ site.window owner ∧
          (∀ y ∈ own.symm '' domain,
            site.chart o y ∈ closedBall (nativeGridCenter (origin o) mesh (idx c))
              (materialGridRadius n mesh)) ∧
          tsupport (p b).realField ∪ tsupport (p b).imagField ⊆ own.symm '' sample ∧
          ∀ u : {s : ℝ // 0 < s},
            (u : ℝ) = registeredHarmonicScale ((d : ℝ) ^ 2) k →
            ForcingJet (grade₀ + 2) u domain sample (fun x ↦ (vel x).1) f ∧
            ForcingJet (grade₀ + 2) u domain sample (fun x ↦ (vel x).2) f ∧
            (u : ℝ) ^ 3 * f ≤ sourceₛ.value site.amplitude site.δ tauₛ t.val *
              site.amplitude ^ (-(growth : ℝ) * tauₛ) * (fixed : ℝ)) :
    HistoryHarmonicReceipts j β basis site phase wave r m₀ rawRates cost A origin mesh idx fixed growth := by
  intro a ha
  dsimp only
  obtain ⟨b, hcell, hlab, hmode, _⟩ := retained a ha
  have hb : (mixedGridLabel G.labels b).support.card ≤ 1 := hlab ▸ ha
  have horig : A.spectrum.origin (mixedGridCell A.spectrum.labels a) = G.origin (mixedGridCell G.labels b) := by
    have sameOrigin := congrArg
      (fun H : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z t.castSucc Cut ↦ H.origin) same
    exact (congrFun sameOrigin (mixedGridCell A.spectrum.labels a)).trans (congrArg G.origin hcell)
  obtain ⟨owner, domain, sample, d, k, f, hlo, hhi, hfit, hdelta,
    hopen, hsub, htarget, hwin, hball, hcarry, hjets⟩ := modes b hb
  obtain ⟨u, hu_eq, _, hclock, _⟩ := single_harmonic_scale_clock mesh d hfit hunit hdelta k hlo hhi
  obtain ⟨hre, him, hprice⟩ := hjets u hu_eq
  have hgeo := harmonic_domain_to_receipt_geometry
    (site.chart (G.origin (mixedGridCell G.labels b))) (site.chart owner)
    (site.window owner)
    (nativeGridCenter (origin (G.origin (mixedGridCell G.labels b))) mesh (idx (mixedGridCell G.labels b)))
    (materialGridRadius n mesh)
    domain sample (tsupport (p b).realField ∪ tsupport (p b).imagField)
    hopen hsub htarget hwin hball hcarry
  have hvel_eq :
      (fun x ↦ fullIntegerVelocityOperators
        (WeightCarrierTable.integer A.output.weight A.output.label
          ((site.withMaterialPhases phase wave).phase owner)
          ((site.withMaterialPhases phase wave).wavelength owner))
        (site.chart owner) x (some a)) =
      historyModeVelocity site phase wave owner (mixedGridLabel G.labels b) (p b) := by
    change historyModeVelocity site phase wave owner (mixedGridLabel A.spectrum.labels a) (A.modes a) = _
    rw [hlab, hmode]
  refine ⟨owner, domain, sample, u, f, hgeo.1, hgeo.2.1, hgeo.2.2.1, hgeo.2.2.2.1, ?_, ?_, hclock, ?_, ?_, hprice⟩
  · rw [horig, hcell, hmode]
    exact hgeo.2.2.2.2.1
  · rw [hmode]
    exact hgeo.2.2.2.2.2
  · have h1 : (fun x ↦ (fullIntegerVelocityOperators
        (WeightCarrierTable.integer A.output.weight A.output.label
          ((site.withMaterialPhases phase wave).phase owner)
          ((site.withMaterialPhases phase wave).wavelength owner))
        (site.chart owner) x (some a)).1) =
        fun x ↦ (historyModeVelocity site phase wave owner (mixedGridLabel G.labels b) (p b) x).1 := by
      funext x
      exact congrArg Prod.fst (congrFun hvel_eq x)
    rw [h1]
    exact hre
  · have h2 : (fun x ↦ (fullIntegerVelocityOperators
        (WeightCarrierTable.integer A.output.weight A.output.label
          ((site.withMaterialPhases phase wave).phase owner)
          ((site.withMaterialPhases phase wave).wavelength owner))
        (site.chart owner) x (some a)).2) =
        fun x ↦ (historyModeVelocity site phase wave owner (mixedGridLabel G.labels b) (p b) x).2 := by
      funext x
      exact congrArg Prod.snd (congrFun hvel_eq x)
    rw [h2]
    exact him

omit [DecidableEq Cut] in
/-- Fully-wired `PhysicalBand.total family s` producer of `HistoryHarmonicReceipts` using
`history_fine_return_clock` AND `history_fine_return_domain`. Automatically derives the harmonic
scale `u`, the affine solving domain `domain`, `site.δ ≤ 2 * (u : ℝ)^2`, and all geometric
inclusions for every retained single-letter slot of `A`. -/
theorem historyHarmonicReceipts_of_band_spectrum
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
    (basis : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    (atlas : BufferedScalarAtlas «ι» n M) (win : MixedPriceGeometry atlas)
    (r m₀ levels : ℕ) (positive : 0 < levels)
    (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    {δ_comp A_comp : ℝ} (ep : 0 < δ_comp) (big : 1 ≤ A_comp) :
    ∃ limit : {s : ℝ // 0 < s},
    ∀ (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M)
      (hatlas : site.atlas = atlas),
      ((⟨site.window, site.closed, site.inside⟩ : MixedPriceGeometry site.atlas) = hatlas ▸ win) →
      MaterialPhaseCollar site.atlas site.window →
      ∀ (phase : (ℕ ⊕ ℕ) → M → ℝ)
        (family : Fin levels → PhysicalBand n M) (s : Fin levels → ℝ)
        {V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M} {t : Fin 2},
      let tune := historyPad (PhysicalBand.wave family) 1
      let live := site.withMaterialPhases phase tune
      let U := PhysicalBand.total family s
      let depthₛ := nativeGridFeedbackDepth n r
      let grade₀ := quarticFeedbackBase m₀ depthₛ t.castSucc
      let ratesₛ := fun l : Fin 3 ↦ (rawRates l).buffered
      let windowsₛ : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
      let pricesₛ := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
      let countₛ := nativeGridCountRate «ι» n
      let parsSite := pricedGridParameters (κ := ℕ ⊕ ℕ) (q := q) j β basis site.atlas windowsₛ r m₀ rawRates cost
      let tauₛ := parsSite.β + parsSite.η
      let bookₛ := prepaidGridBook (κ := ℕ ⊕ ℕ) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ ratesₛ pricesₛ countₛ
      let sourceₛ := (bookₛ.1 t.castSucc).positiveRate
      ∀ (A : RegisteredSplitStage (q := q) j β basis site phase tune r m₀ rawRates cost U V Z t.castSucc Cut)
        (G : RegisteredGridSpectrum live U V Z t.castSucc Cut)
        (harm : QuarticComponentData n «ι» G.count) (p : Fin G.count → QuarticModeField n M)
        (cover : MixedPrimaryCover live U)
        (origin : «ι» → CriticalEmbedding.E n) (mesh : {s : ℝ // 0 < s})
        (idx : Cut → Fin n → ℤ) (cellRoom : Cut → Set (CriticalEmbedding.E n)),
        A.spectrum = G →
        (∀ a : Fin A.spectrum.count, (mixedGridLabel A.spectrum.labels a).support.card ≤ 1 →
          ∃ b : Fin G.count, mixedGridCell A.spectrum.labels a = mixedGridCell G.labels b ∧
            mixedGridLabel A.spectrum.labels a = mixedGridLabel G.labels b ∧
            A.modes a = p b ∧ A.data.wavelength a = harm.wavelength b) →
        (∀ c, G.palette c = fourierCellPrimaryPalette live U cover (G.origin c) (cellRoom c)) →
        (∀ c, G.body c = physicalGridSourceBody site.atlas site.center site.scale origin mesh (G.origin c) (idx c)) →
        (∀ i, cover.primary i = Sum.inl i.val) →
        site.amplitude ≤ (limit : ℝ) →
        site.exponent = blockExponent r + 2 * parsSite.β →
        (mesh : ℝ) = Real.sqrt (site.amplitude ^ (blockExponent r)) →
        (mesh : ℝ) ≤ 1 / 2 →
        2 * materialGridRadius n mesh ≤ site.atlas.radius →
        (∀ lv lvIdx, (family lv).wavelength lvIdx =
          (bandWidth parsSite levels site.amplitude (lv.val + 1)) ^ 2) →
        (∀ (i₁ i₂ : «ι») (pt y : M),
          pt ∈ site.window i₂ → pt ∈ site.window i₁ → y ∈ (site.chart i₁).source →
          (site.scale : ℝ) * dist (site.chart i₁ y) (site.chart i₁ pt) ≤ δ_comp →
          y ∈ (site.chart i₂).source ∧
            dist (site.chart i₂ y) (site.chart i₂ pt) ≤ A_comp * dist (site.chart i₁ y) (site.chart i₁ pt)) →
        (∀ i, tsupport (site.atlas.part i) ⊆ site.window i) →
        ∀ (fixed growth : ℝ≥0),
          (∀ b : Fin G.count, (mixedGridLabel G.labels b).support.card ≤ 1 →
            let c := mixedGridCell G.labels b
            let o := G.origin c
            let ob := site.chart o
            let mask := physicalGridSourceBody site.atlas site.center site.scale origin mesh o (idx c)
            let z := nativeGridCenter (origin o) mesh (idx c)
            let Zball := ball z (materialGridRadius n mesh)
            let u₀ := 33 * site.amplitude ^ (blockExponent r / 2 - blockExponent r / 640) / 128
            ∀ (idxJ : Fin (Fintype.card (PhysicalBand.Label family))) (k : ℤ),
              let l : ℕ ⊕ ℕ := Sum.inl idxJ.val
              let d := bandWidth parsSite levels site.amplitude ((PhysicalBand.read family idxJ).1.val + 1)
              1 ≤ k → k ≤ 4 →
              (mixedGridLabel G.labels b = Finsupp.single l k ∨
                mixedGridLabel G.labels b = -Finsupp.single l k) →
              ∃ (owner : «ι») (point room : CriticalEmbedding.E n)
                (sample : Set (CriticalEmbedding.E n)) (f : ℝ),
                let own := site.chart owner
                let domain := integerModeSolveOverlap ob own Zball
                let vel := historyModeVelocity site phase tune owner (mixedGridLabel G.labels b) (p b)
                point ∈ closedBall room (4 * u₀) ∧
                closedBall room (8 * u₀) ⊆ own.target ∩ own.symm ⁻¹' site.window owner ∧
                (∃ y ∈ mask, ob.symm y ∈ site.window owner ∧
                  dist (own (ob.symm y)) point ≤ d * (2 / site.amplitude ^ parsSite.β)) ∧
                sample ⊆ domain ∧
                tsupport (p b).realField ∪ tsupport (p b).imagField ⊆ own.symm '' sample ∧
                ∀ u : {s : ℝ // 0 < s},
                  (u : ℝ) = registeredHarmonicScale (tune l) k →
                  ForcingJet (grade₀ + 2) u domain sample (fun x ↦ (vel x).1) f ∧
                  ForcingJet (grade₀ + 2) u domain sample (fun x ↦ (vel x).2) f ∧
                  (u : ℝ) ^ 3 * f ≤ sourceₛ.value site.amplitude site.δ tauₛ t.val *
                    site.amplitude ^ (-(growth : ℝ) * tauₛ) * (fixed : ℝ)) →
          HistoryHarmonicReceipts j β basis site phase tune r m₀ rawRates cost A origin mesh idx fixed growth := by
  let parsₛ := pricedGridParameters (κ := ℕ ⊕ ℕ) (q := q) j β basis atlas win r m₀ rawRates cost
  obtain ⟨limit, hband⟩ :=
    history_band_harmonic_clock_and_domain (M := M) («ι» := «ι») parsₛ positive ep big
  refine ⟨limit, ?_⟩
  intro site hatlas hwin collar phase family s V Z t tune live U depthₛ grade₀ ratesₛ windowsₛ
    pricesₛ countₛ parsSite tauₛ bookₛ sourceₛ A G harm p cover origin mesh idx cellRoom
    same retained hpal hbody hnamed hsmall hwidth hmesh htiny hrad hsched hcomp hcar
    fixed growth hmodes
  have hparsEq : parsSite = parsₛ := by
    subst hatlas
    have hw : windowsₛ = win := hwin
    dsimp only [parsSite, parsₛ]
    rw [hw]
  have hmesh_le_one : (mesh : ℝ) ≤ 1 := htiny.trans (by norm_num)
  refine historyHarmonicReceipts_of_retained_modes j β basis site phase tune r m₀ rawRates cost
    A G harm p same retained origin mesh idx hmesh_le_one fixed growth ?_
  dsimp only
  intro b hb
  let c := mixedGridCell G.labels b
  let o := G.origin c
  have hsel : mixedGridLabel G.labels b ∈ selectedReturnWordSet
      (fourierCellPrimaryPalette live U cover o (cellRoom c))
      (t.castSucc.val + 2)
      (physicalGridSourceBody site.atlas site.center site.scale origin mesh o (idx c))
      (live.forcing U V Z t.castSucc o) := by
    have hmem : mixedGridLabel G.labels b ∈ G.labels c := (mixedGridIndex G.labels b).2.property
    unfold RegisteredGridSpectrum.labels at hmem
    rwa [hpal c, hbody c] at hmem
  have hwidth' : site.exponent = blockExponent r + 2 * parsₛ.β := by
    rw [← hparsEq]; exact hwidth
  have htiny' : Real.sqrt (site.amplitude ^ (blockExponent r)) ≤ 1 / 2 := by
    rw [← hmesh]; exact htiny
  have hsched' : ∀ lv lvIdx, (family lv).wavelength lvIdx =
      (bandWidth parsₛ levels site.amplitude (lv.val + 1)) ^ 2 := by
    rw [← hparsEq]; exact hsched
  obtain ⟨idxJ, _, _, hdpos, hd_mesh, hpaid, hdelta, k, hklo, _, hk4, horient,
    u, hu_eq, _, _, hdomFn⟩ :=
    hband site collar phase family s hsmall hwidth' htiny' hsched' hcomp hcar
      origin mesh hmesh hrad cover hnamed V Z t.castSucc o (idx c) (cellRoom c)
      (mixedGridLabel G.labels b) hsel hb
  obtain ⟨owner, point, room, sample, f, hcore, hinside, htouch, hsub, hcarry, hjets⟩ :=
    hmodes b hb idxJ k hklo hk4 horient
  have htouch' : ∃ y ∈ physicalGridSourceBody site.atlas site.center site.scale origin mesh o (idx c),
      (site.chart o).symm y ∈ site.window owner ∧
      dist (site.chart owner ((site.chart o).symm y)) point ≤
        bandWidth parsₛ levels site.amplitude ((PhysicalBand.read family idxJ).1.val + 1) *
          (2 / site.amplitude ^ parsₛ.β) := by
    rw [← hparsEq]; exact htouch
  obtain ⟨hopen, htarget, _, _, hwin', _, hball, _⟩ :=
    hdomFn owner point room 0 hcore hinside htouch'
  let dVal : {s : ℝ // 0 < s} :=
    ⟨bandWidth parsₛ levels site.amplitude ((PhysicalBand.read family idxJ).1.val + 1), hdpos⟩
  have hkpos : 0 < k := by omega
  have hdelta_d : site.δ ≤ (dVal : ℝ) ^ 2 := by
    rw [← hpaid]; exact hdelta
  refine ⟨owner,
    integerModeSolveOverlap (site.chart o) (site.chart owner)
      (ball (nativeGridCenter (origin o) mesh (idx c)) (materialGridRadius n mesh)),
    sample, dVal, k, f, hkpos, hk4, hd_mesh, hdelta_d,
    hopen, hsub, htarget, hwin', hball, hcarry, ?_⟩
  intro u' hu'
  have hu'_tune : (u' : ℝ) = registeredHarmonicScale (tune (Sum.inl idxJ.val)) k := by
    rw [hu']
    exact congrArg (fun t ↦ registeredHarmonicScale t k) hpaid.symm
  exact hjets u' hu'_tune

end PartA

/-! ## Section 3 (Part B): Book-upgrade & velocity-window propagation -/

section PartB

set_option backward.isDefEq.respectTransparency false

variable {«ι» Cut M : Type*} {S : Type} {n q : ℕ} [DecidableEq Cut] [Fintype Cut]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]

/-- Generalizes `history_fine_return_loss` to the exact product rate `singleCount.times rate`
for any `growth : ℝ≥0` bounded by `2 * depth + 3` (including `growth = ((s + 1 : ℕ) : ℝ≥0)`
for any `s ≤ 2 * depth + 2`). -/
theorem history_fine_return_single_loss_le
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
    (basis : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    (atlas : BufferedScalarAtlas «ι» n M) (win : MixedPriceGeometry atlas)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (zero : (cost.mean 0).loss = 0)
    (initial : cost.primary.loss = cost.primaryCount.loss +
      ((quarticFeedbackOrder m₀ (nativeGridFeedbackDepth n r) : ℕ) : ℝ≥0))
    (reserve : ((8 * (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 0 + 3) : ℕ) : ℝ≥0) ≤
      (cost.mean 1).loss)
    (t : Fin 2) (fixed growth : ℝ≥0)
    (growthBound : growth ≤ ((2 * nativeGridFeedbackDepth n r + 3 : ℕ) : ℝ≥0)) :
    let depthₛ := nativeGridFeedbackDepth n r
    let ratesₛ := fun l : Fin 3 ↦ (rawRates l).buffered
    let cutsₛ := nativeGridCountRate «ι» n
    let quote := NativeGridSeedCosts.physicalAtlasPrices cost atlas win.window win.closed win.inside r m₀
    let bookₛ := prepaidGridBook (κ := ℕ ⊕ ℕ) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ ratesₛ quote cutsₛ
    let grade₀ := quarticFeedbackBase m₀ depthₛ t.castSucc
    let word := (prepaidGridReturn (κ := ℕ ⊕ ℕ) («ι» := «ι») (q := q) (M := M)
      j β basis (ratesₛ t.castSucc) grade₀ depthₛ (quote.det t.castSucc)).2
    let src := (bookₛ.1 t.castSucc).positiveRate
    let many := mixedActiveSeedRate (t.val + 2) quote.primaryCount (ForcingSeedRate.fixed cutsₛ) (src.times word)
    let singleCount := historyFineCellRate «ι» n quote.primaryCount
    let rate := historyFineSingleRate src grade₀ fixed growth
    (singleCount.times rate).loss ≤ max (cost.mean t).loss many.loss := by
  intro depthₛ ratesₛ cutsₛ quote bookₛ grade₀ word src many singleCount rate
  have hbase := history_fine_return_loss (q := q) j β basis atlas win r m₀ rawRates cost
    zero initial reserve t (s := 2 * depthₛ + 2) le_rfl
  have hloss_eq : (singleCount.times rate).loss = quote.primaryCount.loss + (src.loss + growth) := by
    change (0 + quote.primaryCount.loss) + (src.loss + growth) = _
    rw [zero_add]
  rw [hloss_eq]
  have hmono : quote.primaryCount.loss + (src.loss + growth) ≤
      quote.primaryCount.loss + (src.loss + (((2 * depthₛ + 2) + 1 : ℕ) : ℝ≥0)) :=
    add_le_add le_rfl (add_le_add le_rfl growthBound)
  exact hmono.trans hbase

/-- Chain `HistoryHarmonicReceipts` directly through `history_fine_return_read`,
`history_fine_return_book`, `history_fine_return_single_loss_le`,
`history_fine_return_parameters`, and `historyFineReturnStage`:
upgrades `cost` to `raised` without changing `pricedGridParameters`, any earlier book column
`(bookₛ raised).2 a` (`a < t.succ`), or `pricedGridAmplitudeCap`, and delivers the full
`observedVelocityWindow` of `A.output` (and `B.output`) at `(bookₛ raised).2 t.succ` for
every later stage `k > t.castSucc`. -/
theorem history_fine_return_propagate
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
    (basis : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    {U V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M} {t : Fin 2}
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost U V Z t.castSucc Cut)
    (actual : HistoryFineReceipts j β basis site phase wave r m₀ rawRates cost A)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (rooms : roomPaletteBound site phase wave A.spectrum cover)
    (overlap : ∀ x, (A.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n)
    (origin : «ι» → CriticalEmbedding.E n) (mesh : {s : ℝ // 0 < s}) (idx : Cut → Fin n → ℤ)
    (unique : Injective (fun c ↦ (A.spectrum.origin c, idx c)))
    (sourceBody : ∀ c, A.spectrum.body c =
      site.chart (A.spectrum.origin c) '' tsupport (A.spectrum.partition c))
    (zero : (cost.mean 0).loss = 0)
    (initial : cost.primary.loss = cost.primaryCount.loss +
      ((quarticFeedbackOrder m₀ (nativeGridFeedbackDepth n r) : ℕ) : ℝ≥0))
    (reserve : ((8 * (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 0 + 3) : ℕ) : ℝ≥0) ≤
      (cost.mean 1).loss)
    (fixed growth : ℝ≥0)
    (growthBound : growth ≤ ((2 * nativeGridFeedbackDepth n r + 3 : ℕ) : ℝ≥0))
    (one : HistoryHarmonicReceipts j β basis site phase wave r m₀ rawRates cost A origin mesh idx fixed growth) :
    let live := site.withMaterialPhases phase wave
    let depthₛ := nativeGridFeedbackDepth n r
    let grade₀ := quarticFeedbackBase m₀ depthₛ t.castSucc
    let ratesₛ := fun l : Fin 3 ↦ (rawRates l).buffered
    let windowsₛ : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let pricesOf := fun K : NativeGridSeedCosts ↦
      K.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
    let countₛ := nativeGridCountRate «ι» n
    let parOf := fun K : NativeGridSeedCosts ↦
      pricedGridParameters (κ := ℕ ⊕ ℕ) (q := q) j β basis site.atlas windowsₛ r m₀ rawRates K
    let bookOf := fun K : NativeGridSeedCosts ↦
      prepaidGridBook (κ := ℕ ⊕ ℕ) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ ratesₛ (pricesOf K) countₛ
    let tauₛ := (parOf cost).β + (parOf cost).η
    let fineₛ := blockExponent r + 2 * (parOf cost).β
    let meshFine : {s : ℝ // 0 < s} :=
      ⟨Real.sqrt (site.amplitude ^ fineₛ), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let sourceₛ := ((bookOf cost).1 t.castSucc).positiveRate
    let singleCount := historyFineCellRate «ι» n (pricesOf cost).primaryCount
    let rate := historyFineSingleRate sourceₛ grade₀ fixed growth
    let extra := (pricesOf cost).chart t * (singleCount.times rate).coefficient
    let raised := historyFineReturnBook cost t extra
    let B := historyFineReturnStage j β basis r m₀ rawRates cost site phase wave t extra A
    cover.countRate ≤ (pricesOf cost).primaryCount.coefficient →
    (cover.loss : ℝ) ≤ ((pricesOf cost).primaryCount.loss : ℝ) * tauₛ →
    site.exponent = fineₛ →
    parOf raised = parOf cost ∧
    (∀ a, a < t.succ → (bookOf raised).2 a = (bookOf cost).2 a) ∧
    (bookOf raised).1 t.castSucc = (bookOf cost).1 t.castSucc ∧
    (∀ fraction : {s : ℝ // 0 < s},
      pricedGridAmplitudeCap (κ := ℕ ⊕ ℕ) (q := q) j β basis site.atlas windowsₛ r m₀ rawRates raised fraction =
        pricedGridAmplitudeCap (κ := ℕ ⊕ ℕ) (q := q) j β basis site.atlas windowsₛ r m₀ rawRates cost fraction) ∧
    (B.spectrum = A.spectrum ∧ B.output = A.output ∧
      B.mean.value = A.mean.value ∧ B.mean.error = A.mean.error) ∧
    (∀ k : Fin 3, t.castSucc < k → ∀ b z, z ∈ site.obs b →
      live.observedVelocityWindow A.output b (quarticFeedbackSourceOrder m₀ depthₛ k)
        meshFine ((bookOf raised).2 t.succ) tauₛ (t.val + 1) z) ∧
    (∀ k : Fin 3, t.castSucc < k → ∀ b z, z ∈ site.obs b →
      live.observedVelocityWindow B.output b (quarticFeedbackSourceOrder m₀ depthₛ k)
        ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parOf raised).β)),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        ((bookOf raised).2 t.succ) ((parOf raised).β + (parOf raised).η) (t.val + 1) z) := by
  intro live depthₛ grade₀ ratesₛ windowsₛ pricesOf countₛ parOf bookOf tauₛ fineₛ meshFine
    sourceₛ singleCount rate extra raised B charged loss width
  have hread := history_fine_return_read j β basis site phase wave r m₀ rawRates cost A
    actual cover rooms overlap charged loss origin mesh idx unique sourceBody width fixed growth one
  have hloss := history_fine_return_single_loss_le (q := q) j β basis site.atlas windowsₛ
    r m₀ rawRates cost zero initial reserve t fixed growth growthBound
  obtain ⟨hpar, hpast, hcurr, hbook⟩ := history_fine_return_book (q := q) j β basis site.atlas windowsₛ
    r m₀ rawRates cost t singleCount rate
  have hfeeEq : (bookOf raised).2 t.succ =
      (cost.mean t).plus ((ForcingSeedRate.fixed ((pricesOf cost).chart t)).times
        ((singleCount.times rate).plus
          (mixedActiveSeedRate (t.val + 2) (pricesOf cost).primaryCount
            (ForcingSeedRate.fixed countₛ)
            (sourceₛ.times (prepaidGridReturn (κ := ℕ ⊕ ℕ) («ι» := «ι») (q := q) (M := M)
              j β basis (ratesₛ t.castSucc) grade₀ depthₛ ((pricesOf cost).det t.castSucc)).2)))) :=
    hbook hloss
  have hparam := history_fine_return_parameters (q := q) j β basis site.atlas windowsₛ
    r m₀ rawRates cost t extra
  have hout := history_fine_return_output j β basis r m₀ rawRates cost site phase wave t extra A
  have hvelA : ∀ k : Fin 3, t.castSucc < k → ∀ b z, z ∈ site.obs b →
      live.observedVelocityWindow A.output b (quarticFeedbackSourceOrder m₀ depthₛ k)
        meshFine ((bookOf raised).2 t.succ) tauₛ (t.val + 1) z := by
    intro k hk b z hz
    rw [hfeeEq]
    exact hread k hk b z hz
  have hvelB : ∀ k : Fin 3, t.castSucc < k → ∀ b z, z ∈ site.obs b →
      live.observedVelocityWindow B.output b (quarticFeedbackSourceOrder m₀ depthₛ k)
        ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parOf raised).β)),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        ((bookOf raised).2 t.succ) ((parOf raised).β + (parOf raised).η) (t.val + 1) z := by
    intro k hk b z hz
    have hpar_rw : parOf raised = parOf cost := hpar
    change live.observedVelocityWindow A.output b (quarticFeedbackSourceOrder m₀ depthₛ k)
      ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parOf raised).β)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ((bookOf raised).2 t.succ) ((parOf raised).β + (parOf raised).η) (t.val + 1) z
    rw [hpar_rw]
    exact hvelA k hk b z hz
  exact ⟨hpar, hpast, hcurr, hparam.2.2.2.1, hout, hvelA, hvelB⟩

/-- End-to-end stage split + harmonic-receipt + book-upgrade propagation:
chains `history_complete_split` directly into `historyHarmonicReceipts_of_retained_modes` and
`history_fine_return_propagate`, producing both the original split stage `A` and the upgraded
book `raised` + stage `B` with full `observedVelocityWindow` for all later stages `k > t.castSucc`. -/
theorem history_complete_split_and_propagate
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
    (basis : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    {U V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M} {t : Fin 2}
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z t.castSucc Cut)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (mean : MaterialGridMeanData (q := q) j β basis site phase wave r m₀ rawRates cost U V Z t.castSucc)
    (move : (cost.meanMovement t.castSucc : ℝ) ≤ 3) (last : (cost.meanError t.castSucc : ℝ) ≤ 3)
    (harm : QuarticComponentData n «ι» G.count) (p : Fin G.count → QuarticModeField n M)
    (single : ∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
      G.reads harm a ∧ harm.ModeReady site.chart site.obs site.reference site.σ site.δ
        (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) t.castSucc) a (p a))
    (one : quarticModeBill (site.withMaterialPhases phase wave) t.castSucc.succ
      (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) t.castSucc) harm
      (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1))
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (rooms : roomPaletteBound site phase wave G cover)
    (many : cover.countRate ≤ cost.primaryCount.coefficient)
    {cap u : ℝ} (hu : u ≤ 1)
    (paid : ∀ coeff gain : ℝ, coeff ≤ cap → 1 / 40 ≤ gain → coeff * site.amplitude ^ gain ≤ u)
    (fraction : {s : ℝ // 0 < s})
    (overlap : ∀ x, (G.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n)
    (o : «ι» → CriticalEmbedding.E n) (mesh : {s : ℝ // 0 < s}) (index : Cut → Fin n → ℤ)
    (unique : Injective (fun c ↦ (G.origin c, index c)))
    (body : ∀ c, G.body c = physicalGridSourceBody site.atlas site.center site.scale o mesh
      (G.origin c) (index c))
    (mask : ∀ c, (G.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale o mesh
      (G.origin c) (index c))
    (size : (mesh : ℝ) ≤ 1)
    (zero : (cost.mean 0).loss = 0)
    (initial : cost.primary.loss = cost.primaryCount.loss +
      ((quarticFeedbackOrder m₀ (nativeGridFeedbackDepth n r) : ℕ) : ℝ≥0))
    (reserve : ((8 * (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 0 + 3) : ℕ) : ℝ≥0) ≤
      (cost.mean 1).loss)
    (fixed growth : ℝ≥0)
    (growthBound : growth ≤ ((2 * nativeGridFeedbackDepth n r + 3 : ℕ) : ℝ≥0)) :
    let live := site.withMaterialPhases phase wave
    let depthₛ := nativeGridFeedbackDepth n r
    let grade₀ := quarticFeedbackBase m₀ depthₛ t.castSucc
    let orderₛ := quarticFeedbackSourceOrder m₀ depthₛ t.castSucc
    let ratesₛ := fun l : Fin 3 ↦ (rawRates l).buffered
    let windowsₛ : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let pricesOf := fun K : NativeGridSeedCosts ↦
      K.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
    let countₛ := nativeGridCountRate «ι» n
    let parOf := fun K : NativeGridSeedCosts ↦
      pricedGridParameters (κ := ℕ ⊕ ℕ) (q := q) j β basis site.atlas windowsₛ r m₀ rawRates K
    let tauₛ := (parOf cost).β + (parOf cost).η
    let bookOf := fun K : NativeGridSeedCosts ↦
      prepaidGridBook (κ := ℕ ⊕ ℕ) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ ratesₛ (pricesOf K) countₛ
    let ratesAtₛ := prepaidGridRates (κ := ℕ ⊕ ℕ) («ι» := «ι») (q := q) (M := M)
      j β basis r m₀ depthₛ ratesₛ (pricesOf cost) countₛ (parOf cost)
    let earlyₛ := earlyMixedWeightPrices (κ := ℕ ⊕ ℕ) (q := q) j β basis site.atlas windowsₛ
      m₀ depthₛ ratesₛ ratesAtₛ cost.primaryCount.coefficient
    let fineₛ := blockExponent r + 2 * (parOf cost).β
    let v : {s : ℝ // 0 < s} :=
      ⟨Real.sqrt (site.amplitude ^ fineₛ), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let sourceₛ := ((bookOf cost).1 t.castSucc).positiveRate
    let singleCount := historyFineCellRate «ι» n (pricesOf cost).primaryCount
    let rate := historyFineSingleRate sourceₛ grade₀ fixed growth
    let extra := (pricesOf cost).chart t * (singleCount.times rate).coefficient
    let raised := historyFineReturnBook cost t extra
    let keep := fun a : Fin G.count ↦ 2 ≤ (mixedGridLabel G.labels a).support.card
    let velocity := fun (Y : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) (l : Fin 3) ↦ ∀ a z, z ∈ site.obs a →
      live.observedVelocityWindow Y a orderₛ v ((bookOf cost).2 l) tauₛ l.val z
    (cover.loss : ℝ) ≤ (cost.primaryCount.loss : ℝ) * tauₛ →
    (∑ a, ((earlyₛ a).1 ^ 2 + (earlyₛ a).2 ^ 2)) ≤ cap →
    site.exponent = fineₛ →
    site.amplitude ≤ pricedGridAmplitudeCap (κ := ℕ ⊕ ℕ) (q := q) j β basis site.atlas windowsₛ
      r m₀ rawRates cost fraction →
    Real.sqrt (site.amplitude ^ fineₛ) ≤ mesh →
    ((∀ a, (mixedGridLabel G.labels a).support.card ≤ 1) ∨
      ∃ geometry : Cut → ((ℕ ⊕ ℕ) →₀ ℤ) → MixedIntegerWord (ℕ ⊕ ℕ) «ι» S (CriticalEmbedding.E n) n q,
      ∀ a, keep a →
        let W := mixedGridWord live G.labels G.origin geometry a
        let maskAt := fun y : CriticalEmbedding.E n ↦
          G.partition (mixedGridCell G.labels a) ((live.chart (G.origin (mixedGridCell G.labels a))).symm y)
        (ratesₛ t.castSucc).words j β basis ({W.blank with seed := 1})
          (site.chart W.source) site.G site.slope site.amplitude orderₛ ∧
        W.domain ∩ tsupport maskAt ⊆ W.outerBody ∧ G.body (mixedGridCell G.labels a) ⊆ W.domain ∧
        (site.chart W.source).symm '' W.outerBody ⊆ site.window W.source ∧
        W.exponent = fineₛ ∧ site.amplitude ^ (parOf cost).detLoss ≤ (cost.buffered.det t.castSucc : ℝ) * W.determinant ∧
        W.samples = G.body (mixedGridCell G.labels a)) →
    velocity U 0 → (1 ≤ t.castSucc.val → velocity V 1) → (2 ≤ t.castSucc.val → velocity Z 2) →
    (∀ b : Fin G.count, (mixedGridLabel G.labels b).support.card ≤ 1 →
      let c := mixedGridCell G.labels b
      let ob := G.origin c
      ∃ (owner : «ι») (domain sample : Set (CriticalEmbedding.E n))
        (d : {s : ℝ // 0 < s}) (k : ℤ) (f : ℝ),
        let own := site.chart owner
        let vel := historyModeVelocity site phase wave owner (mixedGridLabel G.labels b) (p b)
        0 < k ∧ k ≤ 4 ∧ (d : ℝ) ≤ (mesh : ℝ) ∧ site.δ ≤ (d : ℝ) ^ 2 ∧
        IsOpen domain ∧ sample ⊆ domain ∧ domain ⊆ own.target ∧
        own.symm '' domain ⊆ site.window owner ∧
        (∀ y ∈ own.symm '' domain,
          site.chart ob y ∈ closedBall (nativeGridCenter (o ob) mesh (index c))
            (materialGridRadius n mesh)) ∧
        tsupport (p b).realField ∪ tsupport (p b).imagField ⊆ own.symm '' sample ∧
        ∀ u' : {s : ℝ // 0 < s},
          (u' : ℝ) = registeredHarmonicScale ((d : ℝ) ^ 2) k →
          ForcingJet (grade₀ + 2) u' domain sample (fun x ↦ (vel x).1) f ∧
          ForcingJet (grade₀ + 2) u' domain sample (fun x ↦ (vel x).2) f ∧
          (u' : ℝ) ^ 3 * f ≤ sourceₛ.value site.amplitude site.δ tauₛ t.val *
            site.amplitude ^ (-(growth : ℝ) * tauₛ) * (fixed : ℝ)) →
    ∃ A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost U V Z t.castSucc Cut,
      let B := historyFineReturnStage j β basis r m₀ rawRates cost site phase wave t extra A
      A.spectrum = G ∧ A.mean = mean ∧ A.output.hasLetterOrder (t.castSucc.val + 2) ∧
      parOf raised = parOf cost ∧
      (∀ a, a < t.succ → (bookOf raised).2 a = (bookOf cost).2 a) ∧
      (B.spectrum = G ∧ B.output = A.output ∧
        B.mean.value = A.mean.value ∧ B.mean.error = A.mean.error) ∧
      (∀ k : Fin 3, t.castSucc < k → ∀ b z, z ∈ site.obs b →
        live.observedVelocityWindow B.output b (quarticFeedbackSourceOrder m₀ depthₛ k)
          ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parOf raised).β)),
            Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
          ((bookOf raised).2 t.succ) ((parOf raised).β + (parOf raised).η) (t.val + 1) z) := by
  intro live depthₛ grade₀ orderₛ ratesₛ windowsₛ pricesOf countₛ parOf tauₛ bookOf
    ratesAtₛ earlyₛ fineₛ v sourceₛ singleCount rate extra raised keep velocity
    loss fits width small fitsFine evidence pa pb pc hmodes
  obtain ⟨A, eqA, eqM, hord, _, _, _, retained, actual⟩ :=
    history_complete_split (q := q) j β basis site phase wave G r m₀ rawRates cost
      mean move last harm p single one cover (Or.inr rooms) many loss hu paid fits width fraction
      small overlap o mesh index body mask size fitsFine evidence pa pb pc
  have hreceipts : HistoryHarmonicReceipts j β basis site phase wave r m₀ rawRates cost A o mesh index fixed growth :=
    historyHarmonicReceipts_of_retained_modes j β basis site phase wave r m₀ rawRates cost
      A G harm p eqA retained o mesh index size fixed growth hmodes
  have hroomsA : roomPaletteBound site phase wave A.spectrum cover := eqA ▸ rooms
  have hoverA : ∀ x, (A.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n :=
    eqA ▸ overlap
  have huniqA : Injective (fun c ↦ (A.spectrum.origin c, index c)) := eqA ▸ unique
  have hsrcBody : ∀ c, A.spectrum.body c =
      site.chart (A.spectrum.origin c) '' tsupport (A.spectrum.partition c) := by
    rw [eqA]
    intro c
    rw [body c, mask c]
    rfl
  obtain ⟨hpar, hpast, _, _, hout, _, hvelB⟩ :=
    history_fine_return_propagate j β basis site phase wave r m₀ rawRates cost A
      actual cover hroomsA hoverA o mesh index huniqA hsrcBody zero initial reserve
      fixed growth growthBound hreceipts many loss width
  refine ⟨A, eqA, eqM, hord, hpar, hpast, ⟨hout.1.trans eqA, hout.2.1, hout.2.2.1, hout.2.2.2⟩, hvelB⟩

end PartB

/-! ## Section 4 (Part C): Stage-0 single-letter classification, diagonal isolation, and bill interface -/

section PartC

variable {κ «ι» Cut M : Type*} {n : ℕ} [DecidableEq κ] [Fintype Cut] [DecidableEq Cut]
  [Fintype «ι»] [DecidableEq «ι»]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M]

/-- Stage-0 single-letter classification (`U, U, U` with `U.weight.mean = 0`):
every active single-letter word `m` with `m.support.card ≤ 1` is strictly a pure second
harmonic `± Finsupp.single l 2` for some `l ∈ P` with nonzero folded source at `2 • l`,
and is NEVER a first harmonic `± Finsupp.single l 1`. -/
theorem stage0_single_letter_classification
    (L : MixedPhysicalSite κ «ι» n M) (U : MixedPhysicalWeight κ n M)
    (cover : MixedPrimaryCover L U) (zero : U.weight.mean = 0)
    (b : «ι») (P : Finset κ) (O : Set (CriticalEmbedding.E n)) (m : κ →₀ ℤ)
    (selected : m ∈ selectedReturnWordSet P 2 O (L.forcing U U U 0 b))
    (one : m.support.card ≤ 1) :
    (∃ l ∈ P, (m = Finsupp.single l (2 : ℤ) ∨ m = -Finsupp.single l (2 : ℤ)) ∧
      ∃ z ∈ O, ∃ u v, foldedIntegerSource (L.forcing U U U 0 b u v z)
        (Finsupp.single l (2 : ℤ)) ≠ 0) ∧
    (∀ l : κ, m ≠ Finsupp.single l (1 : ℤ) ∧ m ≠ -Finsupp.single l (1 : ℤ)) := by
  rcases registered_selected_quadratic_double L U cover zero b P O m selected with
    many | ⟨l₀, hl₀, horient, hactive⟩
  · exact False.elim (Nat.not_succ_le_self 1 (many.trans one))
  refine ⟨⟨l₀, hl₀, horient, hactive⟩, fun l ↦ ?_⟩
  have hne := single_two_ne_pm_one l₀ l
  rcases horient with rfl | rfl
  · exact ⟨hne.1, hne.2.1⟩
  · exact ⟨hne.2.2.1, hne.2.2.2⟩

omit [T2Space M] [CompactSpace M] in
/-- `PhysicalBand.total family s` has identically zero smooth mean. -/
theorem physicalBand_total_mean_zero {I : Type*} [Fintype I]
    (family : I → PhysicalBand n M) (s : I → ℝ) :
    (PhysicalBand.total family s).weight.mean = 0 := rfl

/-- `sampledPrimaryLabel` is injective on `Fin N`. -/
theorem sampledPrimaryLabel_injective (N : ℕ) :
    Function.Injective (sampledPrimaryLabel (N := N)) := by
  intro i j h
  have hval := congrFun (congrArg DFunLike.coe h) (Sum.inl i.val)
  simp only [sampledPrimaryLabel, Finsupp.single_apply, ite_true] at hval
  split_ifs at hval with hEq
  · exact Fin.ext (Sum.inl.inj hEq).symm
  · omega

omit [T2Space M] [CompactSpace M] in
/-- Exact diagonal isolation of `physicalGramCoefficients` at pure second harmonics
`± Finsupp.single (primary j₀) 2` whenever the primary labels are `Finsupp.single (primary j) 1`
for an injective `primary : Fin A.count → κ`. Zero cross-mode interference occurs:
the negative orientation vanishes identically, and the positive orientation equals solely the
diagonal `(some j₀, some j₀)` self-pairing. -/
theorem physicalGramCoefficients_double_diagonal
    {A : QuarticWeight n M} {pa : WeightCarrierTable A}
    (ka : LiftedWeightCarriers pa (κ →₀ ℤ))
    (primary : Fin A.count → κ) (hinj : Function.Injective primary)
    (hlab : ∀ j, ka.label j = Finsupp.single (primary j) (1 : ℤ))
    (e : OpenPartialHomeomorph M (CriticalEmbedding.E n)) (z u v : CriticalEmbedding.E n)
    (j₀ : Fin A.count) :
    let target : κ →₀ ℤ := Finsupp.single (primary j₀) (2 : ℤ)
    let L := realVelocityCoefficients pa e z u (some j₀)
    let R := realVelocityCoefficients pa e z v (some j₀)
    (physicalGramCoefficients ka ka e z u v).1 (-target) = 0 ∧
    (physicalGramCoefficients ka ka e z u v).2 (-target) = 0 ∧
    (physicalGramCoefficients ka ka e z u v).1 target =
      (inner ℝ L.1 R.1 - inner ℝ L.2 R.2) / 2 ∧
    (physicalGramCoefficients ka ka e z u v).2 target =
      (inner ℝ L.2 R.1 + inner ℝ L.1 R.2) / 2 := by
  intro target L R
  have hnone : ka.slotLabel none = 0 := rfl
  have hsome : ∀ j, ka.slotLabel (some j) = Finsupp.single (primary j) (1 : ℤ) := hlab
  have hgram_eq (m : κ →₀ ℤ) :=
    trigGramCoefficients_option_sum_eval ka.slotLabel
      (fun p ↦ (realVelocityCoefficients pa e z u p).1)
      (fun p ↦ (realVelocityCoefficients pa e z u p).2)
      (fun q ↦ (realVelocityCoefficients pa e z v q).1)
      (fun q ↦ (realVelocityCoefficients pa e z v q).2) m
  have hleft1 : (fun j ↦ (jointLeftVelocity (B := A) pa e z u j).1) =
      Sum.elim (fun p ↦ (realVelocityCoefficients pa e z u p).1) (fun _ ↦ 0) := by
    funext x; cases x <;> rfl
  have hleft2 : (fun j ↦ (jointLeftVelocity (B := A) pa e z u j).2) =
      Sum.elim (fun p ↦ (realVelocityCoefficients pa e z u p).2) (fun _ ↦ 0) := by
    funext x; cases x <;> rfl
  have hright1 : (fun j ↦ (jointRightVelocity (A := A) pa e z v j).1) =
      Sum.elim (fun _ ↦ 0) (fun q ↦ (realVelocityCoefficients pa e z v q).1) := by
    funext x; cases x <;> rfl
  have hright2 : (fun j ↦ (jointRightVelocity (A := A) pa e z v j).2) =
      Sum.elim (fun _ ↦ 0) (fun q ↦ (realVelocityCoefficients pa e z v q).2) := by
    funext x; cases x <;> rfl
  have hfst_eq : ∀ m, (physicalGramCoefficients ka ka e z u v).1 m =
      ∑ p : Option (Fin A.count), ∑ q : Option (Fin A.count),
        ((if ka.slotLabel p - ka.slotLabel q = m then
            (inner ℝ (realVelocityCoefficients pa e z u p).1 (realVelocityCoefficients pa e z v q).1 +
              inner ℝ (realVelocityCoefficients pa e z u p).2 (realVelocityCoefficients pa e z v q).2) / 2
          else 0) +
         (if ka.slotLabel p + ka.slotLabel q = m then
            (inner ℝ (realVelocityCoefficients pa e z u p).1 (realVelocityCoefficients pa e z v q).1 -
              inner ℝ (realVelocityCoefficients pa e z u p).2 (realVelocityCoefficients pa e z v q).2) / 2
          else 0)) := by
    intro m
    unfold physicalGramCoefficients jointVelocityLabels
    dsimp only
    rw [hleft1, hleft2, hright1, hright2]
    exact (hgram_eq m).1
  have hsnd_eq : ∀ m, (physicalGramCoefficients ka ka e z u v).2 m =
      ∑ p : Option (Fin A.count), ∑ q : Option (Fin A.count),
        ((if ka.slotLabel p - ka.slotLabel q = m then
            (inner ℝ (realVelocityCoefficients pa e z u p).2 (realVelocityCoefficients pa e z v q).1 -
              inner ℝ (realVelocityCoefficients pa e z u p).1 (realVelocityCoefficients pa e z v q).2) / 2
          else 0) +
         (if ka.slotLabel p + ka.slotLabel q = m then
            (inner ℝ (realVelocityCoefficients pa e z u p).2 (realVelocityCoefficients pa e z v q).1 +
              inner ℝ (realVelocityCoefficients pa e z u p).1 (realVelocityCoefficients pa e z v q).2) / 2
          else 0)) := by
    intro m
    unfold physicalGramCoefficients jointVelocityLabels
    dsimp only
    rw [hleft1, hleft2, hright1, hright2]
    exact (hgram_eq m).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hfst_eq (-target)]
    apply Finset.sum_eq_zero; intro p _
    apply Finset.sum_eq_zero; intro q _
    have hne := primary_slotLabel_sub_ne_two primary ka.slotLabel hnone hsome j₀ p q
    simp [target, hne.2.1, hne.2.2]
  · rw [hsnd_eq (-target)]
    apply Finset.sum_eq_zero; intro p _
    apply Finset.sum_eq_zero; intro q _
    have hne := primary_slotLabel_sub_ne_two primary ka.slotLabel hnone hsome j₀ p q
    simp [target, hne.2.1, hne.2.2]
  · rw [hfst_eq target]
    rw [Finset.sum_eq_single (some j₀)]
    · rw [Finset.sum_eq_single (some j₀)]
      · have hsub := (primary_slotLabel_sub_ne_two primary ka.slotLabel hnone hsome j₀ (some j₀) (some j₀)).1
        rw [sub_self] at hsub
        have hadd := (primary_slotLabel_add_eq_two_iff primary hinj ka.slotLabel hnone hsome j₀ (some j₀) (some j₀)).2 ⟨rfl, rfl⟩
        simp [target, L, R, hsub, hadd]
      · intro q _ hq
        have hsub := (primary_slotLabel_sub_ne_two primary ka.slotLabel hnone hsome j₀ (some j₀) q).1
        have hadd : ka.slotLabel (some j₀) + ka.slotLabel q ≠ target := by
          intro h
          exact hq ((primary_slotLabel_add_eq_two_iff primary hinj ka.slotLabel hnone hsome j₀ (some j₀) q).1 h).2
        simp [target, hsub, hadd]
      · simp
    · intro p _ hp
      apply Finset.sum_eq_zero; intro q _
      have hsub := (primary_slotLabel_sub_ne_two primary ka.slotLabel hnone hsome j₀ p q).1
      have hadd : ka.slotLabel p + ka.slotLabel q ≠ target := by
        intro h
        exact hp ((primary_slotLabel_add_eq_two_iff primary hinj ka.slotLabel hnone hsome j₀ p q).1 h).1
      simp [target, hsub, hadd]
    · simp
  · rw [hsnd_eq target]
    rw [Finset.sum_eq_single (some j₀)]
    · rw [Finset.sum_eq_single (some j₀)]
      · have hsub := (primary_slotLabel_sub_ne_two primary ka.slotLabel hnone hsome j₀ (some j₀) (some j₀)).1
        rw [sub_self] at hsub
        have hadd := (primary_slotLabel_add_eq_two_iff primary hinj ka.slotLabel hnone hsome j₀ (some j₀) (some j₀)).2 ⟨rfl, rfl⟩
        simp [target, L, R, hsub, hadd]
      · intro q _ hq
        have hsub := (primary_slotLabel_sub_ne_two primary ka.slotLabel hnone hsome j₀ (some j₀) q).1
        have hadd : ka.slotLabel (some j₀) + ka.slotLabel q ≠ target := by
          intro h
          exact hq ((primary_slotLabel_add_eq_two_iff primary hinj ka.slotLabel hnone hsome j₀ (some j₀) q).1 h).2
        simp [target, hsub, hadd]
      · simp
    · intro p _ hp
      apply Finset.sum_eq_zero; intro q _
      have hsub := (primary_slotLabel_sub_ne_two primary ka.slotLabel hnone hsome j₀ p q).1
      have hadd : ka.slotLabel p + ka.slotLabel q ≠ target := by
        intro h
        exact hp ((primary_slotLabel_add_eq_two_iff primary hinj ka.slotLabel hnone hsome j₀ p q).1 h).1
      simp [target, hsub, hadd]
    · simp

omit [Fintype «ι»] [DecidableEq «ι»] [T2Space M] [CompactSpace M] in
/-- Exact closed-form diagonal formula and support isolation for `foldedIntegerSource` of the
stage-0 forcing `L.forcing U U U 0 b u v z` at `± Finsupp.single (primary j₀) 2`, whenever
`U.label j = Finsupp.single (primary j) 1` with `Injective primary`. -/
theorem stage0_double_harmonic_folded_diagonal
    (L : MixedPhysicalSite κ «ι» n M) (U : MixedPhysicalWeight κ n M)
    (primary : Fin U.weight.count → κ) (hinj : Function.Injective primary)
    (hlab : ∀ j, U.label j = Finsupp.single (primary j) (1 : ℤ))
    (b : «ι») (u v z : CriticalEmbedding.E n) (j₀ : Fin U.weight.count) :
    let target : κ →₀ ℤ := Finsupp.single (primary j₀) (2 : ℤ)
    let tab := WeightCarrierTable.integer U.weight U.label (L.phase b) (L.wavelength b)
    let V₁ := realVelocityCoefficients tab (L.chart b) z u (some j₀)
    let V₂ := realVelocityCoefficients tab (L.chart b) z v (some j₀)
    foldedIntegerSource (L.forcing U U U 0 b u v z) target =
      ((-(inner ℝ V₁.1 V₂.1 - inner ℝ V₁.2 V₂.2) / 2 : ℝ) : ℂ) +
      Complex.I * (((inner ℝ V₁.2 V₂.1 + inner ℝ V₁.1 V₂.2) / 2 : ℝ) : ℂ) ∧
    ((L.chart b).symm z ∉ tsupport (U.weight.realField j₀) ∪ tsupport (U.weight.imagField j₀) →
      foldedIntegerSource (L.forcing U U U 0 b u v z) target = 0 ∧
      foldedIntegerSource (L.forcing U U U 0 b u v z) (-target) = 0) := by
  intro target tab V₁ V₂
  have hdiag := physicalGramCoefficients_double_diagonal
    (U.carriers (L.phase b) (L.wavelength b)) primary hinj hlab (L.chart b) z u v j₀
  have hform :
      foldedIntegerSource (L.forcing U U U 0 b u v z) target =
        ((-(inner ℝ V₁.1 V₂.1 - inner ℝ V₁.2 V₂.2) / 2 : ℝ) : ℂ) +
        Complex.I * (((inner ℝ V₁.2 V₂.1 + inner ℝ V₁.1 V₂.2) / 2 : ℝ) : ℂ) := by
    unfold foldedIntegerSource MixedPhysicalSite.forcing integerQuarticForcingTable
    dsimp only
    rw [Prod.fst_neg, Prod.snd_neg, Finsupp.neg_apply, Finsupp.neg_apply,
      Finsupp.neg_apply, Finsupp.neg_apply]
    rw [hdiag.1, hdiag.2.1, hdiag.2.2.1, hdiag.2.2.2]
    push_cast
    ring
  refine ⟨hform, ?_⟩
  intro hout
  have hre_out : (L.chart b).symm z ∉ tsupport (U.weight.realField j₀) :=
    fun h ↦ hout (Or.inl h)
  have him_out : (L.chart b).symm z ∉ tsupport (U.weight.imagField j₀) :=
    fun h ↦ hout (Or.inr h)
  have hv_zero (w : CriticalEmbedding.E n) :
      realVelocityCoefficients tab (L.chart b) z w (some j₀) = (0, 0) := by
    have hr0 : weightChartVelocity (L.chart b) (weightRealSlot U.weight (some j₀)) z w = 0 := by
      unfold weightChartVelocity weightRealSlot
      rw [actualVelocity_eq_zero_of_notMem_tsupport (U.weight.realField j₀) _ hre_out]
      rfl
    have hi0 : weightChartVelocity (L.chart b) (weightImagSlot U.weight (some j₀)) z w = 0 := by
      unfold weightChartVelocity weightImagSlot
      rw [actualVelocity_eq_zero_of_notMem_tsupport (U.weight.imagField j₀) _ him_out]
      rfl
    have hwf : weightFourierVelocity U.weight tab.phase (L.chart b) (some j₀) z w = 0 := by
      funext c
      simp [weightFourierVelocity, demodulatedVelocity, hr0, hi0]
    apply Prod.ext <;> ext c <;> simp [realVelocityCoefficients, hwf]
  have h1 : V₁ = (0, 0) := hv_zero u
  have hpos : foldedIntegerSource (L.forcing U U U 0 b u v z) target = 0 := by
    rw [hform]
    have h1a : V₁.1 = 0 := congrArg Prod.fst h1
    have h1b : V₁.2 = 0 := congrArg Prod.snd h1
    rw [h1a, h1b]
    simp
  have hneg : foldedIntegerSource (L.forcing U U U 0 b u v z) (-target) = 0 := by
    rw [foldedIntegerSource_neg, hpos, map_zero]
  exact ⟨hpos, hneg⟩

omit [Fintype «ι»] [DecidableEq «ι»] [T2Space M] [CompactSpace M] in
/-- Closed-form diagonal self-pairing coefficient of a single mode `j₀` at its pure second
harmonic in chart `b`. -/
def stage0DiagonalFoldedValue
    (L : MixedPhysicalSite κ «ι» n M) (U : MixedPhysicalWeight κ n M)
    (b : «ι») (u v z : CriticalEmbedding.E n) (j₀ : Fin U.weight.count) : ℂ :=
  let tab := WeightCarrierTable.integer U.weight U.label (L.phase b) (L.wavelength b)
  let V₁ := realVelocityCoefficients tab (L.chart b) z u (some j₀)
  let V₂ := realVelocityCoefficients tab (L.chart b) z v (some j₀)
  ((-(inner ℝ V₁.1 V₂.1 - inner ℝ V₁.2 V₂.2) / 2 : ℝ) : ℂ) +
  Complex.I * (((inner ℝ V₁.2 V₂.1 + inner ℝ V₁.1 V₂.2) / 2 : ℝ) : ℂ)

/-- General stage-0 unique-mode & diagonal-isolation theorem for any zero-mean weight `U`
with canonical primary labels `U.label j = Finsupp.single (.inl j.val) 1` and matching cover. -/
theorem stage0_single_letter_unique_mode_of_primary
    (L : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M)
    (U : MixedPhysicalWeight (ℕ ⊕ ℕ) n M)
    (zero : U.weight.mean = 0)
    (hlab : ∀ j : Fin U.weight.count, U.label j = Finsupp.single (Sum.inl j.val) (1 : ℤ))
    (cover : MixedPrimaryCover L U)
    (named : ∀ j, cover.primary j = Sum.inl j.val)
    (b : «ι») (room O : Set (CriticalEmbedding.E n)) (m : (ℕ ⊕ ℕ) →₀ ℤ) :
    m ∈ selectedReturnWordSet
      (fourierCellPrimaryPalette L U cover b room) 2 O (L.forcing U U U 0 b) →
    m.support.card ≤ 1 →
    (∃! j₀ : Fin U.weight.count,
      m = Finsupp.single (Sum.inl j₀.val) (2 : ℤ) ∨
      m = -Finsupp.single (Sum.inl j₀.val) (2 : ℤ)) ∧
    ∃ j₀ : Fin U.weight.count,
      (m = Finsupp.single (Sum.inl j₀.val) (2 : ℤ) ∨
        m = -Finsupp.single (Sum.inl j₀.val) (2 : ℤ)) ∧
      (∃ z ∈ O, (L.chart b).symm z ∈
        tsupport (U.weight.realField j₀) ∪ tsupport (U.weight.imagField j₀)) ∧
      ∀ u v z,
        foldedIntegerSource (L.forcing U U U 0 b u v z)
          (Finsupp.single (Sum.inl j₀.val) (2 : ℤ)) =
          stage0DiagonalFoldedValue L U b u v z j₀ := by
  intro selected one
  have hclass := stage0_single_letter_classification L U cover zero b _ O m selected one
  obtain ⟨l, hl, horient, z, hz, u₀, v₀, hne⟩ := hclass.1
  obtain ⟨j₀, _, rfl⟩ := Finset.mem_image.mp hl
  rw [named j₀] at horient hne
  have hdiag := fun u v z ↦ stage0_double_harmonic_folded_diagonal L U
    (fun j : Fin U.weight.count ↦ (Sum.inl j.val : ℕ ⊕ ℕ))
    (fun i₁ i₂ h ↦ Fin.ext (Sum.inl.inj h)) hlab b u v z j₀
  have hsupp : (L.chart b).symm z ∈
      tsupport (U.weight.realField j₀) ∪ tsupport (U.weight.imagField j₀) := by
    by_contra hout
    exact hne ((hdiag u₀ v₀ z).2 hout).1
  have huniq : ∀ j₁ : Fin U.weight.count,
      (m = Finsupp.single (Sum.inl j₁.val) (2 : ℤ) ∨
        m = -Finsupp.single (Sum.inl j₁.val) (2 : ℤ)) → j₁ = j₀ :=
    fun _ hj₁ ↦ double_harmonic_index_unique horient hj₁
  exact ⟨⟨j₀, horient, huniq⟩, j₀, horient, ⟨z, hz, hsupp⟩, fun u v z ↦ (hdiag u v z).1⟩

omit [T2Space M] [CompactSpace M] in
/-- The mode count of `PhysicalBand.total family s` is definitionally
`Fintype.card (PhysicalBand.Label family)`. -/
theorem physicalBand_total_count {I : Type*} [Fintype I]
    (family : I → PhysicalBand n M) (s : I → ℝ) :
    (PhysicalBand.total family s).weight.count = Fintype.card (PhysicalBand.Label family) := rfl

/-- Specialization of `stage0_single_letter_unique_mode_of_primary` to
`U = PhysicalBand.total family s`: every active single-letter word at stage `0` arises from a
**unique** primary mode `j₀` (pure second harmonic `± Finsupp.single (.inl j₀.val) 2`, never first
harmonic), has diagonal-only folded source `stage0DiagonalFoldedValue` (zero cross-mode
interference), and witnesses a point `z ∈ O` inside
`tsupport (U.weight.realField j₀) ∪ tsupport (U.weight.imagField j₀)`. -/
theorem physicalBand_stage0_single_letter_unique_mode {I : Type*} [Fintype I]
    (L : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M)
    (family : I → PhysicalBand n M) (s : I → ℝ)
    (cover : MixedPrimaryCover L (PhysicalBand.total family s))
    (named : ∀ j, cover.primary j = Sum.inl j.val)
    (b : «ι») (room O : Set (CriticalEmbedding.E n)) (m : (ℕ ⊕ ℕ) →₀ ℤ) :
    m ∈ selectedReturnWordSet
      (fourierCellPrimaryPalette L (PhysicalBand.total family s) cover b room)
      2 O (L.forcing (PhysicalBand.total family s) (PhysicalBand.total family s)
        (PhysicalBand.total family s) 0 b) →
    m.support.card ≤ 1 →
    (∃! j₀ : Fin (PhysicalBand.total family s).weight.count,
      m = Finsupp.single (Sum.inl j₀.val) (2 : ℤ) ∨
      m = -Finsupp.single (Sum.inl j₀.val) (2 : ℤ)) ∧
    ∃ j₀ : Fin (PhysicalBand.total family s).weight.count,
      (m = Finsupp.single (Sum.inl j₀.val) (2 : ℤ) ∨
        m = -Finsupp.single (Sum.inl j₀.val) (2 : ℤ)) ∧
      (∃ z ∈ O, (L.chart b).symm z ∈
        tsupport ((PhysicalBand.total family s).weight.realField j₀) ∪
          tsupport ((PhysicalBand.total family s).weight.imagField j₀)) ∧
      ∀ u v z,
        foldedIntegerSource
          (L.forcing (PhysicalBand.total family s) (PhysicalBand.total family s)
            (PhysicalBand.total family s) 0 b u v z)
          (Finsupp.single (Sum.inl j₀.val) (2 : ℤ)) =
          stage0DiagonalFoldedValue L (PhysicalBand.total family s) b u v z j₀ :=
  stage0_single_letter_unique_mode_of_primary L (PhysicalBand.total family s)
    (physicalBand_total_mean_zero family s) (fun _ ↦ rfl) cover named b room O m

/-- Clean `(one)` bill interface at stage `0` (`i = 1 : Fin 4`):
discharges `quarticModeBill L 1 m harm (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1)`
from per-active-cell bounds via `quarticModeBill_of_active_prices` and
`RegisteredGridSpectrum.quadratic_single_count`. -/
theorem stage0_harmonic_mode_bill_of_active_cells
    (L : MixedPhysicalSite κ «ι» n M) (U : MixedPhysicalWeight κ n M)
    (G : RegisteredGridSpectrum L U U U 0 Cut)
    (cover : MixedPrimaryCover L U) (zero : U.weight.mean = 0)
    (m : ℕ) (harm : QuarticComponentData n «ι» G.count)
    (active : ∀ b z, z ∈ L.obs b →
      ∃ (cells : Finset Cut) (V E₀ : ℝ),
        (∀ a : Fin G.count, (mixedGridLabel G.labels a).support.card ≤ 1 →
          mixedGridCell G.labels a ∉ cells →
          harm.packetValue b z a = 0 ∧ ∀ k ≤ m, harm.packetError b z k a = 0) ∧
        (∀ a : Fin G.count, (mixedGridLabel G.labels a).support.card ≤ 1 →
          mixedGridCell G.labels a ∈ cells →
          L.amplitude * harm.packetValue b z a ≤ V ∧
          ∀ k ≤ m, L.amplitude * harm.packetError b z k a ≤ E₀) ∧
        0 ≤ V ∧ 0 ≤ E₀ ∧
        ((∑ c ∈ cells, 2 * (G.palette c).card : ℕ) : ℝ) * V ≤
          L.amplitude ^ ((1 : ℝ) - 1 / 40) * L.δ ^ (-(3 : ℝ) / 2) ∧
        ((∑ c ∈ cells, 2 * (G.palette c).card : ℕ) : ℝ) * E₀ ≤ L.amplitude ^ (2 + 1 / 8 : ℝ)) :
    quarticModeBill L 1 m harm (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1) := by
  apply quarticModeBill_of_active_prices L 1 m harm
    (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1)
  intro b z hz
  obtain ⟨cells, V, E₀, hoff, hcap, hV, hE, hmove, herr⟩ := active b z hz
  let A : Finset (Fin G.count) :=
    Finset.univ.filter (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1 ∧
      mixedGridCell G.labels a ∈ cells)
  have hsub : ∀ a ∈ A, (mixedGridLabel G.labels a).support.card ≤ 1 :=
    fun a ha ↦ (Finset.mem_filter.mp ha).2.1
  have hused : ∀ a ∈ A, mixedGridCell G.labels a ∈ cells :=
    fun a ha ↦ (Finset.mem_filter.mp ha).2.2
  have hcard : A.card ≤ ∑ c ∈ cells, 2 * (G.palette c).card :=
    G.quadratic_single_count cover zero A cells hsub hused
  have hsq : (Real.sqrt L.amplitude) ^ ((1 : Fin 4).val + 1) = L.amplitude := by
    rw [show (1 : Fin 4).val + 1 = 2 by decide, Real.sq_sqrt L.positive.le]
  have hexp1 : (((1 : Fin 4).val : ℝ) + 1) / 2 - 1 / 40 = (1 : ℝ) - 1 / 40 := by
    rw [show (1 : Fin 4).val = 1 by decide]
    norm_num
  have hexp2 : -3 * ((1 : Fin 4).val : ℝ) / 2 = -(3 : ℝ) / 2 := by
    rw [show (1 : Fin 4).val = 1 by decide]
    norm_num
  refine ⟨A, ∑ c ∈ cells, 2 * (G.palette c).card, V, E₀, hsub, hcard, ?_, ?_, hV, hE, ?_, herr⟩
  · intro a ha hnotA
    have hnotcell : mixedGridCell G.labels a ∉ cells := fun hc ↦
      hnotA (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha, hc⟩)
    exact hoff a ha hnotcell
  · intro a ha
    rw [hsq]
    exact hcap a (hsub a ha) (hused a ha)
  · rw [hexp1, hexp2]
    exact hmove

/-- Specialization of `stage0_harmonic_mode_bill_of_active_cells` to `PhysicalBand.total family s`,
automatically discharging `U.weight.mean = 0`. -/
theorem physicalBand_stage0_harmonic_bill {I : Type*} [Fintype I]
    (L : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M)
    (family : I → PhysicalBand n M) (s : I → ℝ)
    (G : RegisteredGridSpectrum L (PhysicalBand.total family s)
      (PhysicalBand.total family s) (PhysicalBand.total family s) 0 Cut)
    (cover : MixedPrimaryCover L (PhysicalBand.total family s))
    (m : ℕ) (harm : QuarticComponentData n «ι» G.count)
    (active : ∀ b z, z ∈ L.obs b →
      ∃ (cells : Finset Cut) (V E₀ : ℝ),
        (∀ a : Fin G.count, (mixedGridLabel G.labels a).support.card ≤ 1 →
          mixedGridCell G.labels a ∉ cells →
          harm.packetValue b z a = 0 ∧ ∀ k ≤ m, harm.packetError b z k a = 0) ∧
        (∀ a : Fin G.count, (mixedGridLabel G.labels a).support.card ≤ 1 →
          mixedGridCell G.labels a ∈ cells →
          L.amplitude * harm.packetValue b z a ≤ V ∧
          ∀ k ≤ m, L.amplitude * harm.packetError b z k a ≤ E₀) ∧
        0 ≤ V ∧ 0 ≤ E₀ ∧
        ((∑ c ∈ cells, 2 * (G.palette c).card : ℕ) : ℝ) * V ≤
          L.amplitude ^ ((1 : ℝ) - 1 / 40) * L.δ ^ (-(3 : ℝ) / 2) ∧
        ((∑ c ∈ cells, 2 * (G.palette c).card : ℕ) : ℝ) * E₀ ≤ L.amplitude ^ (2 + 1 / 8 : ℝ)) :
    quarticModeBill L 1 m harm (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1) :=
  stage0_harmonic_mode_bill_of_active_cells L (PhysicalBand.total family s) G cover
    (physicalBand_total_mean_zero family s) m harm active

end PartC

end CriticalEmbedding.Feedback.NeonHarmonicReceiptsBridge
