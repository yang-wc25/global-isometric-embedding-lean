import CriticalEmbedding.Feedback.NeonArbitraryMassInverse
import CriticalEmbedding.Feedback.NeonFourthDisplacedSolves
import CriticalEmbedding.Convergence.PhysicalFoldedCellSeeds
import CriticalEmbedding.Convergence.PhysicalMixedFourierRemainder

/-!
# High-degree carrier-preserving quadratic stages and arbitrary-mass integer inverse

This module closes the Route B mathematical gap identified in `NeonFourthDisplacedSolves`:
carrier-preserving displaced weights `U + y • B` (carrier degree `d₀ = 2`) and
`U + x • C + y • B` (carrier degree `d₀ = 3`) preserve slow-width velocity windows at
arbitrary width `ell = √w` with zero `(ell / δ)^N` blowup, and their active labels are
supported in `integerPrimaryWords P d₀` on the *same* primary palette `P` and count rate
as `U` — without needing a `MixedPrimaryCover` on the displaced weight!

## Summary of proved results

1. **Arbitrary-mass integer word inverse (`exists_combinedIntegerWord_of_geometry_at_mass`,
   `exists_mixedWord_supplier_at_mass`)**:
   By collapsing any finite integer word `m : κ →₀ ℤ` with `∑ l ∈ m.support, |(m l : ℝ)| ≤ M`
   into the single-letter phase `ψ y := ∑ l ∈ m.support, (m l * (w / λ l)) * φ l y` at
   wavelength `w` (`m' = Finsupp.single () 1`, mass `1 ≤ 4`), the canonical upstream integer
   solver `exists_combinedIntegerWord_of_geometry` at rescaled phase bounds `(M * P₀, M * P₁)`
   produces the *exact* same `PlacedIntegerMode` (`carrier`, `positions`, `transport`, `mode`)
   for *any* mass bound `M ≥ 0` — eliminating the `mass ≤ 4` obstruction for both `d₀ = 2`
   (`M = 4`, natively compatible with `MixedIntegerWord.Raw`) and `d₀ = 3` (`M = 6`).

2. **Generalized local carrier ancestry (`CarrierAncestryAt`, `LocalCarrierAncestry`)**:
   - `localCarrierAncestry_displacedPair`: for `displacedPair U B y` (`U + y • B`),
     degree `d₀ = 2`, quadratic self-Gram `g(V)` has active words in `integerPrimaryWords P 4`
     (`l¹`-mass `≤ 4`, directly compatible with canonical `MixedIntegerWord.Raw` and `mixedUnitFees`!).
   - `localCarrierAncestry_displacedModes_deg2`: same `d₀ = 2, mass ≤ 4` for `displacedModes U B C 0 y`.
   - `localCarrierAncestry_displacedModes`: for full `displacedModes U B C x y`,
     degree `d₀ = 3`, quadratic self-Gram `g(V)` has active words in `integerPrimaryWords P 6`
     (`l¹`-mass `≤ 6`), inheriting `U`'s exact `countRate` and `loss`.

3. **High-degree Fourier cells, slow-width `ForcingJet` bridge, and quadratic stage assembly**:
   - `CarrierFourierCells`: generalizes `MixedFourierCells` at `i = 0` from degree `1` (`k = 2`)
     to arbitrary carrier degree `d₀` (`k = 2 * d₀`), proving exact signed principal cancellation
     (`CarrierFourierCells.principal_remainder`) and `FourierMeanErrorBounds`.
   - `mixedCellPointTables_of_observedVelocityWindow` &
     `prepaidMaterialCell_rawAtMass_of_observedVelocityWindow`: wires slow-width
     `observedVelocityWindow` at arbitrary width `ell = √w` and order `N` directly into
     `MixedCellPointTables` and `RawAtMass` (and canonical `Raw` when `M = 4`).
   - `CarrierQuadraticStageInput` (arbitrary `d₀`, mass `2 * d₀`) and `Deg2QuadraticStageInput`
     (`d₀ = 2`, canonical `R.words` & `mixedUnitFees`) assemble `PaidQuarticStage`,
     `TightComponentSolve`, and `QuarticComponentSolve 1` directly without `MixedPrimaryCover L V`.
   - `quadratic_solve_of_displacedPair_stage` (Bridge A, `d₀ = 2`, `mass ≤ 4`) and
     `physical_packet_of_carrier_displaced_stages` (Bridge B, `d₀ = 3`, `mass ≤ 6`, wired
     directly into `NeonFourthDisplaced.physical_packet_of_uniform_carrier_displaced_solver`
     to conclude `PhysicalQuarticPacketSolve`).
-/

noncomputable section

open Set Filter Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal

namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing CriticalEmbedding.Phase1
open NeonFourthDisplaced

namespace NeonHighDegreeCarrier

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev nhdcDualSeminorm (n : ℕ) : SeminormedAddCommGroup (E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := E n) (F := ℝ)

attribute [local instance 2300] nhdcDualSeminorm

private abbrev nhdcFormSeminorm (n : ℕ) : SeminormedAddCommGroup (E n →L[ℝ] E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := E n) (F := E n →L[ℝ] ℝ)

attribute [local instance 2300] nhdcFormSeminorm

/-! ### Section 2: Generalized local carrier ancestry and degree-2 / degree-3 displaced weights -/

section CarrierAncestry

variable {κ «ι» M : Type*} {n : ℕ} [DecidableEq κ]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, E n)
local notation "IY" => 𝓘(ℝ, E (criticalDim n))
local notation "Row" => κ →₀ ℤ
local notation "Site" => MixedPhysicalSite κ «ι» n M
local notation "Weight" => MixedPhysicalWeight κ n M

/-- Monotonicity of `integerPrimaryWords P k` in the word length `k` via zero-padding. -/
theorem integerPrimaryWords_mono_degree {P : Finset κ} {r s : ℕ} (hrs : r ≤ s) :
    integerPrimaryWords P r ⊆ integerPrimaryWords P s := by
  intro x hx
  have hsum : x + 0 ∈ integerPrimaryWords P (r + (s - r)) :=
    integerPrimaryWords_add hx (integerPrimaryWords_zero_mem P (s - r))
  rw [add_zero, Nat.add_sub_cancel' hrs] at hsum
  exact hsum

/-- Local carrier ancestry of a `MixedPhysicalWeight` on an open chart patch `O` with
primary palette `P` and carrier degree `d₀`. Every active mode label on `O` belongs to
`integerPrimaryWords P d₀`. -/
def CarrierAncestryAt (L : Site) (W : Weight) (d₀ : ℕ) (b : «ι») (O : Set X) (P : Finset κ) : Prop :=
  ∀ y ∈ O, ∀ a : Fin W.weight.count,
    (L.chart b).symm y ∈ tsupport (W.weight.realField a) ∪ tsupport (W.weight.imagField a) →
    W.label a ∈ integerPrimaryWords P d₀

/-- Global site-level carrier ancestry replacing `MixedPrimaryCover` for arbitrary degree `d₀`:
at every observation `z ∈ L.obs b`, there exist an open chart patch `O ∋ z` inside `(L.chart b).target`
and a primary palette `P` of cardinality `≤ countRate * h^(-loss)` carrying all active labels of `W`
within `integerPrimaryWords P d₀`. -/
def LocalCarrierAncestry (L : Site) (W : Weight) (d₀ : ℕ) (countRate loss : ℝ≥0) : Prop :=
  ∀ b z, z ∈ L.obs b →
    ∃ (O : Set X) (P : Finset κ),
      IsOpen O ∧ z ∈ O ∧ O ⊆ (L.chart b).target ∧
      (P.card : ℝ) ≤ (countRate : ℝ) * L.amplitude ^ (-(loss : ℝ)) ∧
      CarrierAncestryAt L W d₀ b O P

theorem CarrierAncestryAt.mono_degree {L : Site} {W : Weight} {r s : ℕ} {b : «ι»}
    {O : Set X} {P : Finset κ} (hrs : r ≤ s) (h : CarrierAncestryAt L W r b O P) :
    CarrierAncestryAt L W s b O P :=
  fun y hy a act ↦ integerPrimaryWords_mono_degree hrs (h y hy a act)

theorem CarrierAncestryAt.velocityWords {L : Site} {W : Weight} {d₀ : ℕ} {b : «ι»}
    {O : Set X} {P : Finset κ} (h : CarrierAncestryAt L W d₀ b O P) :
    ∀ y ∈ O, ∀ u : X,
      IntegerVelocityWordsAt (W.carriers (L.phase b) (L.wavelength b)) P d₀ (L.chart b) y u :=
  fun y hy u ↦ grid_velocities L W P d₀ b y (h y hy) u

/-- Any weight with `CarrierAncestryAt L V d₀ b O P` has its quadratic self-Gram forcing
`L.forcing V V V 0 b` supported on `integerPrimaryWords P (2 * d₀)` (l¹-mass `≤ 2 * d₀`). -/
theorem CarrierAncestryAt.quadForcing_tableOn {L : Site} {V : Weight} {d₀ : ℕ} {b : «ι»}
    {O : Set X} {P : Finset κ} (h : CarrierAncestryAt L V d₀ b O P) :
    ∀ y ∈ O, ∀ u v : X, IntegerTableOn P (2 * d₀) (L.forcing V V V 0 b u v y) := by
  intro y hy u v
  have hvel := h.velocityWords y hy
  have htab := (physicalGram_integerTableOn
    (V.carriers (L.phase b) (L.wavelength b)) (V.carriers (L.phase b) (L.wavelength b))
    P d₀ d₀ (L.chart b) y u v (hvel u) (hvel v)).neg
  change IntegerTableOn P (2 * d₀) (-physicalGramCoefficients _ _ _ _ _ _)
  rw [two_mul]
  exact htab

/-- Extract local primary patch `O` and palette `P` from a `MixedPrimaryCover L U`. -/
private theorem primaryCover_patch_ancestry (L : Site) (U : Weight) (cover : MixedPrimaryCover L U)
    (b : «ι») (z : X) (hz : z ∈ L.obs b) :
    ∃ (O : Set X) (P : Finset κ),
      IsOpen O ∧ z ∈ O ∧ O ⊆ (L.chart b).target ∧
      (P.card : ℝ) ≤ (cover.countRate : ℝ) * L.amplitude ^ (-(cover.loss : ℝ)) ∧
      CarrierAncestryAt L U 1 b O P := by
  classical
  have ht : z ∈ (L.chart b).target :=
    nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff b) _ _ hz
  obtain ⟨U₀, openU, center, hnear⟩ :=
    exists_primary_patch_at_observation L.chart cover.source cover.body cover.closed b z ht
  let O := U₀ ∩ (L.chart b).target
  let P := integerObservedPrimaries L.chart cover.source cover.body cover.primary b z
  have hcount : (P.card : ℝ) ≤ (cover.countRate : ℝ) * L.amplitude ^ (-(cover.loss : ℝ)) :=
    (show (P.card : ℝ) ≤ ((activeIntegerPacketModes L.chart cover.source cover.body b z).card : ℝ) by
      exact_mod_cast integerObservedPrimaries_card L.chart cover.source cover.body cover.primary b z).trans
      (cover.count b z hz)
  refine ⟨O, P, openU.inter (L.chart b).open_target, ⟨center, ht⟩, Set.inter_subset_right, hcount, ?_⟩
  intro y hy a active
  have hbody : (L.chart b).symm y ∈ (L.chart (cover.source a)).symm '' cover.body a :=
    active.elim (fun h ↦ cover.realBody a h) (fun h ↦ cover.imagBody a h)
  have hact : a ∈ activeIntegerPacketModes L.chart cover.source cover.body b y :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbody⟩
  exact integerPrimaryWords_of_letter ((mem_integerPrimaryLetters P _).2
    (Or.inr ⟨cover.primary a, Finset.mem_image.mpr ⟨a, hnear y hy.1 hact, rfl⟩, cover.label a⟩))

/-- A `MixedPrimaryCover L U` supplies degree-1 `LocalCarrierAncestry` at the same rate and loss. -/
theorem LocalCarrierAncestry.of_primaryCover (L : Site) (U : Weight) (cover : MixedPrimaryCover L U) :
    LocalCarrierAncestry L U 1 cover.countRate cover.loss :=
  fun b z hz ↦ primaryCover_patch_ancestry L U cover b z hz

/-- Degree-2 carrier-preserving displaced weight `U + y • B` concatenating only the modes
of `U` and `y • B` (no third weight `C` needed). Every pairwise interaction in `g(U + y • B)`
has letter-mass `≤ 2 + 2 = 4`, directly fitting canonical `MixedIntegerWord.Raw.mass ≤ 4`. -/
def displacedPair (U B : Weight) (y : ℝ) : Weight :=
  let J := Fin U.weight.count ⊕ Fin B.weight.count
  let pick := (Fintype.equivFin J).symm
  { weight := {
      count := Fintype.card J
      mean := U.weight.mean + y • B.weight.mean
      meanSmooth := U.weight.meanSmooth.add (contMDiff_const_rescale _ B.weight.meanSmooth y)
      realField := fun j ↦ match pick j with
        | .inl a => U.weight.realField a
        | .inr b => y • B.weight.realField b
      imagField := fun j ↦ match pick j with
        | .inl a => U.weight.imagField a
        | .inr b => y • B.weight.imagField b
      wavelength := fun j ↦ match pick j with
        | .inl a => U.weight.wavelength a
        | .inr b => B.weight.wavelength b
      realSmooth := by
        intro j
        cases pick j with
        | inl a => exact U.weight.realSmooth a
        | inr b => exact contMDiff_const_rescale _ (B.weight.realSmooth b) y }
    label := fun j ↦ match pick j with
      | .inl a => U.label a
      | .inr b => B.label b }

omit [DecidableEq κ] in
theorem displacedPair_field (U B : Weight) (y : ℝ) :
    (displacedPair U B y).weight.field = U.weight.field + y • B.weight.field := by
  let J := Fin U.weight.count ⊕ Fin B.weight.count
  let e : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  have hsum : ∑ j : Fin (displacedPair U B y).weight.count,
      (displacedPair U B y).weight.realField j =
      (∑ a, U.weight.realField a) + y • (∑ b, B.weight.realField b) := by
    let g : J → M → Y := fun s ↦ match s with
      | .inl a => U.weight.realField a
      | .inr b => y • B.weight.realField b
    change ∑ j : Fin (Fintype.card J), g (e.symm j) = _
    rw [Equiv.sum_comp e.symm g, Fintype.sum_sum_type]
    simp only [g, ← Finset.smul_sum]
  unfold QuarticWeight.field
  rw [hsum]
  change (U.weight.mean + y • B.weight.mean) +
    ((∑ a, U.weight.realField a) + y • (∑ b, B.weight.realField b)) =
    (U.weight.mean + ∑ a, U.weight.realField a) + y • (B.weight.mean + ∑ b, B.weight.realField b)
  simp only [smul_add]
  abel

/-- Combined degree-0 forcing seed rate for `displacedPair U B y` whenever `|y| ≤ 2 * δ^(3/2)`. -/
def displacedPairSeedRate (r₀ r₁ : ForcingSeedRate) : ForcingSeedRate :=
  ⟨r₀.coefficient + 2 * r₁.coefficient, max r₀.loss r₁.loss⟩

omit [ChartedSpace X M] [IsManifold 𝓘(ℝ, X) ∞ M] in
private theorem tsupport_const_smul_subset {f : M → Y} (c : ℝ) :
    tsupport (c • f) ⊆ tsupport f :=
  tsupport_smul_subset_right (fun _ : M ↦ c) f

/-- Carrier ancestry transfer for `displacedPair U B y`: degree `2` on the same patch `O` and palette `P`. -/
theorem carrierAncestry_displacedPair {L : Site} {U B : Weight} {b : «ι»} {O : Set X} {P : Finset κ}
    (y : ℝ) (hU : CarrierAncestryAt L U 1 b O P) (hB : CarrierAncestryAt L B 2 b O P) :
    CarrierAncestryAt L (displacedPair U B y) 2 b O P := by
  let J := Fin U.weight.count ⊕ Fin B.weight.count
  let eqJ : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  intro z hz j active
  have step : ∀ s : J, eqJ.symm j = s → (displacedPair U B y).label j ∈ integerPrimaryWords P 2 := by
    intro s hs
    have hs' : (Fintype.equivFin (Fin U.weight.count ⊕ Fin B.weight.count)).symm j = s := hs
    cases s with
    | inl a =>
      have hlab : (displacedPair U B y).label j = U.label a := by
        dsimp only [displacedPair]; rw [hs']
      have hact : (L.chart b).symm z ∈ tsupport (U.weight.realField a) ∪ tsupport (U.weight.imagField a) := by
        dsimp only [displacedPair] at active; rw [hs'] at active; exact active
      rw [hlab]
      exact integerPrimaryWords_mono_degree (by omega) (hU z hz a hact)
    | inr d =>
      have hlab : (displacedPair U B y).label j = B.label d := by
        dsimp only [displacedPair]; rw [hs']
      have hact : (L.chart b).symm z ∈ tsupport (B.weight.realField d) ∪ tsupport (B.weight.imagField d) := by
        dsimp only [displacedPair] at active; rw [hs'] at active
        rcases active with hr | hi
        · exact Or.inl (tsupport_const_smul_subset y hr)
        · exact Or.inr (tsupport_const_smul_subset y hi)
      rw [hlab]
      exact hB z hz d hact
  exact step (eqJ.symm j) rfl

/-- Global degree-2 carrier ancestry for `displacedPair U B y` from ONLY `MixedPrimaryCover L U`
and `L.uses B (L.forcing U U U 0)` — preserving `U`'s exact `countRate` and `loss`. -/
theorem localCarrierAncestry_displacedPair (L : Site) (U B : Weight) (y : ℝ)
    (cover : MixedPrimaryCover L U) (priorB : L.uses B (L.forcing U U U 0)) :
    LocalCarrierAncestry L (displacedPair U B y) 2 cover.countRate cover.loss := by
  intro b z hz
  obtain ⟨O, P, openO, zO, subO, hcard, hU⟩ := primaryCover_patch_ancestry L U cover b z hz
  have hB : CarrierAncestryAt L B 2 b O P := fun w hw a active ↦
    grid_returned_label L B U U U 0 P b O (priorB b O openO subO)
      hU.velocityWords (fun bad ↦ by omega) (fun bad ↦ by omega) w hw a active
  exact ⟨O, P, openO, zO, subO, hcard, carrierAncestry_displacedPair y hU hB⟩

/-- When `x = 0`, the `C` modes of `displacedModes U B C 0 y` vanish identically (`tsupport = ∅`),
so `displacedModes U B C 0 y` ALSO has degree-2 carrier ancestry (mass `≤ 4` in `g(V)`!)
requiring NO hypothesis on `C`. -/
theorem localCarrierAncestry_displacedModes_deg2 (L : Site) (U B C : Weight) (y : ℝ)
    (cover : MixedPrimaryCover L U) (priorB : L.uses B (L.forcing U U U 0)) :
    LocalCarrierAncestry L (displacedModes U B C 0 y) 2 cover.countRate cover.loss := by
  intro b z hz
  obtain ⟨O, P, openO, zO, subO, hcard, hU⟩ := primaryCover_patch_ancestry L U cover b z hz
  have hB : CarrierAncestryAt L B 2 b O P := fun w hw a active ↦
    grid_returned_label L B U U U 0 P b O (priorB b O openO subO)
      hU.velocityWords (fun bad ↦ by omega) (fun bad ↦ by omega) w hw a active
  refine ⟨O, P, openO, zO, subO, hcard, ?_⟩
  let J := Fin U.weight.count ⊕ (Fin C.weight.count ⊕ Fin B.weight.count)
  let eqJ : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  intro w hw j active
  have step : ∀ s : J, eqJ.symm j = s → (displacedModes U B C 0 y).label j ∈ integerPrimaryWords P 2 := by
    intro s hs
    have hs' : (Fintype.equivFin (Fin U.weight.count ⊕ (Fin C.weight.count ⊕ Fin B.weight.count))).symm j = s := hs
    rcases s with a | c | d
    · have hlab : (displacedModes U B C 0 y).label j = U.label a := by
        dsimp only [displacedModes]; rw [hs']
      have hact : (L.chart b).symm w ∈ tsupport (U.weight.realField a) ∪ tsupport (U.weight.imagField a) := by
        dsimp only [displacedModes] at active; rw [hs'] at active; exact active
      rw [hlab]
      exact integerPrimaryWords_mono_degree (by omega) (hU w hw a hact)
    · exfalso
      have hr : (displacedModes U B C 0 y).weight.realField j = 0 := by
        dsimp only [displacedModes]; rw [hs']; exact zero_smul ℝ _
      have hi : (displacedModes U B C 0 y).weight.imagField j = 0 := by
        dsimp only [displacedModes]; rw [hs']; exact zero_smul ℝ _
      rw [hr, hi, tsupport_zero, Set.union_self] at active
      exact Set.notMem_empty _ active
    · have hlab : (displacedModes U B C 0 y).label j = B.label d := by
        dsimp only [displacedModes]; rw [hs']
      have hact : (L.chart b).symm w ∈ tsupport (B.weight.realField d) ∪ tsupport (B.weight.imagField d) := by
        dsimp only [displacedModes] at active; rw [hs'] at active
        rcases active with hr | hi
        · exact Or.inl (tsupport_const_smul_subset y hr)
        · exact Or.inr (tsupport_const_smul_subset y hi)
      rw [hlab]
      exact hB w hw d hact
  exact step (eqJ.symm j) rfl

/-- Carrier ancestry transfer for full `displacedModes U B C x y`: degree `3` on the same
patch `O` and primary palette `P`. -/
theorem carrierAncestry_displacedModes {L : Site} {U B C : Weight} {b : «ι»} {O : Set X} {P : Finset κ}
    (x y : ℝ) (hU : CarrierAncestryAt L U 1 b O P) (hB : CarrierAncestryAt L B 2 b O P)
    (hC : CarrierAncestryAt L C 3 b O P) :
    CarrierAncestryAt L (displacedModes U B C x y) 3 b O P := by
  let J := Fin U.weight.count ⊕ (Fin C.weight.count ⊕ Fin B.weight.count)
  let eqJ : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  intro w hw j active
  have step : ∀ s : J, eqJ.symm j = s → (displacedModes U B C x y).label j ∈ integerPrimaryWords P 3 := by
    intro s hs
    have hs' : (Fintype.equivFin (Fin U.weight.count ⊕ (Fin C.weight.count ⊕ Fin B.weight.count))).symm j = s := hs
    rcases s with a | c | d
    · have hlab : (displacedModes U B C x y).label j = U.label a := by
        dsimp only [displacedModes]; rw [hs']
      have hact : (L.chart b).symm w ∈ tsupport (U.weight.realField a) ∪ tsupport (U.weight.imagField a) := by
        dsimp only [displacedModes] at active; rw [hs'] at active; exact active
      rw [hlab]
      exact integerPrimaryWords_mono_degree (by omega) (hU w hw a hact)
    · have hlab : (displacedModes U B C x y).label j = C.label c := by
        dsimp only [displacedModes]; rw [hs']
      have hact : (L.chart b).symm w ∈ tsupport (C.weight.realField c) ∪ tsupport (C.weight.imagField c) := by
        dsimp only [displacedModes] at active; rw [hs'] at active
        rcases active with hr | hi
        · exact Or.inl (tsupport_const_smul_subset x hr)
        · exact Or.inr (tsupport_const_smul_subset x hi)
      rw [hlab]
      exact hC w hw c hact
    · have hlab : (displacedModes U B C x y).label j = B.label d := by
        dsimp only [displacedModes]; rw [hs']
      have hact : (L.chart b).symm w ∈ tsupport (B.weight.realField d) ∪ tsupport (B.weight.imagField d) := by
        dsimp only [displacedModes] at active; rw [hs'] at active
        rcases active with hr | hi
        · exact Or.inl (tsupport_const_smul_subset y hr)
        · exact Or.inr (tsupport_const_smul_subset y hi)
      rw [hlab]
      exact integerPrimaryWords_mono_degree (by omega) (hB w hw d hact)
  exact step (eqJ.symm j) rfl

/-- Global degree-3 carrier ancestry for `displacedModes U B C x y` from ONLY `MixedPrimaryCover L U`,
`L.uses B (L.forcing U U U 0)`, and `L.uses C (L.forcing U B U 1)` — preserving `U`'s exact
`countRate` and `loss`. -/
theorem localCarrierAncestry_displacedModes (L : Site) (U B C : Weight) (x y : ℝ)
    (cover : MixedPrimaryCover L U)
    (priorB : L.uses B (L.forcing U U U 0)) (priorC : L.uses C (L.forcing U B U 1)) :
    LocalCarrierAncestry L (displacedModes U B C x y) 3 cover.countRate cover.loss := by
  intro b z hz
  obtain ⟨O, P, openO, zO, subO, hcard, hU⟩ := primaryCover_patch_ancestry L U cover b z hz
  have hB : CarrierAncestryAt L B 2 b O P := fun w hw a active ↦
    grid_returned_label L B U U U 0 P b O (priorB b O openO subO)
      hU.velocityWords (fun bad ↦ by omega) (fun bad ↦ by omega) w hw a active
  have hC : CarrierAncestryAt L C 3 b O P := fun w hw a active ↦
    grid_returned_label L C U B U 1 P b O (priorC b O openO subO)
      hU.velocityWords (fun _ ↦ hB.velocityWords) (fun bad ↦ by omega) w hw a active
  exact ⟨O, P, openO, zO, subO, hcard, carrierAncestry_displacedModes x y hU hB hC⟩

private theorem actualVelocity_const_smul_pair (f : M → Y) (c : ℝ) (p : M) :
    actualVelocity (I := IM) (c • f) p = c • actualVelocity (I := IM) f p := by
  by_cases hc : c = 0
  · subst hc
    have h0 : (0 : ℝ) • f = fun _ : M ↦ (0 : Y) := by funext x; simp
    apply ContinuousLinearMap.ext
    intro v
    rw [h0]
    unfold actualVelocity
    rw [mfderiv_const]
    simp only [ContinuousLinearMap.comp_zero, smul_apply, zero_smul]
    rfl
  · by_cases hd : MDifferentiableAt IM IY f p
    · unfold actualVelocity
      have hsmul : HasMFDerivAt IM IY (fun x ↦ c • f x) p (c • mfderiv IM IY f p) :=
        hd.hasMFDerivAt.const_smul c
      exact hsmul.mfderiv
    · have hnd : ¬ MDifferentiableAt IM IY (c • f) p := by
        intro hcf
        have hback : f = c⁻¹ • (c • f) := by
          funext x; simp [smul_smul, inv_mul_cancel₀ hc]
        rw [hback] at hd
        exact hd (hcf.const_smul c⁻¹)
      unfold actualVelocity
      rw [mfderiv_zero_of_not_mdifferentiableAt hd, mfderiv_zero_of_not_mdifferentiableAt hnd,
        ContinuousLinearMap.comp_zero, ContinuousLinearMap.comp_zero]
      apply ContinuousLinearMap.ext
      intro v
      rw [smul_apply]
      change (0 : Y) = c • (0 : Y)
      rw [smul_zero]

omit [DecidableEq κ] in
private theorem fullVel_pair_mean {U B : Weight} {y : ℝ}
    (φ : κ → X → ℝ) («λ₀» : κ → ℝ) (e : OpenPartialHomeomorph M X) (z : X) :
    let W := displacedPair U B y
    let TU := WeightCarrierTable.integer U.weight U.label φ «λ₀»
    let TB := WeightCarrierTable.integer B.weight B.label φ «λ₀»
    let TW := WeightCarrierTable.integer W.weight W.label φ «λ₀»
    (fullIntegerVelocityOperators TW e z none).1 =
      (fullIntegerVelocityOperators TU e z none).1 + y • (fullIntegerVelocityOperators TB e z none).1 ∧
    (fullIntegerVelocityOperators TW e z none).2 =
      (fullIntegerVelocityOperators TU e z none).2 + y • (fullIntegerVelocityOperators TB e z none).2 := by
  intro W TU TB TW
  have hm : actualVelocity (I := IM) (U.weight.mean + y • B.weight.mean) (e.symm z) =
      actualVelocity (I := IM) U.weight.mean (e.symm z) +
      y • actualVelocity (I := IM) B.weight.mean (e.symm z) := by
    unfold actualVelocity
    rw [ambientDerivative_add _ _ U.weight.meanSmooth (contMDiff_const_rescale _ B.weight.meanSmooth y),
      ambientDerivative_const_rescale _ B.weight.meanSmooth]
  have hzero : (actualVelocity (I := IM) (0 : M → Y) (e.symm z)).comp (inverseChartTangent e z) = 0 := by
    have h0 : (0 : M → Y) = fun _ : M ↦ (0 : Y) := rfl
    unfold actualVelocity
    rw [h0, mfderiv_const, ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp]
  constructor <;> apply ContinuousLinearMap.ext <;> intro u <;>
    simp only [fullIntegerVelocityOperators, weightPhaseSlot, weightRealSlot, weightImagSlot,
      inv_one, Complex.one_re, Complex.one_im, one_smul, zero_smul, smul_zero, neg_zero,
      sub_zero, add_zero, sub_apply, add_apply,
      smul_apply, ContinuousLinearMap.comp_apply, hzero, W, displacedPair, hm]

private theorem fullVel_pair_mode {W' : QuarticWeight n M} {TW' : WeightCarrierTable W'}
    {W : QuarticWeight n M} {TW : WeightCarrierTable W}
    (e : OpenPartialHomeomorph M X) (z : X) (a : Fin W.count) (a' : Fin W'.count) (c : ℝ)
    (hr : W.realField a = c • W'.realField a') (hi : W.imagField a = c • W'.imagField a')
    (hp : TW.phase a = TW'.phase a') :
    (fullIntegerVelocityOperators TW e z (some a)).1 =
      c • (fullIntegerVelocityOperators TW' e z (some a')).1 ∧
    (fullIntegerVelocityOperators TW e z (some a)).2 =
      c • (fullIntegerVelocityOperators TW' e z (some a')).2 := by
  have hre := actualVelocity_const_smul_pair (W'.realField a') c (e.symm z)
  have him := actualVelocity_const_smul_pair (W'.imagField a') c (e.symm z)
  constructor <;> apply ContinuousLinearMap.ext <;> intro u <;>
    simp only [fullIntegerVelocityOperators, weightPhaseSlot, weightRealSlot, weightImagSlot,
      hr, hi, hp, hre, him, sub_apply, smul_apply,
      ContinuousLinearMap.comp_apply, smul_sub, smul_comm c]

private theorem forcingJet_linearComb2 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {N : ℕ} {ell : {r : ℝ // 0 < r}} {U Z : Set X} (openU : IsOpen U) (hZU : Z ⊆ U)
    {f g : X → V} {K₁ K₂ : ℝ} (y : ℝ)
    (hf : ForcingJet N ell U Z f K₁) (hg : ForcingJet N ell U Z g K₂) :
    ForcingJet N ell U Z (fun x ↦ f x + y • g x) (K₁ + |y| * K₂) :=
  hf.add openU hZU (hg.scale openU hZU y)

omit [DecidableEq κ] in
/-- Slow-width `observedVelocityWindow` transfer for `displacedPair U B y` whenever
`|y| ≤ 2 * L.δ ^ (3 / 2 : ℝ)`. Works at *any* observation width `ell = √w` and *any*
derivative order `N`, with degree `0` and zero `(ell / δ)^N` blowup. -/
theorem displacedPair_observedVelocityWindow [Fintype «ι»] [DecidableEq «ι»]
    [CompactSpace M] [T2Space M]
    (L : Site) (U B : Weight) (b : «ι») (N : ℕ) (ell : {r : ℝ // 0 < r})
    (r₀ r₁ : ForcingSeedRate) (τ : ℝ) (hτ : 0 ≤ τ) (z : X)
    {y : ℝ} (hy_le : |y| ≤ 2 * L.δ ^ (3 / 2 : ℝ))
    (hU : L.observedVelocityWindow U b N ell r₀ τ 0 z)
    (hB : L.observedVelocityWindow B b N ell r₁ τ 1 z) :
    L.observedVelocityWindow (displacedPair U B y) b N ell
      (displacedPairSeedRate r₀ r₁) τ 0 z := by
  obtain ⟨OU, fU, opU, zU, subU, tabU, payU⟩ := hU
  obtain ⟨OB, fB, opB, zB, subB, tabB, payB⟩ := hB
  let O := OU ∩ OB
  have opO : IsOpen O := opU.inter opB
  have zO : z ∈ O := ⟨zU, zB⟩
  have subO : O ⊆ (L.chart b).target := Set.inter_subset_left.trans subU
  have singO : ({z} : Set X) ⊆ O := Set.singleton_subset_iff.mpr zO
  let W := displacedPair U B y
  let J := Fin U.weight.count ⊕ Fin B.weight.count
  let eqJ : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let feesW : Option (Fin W.weight.count) → ℝ
    | none => fU none + |y| * fB none
    | some j => match eqJ.symm j with
      | .inl a => fU (some a)
      | .inr d => |y| * fB (some d)
  have rest {U' : Set X} {g : X → (X →L[ℝ] Y)} {K : ℝ} (sub : O ⊆ U')
      (h : ForcingJet N ell U' {z} g K) : ForcingJet N ell O {z} g K :=
    ⟨h.smooth.mono sub, h.budget.1.mono sub, h.budget.2.1, h.budget.2.2⟩
  refine ⟨O, feesW, opO, zO, subO, ?_, ?_⟩
  · intro s
    cases s with
    | none =>
      have c1 := forcingJet_linearComb2 opO singO y
        (rest Set.inter_subset_left (tabU none).1) (rest Set.inter_subset_right (tabB none).1)
      have c2 := forcingJet_linearComb2 opO singO y
        (rest Set.inter_subset_left (tabU none).2) (rest Set.inter_subset_right (tabB none).2)
      exact ⟨ForcingJet.congr opO singO c1 (fun w _ ↦ (fullVel_pair_mean (L.phase b) (L.wavelength b) (L.chart b) w).1),
        ForcingJet.congr opO singO c2 (fun w _ ↦ (fullVel_pair_mean (L.phase b) (L.wavelength b) (L.chart b) w).2)⟩
    | some j =>
      have hj : ∀ s : J, eqJ.symm j = s →
          ForcingJet N ell O {z}
            (fun w ↦ (fullIntegerVelocityOperators
              (WeightCarrierTable.integer W.weight W.label (L.phase b) (L.wavelength b))
              (L.chart b) w (some j)).1) (feesW (some j)) ∧
          ForcingJet N ell O {z}
            (fun w ↦ (fullIntegerVelocityOperators
              (WeightCarrierTable.integer W.weight W.label (L.phase b) (L.wavelength b))
              (L.chart b) w (some j)).2) (feesW (some j)) := by
        intro s hs
        have hs' : (Fintype.equivFin (Fin U.weight.count ⊕ Fin B.weight.count)).symm j = s := hs
        cases s with
        | inl a =>
          have hf : feesW (some j) = fU (some a) := by simp [feesW, hs]
          rw [hf]
          have h1 := rest Set.inter_subset_left (tabU (some a)).1
          have h2 := rest Set.inter_subset_left (tabU (some a)).2
          have hmatch (w : X) := fullVel_pair_mode
            (TW' := WeightCarrierTable.integer U.weight U.label (L.phase b) (L.wavelength b))
            (TW := WeightCarrierTable.integer W.weight W.label (L.phase b) (L.wavelength b))
            (L.chart b) w j a 1
            (by dsimp only [W, displacedPair]; rw [hs', one_smul])
            (by dsimp only [W, displacedPair]; rw [hs', one_smul])
            (by dsimp only [W, displacedPair, WeightCarrierTable.integer]; rw [hs'])
          exact ⟨ForcingJet.congr opO singO h1 (fun w _ ↦ by simpa only [one_smul] using (hmatch w).1),
            ForcingJet.congr opO singO h2 (fun w _ ↦ by simpa only [one_smul] using (hmatch w).2)⟩
        | inr d =>
          have hf : feesW (some j) = |y| * fB (some d) := by simp [feesW, hs]
          rw [hf]
          have h1 := ForcingJet.scale opO singO y (rest Set.inter_subset_right (tabB (some d)).1)
          have h2 := ForcingJet.scale opO singO y (rest Set.inter_subset_right (tabB (some d)).2)
          have hmatch (w : X) := fullVel_pair_mode
            (TW' := WeightCarrierTable.integer B.weight B.label (L.phase b) (L.wavelength b))
            (TW := WeightCarrierTable.integer W.weight W.label (L.phase b) (L.wavelength b))
            (L.chart b) w j d y
            (by dsimp only [W, displacedPair]; rw [hs'])
            (by dsimp only [W, displacedPair]; rw [hs'])
            (by dsimp only [W, displacedPair, WeightCarrierTable.integer]; rw [hs'])
          exact ⟨ForcingJet.congr opO singO h1 (fun w _ ↦ (hmatch w).1),
            ForcingJet.congr opO singO h2 (fun w _ ↦ (hmatch w).2)⟩
      exact hj (eqJ.symm j) rfl
  · have hsum : (∑ s, feesW s) = (∑ s, fU s) + |y| * (∑ s, fB s) := by
      rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_option]
      have hmodes : (∑ j : Fin W.weight.count, feesW (some j)) =
          (∑ a, fU (some a)) + |y| * (∑ d, fB (some d)) := by
        let g : J → ℝ := fun s ↦ match s with
          | .inl a => fU (some a)
          | .inr d => |y| * fB (some d)
        change ∑ j : Fin (Fintype.card J), g (eqJ.symm j) = _
        rw [Equiv.sum_comp eqJ.symm g, Fintype.sum_sum_type]
        simp only [g, ← Finset.mul_sum]
      rw [hmodes]
      change (fU none + |y| * fB none) + _ = _
      ring
    have dp : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
    let lmax : ℝ≥0 := max r₀.loss r₁.loss
    have loss_mono (r : ForcingSeedRate) (hr : r.loss ≤ lmax) :
        L.amplitude ^ (-(r.loss : ℝ) * τ) ≤ L.amplitude ^ (-(lmax : ℝ) * τ) := by
      have le : (r.loss : ℝ) ≤ (lmax : ℝ) := hr
      exact Real.rpow_le_rpow_of_exponent_ge L.positive L.small
        (by nlinarith [mul_le_mul_of_nonneg_right le hτ])
    have bU : ∑ s, fU s ≤ (r₀.coefficient : ℝ) * L.amplitude ^ (-(lmax : ℝ) * τ) := by
      have raw := payU.bound
      simp only [ForcingSeedRate.value, Nat.cast_zero, mul_zero, zero_div, Real.rpow_zero, mul_one] at raw
      exact raw.trans (mul_le_mul_of_nonneg_left (loss_mono r₀ (le_max_left _ _)) r₀.coefficient.2)
    have bB : |y| * (∑ s, fB s) ≤ (2 * (r₁.coefficient : ℝ)) * L.amplitude ^ (-(lmax : ℝ) * τ) := by
      have raw := payB.bound
      have dcancel : (2 * L.δ ^ (3 / 2 : ℝ)) * L.δ ^ (-3 * ((1 : ℕ) : ℝ) / 2) = 2 := by
        rw [show -3 * ((1 : ℕ) : ℝ) / 2 = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg dp.le]
        have nz : L.δ ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos dp _).ne'
        field_simp
      calc
        |y| * (∑ s, fB s)
          ≤ (2 * L.δ ^ (3 / 2 : ℝ)) * r₁.value L.amplitude L.δ τ 1 :=
            mul_le_mul hy_le raw payB.nonneg (by positivity)
        _ = (r₁.coefficient : ℝ) * L.amplitude ^ (-(r₁.loss : ℝ) * τ) *
              ((2 * L.δ ^ (3 / 2 : ℝ)) * L.δ ^ (-3 * ((1 : ℕ) : ℝ) / 2)) := by
            unfold ForcingSeedRate.value; ring
        _ = (2 * (r₁.coefficient : ℝ)) * L.amplitude ^ (-(r₁.loss : ℝ) * τ) := by
            rw [dcancel]; ring
        _ ≤ (2 * (r₁.coefficient : ℝ)) * L.amplitude ^ (-(lmax : ℝ) * τ) :=
            mul_le_mul_of_nonneg_left (loss_mono r₁ (le_max_right _ _)) (by positivity)
    refine ⟨?_, ?_⟩
    · rw [hsum]
      exact add_nonneg payU.nonneg (mul_nonneg (abs_nonneg _) payB.nonneg)
    · rw [hsum]
      refine (add_le_add bU bB).trans_eq ?_
      simp only [ForcingSeedRate.value, displacedPairSeedRate, Nat.cast_zero, mul_zero, zero_div,
        Real.rpow_zero, mul_one, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat, lmax]
      ring

end CarrierAncestry

/-! ### Section 3: High-degree word ancestry, Fourier cells, and slow-width `ForcingJet` bridge -/

section HighDegreeCells

variable {κ «ι» J S F Cut M : Type*} {n q : ℕ} [DecidableEq κ]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, E n)
local notation "Row" => κ →₀ ℤ
local notation "Site" => MixedPhysicalSite κ «ι» n M
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "Word" => MixedIntegerWord κ «ι» S F n q

/-- Generalized `MixedIntegerWord.body_character` for the quadratic self-Gram forcing
`L.forcing V V V 0` of a carrier-degree-`d₀` weight `V`: any active word on `O` belongs to
`integerPrimaryWords P (2 * d₀)` (and therefore has support in `P` and `l¹`-mass `≤ 2 * d₀`). -/
theorem word_body_character_of_carrierDegree («D» : Word) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (L : Site) (V : Weight) (d₀ : ℕ) (b : «ι») (P : Finset κ) {O : Set X}
    (openO : IsOpen O) {z : X} (zO : z ∈ O) (zb : z ∈ (L.chart b).target)
    (inside : «D».domain ⊆ (L.chart «D».source).target)
    (bodyIn : «D».body ⊆ (L.chart «D».source).target)
    (charged : (L.chart b).symm z ∈ (L.chart «D».source).symm '' «D».body)
    (anc : CarrierAncestryAt L V d₀ b O P) (mask : X → ℝ)
    (read : «D».reads j (L.chart «D».source) (L.chart b) mask (L.forcing V V V 0 b)) :
    «D».label ∈ integerPrimaryWords P (2 * d₀) := by
  classical
  obtain ⟨y, hy, hd, ho, nz⟩ :=
    mixedWordBody_overlap (L.chart «D».source) (L.chart b) openO zb zO inside «D».forcing bodyIn charged
  have someSlot : ∃ a d, integerReturnPrincipal j «D».forcing a d y ≠ 0 := by
    by_contra! none
    have miss := integerReturnPrincipal_zero_at j «D».forcing y none
    exact nz.elim (fun bad ↦ bad miss.1) (fun bad ↦ bad miss.2)
  obtain ⟨a, d, nonzero⟩ := someSlot
  rw [read y hy hd a d] at nonzero
  by_contra out
  have other : -«D».label ∉ integerPrimaryWords P (2 * d₀) :=
    fun h ↦ out (by simpa only [neg_neg] using integerPrimaryWords_neg h)
  have vanish (u v : X) :
      foldedIntegerSource (L.forcing V V V 0 b u v ((L.chart b) ((L.chart «D».source).symm y))) «D».label = 0 := by
    have tab := anc.quadForcing_tableOn ((L.chart b) ((L.chart «D».source).symm y)) ho u v
    obtain ⟨c₁, s₁⟩ := tab «D».label out
    obtain ⟨c₂, s₂⟩ := tab (-«D».label) other
    by_contra hne
    have hnz := (foldedIntegerSource_ne_zero_iff _ _).1 hne
    simp [c₁, c₂, s₁, s₂] at hnz
  exact nonzero (by simp only [Function.comp_apply, vanish, add_zero, mul_zero, zero_div])

/-- Generalized `MixedFourierCells` at quadratic stage `i = 0` for an arbitrary carrier-degree `d₀`
weight `V`, using `selectedReturnWordSet (palette c) (2 * d₀) ...`. -/
structure CarrierFourierCells [Fintype Cut] (L : Site) (V : Weight) (d₀ : ℕ) where
  origin : Cut → «ι»
  palette : Cut → Finset κ
  window : Cut → Set X
  partition : SmoothPartitionOfUnity Cut IM M univ
  geometry : Cut → Row → Word
  ancestry : ∀ c, CarrierAncestryAt L V d₀ (origin c) (window c) (palette c)
  cover : ∀ c x, partition c x ≠ 0 → x ∈ (L.chart (origin c)).source ∧ L.chart (origin c) x ∈ window c
  guards : ∀ c m,
    m ∈ selectedReturnWordSet (palette c) (2 * d₀) (window c) (L.forcing V V V 0 (origin c)) →
    window c ⊆ (geometry c m).domain

/-- Build degree-2 `CarrierFourierCells` for `displacedPair U B y` from ONLY `MixedPrimaryCover L U`
and `L.uses B (L.forcing U U U 0)`. Every selected word automatically has `l¹`-mass `≤ 4`! -/
def CarrierFourierCells.of_displacedPair [Fintype Cut] (L : Site) (U B : Weight) (y : ℝ)
    (cover : MixedPrimaryCover L U) (priorB : L.uses B (L.forcing U U U 0))
    (origin : Cut → «ι») (window : Cut → Set X)
    (openWindow : ∀ c, IsOpen (window c)) (inTarget : ∀ c, window c ⊆ (L.chart (origin c)).target)
    («π» : SmoothPartitionOfUnity Cut IM M univ) (geometry : Cut → Row → Word)
    (hcov : ∀ c x, «π» c x ≠ 0 → x ∈ (L.chart (origin c)).source ∧ L.chart (origin c) x ∈ window c)
    (guard : ∀ c m,
      m ∈ selectedReturnWordSet (fourierCellPrimaryPalette L U cover (origin c) (window c)) 4
        (window c) (L.forcing (displacedPair U B y) (displacedPair U B y) (displacedPair U B y) 0 (origin c)) →
      window c ⊆ (geometry c m).domain) :
    CarrierFourierCells (Cut := Cut) (S := S) (F := F) (q := q) L (displacedPair U B y) 2 := by
  classical
  let palette := fun c ↦ fourierCellPrimaryPalette L U cover (origin c) (window c)
  have hU (c : Cut) : CarrierAncestryAt L U 1 (origin c) (window c) (palette c) := by
    intro w hw a active
    have hbody : (L.chart (origin c)).symm w ∈ (L.chart (cover.source a)).symm '' cover.body a :=
      active.elim (fun h ↦ cover.realBody a h) (fun h ↦ cover.imagBody a h)
    have mem : cover.primary a ∈ palette c :=
      Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hw, hbody⟩, rfl⟩
    exact integerPrimaryWords_of_letter ((mem_integerPrimaryLetters (palette c) _).2
      (Or.inr ⟨cover.primary a, mem, cover.label a⟩))
  have hB (c : Cut) : CarrierAncestryAt L B 2 (origin c) (window c) (palette c) := fun w hw a active ↦
    grid_returned_label L B U U U 0 (palette c) (origin c) (window c)
      (priorB (origin c) (window c) (openWindow c) (inTarget c))
      (hU c).velocityWords (fun bad ↦ by omega) (fun bad ↦ by omega) w hw a active
  exact ⟨origin, palette, window, «π», geometry,
    fun c ↦ carrierAncestry_displacedPair y (hU c) (hB c), hcov, guard⟩

/-- Build degree-3 `CarrierFourierCells` for `displacedModes U B C x y` from ONLY
`MixedPrimaryCover L U`, `L.uses B (L.forcing U U U 0)`, and `L.uses C (L.forcing U B U 1)`. -/
def CarrierFourierCells.of_displacedModes [Fintype Cut] (L : Site) (U B C : Weight) (x y : ℝ)
    (cover : MixedPrimaryCover L U)
    (priorB : L.uses B (L.forcing U U U 0)) (priorC : L.uses C (L.forcing U B U 1))
    (origin : Cut → «ι») (window : Cut → Set X)
    (openWindow : ∀ c, IsOpen (window c)) (inTarget : ∀ c, window c ⊆ (L.chart (origin c)).target)
    («π» : SmoothPartitionOfUnity Cut IM M univ) (geometry : Cut → Row → Word)
    (hcov : ∀ c x', «π» c x' ≠ 0 → x' ∈ (L.chart (origin c)).source ∧ L.chart (origin c) x' ∈ window c)
    (guard : ∀ c m,
      m ∈ selectedReturnWordSet (fourierCellPrimaryPalette L U cover (origin c) (window c)) 6
        (window c) (L.forcing (displacedModes U B C x y) (displacedModes U B C x y)
          (displacedModes U B C x y) 0 (origin c)) →
      window c ⊆ (geometry c m).domain) :
    CarrierFourierCells (Cut := Cut) (S := S) (F := F) (q := q) L (displacedModes U B C x y) 3 := by
  classical
  let palette := fun c ↦ fourierCellPrimaryPalette L U cover (origin c) (window c)
  have hU (c : Cut) : CarrierAncestryAt L U 1 (origin c) (window c) (palette c) := by
    intro w hw a active
    have hbody : (L.chart (origin c)).symm w ∈ (L.chart (cover.source a)).symm '' cover.body a :=
      active.elim (fun h ↦ cover.realBody a h) (fun h ↦ cover.imagBody a h)
    have mem : cover.primary a ∈ palette c :=
      Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hw, hbody⟩, rfl⟩
    exact integerPrimaryWords_of_letter ((mem_integerPrimaryLetters (palette c) _).2
      (Or.inr ⟨cover.primary a, mem, cover.label a⟩))
  have hB (c : Cut) : CarrierAncestryAt L B 2 (origin c) (window c) (palette c) := fun w hw a active ↦
    grid_returned_label L B U U U 0 (palette c) (origin c) (window c)
      (priorB (origin c) (window c) (openWindow c) (inTarget c))
      (hU c).velocityWords (fun bad ↦ by omega) (fun bad ↦ by omega) w hw a active
  have hC (c : Cut) : CarrierAncestryAt L C 3 (origin c) (window c) (palette c) := fun w hw a active ↦
    grid_returned_label L C U B U 1 (palette c) (origin c) (window c)
      (priorC (origin c) (window c) (openWindow c) (inTarget c))
      (hU c).velocityWords (fun _ ↦ (hB c).velocityWords) (fun bad ↦ by omega) w hw a active
  exact ⟨origin, palette, window, «π», geometry,
    fun c ↦ carrierAncestry_displacedModes x y (hU c) (hB c) (hC c), hcov, guard⟩

omit [DecidableEq κ] in
private theorem materialAngle_same_site (site : Site) (phase : κ → M → ℝ) (wave : κ → ℝ)
    (a b : «ι») (z : X) (hit : (site.chart a).symm z ∈ (site.chart b).source) :
    let L := site.withMaterialPhases phase wave
    materialIntegerAngle (L.phase a) (L.wavelength a) z =
      materialIntegerAngle (L.phase b) (L.wavelength b) (L.chart b ((L.chart a).symm z)) := by
  intro L
  apply AddMonoidHom.ext
  intro r
  change (∑ l ∈ r.support, (r l : ℝ) * phase l ((site.chart a).symm z) / wave l) =
    ∑ l ∈ r.support, (r l : ℝ) * phase l ((site.chart b).symm ((site.chart b) ((site.chart a).symm z))) / wave l
  rw [(site.chart b).left_inv hit]

omit [DecidableEq κ] in
private theorem materialIntegerPhase_value_site (m : Row) (φ : κ → X → ℝ) (wave : κ → ℝ) (z : X) :
    Complex.exp ((materialIntegerAngle φ wave z m : ℂ) * Complex.I) = materialIntegerPhase m φ wave z := by
  change _ = ∏ l ∈ m.support, Complex.exp (Complex.I * ((φ l z / wave l : ℝ) : ℂ)) ^ (m l)
  rw [congrFun (Correction.IntegerCarriers.integer_carrier_product_eq_exp m φ wave) z,
    mul_comm Complex.I]
  rfl

private theorem carrierGrid_physical_fourier_sum [Fintype Cut]
    (site : Site) (phase : κ → M → ℝ) (wave : κ → ℝ) (V : Weight) (k : ℕ)
    (origin : Cut → «ι») (P : Cut → Finset κ) (O : Cut → Set X)
    («π» : SmoothPartitionOfUnity Cut IM M univ) :
    let L := site.withMaterialPhases phase wave
    let f := fun c ↦ L.forcing V V V 0 (origin c)
    let S := fun c ↦ selectedReturnWordSet (P c) k (O c) (f c)
    (∀ c y, y ∈ O c → ∀ u v, IntegerTableOn (P c) k (f c u v y)) →
    (∀ c x, «π» c x ≠ 0 → x ∈ (L.chart (origin c)).source ∧ L.chart (origin c) x ∈ O c) →
    ∀ (b : «ι») (z u v : X), z ∈ (L.chart b).target →
    let x := (L.chart b).symm z
    let center := fun c ↦ L.chart (origin c) x
    let J := fun c ↦ fderiv ℝ ((L.chart (origin c) : M → X) ∘ ((L.chart b).symm : X → M)) z
    let table := L.forcing V V V 0 b u v z
    let θ := materialIntegerAngle (L.phase b) (L.wavelength b) z
    trigRealize θ table = table.1 0 +
      ∑ a : Fin (Fintype.card (MixedGridEntries S)),
        let c := mixedGridCell S a
        let m := mixedGridLabel S a
        «π» c x * (materialIntegerPhase m (L.phase (origin c)) (L.wavelength (origin c)) (center c) *
          foldedIntegerSource (f c (J c u) (J c v) (center c)) m).re := by
  classical
  intro L f S support hit b z u v hz x center J table θ
  let angles := fun c ↦ materialIntegerAngle (L.phase (origin c)) (L.wavelength (origin c)) (center c)
  let rows := fun c ↦ f c (J c u) (J c v) (center c)
  have total : ∑ c, «π» c x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using «π».sum_eq_one (Set.mem_univ x)
  have compare (c : Cut) (paid : «π» c x ≠ 0) : table = rows c ∧ θ = angles c := by
    have inside := (hit c x paid).1
    exact ⟨L.forcing_chart_transition V V V 0 b (origin c) z u v hz inside
      (V.materialAgreement_of_pullback site phase wave hz inside)
      (fun _ ↦ V.materialAgreement_of_pullback site phase wave hz inside)
      (fun _ ↦ V.materialAgreement_of_pullback site phase wave hz inside),
      materialAngle_same_site site phase wave b (origin c) z inside⟩
  have purchase := mixedGridIndex_fourier_sum P k O f support (fun c ↦ «π» c x) angles center
    (fun c ↦ J c u) (fun c ↦ J c v) (fun c paid ↦ (hit c x paid).2)
  have value : (∑ c, «π» c x * trigRealize (angles c) (rows c)) = trigRealize θ table := by
    calc
      _ = ∑ c, «π» c x * trigRealize θ table := Finset.sum_congr rfl (fun c _ ↦ by
        by_cases paid : «π» c x = 0
        · simp only [paid, zero_mul]
        · rw [(compare c paid).1, (compare c paid).2])
      _ = _ := by rw [← Finset.sum_mul, total, one_mul]
  have zero : (∑ c, «π» c x * (rows c).1 0) = table.1 0 := by
    calc
      _ = ∑ c, «π» c x * table.1 0 := Finset.sum_congr rfl (fun c _ ↦ by
        by_cases paid : «π» c x = 0
        · simp only [paid, zero_mul]
        · rw [(compare c paid).1])
      _ = _ := by rw [← Finset.sum_mul, total, one_mul]
  rw [← value, purchase, zero]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  simp only [angles, materialIntegerPhase_value_site, S]

private theorem carrierGrid_physical_principal_sum [Fintype Cut]
    (site : Site) (phase : κ → M → ℝ) (wave : κ → ℝ) (V : Weight) (k : ℕ)
    (origin : Cut → «ι») (P : Cut → Finset κ) (O : Cut → Set X)
    («π» : SmoothPartitionOfUnity Cut IM M univ) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (geometry : Cut → Row → Word) :
    let L := site.withMaterialPhases phase wave
    let f := fun c ↦ L.forcing V V V 0 (origin c)
    let S := fun c ↦ selectedReturnWordSet (P c) k (O c) (f c)
    (∀ c y, y ∈ O c → ∀ u v, IntegerTableOn (P c) k (f c u v y)) →
    (∀ c x, «π» c x ≠ 0 → x ∈ (L.chart (origin c)).source ∧ L.chart (origin c) x ∈ O c) →
    (∀ c m, m ∈ S c → O c ⊆ (geometry c m).domain) →
    ∀ (b : «ι») (z u v : X), z ∈ (L.chart b).target →
    let θ := materialIntegerAngle (L.phase b) (L.wavelength b) z
    let obs := fun u v ↦ L.forcing V V V 0 b u v z
    let W := fun a : Fin (Fintype.card (MixedGridEntries S)) ↦
      let c := mixedGridCell S a
      let raw := mixedGridWord L S origin geometry a
      raw.withFoldedSource j L V V V 0 (fun y ↦ «π» c ((L.chart (origin c)).symm y))
    (trigRealize θ (obs u v) + trigRealize θ (obs v u)) / 2 -
      (∑ a, (observedIntegerCarrier (L.chart (W a).source) (L.chart b) (W a).domain (W a).carrier z *
        observedIntegerPrincipal (L.chart (W a).source) (L.chart b) (W a).domain
          (integerReturnPrincipal j (W a).forcing) u v z).re) = ((obs u v).1 0 + (obs v u).1 0) / 2 := by
  classical
  intro L f S support hit guards b z u v hz θ obs W
  have sumUV := carrierGrid_physical_fourier_sum site phase wave V k origin P O «π» support hit b z u v hz
  have sumVU := carrierGrid_physical_fourier_sum site phase wave V k origin P O «π» support hit b z v u hz
  have slot (a : Fin (Fintype.card (MixedGridEntries S))) :
      (observedIntegerCarrier (L.chart (W a).source) (L.chart b) (W a).domain (W a).carrier z *
        observedIntegerPrincipal (L.chart (W a).source) (L.chart b) (W a).domain
          (integerReturnPrincipal j (W a).forcing) u v z).re =
        let c := mixedGridCell S a
        let m := mixedGridLabel S a
        let x := (L.chart b).symm z
        let center := L.chart (origin c) x
        let J := fderiv ℝ ((L.chart (origin c) : M → X) ∘ ((L.chart b).symm : X → M)) z
        let p := materialIntegerPhase m (L.phase (origin c)) (L.wavelength (origin c)) center
        («π» c x * (p * foldedIntegerSource (f c (J u) (J v) center) m).re +
          «π» c x * (p * foldedIntegerSource (f c (J v) (J u) center) m).re) / 2 := by
    have hcov : ∀ x, «π» (mixedGridCell S a) x ≠ 0 →
        x ∈ (L.chart (origin (mixedGridCell S a))).source ∧
        L.chart (origin (mixedGridCell S a)) x ∈ (mixedGridWord L S origin geometry a).domain := by
      intro x hx
      obtain ⟨hs, ho⟩ := hit (mixedGridCell S a) x hx
      exact ⟨hs, guards (mixedGridCell S a) (mixedGridLabel S a) (mixedGridIndex S a).2.property ho⟩
    exact mixedGrid_observed_principal L j V V V 0 «π» S origin geometry a hcov b z u v hz
  have hsum : (∑ a, (observedIntegerCarrier (L.chart (W a).source) (L.chart b) (W a).domain (W a).carrier z *
      observedIntegerPrincipal (L.chart (W a).source) (L.chart b) (W a).domain
        (integerReturnPrincipal j (W a).forcing) u v z).re) =
      ((∑ a : Fin (Fintype.card (MixedGridEntries S)),
          let c := mixedGridCell S a
          let m := mixedGridLabel S a
          let x := (L.chart b).symm z
          let center := L.chart (origin c) x
          let J := fderiv ℝ ((L.chart (origin c) : M → X) ∘ ((L.chart b).symm : X → M)) z
          «π» c x * (materialIntegerPhase m (L.phase (origin c)) (L.wavelength (origin c)) center *
            foldedIntegerSource (f c (J u) (J v) center) m).re) +
       (∑ a : Fin (Fintype.card (MixedGridEntries S)),
          let c := mixedGridCell S a
          let m := mixedGridLabel S a
          let x := (L.chart b).symm z
          let center := L.chart (origin c) x
          let J := fderiv ℝ ((L.chart (origin c) : M → X) ∘ ((L.chart b).symm : X → M)) z
          «π» c x * (materialIntegerPhase m (L.phase (origin c)) (L.wavelength (origin c)) center *
            foldedIntegerSource (f c (J v) (J u) center) m).re)) / 2 := by
    rw [Finset.sum_congr rfl (fun a _ ↦ slot a), ← Finset.sum_div, Finset.sum_add_distrib]
  rw [hsum]
  change (trigRealize θ (obs u v) + trigRealize θ (obs v u)) / 2 - _ = _
  linarith only [sumUV, sumVU]

namespace CarrierFourierCells

variable [Fintype Cut] (site : MixedPhysicalSite κ «ι» n M) (phase : κ → M → ℝ) (wave : κ → ℝ)
  (V : MixedPhysicalWeight κ n M) (d₀ : ℕ)
local notation "Lₚ" => site.withMaterialPhases phase wave
variable (G : CarrierFourierCells (M := M) (n := n) (Cut := Cut) (S := S) (F := F) (q := q)
  (site.withMaterialPhases phase wave) V d₀)

def labels (c : Cut) : Finset Row :=
  selectedReturnWordSet (G.palette c) (2 * d₀) (G.window c) ((Lₚ).forcing V V V 0 (G.origin c))

abbrev slots : ℕ := Fintype.card (MixedGridEntries (G.labels site phase wave V d₀))

def rawWords (a : Fin (G.slots site phase wave V d₀)) : Word :=
  mixedGridWord Lₚ (G.labels site phase wave V d₀) G.origin G.geometry a

def maskAt (a : Fin (G.slots site phase wave V d₀)) (y : X) : ℝ :=
  G.partition (mixedGridCell (G.labels site phase wave V d₀) a)
    (((Lₚ).chart (G.origin (mixedGridCell (G.labels site phase wave V d₀) a))).symm y)

def words (j : S ≃ₗ[ℝ] SymmetricSquare X) (a : Fin (G.slots site phase wave V d₀)) : Word :=
  (G.rawWords site phase wave V d₀ a).withFoldedSource j Lₚ V V V 0
    (G.maskAt site phase wave V d₀ a)

def prepaidWords (j : S ≃ₗ[ℝ] SymmetricSquare X) (order : ℕ)
    (cut primary : ForcingSeedRate) (τ : ℝ) (a : Fin (G.slots site phase wave V d₀)) : Word :=
  (G.rawWords site phase wave V d₀ a).prepaidMaterialCell j Lₚ V V V 0
    (G.maskAt site phase wave V d₀ a) order cut primary primary primary τ

/-- Exact principal cancellation on `(Lₚ.chart b).target` for arbitrary carrier degree `d₀`.
Every surviving word of `g(V)` up to degree `2 * d₀` is accounted for in the finite sum. -/
theorem principal_remainder (j : S ≃ₗ[ℝ] SymmetricSquare X) (d m : ℕ)
    (gain price T δ : ℝ) (meanValue : «ι» → X → ℝ) (meanError : «ι» → X → ℕ → ℝ)
    (b : «ι») (u v : X) :
    let Dₚ := mixedComponentData (G.words site phase wave V d₀ j) j (Lₚ).chart d m (Lₚ).slope
      (Lₚ).amplitude gain price T δ meanValue meanError
    let Qₚ := mixedChartSelection (Lₚ).demand V V V (Lₚ).phase (Lₚ).wavelength 0
    let Kₚ := mixedChartLift Lₚ V V V 0
    EqOn (fun z ↦ Qₚ.observed b ((Lₚ).chart b) z u v - Kₚ.formalMean b ((Lₚ).chart b) u v z -
      ∑ a, (Dₚ.carrier b a z * Dₚ.principal b a u v z).re) 0 ((Lₚ).chart b).target := by
  intro Dₚ Qₚ Kₚ z hz
  have support (c : Cut) (y : X) (hy : y ∈ G.window c) (p q' : X) :
      IntegerTableOn (G.palette c) (2 * d₀) ((Lₚ).forcing V V V 0 (G.origin c) p q' y) :=
    (G.ancestry c).quadForcing_tableOn y hy p q'
  let θ := materialIntegerAngle ((Lₚ).phase b) ((Lₚ).wavelength b) z
  let uv := (Lₚ).forcing V V V 0 b u v z
  let vu := (Lₚ).forcing V V V 0 b v u z
  have original := carrierGrid_physical_principal_sum site phase wave V (2 * d₀)
    G.origin G.palette G.window G.partition j G.geometry support G.cover G.guards b z u v hz
  change (trigRealize θ uv + trigRealize θ vu) / 2 -
    ∑ a, (Dₚ.carrier b a z * Dₚ.principal b a u v z).re = (uv.1 0 + vu.1 0) / 2 at original
  obtain ⟨sameZero, sameValue⟩ := mixedForcing_zero_and_realize_symmetric Lₚ V V V 0 b z u v
  change uv.1 0 = vu.1 0 at sameZero
  change trigRealize θ uv = trigRealize θ vu at sameValue
  rw [← sameZero, ← sameValue] at original
  have osc := mixedChartLift_oscillatory Lₚ V V V 0 b z u v
  change Qₚ.observed b ((Lₚ).chart b) z u v - Kₚ.formalMean b ((Lₚ).chart b) u v z =
    trigRealize θ uv - uv.1 0 at osc
  change Qₚ.observed b ((Lₚ).chart b) z u v - Kₚ.formalMean b ((Lₚ).chart b) u v z -
    ∑ a, (Dₚ.carrier b a z * Dₚ.principal b a u v z).re = 0
  linarith only [original, osc]

/-- Remaining continuum-mean and normal-sampling error obligations for degree-`d₀` `CarrierFourierCells`. -/
def RemainingMeanErrors {α : Type*} (j : S ≃ₗ[ℝ] SymmetricSquare X) (d m : ℕ)
    (gain price T δ : ℝ) (meanValue : «ι» → X → ℝ) (meanError : «ι» → X → ℕ → ℝ)
    (σ : ℝ) (I : Finset α) (means : α → QuarticMeanField n M) : Prop :=
  let Dₚ := mixedComponentData (G.words site phase wave V d₀ j) j (Lₚ).chart d m (Lₚ).slope
    (Lₚ).amplitude gain price T δ meanValue meanError
  let Kₚ := mixedChartLift Lₚ V V V 0
  ∀ b, ∀ z ∈ (Lₚ).obs b, ∀ k ≤ m, ∀ u v : X,
    ∃ (O : Set X) (read : α → X → X → X → ℝ) (continuum : X → ℝ) (error₁ error₂ : ℝ),
      IsOpen O ∧ z ∈ O ∧ (∀ a ∈ I, NormalMeanReading (Lₚ).G ((Lₚ).chart b) σ (means a) O (read a)) ∧
      error₁ + error₂ ≤ Dₚ.meanError b z k * (‖u‖ * ‖v‖) ∧
      Nonempty (QuarticComponentJet (fun y ↦ Kₚ.formalMean b ((Lₚ).chart b) u v y - continuum y) z k δ error₁) ∧
      Nonempty (QuarticComponentJet (fun y ↦ continuum y - ∑ a ∈ I, read a u v y) z k δ error₂)

/-- Exact `FourierMeanErrorBounds` from `RemainingMeanErrors` for arbitrary carrier degree `d₀`,
using `prepaidWords` (whose symbols equal `words`). -/
theorem fourierMeanErrorBounds {α : Type*} (j : S ≃ₗ[ℝ] SymmetricSquare X) (order : ℕ)
    (cut primary : ForcingSeedRate) (τ : ℝ) (d m : ℕ)
    (gain price T δ : ℝ) (meanValue : «ι» → X → ℝ) (meanError : «ι» → X → ℕ → ℝ)
    (σ : ℝ) (I : Finset α) (means : α → QuarticMeanField n M)
    (paid : G.RemainingMeanErrors site phase wave V d₀ j d m gain price T δ meanValue meanError σ I means) :
    let Dₚ := mixedComponentData (G.prepaidWords site phase wave V d₀ j order cut primary τ)
      j (Lₚ).chart d m (Lₚ).slope (Lₚ).amplitude gain price T δ meanValue meanError
    FourierMeanErrorBounds (mixedChartSelection (Lₚ).demand V V V (Lₚ).phase (Lₚ).wavelength 0)
      Dₚ (Lₚ).chart (Lₚ).obs (Lₚ).G σ δ m I means := by
  intro Dₚ b z hz k hk u v
  obtain ⟨O, read, continuum, E₁, E₂, op, owns, normal, bound, ⟨left⟩, right⟩ := paid b z hz k hk u v
  refine ⟨O, read, continuum, E₁, E₂, op, owns, normal, bound, ?_, right⟩
  have ht : z ∈ ((Lₚ).chart b).target :=
    nativeOuterCutoff_support_in_chart ((Lₚ).atlas.supportCutoff b) _ _ hz
  let proofWindow := left.window ∩ ((Lₚ).chart b).target
  have openWindow : IsOpen proofWindow := left.isOpen.inter ((Lₚ).chart b).open_target
  have here : z ∈ proofWindow := ⟨left.mem, ht⟩
  have eq : EqOn (fun y ↦ (mixedChartSelection (Lₚ).demand V V V (Lₚ).phase (Lₚ).wavelength 0).observed
        b ((Lₚ).chart b) y u v -
        (∑ a, (Dₚ.carrier b a y * Dₚ.principal b a u v y).re) - continuum y)
      (fun y ↦ (mixedChartLift Lₚ V V V 0).formalMean b ((Lₚ).chart b) u v y - continuum y) proofWindow := by
    intro y hy
    have raw := G.principal_remainder site phase wave V d₀ j d m gain price T δ meanValue meanError b u v hy.2
    change _ - _ - ∑ a, (Dₚ.carrier b a y * Dₚ.principal b a u v y).re = 0 at raw
    dsimp only
    linarith only [raw]
  refine ⟨⟨proofWindow, openWindow, here, ?_, ?_⟩⟩
  · exact (left.reg.mono Set.inter_subset_left).congr_of_eventuallyEq_of_mem
      (eq.eventuallyEq_of_mem self_mem_nhdsWithin) here
  · rw [eq.iteratedFDerivWithin (𝕜 := ℝ) k here]
    exact left.restrict_bound openWindow here

end CarrierFourierCells

/-- Bridge from slow-width `observedVelocityWindow` at arbitrary width `ell = √w` and order `N`
directly into `MixedCellPointTables` at stage `i = 0` (zero `(ell / δ)^N` blowup!). -/
def mixedCellPointTables_of_observedVelocityWindow [Fintype «ι»] [DecidableEq «ι»]
    [CompactSpace M] [T2Space M]
    («D» : Word) (L : Site) (V : Weight) (N : ℕ) (mask : X → ℝ)
    (cut primary : ForcingSeedRate) (τ : ℝ) (z : X)
    (openΩ : IsOpen «D».domain) (hz : z ∈ «D».domain)
    (hwin : L.observedVelocityWindow V «D».source N
      ⟨Real.sqrt (L.amplitude ^ «D».exponent), Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩
      primary τ 0 z)
    (patchM : Set X) (openM : IsOpen patchM) (zM : z ∈ patchM) (cutoffFee : ℝ)
    (hmask : ForcingJet N
      ⟨Real.sqrt (L.amplitude ^ «D».exponent), Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩
      patchM {z} mask cutoffFee)
    (hcut : cut.Pays L.amplitude L.δ τ 0 cutoffFee) :
    MixedCellPointTables «D» L V V V 0 N mask cut primary primary primary τ z :=
  let OV := hwin.choose
  let feesV := hwin.choose_spec.choose
  let hspec := hwin.choose_spec.choose_spec
  let openV := hspec.1
  let zV := hspec.2.1
  let tabV := hspec.2.2.2.1
  let payV := hspec.2.2.2.2
  let P := «D».domain ∩ (OV ∩ patchM)
  have openP : IsOpen P := openΩ.inter (openV.inter openM)
  have zP : z ∈ P := ⟨hz, zV, zM⟩
  have subD : P ⊆ «D».domain := Set.inter_subset_left
  have subV : P ⊆ OV := Set.inter_subset_right.trans Set.inter_subset_left
  have subM : P ⊆ patchM := Set.inter_subset_right.trans Set.inter_subset_right
  ⟨P, openP, zP, subD, feesV, feesV, feesV, cutoffFee,
    ⟨⟨hmask.smooth.mono subM, hmask.budget.1.mono subM, hmask.budget.2.1, hmask.budget.2.2⟩,
      hcut,
      fun s ↦
        ⟨⟨(tabV s).1.smooth.mono subV, (tabV s).1.budget.1.mono subV, (tabV s).1.budget.2.1, (tabV s).1.budget.2.2⟩,
         ⟨(tabV s).2.smooth.mono subV, (tabV s).2.budget.1.mono subV, (tabV s).2.budget.2.1, (tabV s).2.budget.2.2⟩⟩,
      payV, fun bad ↦ by omega, fun bad ↦ by omega⟩⟩

/-- Bridge from slow-width `observedVelocityWindow` + unit-blank `wordsAtMass` directly into
`wordsAtMass` of the prepaid folded cell `«D».prepaidMaterialCell j L V V V 0 mask N cut primary ... τ`.
Works at arbitrary mass cap `massCap` (in particular `4` for `d₀ = 2` and `6` for `d₀ = 3`),
arbitrary slow width `ell = √w`, and arbitrary derivative order `N`! -/
theorem prepaidMaterialCell_rawAtMass_of_observedVelocityWindow
    [Fintype «ι»] [DecidableEq «ι»] [Fintype J] [DecidableEq J] [CompactSpace M] [T2Space M]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F) («D» : Word) (L : Site) (R : MixedInverseRates)
    (massCap : ℝ) (V : Weight) (N : ℕ) (mask : X → ℝ)
    (cut primary : ForcingSeedRate) (τ : ℝ) (hτ : 0 ≤ τ)
    (shape : wordsAtMass R massCap j β basis ({«D».blank with seed := 1} : Word)
      (L.chart «D».source) L.G L.slope L.amplitude N)
    (off : ∀ y ∈ «D».domain, y ∉ «D».outerBody → mask y = 0)
    (unitWidth : L.amplitude ^ «D».exponent ≤ 1)
    (hwin : ∀ z ∈ «D».samples ∩ tsupport mask,
      L.observedVelocityWindow V «D».source N
        ⟨Real.sqrt (L.amplitude ^ «D».exponent), Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩
        primary τ 0 z)
    (hmask : ∀ z ∈ «D».samples ∩ tsupport mask,
      ∃ (patchM : Set X) (cutoffFee : ℝ), IsOpen patchM ∧ z ∈ patchM ∧
        ForcingJet N
          ⟨Real.sqrt (L.amplitude ^ «D».exponent), Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩
          patchM {z} mask cutoffFee ∧
        cut.Pays L.amplitude L.δ τ 0 cutoffFee) :
    let W := «D».prepaidMaterialCell j L V V V 0 mask N cut primary primary primary τ
    wordsAtMass R massCap j β basis W (L.chart «D».source) L.G L.slope L.amplitude N := by
  intro W
  let tables : ∀ z ∈ «D».samples ∩ tsupport mask,
      MixedCellPointTables «D» L V V V 0 N mask cut primary primary primary τ z := fun z hz ↦
    let hm := hmask z hz
    let patchM := hm.choose
    let cutoffFee := hm.choose_spec.choose
    let hms := hm.choose_spec.choose_spec
    mixedCellPointTables_of_observedVelocityWindow «D» L V N mask cut primary τ z
      shape.openDomain (shape.sample hz.1) (hwin z hz) patchM hms.1 hms.2.1 cutoffFee hms.2.2.1 hms.2.2.2
  have receipt := «D».prepaid_input_on_mask j L V V V 0 N mask cut primary primary primary τ hτ
    shape.openDomain shape.inChart shape.compact.isClosed shape.sampledBody off unitWidth tables
  exact { shape with seed_pos := receipt.1, input := receipt.2 }

end HighDegreeCells

/-! ### Section 4: Generalized carrier quadratic stage (`d₀` arbitrary & `d₀ = 2` canonical `Raw`) -/

section CarrierStage

variable {κ «ι» J S F Cut M : Type*} {n q : ℕ} [DecidableEq κ] [DecidableEq Cut]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [Fintype J] [DecidableEq J] [Fintype «ι»] [T2Space M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, E n)
local notation "IY" => 𝓘(ℝ, E (criticalDim n))
local notation "Row" => κ →₀ ℤ
local notation "Site" => MixedPhysicalSite κ «ι» n M
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "Word" => MixedIntegerWord κ «ι» S F n q

/-- Generalized quadratic stage input for a weight `V` of arbitrary carrier degree `d₀`
(replacing `MixedPrimaryCover L V` by `LocalCarrierAncestry L V d₀ countRate loss`, and
replacing `mass ≤ 4` by `mass ≤ 2 * d₀` via `highMassUnitFees`). -/
structure CarrierQuadraticStageInput
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F) (L : Site) (R : MixedInverseRates) (c : MixedStageRates)
    (m depth d₀ : ℕ) (V : Weight) (countRate loss : ℝ≥0)
    (ancestry : LocalCarrierAncestry L V d₀ countRate loss) where
  count : ℕ
  words : Fin count → Word
  cut : Fin count → Cut
  unique : Injective (fun a ↦ (cut a, (words a).label))
  mask : Fin count → X → ℝ
  reads : ∀ b a, (words a).reads j (L.chart (words a).source) (L.chart b) (mask a) (L.forcing V V V 0 b)
  geometry : ∀ a, wordsAtMass R ((2 * d₀ : ℕ) : ℝ) j β basis (words a)
    (L.chart (words a).source) L.G L.slope L.amplitude (m + 3 + depth)
  inWindow : ∀ a, (L.chart (words a).source).symm '' (words a).outerBody ⊆ L.window (words a).source
  band : ∀ a, let w := L.amplitude ^ (words a).exponent
    L.δ ≤ w ∧ w ≤ 1 ∧ 0 < (words a).determinant ∧ L.δ ^ (1 / 2 : ℝ) ≤ c.determinant * (words a).determinant ∧
      w / (Real.sqrt w * (words a).determinant) ≤ c.determinant * L.amplitude ^ c.gap
  depthGain : 3 ≤ c.gap * ((depth + 1 : ℕ) : ℝ)
  smallGain : (highMassUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M)
    j β basis R ((2 * d₀ : ℕ) : ℝ) (Nat.cast_nonneg _) m depth).1 *
    ((c.determinant : ℝ) * L.amplitude ^ c.gap) ≤ 1
  reserve : c.cutLoss + ((2 * d₀ : ℕ) : ℝ) * loss + c.seedLoss ≤ 1 / 40
  seedBound : ∀ a, (words a).seed ≤ (c.seed : ℝ) * L.amplitude ^ (-c.seedLoss) * L.δ ^ (-3 * ((0 : ℕ) : ℝ) / 2)
  cutCount : ∀ b z, z ∈ L.obs b →
    (((activeIntegerPacketModes L.chart (fun a ↦ (words a).source) (fun a ↦ (words a).body) b z).image cut).card : ℝ) ≤
      (c.cut : ℝ) * L.amplitude ^ (-c.cutLoss)
  meanCount : ℕ
  summands : Fin meanCount → QuarticMeanField n M
  meanValue : «ι» → X → ℝ
  meanError : «ι» → X → ℕ → ℝ
  meanPosition : ∀ b z, z ∈ L.obs b →
    meanObservationPrice ((finiteNormalMean Finset.univ summands).field ∘ ((L.chart b).symm : X → M)) z m L.δ ≤ meanValue b z
  meanBook :
    let fees := highMassUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M)
      j β basis R ((2 * d₀ : ℕ) : ℝ) (Nat.cast_nonneg _) m depth
    let «D» := mixedComponentData words j L.chart depth m L.slope L.amplitude fees.1 fees.2
      (L.transition m) L.δ meanValue meanError
    FourierMeanErrorBounds (mixedChartSelection L.demand V V V L.phase L.wavelength 0)
      «D» L.chart L.obs L.G L.slope L.δ m Finset.univ summands
  meanMovement : ∀ b z, z ∈ L.obs b → (Real.sqrt L.amplitude) ^ 2 * meanValue b z ≤
    c.meanMovement * (L.amplitude ^ ((2 : ℝ) / 2 - 1 / 40) * L.δ ^ (-3 * (1 : ℝ) / 2))
  meanLast : ∀ b z, z ∈ L.obs b → ∀ k ≤ m, (Real.sqrt L.amplitude) ^ 2 * meanError b z k ≤
    c.meanError * L.amplitude ^ (2 + 1 / 8 : ℝ)

/-- Degree-2 specialization using canonical `MixedInverseRates.words` (`MixedIntegerWord.Raw`
with `mass ≤ 4`) and canonical `mixedUnitFees` verbatim! Ideal for `displacedPair U B y` (`U + y • B`). -/
structure Deg2QuadraticStageInput
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F) (L : Site) (R : MixedInverseRates) (c : MixedStageRates)
    (m depth : ℕ) (V : Weight) (countRate loss : ℝ≥0)
    (ancestry : LocalCarrierAncestry L V 2 countRate loss) where
  count : ℕ
  words : Fin count → Word
  cut : Fin count → Cut
  unique : Injective (fun a ↦ (cut a, (words a).label))
  mask : Fin count → X → ℝ
  reads : ∀ b a, (words a).reads j (L.chart (words a).source) (L.chart b) (mask a) (L.forcing V V V 0 b)
  geometry : ∀ a, R.words j β basis (words a)
    (L.chart (words a).source) L.G L.slope L.amplitude (m + 3 + depth)
  inWindow : ∀ a, (L.chart (words a).source).symm '' (words a).outerBody ⊆ L.window (words a).source
  band : ∀ a, let w := L.amplitude ^ (words a).exponent
    L.δ ≤ w ∧ w ≤ 1 ∧ 0 < (words a).determinant ∧ L.δ ^ (1 / 2 : ℝ) ≤ c.determinant * (words a).determinant ∧
      w / (Real.sqrt w * (words a).determinant) ≤ c.determinant * L.amplitude ^ c.gap
  depthGain : 3 ≤ c.gap * ((depth + 1 : ℕ) : ℝ)
  smallGain : (mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R m depth).1 *
    ((c.determinant : ℝ) * L.amplitude ^ c.gap) ≤ 1
  reserve : c.cutLoss + (4 : ℝ) * loss + c.seedLoss ≤ 1 / 40
  seedBound : ∀ a, (words a).seed ≤ (c.seed : ℝ) * L.amplitude ^ (-c.seedLoss) * L.δ ^ (-3 * ((0 : ℕ) : ℝ) / 2)
  cutCount : ∀ b z, z ∈ L.obs b →
    (((activeIntegerPacketModes L.chart (fun a ↦ (words a).source) (fun a ↦ (words a).body) b z).image cut).card : ℝ) ≤
      (c.cut : ℝ) * L.amplitude ^ (-c.cutLoss)
  meanCount : ℕ
  summands : Fin meanCount → QuarticMeanField n M
  meanValue : «ι» → X → ℝ
  meanError : «ι» → X → ℕ → ℝ
  meanPosition : ∀ b z, z ∈ L.obs b →
    meanObservationPrice ((finiteNormalMean Finset.univ summands).field ∘ ((L.chart b).symm : X → M)) z m L.δ ≤ meanValue b z
  meanBook :
    let fees := mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R m depth
    let «D» := mixedComponentData words j L.chart depth m L.slope L.amplitude fees.1 fees.2
      (L.transition m) L.δ meanValue meanError
    FourierMeanErrorBounds (mixedChartSelection L.demand V V V L.phase L.wavelength 0)
      «D» L.chart L.obs L.G L.slope L.δ m Finset.univ summands
  meanMovement : ∀ b z, z ∈ L.obs b → (Real.sqrt L.amplitude) ^ 2 * meanValue b z ≤
    c.meanMovement * (L.amplitude ^ ((2 : ℝ) / 2 - 1 / 40) * L.δ ^ (-3 * (1 : ℝ) / 2))
  meanLast : ∀ b z, z ∈ L.obs b → ∀ k ≤ m, (Real.sqrt L.amplitude) ^ 2 * meanError b z k ≤
    c.meanError * L.amplitude ^ (2 + 1 / 8 : ℝ)

/-! Shared parameter-stripped assembly helpers for any `(fees, buy)` word family. -/

omit [Fintype «ι»] [T2Space M] in
private theorem carrier_active_seedSum {N : ℕ} (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (L : Site) (c : MixedStageRates) (d₀ : ℕ) (V : Weight) (countRate loss : ℝ≥0)
    (ancestry : LocalCarrierAncestry L V d₀ countRate loss)
    (words : Fin N → Word) (cut : Fin N → Cut) (mask : Fin N → X → ℝ)
    (unique : Injective (fun a ↦ (cut a, (words a).label)))
    (inChart : ∀ a, (words a).domain ⊆ (L.chart (words a).source).target)
    (bodyIn : ∀ a, (words a).body ⊆ (L.chart (words a).source).target)
    (reads : ∀ b a, (words a).reads j (L.chart (words a).source) (L.chart b) (mask a) (L.forcing V V V 0 b))
    (seedBound : ∀ a, (words a).seed ≤ (c.seed : ℝ) * L.amplitude ^ (-c.seedLoss) * L.δ ^ (-3 * ((0 : ℕ) : ℝ) / 2))
    (cutCount : ∀ b z, z ∈ L.obs b →
      (((activeIntegerPacketModes L.chart (fun a ↦ (words a).source) (fun a ↦ (words a).body) b z).image cut).card : ℝ) ≤
        (c.cut : ℝ) * L.amplitude ^ (-c.cutLoss))
    (b : «ι») (z : X) (hz : z ∈ L.obs b) :
    let active := activeIntegerPacketModes L.chart (fun a ↦ (words a).source) (fun a ↦ (words a).body) b z
    (∑ a ∈ active, (words a).seed) ≤ ((c.cut : ℝ) * (1 + 2 * (countRate : ℝ)) ^ (2 * d₀) * c.seed) *
      L.amplitude ^ (-(c.cutLoss + ((2 * d₀ : ℕ) : ℝ) * loss + c.seedLoss)) *
      L.δ ^ (-3 * ((0 : ℕ) : ℝ) / 2) := by
  classical
  intro active
  have ht : z ∈ (L.chart b).target :=
    nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff b) _ _ hz
  obtain ⟨O, P, openO, zO, _, hcount, hanc⟩ := ancestry b z hz
  apply mixedWord_active_source_price active (active.image cut) cut (fun a ↦ (words a).label)
    P (2 * d₀) 0 (fun a ↦ (words a).seed) L.positive L.small (Real.rpow_pos_of_pos L.positive _)
    countRate.2 c.seed.2 c.cut.2 loss.2 hcount (cutCount b z hz)
    (fun a ha ↦ Finset.mem_image_of_mem _ ha) _ unique.injOn (fun a _ ↦ seedBound a)
  intro a ha
  exact word_body_character_of_carrierDegree (words a) j L V d₀ b P openO zO ht
    (inChart a) (bodyIn a) (Finset.mem_filter.mp ha).2 hanc (mask a) (reads b a)

omit [T2Space M] in
private theorem tightComponentSolve_of_carrier_assembly {N m depth d₀ : ℕ}
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (L : Site) (c : MixedStageRates) (V : Weight)
    (countRate loss : ℝ≥0) (ancestry : LocalCarrierAncestry L V d₀ countRate loss)
    (words : Fin N → Word) (cut : Fin N → Cut) (mask : Fin N → X → ℝ)
    (unique : Injective (fun a ↦ (cut a, (words a).label)))
    (inChart : ∀ a, (words a).domain ⊆ (L.chart (words a).source).target)
    (bodyIn : ∀ a, (words a).body ⊆ (L.chart (words a).source).target)
    (reads : ∀ b a, (words a).reads j (L.chart (words a).source) (L.chart b) (mask a) (L.forcing V V V 0 b))
    (seedNonneg : ∀ a, 0 ≤ (words a).seed)
    (band : ∀ a, let w := L.amplitude ^ (words a).exponent
      L.δ ≤ w ∧ w ≤ 1 ∧ 0 < (words a).determinant ∧ L.δ ^ (1 / 2 : ℝ) ≤ c.determinant * (words a).determinant ∧
        w / (Real.sqrt w * (words a).determinant) ≤ c.determinant * L.amplitude ^ c.gap)
    (depthGain : 3 ≤ c.gap * ((depth + 1 : ℕ) : ℝ))
    (seedBound : ∀ a, (words a).seed ≤ (c.seed : ℝ) * L.amplitude ^ (-c.seedLoss) * L.δ ^ (-3 * ((0 : ℕ) : ℝ) / 2))
    (cutCount : ∀ b z, z ∈ L.obs b →
      (((activeIntegerPacketModes L.chart (fun a ↦ (words a).source) (fun a ↦ (words a).body) b z).image cut).card : ℝ) ≤
        (c.cut : ℝ) * L.amplitude ^ (-c.cutLoss))
    (C₀ K₀ : ℝ) (hC : 1 ≤ C₀) (hK : 0 ≤ K₀)
    (smallGain : C₀ * ((c.determinant : ℝ) * L.amplitude ^ c.gap) ≤ 1)
    (P : QuarticMeanField n M) (modes : Fin N → QuarticModeField n M)
    (meanValue : «ι» → X → ℝ) (meanError : «ι» → X → ℕ → ℝ)
    (meanReady : (mixedComponentData words j L.chart depth m L.slope L.amplitude C₀ K₀
        (L.transition m) L.δ meanValue meanError).MeanReady L.chart L.obs
      (quadSource L.demand V.weight.field) L.reference L.σ L.δ m P)
    (modeReady : ∀ a, (mixedComponentData words j L.chart depth m L.slope L.amplitude C₀ K₀
        (L.transition m) L.δ meanValue meanError).ModeReady L.chart L.obs L.reference L.σ L.δ m a (modes a))
    {loss₀ disc α : ℝ}
    (hres : c.cutLoss + ((2 * d₀ : ℕ) : ℝ) * loss + c.seedLoss ≤ loss₀)
    (hsum : loss₀ + disc ≤ α) (hα : α ≤ 1 / 40)
    (hdisc :
      let B := (c.cut : ℝ) * (1 + 2 * (countRate : ℝ)) ^ (2 * d₀) * c.seed
      (c.meanMovement + mixedMovementPrice (L.transition m) c.determinant K₀ m depth * B) *
        L.amplitude ^ disc ≤ 1 ∧
      (c.meanError + mixedLastPrice (L.transition m) C₀ c.determinant K₀ m depth * B) *
        L.amplitude ^ disc ≤ 1)
    (hmeanTight : ∀ b z, z ∈ L.obs b →
      (Real.sqrt L.amplitude) ^ 2 * meanValue b z ≤
        (c.meanMovement : ℝ) * (L.amplitude ^ (1 - α) * L.δ ^ (-3 / 2 : ℝ)))
    (hmeanLast : ∀ b z, z ∈ L.obs b → ∀ k ≤ m,
      (Real.sqrt L.amplitude) ^ 2 * meanError b z k ≤ (c.meanError : ℝ) * L.amplitude ^ (2 + 1 / 8 : ℝ)) :
    let out := QuarticWeight.fromComponents (fun a ↦ L.amplitude ^ (words a).exponent) P modes
    TightComponentSolve L.chart L.obs 1 (quadSource L.demand V.weight.field)
      L.reference m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ α
      ((c.meanMovement : ℝ) + 1) ((c.meanError : ℝ) + 1) {out} := by
  classical
  intro out
  let «D» := mixedComponentData words j L.chart depth m L.slope L.amplitude C₀ K₀
    (L.transition m) L.δ meanValue meanError
  have hT : 0 ≤ L.transition m :=
    zero_le_one.trans (L.atlas.integerPacketTransitionCost_spec L.window L.closed L.inside m).1
  have hv : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
  have hC0 : 0 ≤ C₀ := zero_le_one.trans hC
  let B := (c.cut : ℝ) * (1 + 2 * (countRate : ℝ)) ^ (2 * d₀) * c.seed
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have nonnegM : 0 ≤ mixedMovementPrice (L.transition m) c.determinant K₀ m depth := by
    dsimp [mixedMovementPrice, packetTransitionPrice]; positivity
  have nonnegE : 0 ≤ mixedLastPrice (L.transition m) C₀ c.determinant K₀ m depth := by
    dsimp [mixedLastPrice, packetTransportPrice]; positivity
  have hpow : 0 ≤ L.amplitude ^ disc := Real.rpow_nonneg L.positive.le disc
  have move_disc : mixedMovementPrice (L.transition m) c.determinant K₀ m depth * B *
      L.amplitude ^ disc ≤ 1 := by
    have h1 := hdisc.1
    have hnn : 0 ≤ (c.meanMovement : ℝ) * L.amplitude ^ disc := mul_nonneg c.meanMovement.2 hpow
    linarith only [h1, hnn]
  have last_disc : mixedLastPrice (L.transition m) C₀ c.determinant K₀ m depth * B *
      L.amplitude ^ disc ≤ 1 := by
    have h2 := hdisc.2
    have hnn : 0 ≤ (c.meanError : ℝ) * L.amplitude ^ disc := mul_nonneg c.meanError.2 hpow
    linarith only [h2, hnn]
  refine ⟨N, «D», {P}, fun _ a ↦ {modes a}, ?_, ?_, ?_, ⟨P, rfl, meanReady⟩,
    fun _ _ _ a ↦ ⟨modes a, rfl, modeReady a⟩⟩
  · rintro Z ⟨P', hP', V', hV', eq⟩
    have ep : P' = P := hP'
    have ev : V' = modes := funext fun a ↦ hV' a
    subst P' V'
    exact eq
  · intro b z hz
    have hseed := carrier_active_seedSum j L c d₀ V countRate loss ancestry words cut mask unique
      inChart bodyIn reads seedBound cutCount b z hz
    have hseed' : (∑ a ∈ activeIntegerPacketModes L.chart (fun a ↦ (words a).source)
        (fun a ↦ (words a).body) b z, (words a).seed) ≤
        B * L.amplitude ^ (-loss₀) * L.δ ^ (-3 * ((0 : ℕ) : ℝ) / 2) := by
      refine hseed.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge L.positive L.small (by linarith)) hB)
        (Real.rpow_nonneg hv.le _))
    have bound := mixedComponentData_charges words j L.chart depth m L.positive L.slope_le hv
      hC hK c.determinant.2 hT smallGain seedNonneg band meanValue meanError b z
    have hmodes := (tight_mode_sums (r := 0) (L := depth) L.positive L.small L.exponent_nonneg
      L.exponent_small (by omega) hB nonnegM nonnegE hsum hα depthGain move_disc last_disc
      hseed' bound.1 (bound.2 0 (Nat.zero_le m))).1
    rw [abs_of_nonneg (Real.sqrt_nonneg _), mul_add]
    have h1 := hmeanTight b z hz
    have hmodes' : (Real.sqrt L.amplitude) ^ 2 * ∑ a, «D».packetValue b z a ≤
        1 * (L.amplitude ^ (1 - α) * L.δ ^ (-3 / 2 : ℝ)) := by
      simpa only [Nat.zero_add, Nat.cast_one, show ((1 : ℝ) + 1) / 2 = 1 by norm_num, mul_one] using hmodes
    have hgoal := add_le_add h1 hmodes'
    simp only [Fin.val_one, Nat.cast_one]
    rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, mul_one, add_mul]
    exact hgoal
  · intro b z hz k hk
    have hseed := carrier_active_seedSum j L c d₀ V countRate loss ancestry words cut mask unique
      inChart bodyIn reads seedBound cutCount b z hz
    have hseed' : (∑ a ∈ activeIntegerPacketModes L.chart (fun a ↦ (words a).source)
        (fun a ↦ (words a).body) b z, (words a).seed) ≤
        B * L.amplitude ^ (-loss₀) * L.δ ^ (-3 * ((0 : ℕ) : ℝ) / 2) := by
      refine hseed.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge L.positive L.small (by linarith)) hB)
        (Real.rpow_nonneg hv.le _))
    have bound := mixedComponentData_charges words j L.chart depth m L.positive L.slope_le hv
      hC hK c.determinant.2 hT smallGain seedNonneg band meanValue meanError b z
    have hmodes := (tight_mode_sums (r := 0) (L := depth) L.positive L.small L.exponent_nonneg
      L.exponent_small (by omega) hB nonnegM nonnegE hsum hα depthGain move_disc last_disc
      hseed' bound.1 (bound.2 k hk)).2
    rw [abs_of_nonneg (Real.sqrt_nonneg _), mul_add]
    exact (add_le_add (hmeanLast b z hz k hk) hmodes).trans_eq (add_mul _ _ _).symm

def CarrierQuadraticStageInput.piece
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {β : Module.Basis J ℝ (StrongDual ℝ X)}
    {basis : Module.Basis J ℝ F} {L : Site} {R : MixedInverseRates} {c : MixedStageRates}
    {m depth d₀ : ℕ} {V : Weight} {countRate loss : ℝ≥0}
    {ancestry : LocalCarrierAncestry L V d₀ countRate loss}
    (S₀ : CarrierQuadraticStageInput (M := M) (Cut := Cut) (q := q) j β basis L R c m depth d₀ V countRate loss ancestry)
    (a : Fin S₀.count) : PhysicalReturnWordPiece S q L.G (L.chart (S₀.words a).source)
    (S₀.words a).label (S₀.words a).phase (S₀.words a).wavelength :=
  let «D» := S₀.words a
  let geom := S₀.geometry a
  let fees := highMassUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M)
    j β basis R ((2 * d₀ : ℕ) : ℝ) (Nat.cast_nonneg _) m depth
  let buy := (highMassUnitFees_spec (κ := κ) («ι» := «ι») (q := q) (M := M)
    j β basis R ((2 * d₀ : ℕ) : ℝ) (Nat.cast_nonneg _) m depth).2.2
  let paid := buy «D» (L.chart «D».source) (nativeChart_mem_maximalAtlas (L.atlas.smoothChart _) _ _) L.G
    (contMDiff_const_rescale L.reference L.smooth (L.scale : ℝ)⁻¹) L.slope L.amplitude L.slope_ne L.positive
    (S₀.band a).2.2.1 (S₀.band a).2.1 geom
  «D».purchasedPiece j (L.chart «D».source) L.G m depth L.slope L.amplitude fees.1 fees.2 geom.openDomain geom.inChart paid

def CarrierQuadraticStageInput.output
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {β : Module.Basis J ℝ (StrongDual ℝ X)}
    {basis : Module.Basis J ℝ F} {L : Site} {R : MixedInverseRates} {c : MixedStageRates}
    {m depth d₀ : ℕ} {V : Weight} {countRate loss : ℝ≥0}
    {ancestry : LocalCarrierAncestry L V d₀ countRate loss}
    (S₀ : CarrierQuadraticStageInput (M := M) (Cut := Cut) (q := q) j β basis L R c m depth d₀ V countRate loss ancestry) :
    Weight :=
  ⟨QuarticWeight.fromComponents (fun a ↦ L.amplitude ^ (S₀.words a).exponent)
    (finiteNormalMean Finset.univ S₀.summands)
    (fun a ↦ (S₀.piece a).paid.mode), fun a ↦ (S₀.words a).label⟩

def CarrierQuadraticStageInput.data
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {β : Module.Basis J ℝ (StrongDual ℝ X)}
    {basis : Module.Basis J ℝ F} {L : Site} {R : MixedInverseRates} {c : MixedStageRates}
    {m depth d₀ : ℕ} {V : Weight} {countRate loss : ℝ≥0}
    {ancestry : LocalCarrierAncestry L V d₀ countRate loss}
    (S₀ : CarrierQuadraticStageInput (M := M) (Cut := Cut) (q := q) j β basis L R c m depth d₀ V countRate loss ancestry) :
    QuarticComponentData n «ι» S₀.count :=
  let fees := highMassUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M)
    j β basis R ((2 * d₀ : ℕ) : ℝ) (Nat.cast_nonneg _) m depth
  mixedComponentData S₀.words j L.chart depth m L.slope L.amplitude fees.1 fees.2
    (L.transition m) L.δ S₀.meanValue S₀.meanError

private theorem CarrierQuadraticStageInput.subset_outer
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {β : Module.Basis J ℝ (StrongDual ℝ X)}
    {basis : Module.Basis J ℝ F} {L : Site} {R : MixedInverseRates} {c : MixedStageRates}
    {m depth d₀ : ℕ} {V : Weight} {countRate loss : ℝ≥0}
    {ancestry : LocalCarrierAncestry L V d₀ countRate loss}
    (S₀ : CarrierQuadraticStageInput (M := M) (Cut := Cut) (q := q) j β basis L R c m depth d₀ V countRate loss ancestry)
    (a : Fin S₀.count) : (S₀.words a).body ⊆ (S₀.words a).outerBody :=
  mixedWordBody_subset (S₀.words a).forcing (S₀.geometry a).compact.isClosed (S₀.geometry a).input.2.2.1

private theorem CarrierQuadraticStageInput.body_in_chart
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {β : Module.Basis J ℝ (StrongDual ℝ X)}
    {basis : Module.Basis J ℝ F} {L : Site} {R : MixedInverseRates} {c : MixedStageRates}
    {m depth d₀ : ℕ} {V : Weight} {countRate loss : ℝ≥0}
    {ancestry : LocalCarrierAncestry L V d₀ countRate loss}
    (S₀ : CarrierQuadraticStageInput (M := M) (Cut := Cut) (q := q) j β basis L R c m depth d₀ V countRate loss ancestry)
    (a : Fin S₀.count) : (S₀.words a).body ⊆ (L.chart (S₀.words a).source).target :=
  (S₀.subset_outer a).trans
    ((S₀.geometry a).sampledBody.trans ((S₀.geometry a).sample.trans (S₀.geometry a).inChart))

theorem CarrierQuadraticStageInput.uses_source
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {β : Module.Basis J ℝ (StrongDual ℝ X)}
    {basis : Module.Basis J ℝ F} {L : Site} {R : MixedInverseRates} {c : MixedStageRates}
    {m depth d₀ : ℕ} {V : Weight} {countRate loss : ℝ≥0}
    {ancestry : LocalCarrierAncestry L V d₀ countRate loss}
    (S₀ : CarrierQuadraticStageInput (M := M) (Cut := Cut) (q := q) j β basis L R c m depth d₀ V countRate loss ancestry) :
    L.uses S₀.output (L.forcing V V V 0) := by
  intro b O op inside
  exact mixedReturn_uses_forcing j S₀.words L.chart b (L.phase b) (L.wavelength b)
    (finiteNormalMean Finset.univ S₀.summands) (fun a ↦ (S₀.piece a).paid.mode) L.amplitude _
    S₀.mask (fun a ↦ (S₀.geometry a).inChart) S₀.body_in_chart
    (fun a ↦ (S₀.piece a).paid.realSupport) (fun a ↦ (S₀.piece a).paid.imagSupport)
    (S₀.reads b) O op inside

theorem CarrierQuadraticStageInput.paidMean
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {β : Module.Basis J ℝ (StrongDual ℝ X)}
    {basis : Module.Basis J ℝ F} {L : Site} {R : MixedInverseRates} {c : MixedStageRates}
    {m depth d₀ : ℕ} {V : Weight} {countRate loss : ℝ≥0}
    {ancestry : LocalCarrierAncestry L V d₀ countRate loss}
    (S₀ : CarrierQuadraticStageInput (M := M) (Cut := Cut) (q := q) j β basis L R c m depth d₀ V countRate loss ancestry) :
    S₀.data.MeanReady L.chart L.obs (quadSource L.demand V.weight.field)
      L.G L.slope L.δ m (finiteNormalMean Finset.univ S₀.summands) := by
  have hten : (mixedChartSelection L.demand V V V L.phase L.wavelength 0).tensor =
      quadSource L.demand V.weight.field := rfl
  rw [← hten]
  apply meanReady_of_actual_fourier_sampling _ _ L.chart L.obs L.G
    (contMDiff_const_rescale L.reference L.smooth (L.scale : ℝ)⁻¹)
    (fun b ↦ nativeChart_mem_maximalAtlas (L.atlas.smoothChart b) _ _)
    (fun b ↦ nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff b) _ _)
    L.slope_ne (Real.rpow_nonneg L.positive.le _) m Finset.univ S₀.summands S₀.meanPosition S₀.meanBook

theorem CarrierQuadraticStageInput.paidModes
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {β : Module.Basis J ℝ (StrongDual ℝ X)}
    {basis : Module.Basis J ℝ F} {L : Site} {R : MixedInverseRates} {c : MixedStageRates}
    {m depth d₀ : ℕ} {V : Weight} {countRate loss : ℝ≥0}
    {ancestry : LocalCarrierAncestry L V d₀ countRate loss}
    (S₀ : CarrierQuadraticStageInput (M := M) (Cut := Cut) (q := q) j β basis L R c m depth d₀ V countRate loss ancestry)
    (a : Fin S₀.count) :
    let «D» := S₀.data
    let word := S₀.piece a
    «D».ModeReady L.chart L.obs L.reference L.σ L.δ m a word.paid.mode ∧ ∀ b z, z ∈ L.obs b →
      NativePacketBound (L.chart b) z (m + 2) L.δ word.paid.mode.realField («D».packetValue b z a) ∧
      NativePacketBound (L.chart b) z (m + 2) L.δ word.paid.mode.imagField («D».packetValue b z a) := by
  let «D» := S₀.words a
  let fees := highMassUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M)
    j β basis R ((2 * d₀ : ℕ) : ℝ) (Nat.cast_nonneg _) m depth
  have E := highMassUnitFees_spec (κ := κ) («ι» := «ι») (q := q) (M := M)
    j β basis R ((2 * d₀ : ℕ) : ℝ) (Nat.cast_nonneg _) m depth
  have cc : 0 ≤ fees.1 := zero_le_one.trans E.1
  have kk : 0 ≤ fees.2 := E.2.1
  have hw : 0 < L.amplitude ^ «D».exponent := Real.rpow_pos_of_pos L.positive _
  have hd : 0 < «D».determinant := (S₀.band a).2.2.1
  have hs : 0 ≤ «D».seed := (S₀.geometry a).seed_pos.le
  have hvel : 0 ≤ «D».velocity depth L.slope L.amplitude fees.1 fees.2 := by
    dsimp [MixedIntegerWord.velocity, integerReturnRawVelocity]; positivity
  have herr : 0 ≤ «D».error depth L.amplitude fees.1 fees.2 := by
    dsimp [MixedIntegerWord.error, integerReturnRawError]; positivity
  have paid := E.2.2 «D» (L.chart «D».source) (nativeChart_mem_maximalAtlas (L.atlas.smoothChart _) _ _) L.G
    (contMDiff_const_rescale L.reference L.smooth (L.scale : ℝ)⁻¹) L.slope L.amplitude L.slope_ne L.positive hd
    (S₀.band a).2.1 (S₀.geometry a)
  exact mixedPurchasedPiece_ready S₀.words j L.atlas L.window L.closed L.inside L.center L.scale L.smallScale
    L.reference L.smooth m depth L.slope L.amplitude fees.1 fees.2 L.δ (Real.rpow_pos_of_pos L.positive _)
    (Real.rpow_le_one L.positive.le L.small L.exponent_nonneg) S₀.meanValue S₀.meanError a
    (S₀.geometry a).openDomain (S₀.geometry a).inChart
    ((S₀.geometry a).compact.of_isClosed_subset isClosed_closure (S₀.subset_outer a))
    ((S₀.subset_outer a).trans (S₀.geometry a).sampledBody) (S₀.geometry a).sample
    ((Set.image_mono (S₀.subset_outer a)).trans (S₀.inWindow a)) hvel herr paid

theorem CarrierQuadraticStageInput.seedSum
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {β : Module.Basis J ℝ (StrongDual ℝ X)}
    {basis : Module.Basis J ℝ F} {L : Site} {R : MixedInverseRates} {c : MixedStageRates}
    {m depth d₀ : ℕ} {V : Weight} {countRate loss : ℝ≥0}
    {ancestry : LocalCarrierAncestry L V d₀ countRate loss}
    (S₀ : CarrierQuadraticStageInput (M := M) (Cut := Cut) (q := q) j β basis L R c m depth d₀ V countRate loss ancestry)
    (b : «ι») (z : X) (hz : z ∈ L.obs b) :
    let active := activeIntegerPacketModes L.chart (fun a ↦ (S₀.words a).source) (fun a ↦ (S₀.words a).body) b z
    (∑ a ∈ active, (S₀.words a).seed) ≤ ((c.cut : ℝ) * (1 + 2 * (countRate : ℝ)) ^ (2 * d₀) * c.seed) *
      L.amplitude ^ (-(c.cutLoss + ((2 * d₀ : ℕ) : ℝ) * loss + c.seedLoss)) *
      L.δ ^ (-3 * ((0 : ℕ) : ℝ) / 2) :=
  carrier_active_seedSum j L c d₀ V countRate loss ancestry S₀.words S₀.cut S₀.mask S₀.unique
    (fun a ↦ (S₀.geometry a).inChart) S₀.body_in_chart S₀.reads S₀.seedBound S₀.cutCount b z hz

/-- Assemble a `PaidQuarticStage` at `i = 0` for any carrier degree `d₀`, with NO `MixedPrimaryCover L V`. -/
def CarrierQuadraticStageInput.paidStage
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {β : Module.Basis J ℝ (StrongDual ℝ X)}
    {basis : Module.Basis J ℝ F} {L : Site} {R : MixedInverseRates} {c : MixedStageRates}
    {m depth d₀ : ℕ} {V : Weight} {countRate loss : ℝ≥0}
    {ancestry : LocalCarrierAncestry L V d₀ countRate loss}
    (S₀ : CarrierQuadraticStageInput (M := M) (Cut := Cut) (q := q) j β basis L R c m depth d₀ V countRate loss ancestry) :
    PaidQuarticStage L m V V V 0
      (carrierChainPrices (q := q) j β basis L R c m depth d₀ countRate) := by
  classical
  let fees := highMassUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M)
    j β basis R ((2 * d₀ : ℕ) : ℝ) (Nat.cast_nonneg _) m depth
  let «D» := S₀.data
  let H := mixedLowerForcing L.demand V.weight V.weight V.weight 0
  let P := finiteNormalMean Finset.univ S₀.summands
  let modes := fun a ↦ (S₀.piece a).paid.mode
  have physicalMean := QuarticComponentData.MeanReady.of_normalized_reference «D» L.chart L.obs H
    L.scale L.reference L.smooth L.slope L.δ m P S₀.paidMean
  refine PaidQuarticStage.ofComponents (L := L) (U := V) (V := V) (Z := V) (i := 0)
    «D» P modes (fun a ↦ (S₀.words a).label) physicalMean
    (fun a ↦ (S₀.paidModes a).1) (fun a b z hz ↦ ((S₀.paidModes a).2 b z hz).2)
    S₀.uses_source ?_
  intro _ _ b z hz
  have E := highMassUnitFees_spec (κ := κ) («ι» := «ι») (q := q) (M := M)
    j β basis R ((2 * d₀ : ℕ) : ℝ) (Nat.cast_nonneg _) m depth
  have C₀ : 0 ≤ fees.1 := zero_le_one.trans E.1
  have K₀ : 0 ≤ fees.2 := E.2.1
  have hT : 0 ≤ L.transition m :=
    zero_le_one.trans (L.atlas.integerPacketTransitionCost_spec L.window L.closed L.inside m).1
  have hv : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
  have nonnegM : 0 ≤ mixedMovementPrice (L.transition m) c.determinant fees.2 m depth := by
    dsimp [mixedMovementPrice, packetTransitionPrice]; positivity
  have nonnegE : 0 ≤ mixedLastPrice (L.transition m) fees.1 c.determinant fees.2 m depth := by
    dsimp [mixedLastPrice, packetTransportPrice]; positivity
  have bound := mixedComponentData_charges S₀.words j L.chart depth m L.positive L.slope_le hv E.1 K₀
    c.determinant.2 hT S₀.smallGain (fun a ↦ (S₀.geometry a).seed_pos.le) S₀.band S₀.meanValue S₀.meanError b z
  have pay (k : ℕ) (hk : k ≤ m) := integerReturn_quartic_purchase (r := 0) (L := depth) L.positive L.small
    L.exponent_nonneg L.exponent_small (by omega)
    (show 0 ≤ (c.cut : ℝ) * (1 + 2 * (countRate : ℝ)) ^ (2 * d₀) * c.seed by positivity)
    nonnegM nonnegE S₀.reserve S₀.depthGain (S₀.seedSum b z hz) bound.1 (bound.2 k hk)
  constructor
  · rw [abs_of_nonneg (Real.sqrt_nonneg _), mul_add]
    have hm := S₀.meanMovement b z hz
    have hp := (pay 0 (Nat.zero_le m)).1
    simp only [Nat.zero_add, Nat.cast_one] at hp
    rw [show (2 : ℝ) / 2 = ((1 : ℝ) + 1) / 2 by norm_num] at hm
    have hsum := (add_le_add hm hp).trans_eq (add_mul _ _ _).symm
    simp only [Fin.val_succ, Fin.val_zero, Nat.zero_add, Nat.cast_one]
    exact hsum
  · intro k hk
    rw [abs_of_nonneg (Real.sqrt_nonneg _), mul_add]
    exact (add_le_add (S₀.meanLast b z hz k hk) (pay k hk).2).trans_eq (add_mul _ _ _).symm

/-- Tight quadratic `TightComponentSolve` at arbitrary movement loss `α ≤ 1/40` for any degree `d₀`. -/
theorem CarrierQuadraticStageInput.tightComponentSolve
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {β : Module.Basis J ℝ (StrongDual ℝ X)}
    {basis : Module.Basis J ℝ F} {L : Site} {R : MixedInverseRates} {c : MixedStageRates}
    {m depth d₀ : ℕ} {V : Weight} {countRate loss : ℝ≥0}
    {ancestry : LocalCarrierAncestry L V d₀ countRate loss}
    (S₀ : CarrierQuadraticStageInput (M := M) (Cut := Cut) (q := q) j β basis L R c m depth d₀ V countRate loss ancestry)
    {loss₀ disc α : ℝ}
    (hres : c.cutLoss + ((2 * d₀ : ℕ) : ℝ) * loss + c.seedLoss ≤ loss₀)
    (hsum : loss₀ + disc ≤ α) (hα : α ≤ 1 / 40)
    (hdisc :
      let bill := carrierChainPrices (q := q) j β basis L R c m depth d₀ countRate
      bill.1 * L.amplitude ^ disc ≤ 1 ∧ bill.2 * L.amplitude ^ disc ≤ 1)
    (hmeanTight : ∀ b z, z ∈ L.obs b →
      (Real.sqrt L.amplitude) ^ 2 * S₀.meanValue b z ≤
        (c.meanMovement : ℝ) * (L.amplitude ^ (1 - α) * L.δ ^ (-3 / 2 : ℝ))) :
    TightComponentSolve L.chart L.obs 1 (quadSource L.demand V.weight.field)
      L.reference m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ α
      ((c.meanMovement : ℝ) + 1) ((c.meanError : ℝ) + 1) {S₀.output.weight} := by
  let fees := highMassUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M)
    j β basis R ((2 * d₀ : ℕ) : ℝ) (Nat.cast_nonneg _) m depth
  have E := highMassUnitFees_spec (κ := κ) («ι» := «ι») (q := q) (M := M)
    j β basis R ((2 * d₀ : ℕ) : ℝ) (Nat.cast_nonneg _) m depth
  have physicalMean := QuarticComponentData.MeanReady.of_normalized_reference S₀.data L.chart L.obs
    (quadSource L.demand V.weight.field) L.scale L.reference L.smooth L.slope L.δ m
    (finiteNormalMean Finset.univ S₀.summands) S₀.paidMean
  exact tightComponentSolve_of_carrier_assembly j L c V countRate loss ancestry
    S₀.words S₀.cut S₀.mask S₀.unique (fun a ↦ (S₀.geometry a).inChart) S₀.body_in_chart S₀.reads
    (fun a ↦ (S₀.geometry a).seed_pos.le) S₀.band S₀.depthGain S₀.seedBound S₀.cutCount
    fees.1 fees.2 E.1 E.2.1 S₀.smallGain (finiteNormalMean Finset.univ S₀.summands)
    (fun a ↦ (S₀.piece a).paid.mode) S₀.meanValue S₀.meanError physicalMean
    (fun a ↦ (S₀.paidModes a).1) hres hsum hα hdisc hmeanTight S₀.meanLast

/-- Standard `QuarticComponentSolve 1` at price `5` directly from `CarrierQuadraticStageInput`. -/
theorem CarrierQuadraticStageInput.componentSolve
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {β : Module.Basis J ℝ (StrongDual ℝ X)}
    {basis : Module.Basis J ℝ F} {L : Site} {R : MixedInverseRates} {c : MixedStageRates}
    {m depth d₀ : ℕ} {V : Weight} {countRate loss : ℝ≥0}
    {ancestry : LocalCarrierAncestry L V d₀ countRate loss}
    (S₀ : CarrierQuadraticStageInput (M := M) (Cut := Cut) (q := q) j β basis L R c m depth d₀ V countRate loss ancestry)
    {loss₀ disc : ℝ}
    (hres : c.cutLoss + ((2 * d₀ : ℕ) : ℝ) * loss + c.seedLoss ≤ loss₀)
    (hsum : loss₀ + disc ≤ 1 / 40)
    (hdisc :
      let bill := carrierChainPrices (q := q) j β basis L R c m depth d₀ countRate
      bill.1 * L.amplitude ^ disc ≤ 1 ∧ bill.2 * L.amplitude ^ disc ≤ 1)
    (hmM : (c.meanMovement : ℝ) ≤ 4) (hmE : (c.meanError : ℝ) ≤ 4) :
    QuarticComponentSolve L.chart L.obs 1 (quadSource L.demand V.weight.field)
      L.reference m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ 5 5 univ := by
  have dp : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
  have htight := S₀.tightComponentSolve (loss₀ := loss₀) (disc := disc) (α := 1 / 40)
    hres hsum le_rfl hdisc (fun b z hz ↦ by
      have raw := S₀.meanMovement b z hz
      rwa [show (2 : ℝ) / 2 = 1 by norm_num, show -3 * (1 : ℝ) / 2 = -3 / 2 by norm_num] at raw)
  exact (htight.retain_field le_rfl L.positive.le dp.le (by linarith) (by linarith) (mem_univ _)).toStandard
    L.positive L.small dp.le (by norm_num) le_rfl

def Deg2QuadraticStageInput.piece
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {β : Module.Basis J ℝ (StrongDual ℝ X)}
    {basis : Module.Basis J ℝ F} {L : Site} {R : MixedInverseRates} {c : MixedStageRates}
    {m depth : ℕ} {V : Weight} {countRate loss : ℝ≥0}
    {ancestry : LocalCarrierAncestry L V 2 countRate loss}
    (S₀ : Deg2QuadraticStageInput (M := M) (Cut := Cut) (q := q) j β basis L R c m depth V countRate loss ancestry)
    (a : Fin S₀.count) : PhysicalReturnWordPiece S q L.G (L.chart (S₀.words a).source)
    (S₀.words a).label (S₀.words a).phase (S₀.words a).wavelength :=
  let «D» := S₀.words a
  let geom := S₀.geometry a
  let fees := mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R m depth
  let buy := (mixedUnitFees_spec (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R m depth).2.2
  let paid := buy «D» (L.chart «D».source) (nativeChart_mem_maximalAtlas (L.atlas.smoothChart _) _ _) L.G
    (contMDiff_const_rescale L.reference L.smooth (L.scale : ℝ)⁻¹) L.slope L.amplitude L.slope_ne L.positive
    (S₀.band a).2.2.1 (S₀.band a).2.1 geom
  «D».purchasedPiece j (L.chart «D».source) L.G m depth L.slope L.amplitude fees.1 fees.2 geom.openDomain geom.inChart paid

def Deg2QuadraticStageInput.output
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {β : Module.Basis J ℝ (StrongDual ℝ X)}
    {basis : Module.Basis J ℝ F} {L : Site} {R : MixedInverseRates} {c : MixedStageRates}
    {m depth : ℕ} {V : Weight} {countRate loss : ℝ≥0}
    {ancestry : LocalCarrierAncestry L V 2 countRate loss}
    (S₀ : Deg2QuadraticStageInput (M := M) (Cut := Cut) (q := q) j β basis L R c m depth V countRate loss ancestry) :
    Weight :=
  ⟨QuarticWeight.fromComponents (fun a ↦ L.amplitude ^ (S₀.words a).exponent)
    (finiteNormalMean Finset.univ S₀.summands)
    (fun a ↦ (S₀.piece a).paid.mode), fun a ↦ (S₀.words a).label⟩

def Deg2QuadraticStageInput.data
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {β : Module.Basis J ℝ (StrongDual ℝ X)}
    {basis : Module.Basis J ℝ F} {L : Site} {R : MixedInverseRates} {c : MixedStageRates}
    {m depth : ℕ} {V : Weight} {countRate loss : ℝ≥0}
    {ancestry : LocalCarrierAncestry L V 2 countRate loss}
    (S₀ : Deg2QuadraticStageInput (M := M) (Cut := Cut) (q := q) j β basis L R c m depth V countRate loss ancestry) :
    QuarticComponentData n «ι» S₀.count :=
  let fees := mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R m depth
  mixedComponentData S₀.words j L.chart depth m L.slope L.amplitude fees.1 fees.2
    (L.transition m) L.δ S₀.meanValue S₀.meanError

private theorem Deg2QuadraticStageInput.subset_outer
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {β : Module.Basis J ℝ (StrongDual ℝ X)}
    {basis : Module.Basis J ℝ F} {L : Site} {R : MixedInverseRates} {c : MixedStageRates}
    {m depth : ℕ} {V : Weight} {countRate loss : ℝ≥0}
    {ancestry : LocalCarrierAncestry L V 2 countRate loss}
    (S₀ : Deg2QuadraticStageInput (M := M) (Cut := Cut) (q := q) j β basis L R c m depth V countRate loss ancestry)
    (a : Fin S₀.count) : (S₀.words a).body ⊆ (S₀.words a).outerBody :=
  mixedWordBody_subset (S₀.words a).forcing (S₀.geometry a).compact.isClosed (S₀.geometry a).input.2.2.1

private theorem Deg2QuadraticStageInput.body_in_chart
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {β : Module.Basis J ℝ (StrongDual ℝ X)}
    {basis : Module.Basis J ℝ F} {L : Site} {R : MixedInverseRates} {c : MixedStageRates}
    {m depth : ℕ} {V : Weight} {countRate loss : ℝ≥0}
    {ancestry : LocalCarrierAncestry L V 2 countRate loss}
    (S₀ : Deg2QuadraticStageInput (M := M) (Cut := Cut) (q := q) j β basis L R c m depth V countRate loss ancestry)
    (a : Fin S₀.count) : (S₀.words a).body ⊆ (L.chart (S₀.words a).source).target :=
  (S₀.subset_outer a).trans
    ((S₀.geometry a).sampledBody.trans ((S₀.geometry a).sample.trans (S₀.geometry a).inChart))

theorem Deg2QuadraticStageInput.uses_source
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {β : Module.Basis J ℝ (StrongDual ℝ X)}
    {basis : Module.Basis J ℝ F} {L : Site} {R : MixedInverseRates} {c : MixedStageRates}
    {m depth : ℕ} {V : Weight} {countRate loss : ℝ≥0}
    {ancestry : LocalCarrierAncestry L V 2 countRate loss}
    (S₀ : Deg2QuadraticStageInput (M := M) (Cut := Cut) (q := q) j β basis L R c m depth V countRate loss ancestry) :
    L.uses S₀.output (L.forcing V V V 0) := by
  intro b O op inside
  exact mixedReturn_uses_forcing j S₀.words L.chart b (L.phase b) (L.wavelength b)
    (finiteNormalMean Finset.univ S₀.summands) (fun a ↦ (S₀.piece a).paid.mode) L.amplitude _
    S₀.mask (fun a ↦ (S₀.geometry a).inChart) S₀.body_in_chart
    (fun a ↦ (S₀.piece a).paid.realSupport) (fun a ↦ (S₀.piece a).paid.imagSupport)
    (S₀.reads b) O op inside

theorem Deg2QuadraticStageInput.paidMean
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {β : Module.Basis J ℝ (StrongDual ℝ X)}
    {basis : Module.Basis J ℝ F} {L : Site} {R : MixedInverseRates} {c : MixedStageRates}
    {m depth : ℕ} {V : Weight} {countRate loss : ℝ≥0}
    {ancestry : LocalCarrierAncestry L V 2 countRate loss}
    (S₀ : Deg2QuadraticStageInput (M := M) (Cut := Cut) (q := q) j β basis L R c m depth V countRate loss ancestry) :
    S₀.data.MeanReady L.chart L.obs (quadSource L.demand V.weight.field)
      L.G L.slope L.δ m (finiteNormalMean Finset.univ S₀.summands) := by
  have hten : (mixedChartSelection L.demand V V V L.phase L.wavelength 0).tensor =
      quadSource L.demand V.weight.field := rfl
  rw [← hten]
  apply meanReady_of_actual_fourier_sampling _ _ L.chart L.obs L.G
    (contMDiff_const_rescale L.reference L.smooth (L.scale : ℝ)⁻¹)
    (fun b ↦ nativeChart_mem_maximalAtlas (L.atlas.smoothChart b) _ _)
    (fun b ↦ nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff b) _ _)
    L.slope_ne (Real.rpow_nonneg L.positive.le _) m Finset.univ S₀.summands S₀.meanPosition S₀.meanBook

theorem Deg2QuadraticStageInput.paidModes
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {β : Module.Basis J ℝ (StrongDual ℝ X)}
    {basis : Module.Basis J ℝ F} {L : Site} {R : MixedInverseRates} {c : MixedStageRates}
    {m depth : ℕ} {V : Weight} {countRate loss : ℝ≥0}
    {ancestry : LocalCarrierAncestry L V 2 countRate loss}
    (S₀ : Deg2QuadraticStageInput (M := M) (Cut := Cut) (q := q) j β basis L R c m depth V countRate loss ancestry)
    (a : Fin S₀.count) :
    let «D» := S₀.data
    let word := S₀.piece a
    «D».ModeReady L.chart L.obs L.reference L.σ L.δ m a word.paid.mode ∧ ∀ b z, z ∈ L.obs b →
      NativePacketBound (L.chart b) z (m + 2) L.δ word.paid.mode.realField («D».packetValue b z a) ∧
      NativePacketBound (L.chart b) z (m + 2) L.δ word.paid.mode.imagField («D».packetValue b z a) := by
  let «D» := S₀.words a
  let fees := mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R m depth
  have E := mixedUnitFees_spec (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R m depth
  have cc : 0 ≤ fees.1 := zero_le_one.trans E.1
  have kk : 0 ≤ fees.2 := E.2.1
  have hw : 0 < L.amplitude ^ «D».exponent := Real.rpow_pos_of_pos L.positive _
  have hd : 0 < «D».determinant := (S₀.band a).2.2.1
  have hs : 0 ≤ «D».seed := (S₀.geometry a).seed_pos.le
  have hvel : 0 ≤ «D».velocity depth L.slope L.amplitude fees.1 fees.2 := by
    dsimp [MixedIntegerWord.velocity, integerReturnRawVelocity]; positivity
  have herr : 0 ≤ «D».error depth L.amplitude fees.1 fees.2 := by
    dsimp [MixedIntegerWord.error, integerReturnRawError]; positivity
  have paid := E.2.2 «D» (L.chart «D».source) (nativeChart_mem_maximalAtlas (L.atlas.smoothChart _) _ _) L.G
    (contMDiff_const_rescale L.reference L.smooth (L.scale : ℝ)⁻¹) L.slope L.amplitude L.slope_ne L.positive hd
    (S₀.band a).2.1 (S₀.geometry a)
  exact mixedPurchasedPiece_ready S₀.words j L.atlas L.window L.closed L.inside L.center L.scale L.smallScale
    L.reference L.smooth m depth L.slope L.amplitude fees.1 fees.2 L.δ (Real.rpow_pos_of_pos L.positive _)
    (Real.rpow_le_one L.positive.le L.small L.exponent_nonneg) S₀.meanValue S₀.meanError a
    (S₀.geometry a).openDomain (S₀.geometry a).inChart
    ((S₀.geometry a).compact.of_isClosed_subset isClosed_closure (S₀.subset_outer a))
    ((S₀.subset_outer a).trans (S₀.geometry a).sampledBody) (S₀.geometry a).sample
    ((Set.image_mono (S₀.subset_outer a)).trans (S₀.inWindow a)) hvel herr paid

theorem Deg2QuadraticStageInput.seedSum
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {β : Module.Basis J ℝ (StrongDual ℝ X)}
    {basis : Module.Basis J ℝ F} {L : Site} {R : MixedInverseRates} {c : MixedStageRates}
    {m depth : ℕ} {V : Weight} {countRate loss : ℝ≥0}
    {ancestry : LocalCarrierAncestry L V 2 countRate loss}
    (S₀ : Deg2QuadraticStageInput (M := M) (Cut := Cut) (q := q) j β basis L R c m depth V countRate loss ancestry)
    (b : «ι») (z : X) (hz : z ∈ L.obs b) :
    let active := activeIntegerPacketModes L.chart (fun a ↦ (S₀.words a).source) (fun a ↦ (S₀.words a).body) b z
    (∑ a ∈ active, (S₀.words a).seed) ≤ ((c.cut : ℝ) * (1 + 2 * (countRate : ℝ)) ^ 4 * c.seed) *
      L.amplitude ^ (-(c.cutLoss + (4 : ℝ) * loss + c.seedLoss)) *
      L.δ ^ (-3 * ((0 : ℕ) : ℝ) / 2) := by
  simpa only [show ((2 * 2 : ℕ) : ℝ) = (4 : ℝ) by norm_num] using
    carrier_active_seedSum j L c 2 V countRate loss ancestry S₀.words S₀.cut S₀.mask S₀.unique
      (fun a ↦ (S₀.geometry a).inChart) S₀.body_in_chart S₀.reads S₀.seedBound S₀.cutCount b z hz

/-- Assemble a `PaidQuarticStage` at `i = 0` using canonical `mixedUnitFees` and `mixedChainPrices ... 4`! -/
def Deg2QuadraticStageInput.paidStage
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {β : Module.Basis J ℝ (StrongDual ℝ X)}
    {basis : Module.Basis J ℝ F} {L : Site} {R : MixedInverseRates} {c : MixedStageRates}
    {m depth : ℕ} {V : Weight} {countRate loss : ℝ≥0}
    {ancestry : LocalCarrierAncestry L V 2 countRate loss}
    (S₀ : Deg2QuadraticStageInput (M := M) (Cut := Cut) (q := q) j β basis L R c m depth V countRate loss ancestry) :
    PaidQuarticStage L m V V V 0
      (mixedChainPrices (q := q) j β basis L R c m depth 4 countRate) := by
  classical
  let fees := mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R m depth
  let «D» := S₀.data
  let H := mixedLowerForcing L.demand V.weight V.weight V.weight 0
  let P := finiteNormalMean Finset.univ S₀.summands
  let modes := fun a ↦ (S₀.piece a).paid.mode
  have physicalMean := QuarticComponentData.MeanReady.of_normalized_reference «D» L.chart L.obs H
    L.scale L.reference L.smooth L.slope L.δ m P S₀.paidMean
  refine PaidQuarticStage.ofComponents (L := L) (U := V) (V := V) (Z := V) (i := 0)
    «D» P modes (fun a ↦ (S₀.words a).label) physicalMean
    (fun a ↦ (S₀.paidModes a).1) (fun a b z hz ↦ ((S₀.paidModes a).2 b z hz).2)
    S₀.uses_source ?_
  intro _ _ b z hz
  have E := mixedUnitFees_spec (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R m depth
  have C₀ : 0 ≤ fees.1 := zero_le_one.trans E.1
  have K₀ : 0 ≤ fees.2 := E.2.1
  have hT : 0 ≤ L.transition m :=
    zero_le_one.trans (L.atlas.integerPacketTransitionCost_spec L.window L.closed L.inside m).1
  have hv : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
  have nonnegM : 0 ≤ mixedMovementPrice (L.transition m) c.determinant fees.2 m depth := by
    dsimp [mixedMovementPrice, packetTransitionPrice]; positivity
  have nonnegE : 0 ≤ mixedLastPrice (L.transition m) fees.1 c.determinant fees.2 m depth := by
    dsimp [mixedLastPrice, packetTransportPrice]; positivity
  have bound := mixedComponentData_charges S₀.words j L.chart depth m L.positive L.slope_le hv E.1 K₀
    c.determinant.2 hT S₀.smallGain (fun a ↦ (S₀.geometry a).seed_pos.le) S₀.band S₀.meanValue S₀.meanError b z
  have pay (k : ℕ) (hk : k ≤ m) := integerReturn_quartic_purchase (r := 0) (L := depth) L.positive L.small
    L.exponent_nonneg L.exponent_small (by omega)
    (show 0 ≤ (c.cut : ℝ) * (1 + 2 * (countRate : ℝ)) ^ 4 * c.seed by positivity)
    nonnegM nonnegE S₀.reserve S₀.depthGain (S₀.seedSum b z hz) bound.1 (bound.2 k hk)
  constructor
  · rw [abs_of_nonneg (Real.sqrt_nonneg _), mul_add]
    have hm := S₀.meanMovement b z hz
    have hp := (pay 0 (Nat.zero_le m)).1
    simp only [Nat.zero_add, Nat.cast_one] at hp
    rw [show (2 : ℝ) / 2 = ((1 : ℝ) + 1) / 2 by norm_num] at hm
    have hsum := (add_le_add hm hp).trans_eq (add_mul _ _ _).symm
    simp only [Fin.val_succ, Fin.val_zero, Nat.zero_add, Nat.cast_one]
    exact hsum
  · intro k hk
    rw [abs_of_nonneg (Real.sqrt_nonneg _), mul_add]
    exact (add_le_add (S₀.meanLast b z hz k hk) (pay k hk).2).trans_eq (add_mul _ _ _).symm

/-- Tight quadratic `TightComponentSolve` from canonical `Deg2QuadraticStageInput` (`mass ≤ 4`). -/
theorem Deg2QuadraticStageInput.tightComponentSolve
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {β : Module.Basis J ℝ (StrongDual ℝ X)}
    {basis : Module.Basis J ℝ F} {L : Site} {R : MixedInverseRates} {c : MixedStageRates}
    {m depth : ℕ} {V : Weight} {countRate loss : ℝ≥0}
    {ancestry : LocalCarrierAncestry L V 2 countRate loss}
    (S₀ : Deg2QuadraticStageInput (M := M) (Cut := Cut) (q := q) j β basis L R c m depth V countRate loss ancestry)
    {loss₀ disc α : ℝ}
    (hres : c.cutLoss + (4 : ℝ) * loss + c.seedLoss ≤ loss₀)
    (hsum : loss₀ + disc ≤ α) (hα : α ≤ 1 / 40)
    (hdisc :
      let bill := mixedChainPrices (q := q) j β basis L R c m depth 4 countRate
      bill.1 * L.amplitude ^ disc ≤ 1 ∧ bill.2 * L.amplitude ^ disc ≤ 1)
    (hmeanTight : ∀ b z, z ∈ L.obs b →
      (Real.sqrt L.amplitude) ^ 2 * S₀.meanValue b z ≤
        (c.meanMovement : ℝ) * (L.amplitude ^ (1 - α) * L.δ ^ (-3 / 2 : ℝ))) :
    TightComponentSolve L.chart L.obs 1 (quadSource L.demand V.weight.field)
      L.reference m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ α
      ((c.meanMovement : ℝ) + 1) ((c.meanError : ℝ) + 1) {S₀.output.weight} := by
  let fees := mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R m depth
  have E := mixedUnitFees_spec (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R m depth
  have physicalMean := QuarticComponentData.MeanReady.of_normalized_reference S₀.data L.chart L.obs
    (quadSource L.demand V.weight.field) L.scale L.reference L.smooth L.slope L.δ m
    (finiteNormalMean Finset.univ S₀.summands) S₀.paidMean
  exact tightComponentSolve_of_carrier_assembly (d₀ := 2) j L c V countRate loss ancestry
    S₀.words S₀.cut S₀.mask S₀.unique (fun a ↦ (S₀.geometry a).inChart) S₀.body_in_chart S₀.reads
    (fun a ↦ (S₀.geometry a).seed_pos.le) S₀.band S₀.depthGain S₀.seedBound S₀.cutCount
    fees.1 fees.2 E.1 E.2.1 S₀.smallGain (finiteNormalMean Finset.univ S₀.summands)
    (fun a ↦ (S₀.piece a).paid.mode) S₀.meanValue S₀.meanError physicalMean
    (fun a ↦ (S₀.paidModes a).1)
    (by simpa only [show ((2 * 2 : ℕ) : ℝ) = (4 : ℝ) by norm_num] using hres)
    hsum hα hdisc hmeanTight S₀.meanLast

/-- Standard `QuarticComponentSolve 1` at price `5` from canonical `Deg2QuadraticStageInput`. -/
theorem Deg2QuadraticStageInput.componentSolve
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {β : Module.Basis J ℝ (StrongDual ℝ X)}
    {basis : Module.Basis J ℝ F} {L : Site} {R : MixedInverseRates} {c : MixedStageRates}
    {m depth : ℕ} {V : Weight} {countRate loss : ℝ≥0}
    {ancestry : LocalCarrierAncestry L V 2 countRate loss}
    (S₀ : Deg2QuadraticStageInput (M := M) (Cut := Cut) (q := q) j β basis L R c m depth V countRate loss ancestry)
    {loss₀ disc : ℝ}
    (hres : c.cutLoss + (4 : ℝ) * loss + c.seedLoss ≤ loss₀)
    (hsum : loss₀ + disc ≤ 1 / 40)
    (hdisc :
      let bill := mixedChainPrices (q := q) j β basis L R c m depth 4 countRate
      bill.1 * L.amplitude ^ disc ≤ 1 ∧ bill.2 * L.amplitude ^ disc ≤ 1)
    (hmM : (c.meanMovement : ℝ) ≤ 4) (hmE : (c.meanError : ℝ) ≤ 4) :
    QuarticComponentSolve L.chart L.obs 1 (quadSource L.demand V.weight.field)
      L.reference m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ 5 5 univ := by
  have dp : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
  have htight := S₀.tightComponentSolve (loss₀ := loss₀) (disc := disc) (α := 1 / 40)
    hres hsum le_rfl hdisc (fun b z hz ↦ by
      have raw := S₀.meanMovement b z hz
      rwa [show (2 : ℝ) / 2 = 1 by norm_num, show -3 * (1 : ℝ) / 2 = -3 / 2 by norm_num] at raw)
  exact (htight.retain_field le_rfl L.positive.le dp.le (by linarith) (by linarith) (mem_univ _)).toStandard
    L.positive L.small dp.le (by norm_num) le_rfl

/-- Grid-level constructor: from `CarrierFourierCells` + slow-width `observedVelocityWindow`
+ unit-blank `wordsAtMass` + `RemainingMeanErrors`, assemble a complete `CarrierQuadraticStageInput`
for arbitrary carrier degree `d₀`! -/
def carrierStageInput_of_prepaid_cells [Fintype Cut] [DecidableEq «ι»] [CompactSpace M]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F) (site : Site) (phase : κ → M → ℝ) (wave : κ → ℝ)
    (R : MixedInverseRates) (base : MixedStageRates) (m depth d₀ : ℕ) (V : Weight)
    (countRate loss : ℝ≥0)
    (ancestry : LocalCarrierAncestry (site.withMaterialPhases phase wave) V d₀ countRate loss)
    (G : CarrierFourierCells (M := M) (n := n) (Cut := Cut) (S := S) (F := F) (q := q)
      (site.withMaterialPhases phase wave) V d₀)
    (cut primary : ForcingSeedRate) (τ : ℝ) (hτ : 0 ≤ τ) :
    let L := site.withMaterialPhases phase wave
    let order := m + 3 + depth
    let rate := foldedPhysicalSeedRate j order 1 cut primary primary primary 0
    let c := rate.stageRates base τ
    let fees := highMassUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M)
      j β basis R ((2 * d₀ : ℕ) : ℝ) (Nat.cast_nonneg _) m depth
    (∀ a, wordsAtMass R ((2 * d₀ : ℕ) : ℝ) j β basis
      ({(G.rawWords site phase wave V d₀ a).blank with seed := 1} : Word)
      (L.chart (G.rawWords site phase wave V d₀ a).source) L.G L.slope L.amplitude order) →
    (∀ a y, y ∈ (G.rawWords site phase wave V d₀ a).domain →
      y ∉ (G.rawWords site phase wave V d₀ a).outerBody → G.maskAt site phase wave V d₀ a y = 0) →
    (∀ a z, z ∈ (G.rawWords site phase wave V d₀ a).samples ∩
        tsupport (G.maskAt site phase wave V d₀ a) →
      L.observedVelocityWindow V (G.rawWords site phase wave V d₀ a).source order
        ⟨Real.sqrt (L.amplitude ^ (G.rawWords site phase wave V d₀ a).exponent),
          Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩ primary τ 0 z) →
    (∀ a z, z ∈ (G.rawWords site phase wave V d₀ a).samples ∩
        tsupport (G.maskAt site phase wave V d₀ a) →
      ∃ (patchM : Set X) (cutoffFee : ℝ), IsOpen patchM ∧ z ∈ patchM ∧
        ForcingJet order
          ⟨Real.sqrt (L.amplitude ^ (G.rawWords site phase wave V d₀ a).exponent),
            Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩
          patchM {z} (G.maskAt site phase wave V d₀ a) cutoffFee ∧
        cut.Pays L.amplitude L.δ τ 0 cutoffFee) →
    (∀ a, (L.chart (G.rawWords site phase wave V d₀ a).source).symm ''
        (G.rawWords site phase wave V d₀ a).outerBody ⊆
      L.window (G.rawWords site phase wave V d₀ a).source) →
    (∀ a, let w := L.amplitude ^ (G.rawWords site phase wave V d₀ a).exponent
      L.δ ≤ w ∧ w ≤ 1 ∧ 0 < (G.rawWords site phase wave V d₀ a).determinant ∧
      L.δ ^ (1 / 2 : ℝ) ≤ base.determinant * (G.rawWords site phase wave V d₀ a).determinant ∧
      w / (Real.sqrt w * (G.rawWords site phase wave V d₀ a).determinant) ≤
        base.determinant * L.amplitude ^ base.gap) →
    3 ≤ base.gap * ((depth + 1 : ℕ) : ℝ) →
    fees.1 * ((base.determinant : ℝ) * L.amplitude ^ base.gap) ≤ 1 →
    base.cutLoss + ((2 * d₀ : ℕ) : ℝ) * loss + (rate.loss : ℝ) * τ ≤ 1 / 40 →
    (∀ b z, z ∈ L.obs b →
      (((activeIntegerPacketModes L.chart
          (fun a ↦ (G.rawWords site phase wave V d₀ a).source)
          (fun a ↦ (G.rawWords site phase wave V d₀ a).outerBody) b z).image
          (mixedGridCell (G.labels site phase wave V d₀))).card : ℝ) ≤
        (base.cut : ℝ) * L.amplitude ^ (-base.cutLoss)) →
    ∀ (meanCount : ℕ) (summands : Fin meanCount → QuarticMeanField n M)
      (meanValue : «ι» → X → ℝ) (meanError : «ι» → X → ℕ → ℝ),
    (∀ b z, z ∈ L.obs b →
      meanObservationPrice ((finiteNormalMean Finset.univ summands).field ∘ ((L.chart b).symm : X → M))
        z m L.δ ≤ meanValue b z) →
    G.RemainingMeanErrors site phase wave V d₀ j depth m fees.1 fees.2
      (L.transition m) L.δ meanValue meanError L.slope Finset.univ summands →
    (∀ b z, z ∈ L.obs b → (Real.sqrt L.amplitude) ^ 2 * meanValue b z ≤
      base.meanMovement * (L.amplitude ^ ((2 : ℝ) / 2 - 1 / 40) * L.δ ^ (-3 * (1 : ℝ) / 2))) →
    (∀ b z, z ∈ L.obs b → ∀ k ≤ m, (Real.sqrt L.amplitude) ^ 2 * meanError b z k ≤
      base.meanError * L.amplitude ^ (2 + 1 / 8 : ℝ)) →
    CarrierQuadraticStageInput (M := M) (Cut := Cut) (q := q) j β basis L R c m depth d₀ V countRate loss ancestry := by
  intro L order rate c fees shape off hwin hmask inWindow band depthGain smallGain reserve
    outerCuts meanCount summands meanValue meanError meanPos remaining meanMove meanLast
  let W := G.prepaidWords site phase wave V d₀ j order cut primary τ
  have raw (a : Fin (G.slots site phase wave V d₀)) :
      wordsAtMass R ((2 * d₀ : ℕ) : ℝ) j β basis (W a) (L.chart (W a).source) L.G L.slope L.amplitude order :=
    prepaidMaterialCell_rawAtMass_of_observedVelocityWindow j β basis
      (G.rawWords site phase wave V d₀ a) L R ((2 * d₀ : ℕ) : ℝ) V order
      (G.maskAt site phase wave V d₀ a) cut primary τ hτ (shape a) (off a) (band a).2.1 (hwin a) (hmask a)
  have subOuter (a : Fin (G.slots site phase wave V d₀)) : (W a).body ⊆ (W a).outerBody :=
    mixedWordBody_subset (W a).forcing (raw a).compact.isClosed (raw a).input.2.2.1
  refine ⟨G.slots site phase wave V d₀, W, mixedGridCell (G.labels site phase wave V d₀),
    mixedGridWord_unique L (G.labels site phase wave V d₀) G.origin G.geometry,
    G.maskAt site phase wave V d₀, ?_, raw, inWindow, band, depthGain, smallGain, reserve, ?_, ?_,
    meanCount, summands, meanValue, meanError, meanPos,
    G.fourierMeanErrorBounds site phase wave V d₀ j order cut primary τ depth m fees.1 fees.2
      (L.transition m) L.δ meanValue meanError L.slope Finset.univ summands remaining,
    meanMove, meanLast⟩
  · intro b a
    exact (G.rawWords site phase wave V d₀ a).prepaidMaterialCell_reads j site phase wave V V V 0 order
      (G.maskAt site phase wave V d₀ a) cut primary primary primary τ (shape a).inChart b
  · intro a
    exact ((G.rawWords site phase wave V d₀ a).prepaidMaterialCell_seed_value j L V V V 0 order
      (G.maskAt site phase wave V d₀ a) cut primary primary primary τ base).le
  · intro b z hz
    have hle : (((activeIntegerPacketModes L.chart (fun a ↦ (W a).source) (fun a ↦ (W a).body) b z).image
          (mixedGridCell (G.labels site phase wave V d₀))).card : ℝ) ≤
        (((activeIntegerPacketModes L.chart
          (fun a ↦ (G.rawWords site phase wave V d₀ a).source)
          (fun a ↦ (G.rawWords site phase wave V d₀ a).outerBody) b z).image
          (mixedGridCell (G.labels site phase wave V d₀))).card : ℝ) := by
      exact_mod_cast activeIntegerPacketModes_image_mono L.chart
        (fun a ↦ (G.rawWords site phase wave V d₀ a).source)
        (fun a ↦ (W a).body) (fun a ↦ (G.rawWords site phase wave V d₀ a).outerBody)
        subOuter (mixedGridCell (G.labels site phase wave V d₀)) b z
    exact hle.trans (outerCuts b z hz)

end CarrierStage

/-! ### Section 5: End-to-end Route B closure bridges (Degree 2 & Degree 3 → `PhysicalQuarticPacketSolve`) -/

section EndToEndBridges

universe u v
variable {n q : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  {idx : Type v} [Fintype idx] {κ : Type*} [DecidableEq κ]
  {J S F Cut : Type*} [DecidableEq Cut] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ, CriticalEmbedding.E (criticalDim n))
local notation "Site" => MixedPhysicalSite κ idx n M
local notation "Weight" => MixedPhysicalWeight κ n M

/-- **Bridge A (Degree `≤ 2`, `mass ≤ 4`)**:
For any displaced pair `U + y • B` with `|y| ≤ 2 * L.δ ^ (3 / 2 : ℝ)`,
automatically constructs `V := displacedPair U B y` with:
- `LocalCarrierAncestry L V 2 cover.countRate cover.loss` (so every word in `g(V)` has `l¹`-mass `≤ 4`!),
- slow-width `observedVelocityWindow` at arbitrary width `ell` and order `N` (degree `0`, zero `(ell/δ)^N` blowup!),
and wires any canonical `Deg2QuadraticStageInput` (using standard `MixedInverseRates.words` and `mixedUnitFees`)
into `QuarticComponentSolve 1 (quadSource L.demand (U.weight.field + y • B.weight.field)) 5 univ`. -/
theorem quadratic_solve_of_displacedPair_stage [DecidableEq idx] [CompactSpace M]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F) (L : Site) (m N : ℕ) (ell : {x : ℝ // 0 < x})
    (r₀ r₁ : ForcingSeedRate) (τ : ℝ) (hτ : 0 ≤ τ)
    (U B : Weight) (y : ℝ) (hy : |y| ≤ 2 * L.δ ^ (3 / 2 : ℝ))
    (cover : MixedPrimaryCover L U) (priorB : L.uses B (L.forcing U U U 0))
    (winU : ∀ b z, z ∈ L.obs b → L.observedVelocityWindow U b N ell r₀ τ 0 z)
    (winB : ∀ b z, z ∈ L.obs b → L.observedVelocityWindow B b N ell r₁ τ 1 z)
    (stageProducer : ∀ (V : Weight)
      (anc : LocalCarrierAncestry L V 2 cover.countRate cover.loss),
      (∀ b z, z ∈ L.obs b →
        L.observedVelocityWindow V b N ell (displacedPairSeedRate r₀ r₁) τ 0 z) →
      ∃ (R : MixedInverseRates) (rate : MixedStageRates) (d : ℕ)
        (_ : Deg2QuadraticStageInput (M := M) (Cut := Cut) (q := q) j dual basis L R rate m d V
          cover.countRate cover.loss anc)
        (loss₀ disc : ℝ),
        let bill := mixedChainPrices (q := q) j dual basis L R rate m d 4 cover.countRate
        rate.cutLoss + (4 : ℝ) * cover.loss + rate.seedLoss ≤ loss₀ ∧
        loss₀ + disc ≤ 1 / 40 ∧
        bill.1 * L.amplitude ^ disc ≤ 1 ∧ bill.2 * L.amplitude ^ disc ≤ 1 ∧
        (rate.meanMovement : ℝ) ≤ 4 ∧ (rate.meanError : ℝ) ≤ 4) :
    QuarticComponentSolve L.chart L.obs 1
      (quadSource L.demand (U.weight.field + y • B.weight.field))
      L.reference m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ 5 5 univ := by
  let V := displacedPair U B y
  have ancV : LocalCarrierAncestry L V 2 cover.countRate cover.loss :=
    localCarrierAncestry_displacedPair L U B y cover priorB
  have winV : ∀ b z, z ∈ L.obs b →
      L.observedVelocityWindow V b N ell (displacedPairSeedRate r₀ r₁) τ 0 z :=
    fun b z hz ↦ displacedPair_observedVelocityWindow L U B b N ell r₀ r₁ τ hτ z hy
      (winU b z hz) (winB b z hz)
  obtain ⟨R, rate, d, S₀, loss₀, disc, hres, hsum, hd1, hd2, hmM, hmE⟩ := stageProducer V ancV winV
  have hsolve := S₀.componentSolve hres hsum ⟨hd1, hd2⟩ hmM hmE
  rwa [displacedPair_field] at hsolve

/-- **Bridge B (Degree `≤ 3`, `mass ≤ 6` → `PhysicalQuarticPacketSolve`)**:
Wires `localCarrierAncestry_displacedModes` + `displacedModes_observedVelocityWindow` +
`CarrierQuadraticStageInput.componentSolve` (powered by arbitrary-mass single-letter phase
collapse at `M = 6`) directly into `NeonFourthDisplaced.physical_packet_of_three_tight_quadratic_responses`.
From a SINGLE uniform `CarrierQuadraticStageInput` producer accepting any degree-3 carrier weight
`V` (with ONLY `LocalCarrierAncestry L V 3 cover.countRate cover.loss` and slow-width
`observedVelocityWindow`, NO `MixedPrimaryCover L V`), automatically instantiates all three
polarization wings and proves `PhysicalQuarticPacketSolve`! -/
theorem physical_packet_of_carrier_displaced_stages [DecidableEq idx] [CompactSpace M]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F)
    {ag : BufferedScalarAtlas idx n M}
    {c : idx → CriticalEmbedding.E n} {s : {x : ℝ // 0 < x}} {hs : (s : ℝ) ≤ 1}
    {g : Reference.Draft.Metric n M} {Fstar : M → CriticalEmbedding.E (criticalDim n)}
    {r : ℕ} {p : PhysicalIterationState (n := n) (M := M)}
    (blocks : PhysicalTransferBlocks ag)
    (smooth : ContMDiff IM IY ∞ Fstar) (μ : ℝ) (hμ : 0 < μ) (unit : μ ≤ 1)
    (sampling : PhysicalFeedbackParameters n r) (windows : FeedbackMaterialWindows ag κ)
    (book : 4 * (16 : ℝ) ≤ (blocks.block r).velocityPrice ∧
      4 * 16 + (2 : ℝ) ^ (blocks.block (r + 1)).grade * (10 * 16 ^ 2) ≤
        (blocks.block r).comparisonPrice)
    (N : ℕ) (ell : {x : ℝ // 0 < x}) (r₀ r₁ r₂ : ForcingSeedRate) (τ : ℝ) (hτ : 0 ≤ τ) :
    let L := reachedMixedPhysicalSite ag blocks c s hs g Fstar smooth μ hμ unit r sampling p windows
    let m := (blocks.block (r + 1)).grade
    let h := L.amplitude
    let solve := fun (i : Fin 4) (H : TensorSection (I := IM) (M := M)) (K : ℝ)
        (out : Set (QuarticWeight n M)) ↦
      QuarticComponentSolve L.chart L.obs i H L.reference m (Real.sqrt h) L.σ h L.δ K K out
    ∀ (U B C : Weight) (cover : MixedPrimaryCover L U),
      L.uses B (L.forcing U U U 0) →
      L.uses C (L.forcing U B U 1) →
      solve 0 0 1 {U.weight} →
      solve 1 (quarticSecondForcing L.demand U.weight) 5 {B.weight} →
      solve 2 (quarticThirdForcing U.weight B.weight) 5 {C.weight} →
      (∀ b z, z ∈ L.obs b → L.observedVelocityWindow U b N ell r₀ τ 0 z) →
      (∀ b z, z ∈ L.obs b → L.observedVelocityWindow B b N ell r₁ τ 1 z) →
      (∀ b z, z ∈ L.obs b → L.observedVelocityWindow C b N ell r₂ τ 2 z) →
      (∀ (V : Weight) (anc : LocalCarrierAncestry L V 3 cover.countRate cover.loss),
        (∀ b z, z ∈ L.obs b →
          L.observedVelocityWindow V b N ell (displacedSeedRate r₀ r₁ r₂) τ 0 z) →
        ∃ (R : MixedInverseRates) (rate : MixedStageRates) (d : ℕ)
          (_ : CarrierQuadraticStageInput (M := M) (Cut := Cut) (q := q) j dual basis L R rate m d 3 V
            cover.countRate cover.loss anc)
          (loss₀ disc : ℝ),
          let bill := carrierChainPrices (q := q) j dual basis L R rate m d 3 cover.countRate
          rate.cutLoss + (6 : ℝ) * cover.loss + rate.seedLoss ≤ loss₀ ∧
          loss₀ + disc ≤ 1 / 40 ∧
          bill.1 * h ^ disc ≤ 1 ∧ bill.2 * h ^ disc ≤ 1 ∧
          (rate.meanMovement : ℝ) ≤ 4 ∧ (rate.meanError : ℝ) ≤ 4) →
      PhysicalQuarticPacketSolve ag c s hs blocks.block g Fstar ((s : ℝ) * μ) r
        (blockExponent r / 8192) p := by
  intro L m h solve U B C cover priorB priorC first second third winU winB winC stageSupply
  have dp : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
  have ht : 0 < L.δ ^ 3 := pow_pos dp 3
  have wingSolve (x y : ℝ) (side : Wing (L.δ ^ 3) x y) :
      TightComponentSolve L.chart L.obs 1
        (quadSource L.demand (U.weight.field + x • C.weight.field + y • B.weight.field))
        L.reference m (Real.sqrt h) L.σ h L.δ (1 / 40) 5 5 univ := by
    let V := displacedModes U B C x y
    have ancV : LocalCarrierAncestry L V 3 cover.countRate cover.loss :=
      localCarrierAncestry_displacedModes L U B C x y cover priorB priorC
    have winV : ∀ b z, z ∈ L.obs b →
        L.observedVelocityWindow V b N ell (displacedSeedRate r₀ r₁ r₂) τ 0 z :=
      fun b z hz ↦ displacedModes_observedVelocityWindow L U B C b N ell r₀ r₁ r₂ τ hτ z ht le_rfl side
        (winU b z hz) (winB b z hz) (winC b z hz)
    obtain ⟨R, rate, d, S₀, loss₀, disc, hres, hsum, hd1, hd2, hmM, hmE⟩ := stageSupply V ancV winV
    have hres' : rate.cutLoss + ((2 * 3 : ℕ) : ℝ) * cover.loss + rate.seedLoss ≤ loss₀ := by
      simpa only [show ((2 * 3 : ℕ) : ℝ) = (6 : ℝ) by norm_num] using hres
    have raw := S₀.componentSolve hres' hsum ⟨hd1, hd2⟩ hmM hmE
    rw [displacedModes_field] at raw
    exact TightComponentSolve.ofStandard raw
  have ht_eq : L.amplitude ^ (0 : ℝ) * L.δ ^ 3 = L.δ ^ 3 := by
    rw [Real.rpow_zero, one_mul]
  refine physical_packet_of_three_tight_quadratic_responses (c := c) (s := s) (hs := hs)
    (g := g) (p := p) blocks smooth μ hμ unit sampling windows book (γ := 0) (α_q := 1 / 40)
    (by norm_num) (by norm_num) U.weight B.weight C.weight first second third ?_ ?_ ?_
  · dsimp only [plus]; rw [ht_eq]; exact wingSolve _ _ .plus
  · dsimp only [reflected]; rw [ht_eq]; exact wingSolve _ _ .minus
  · dsimp only [axis]; rw [ht_eq]
    have last := wingSolve _ _ .axis
    rwa [zero_smul, add_zero] at last

end EndToEndBridges

end NeonHighDegreeCarrier
end CriticalEmbedding.Convergence
end
